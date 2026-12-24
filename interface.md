# GNSS velocity interface

The [host function](host/velocity.mjs) compiles the [velocity program](dist/velocity.wasm) once and creates a fresh WebAssembly instance for each call.  A call supplies eight JavaScript arrays of binary64 numbers and a scalar threshold.  Every input refers to the same measurement epoch.  All matrices use row-major order.

## Inputs

| Argument | Shape | Meaning |
|---|---|---|
| `v` | 3 | Velocity of the reference point in north, east, down axes, m/s |
| `R` | 3 × 3 | Body-to-navigation rotation, with body axes forward, right, down |
| `g` | 3 | Gyro angular rate in body axes, rad/s |
| `b` | 3 | Gyro bias in body axes, rad/s |
| `r` | 3 | Reference point to antenna in body axes, m |
| `z` | 3 | Measured antenna velocity in navigation axes, m/s |
| `prior` | 15 × 15 | Prediction error covariance |
| `noise` | 3 × 3 | Velocity measurement error covariance, m²/s² |
| `threshold` | Scalar | Finite nonnegative limit on the squared Mahalanobis distance |

The error coordinates are position (m), velocity (m/s), right-local rotation (rad), gyro bias (rad/s), and accelerometer bias (m/s²), in five blocks of three.  The first two blocks use navigation axes and the last three use body axes.  Each covariance entry has the product of the units of its two coordinates.

The caller supplies a rotation and a rigid mounting in the stated frames.  The numerical proof uses the exact real values of the supplied binary64 entries, including any rounding in the rotation.  Physical alignment, receiver selection, noise calibration, time alignment, and conversion to binary64 require separate checks.

```js
import {readFileSync} from "node:fs";
import {loadVelocity} from "./host/velocity.mjs";

const velocity = await loadVelocity(readFileSync("dist/velocity.wasm"));
const result = velocity([v, R, g, b, r, z, prior, noise], threshold);
```

The host checks the number and types of the arguments and limits the arrays to 258 elements in total.  It rejects missing elements, nonnumeric entries, and excess storage before calling the module.  For each array it calls `alloc` with `8*(length+1)` bytes, then writes the length as a 64-bit integer followed by the elements, all little-endian.  The host writes a NaN array element as `0x7ff8000000000000`.  The scalar threshold passes through the WebAssembly floating-point API.  The proof covers Lean float representations, which use the canonical NaN.

The [argument placement proof](Imu/Host.lean) starts with a heap top of 4,096 bytes.  The eight arrays cost at most 2,512 bytes including headers.  For a call from a ready store with represented arguments, the [compiled theorem](Imu/Master.lean) requires 57,280 bytes of room after placement.  The resulting heap top is at most 63,888 bytes for a fresh call.

The [native execution proof](Imu/Native.lean) uses a one-page cap.  The WebAssembly module declares a maximum of 65,535 pages, and the JavaScript host checks that memory still occupies one page after the call.  Releasing a block can leave the heap top unchanged.  For an existing WebAssembly store, `hostCall_ready_runs` requires room for the new input blocks plus 57,280 bytes.

## Outcomes

| Status | Verdict | Meaning |
|---:|---:|---|
| 0 | 1 | The upper distance bound is at most the threshold.  The result includes estimates. |
| 0 | 2 | The lower distance bound exceeds the threshold. |
| 0 | 0 | The lower bound is at most the threshold and the upper bound exceeds it. |
| 1 | 0 | An observation array has the wrong length or a nonfinite value, or the threshold is invalid. |
| 2 | 0 | The prior covariance failed validation. |
| 3 | 0 | The measurement covariance failed validation. |
| 4 | 0 | The innovation elimination or distance calculation failed. |
| 5 | 0 | At least one estimate lacks an accepted interval. |

The covariance checks require the stated size, finite entries, symmetry under numerical comparison (`+0` equals `−0`), and strictly positive lower bounds on all elimination pivots.  A singular matrix fails the test.  Rounding can also leave the sign of a small positive pivot uncertain.  A failed check therefore gives no conclusion about definiteness.

For status 0, `lo` and `hi` bound the squared distance.  Status 0 with verdict 1 returns `lower` and `upper` with 243 entries each.  Every other outcome gives two empty arrays.  The host retains its input arrays and copies both result arrays before releasing the WebAssembly allocations.

| Indices in each array | Quantity |
|---|---|
| 0–14 | Error correction in the five blocks above |
| 15–17 | Corrected reference velocity in navigation axes, m/s |
| 18–242 | Pre-reset covariance, entry `(i,j)` at `18 + 15*i + j` |

For receiver A in the [stationary turn](algorithms.md#stationary-turn), `lower[16]` and `upper[16]` bound the updated east velocity.  The east velocity error is coordinate 4, so the endpoints at `18 + 15*4 + 4 = 82` bound its posterior variance in m²/s².  The square root of that variance is about 0.0707 m/s.

Each pair of endpoints bounds one entry of the exact result.  The [posterior proof](Imu/Posterior.lean) establishes positive definiteness of the exact covariance and positivity of each upper diagonal bound.  Positive definiteness of a matrix of endpoints or rounded midpoints requires a separate check.  A subsequent prediction needs a rule for representing uncertainty after rounding, an update to the nominal state, and a covariance transformation for the new attitude coordinates.

## Receiver replay

A [recording](examples/turn.json) is a JSON object with `version: 1`, a `mounts` object, a `predictions` array, and a `packets` array.  The example contains synthetic UBX frames and recorded predictions for a stationary turn.  The [fixture generator](checks/fixture.py) computes the two antenna velocities and packs each frame in little-endian order.

| Field | Applies to | Meaning |
|---|---|---|
| `mounts` | Recording | Map from receiver ID to its fixed body-frame offset `r` in meters |
| `receiver`, `boot` | Both | Receiver ID and restart counter from the acquisition log |
| `week` | Both | Full GPS week of the measurement |
| `towMs` | Prediction | GPS milliseconds into the week, matching the packet's iTOW |
| `measuredUs` | Prediction | Measurement epoch on the extended local microsecond clock |
| `clockValid` | Prediction | The acquisition system has established the GPS-to-local time mapping |
| `v`, `R`, `g`, `b`, `prior`, `threshold` | Prediction | State, rate, covariance, and gate at this epoch |
| `receivedUs` | Packet | Frame completion time on the same local clock, in microseconds |
| `ubx` | Packet | Complete UBX frame as hexadecimal bytes, including header and checksum |

A replay covers one estimator lane.  Each prediction selects one receiver.  The [matcher](host/replay.mjs) requires one prediction per GPS epoch and one NAV-PVT and one NAV-COV from the selected receiver and boot at that epoch.  Duplicate predictions or repeated packets of either type withhold the update.  Packets from a second receiver at the same epoch appear in `discarded` with reason `wrong-receiver`.

The selected receiver must have three finite coordinates in `mounts`.  A missing or invalid entry withholds the update with reason `missing-mount` or `invalid-mount`.  If the prediction also supplies `r`, a difference in any coordinate gives `mount-mismatch`.  For earlier version 1 recordings without `mounts`, replay trusts each prediction's `r`.  The acquisition log must identify which receiver and antenna each port serves.

Among unique predictions with valid clocks, local measurement times must increase in GPS epoch order.  A tie or reversal withholds the update at every epoch involved, with reason `inconsistent-clock`.  The acquisition system remains responsible for the accuracy of the recorded time mapping.

Both arrival delays must be between 0 and 250,000 microseconds inclusive.  The 250 ms limit is a trial value pending latency measurements.  The host measures both delays from the prediction's local measurement time.

The [decoder](host/ubx.mjs) checks frame length, message type, checksum, and time of week against the [M10 SPG 5.10 protocol](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=91).  NAV-PVT must carry a three-dimensional fix with `gnssFixOK`.  NAV-COV must carry version 0 and a valid velocity block.  The decoder converts signed velocity components from mm/s to m/s and expands the six binary32 covariance entries to a symmetric binary64 matrix.  That matrix supplies the measurement noise.  The replay lacks separate calibration for gyro noise, time alignment, and antenna survey uncertainty.

`node replay.mjs examples/turn.json --json` returns an entry per prediction in input order.  Each entry gives a reason and includes the numerical result if the host called the update.  The `discarded` array identifies rejected packet records by zero-based index.  Input `-` reads JSON from standard input.  Reordering packet records preserves the associations.  Each call uses its recorded prediction, independent of earlier corrections.

## Storage and transport

The [storage host](host/storage.mjs) loads a separate [WebAssembly module](dist/storage.wasm).  Each call takes two arrays, a vector of 15 positive finite scales $s$ in error-coordinate units, and a finite limit $\tau$ with $0\le\tau<1$.  It returns `{status, values}`.  Success has status 0 and returns a new array.  Failure returns an empty array.

| Call | Arrays | Result on success |
|---|---|---|
| `correction` | First 18 lower and upper endpoints | Rounded corrections and corrected velocity |
| `covariance` | Remaining 225 lower and upper endpoints | Symmetric positive definite covariance above the enclosed symmetric matrix |
| `transport` | Transform $T$ and positive definite covariance $P$, each 15 by 15 | Symmetric positive definite covariance above $TPT^\top$ |

The [correction proof](Imu/StorageProof.lean) bounds $|x_i-m_i|/s_i\le\tau$ for every $x_i$ in the interval and the returned center $m_i$.  The last three entries use the velocity scales at indices 3 through 5.  The [tests](checks/storage.py) use the square roots of input variances for scales.  Any positive finite scales give the stated bounds on success.

For either covariance call, let $P_\star$ be the target matrix.  The program uses the lower triangle of the intervals for both halves of the rounded matrix $M$.  It computes the following diagonal bound with outward rounding, including the error of the rounded center.

```math
B_{ii}\ \ge\ M_{ii} + s_i\sum_j |(P_\star)_{ij}-M_{ij}|/s_j .
```

The off-diagonal entries remain those of $M$.  The [row proof](Imu/RowBound.lean) gives $B-P_\star\succeq0$.  The program checks $(B_{ii}-(P_\star)_{ii})/B_{ii}\le\tau$ by interval division and requires positive pivots for $B$.  A small error relative to a large prior could exceed the entire posterior variance.  The denominator here is the stored variance after the operation.

| Status | Reason |
|---:|---|
| 1 | Failed input checks, including scales, limit, endpoint symmetry, or input covariance pivots |
| 2 | Invalid interval or failed interval arithmetic |
| 3 | Upper bound exceeds the limit |
| 4 | Stored covariance failed its pivot check |

The [compiled calls](Imu/StorageMaster.lean) require a ready store and represented inputs.  With the host's input sizes, the proved heap allowances after placement are 1,536 bytes for `correction`, 16,384 for `covariance`, and 36,864 for `transport`.  The [file check](checks/File.lean) compares the distributed bytes with the module in those proofs.

## Recursive update

The [fusion host](host/fusion.mjs) compiles [one module](dist/fusion.wasm) and creates a fresh instance for each call.  The nominal state `x` contains 16 words in order $p,v,q,b_g,b_a$, with a scalar-first quaternion taking body axes to navigation axes.  The 225 words of `p` contain the full error covariance in the [input order](#inputs).  Each inertial endpoint contains three angular rates followed by three specific forces.

```js
import {readFileSync} from "node:fs";
import {loadFusion} from "./host/fusion.mjs";

const filter = await loadFusion(readFileSync("dist/fusion.wasm"));
if (!filter.ready(x, p)) throw new Error("Invalid initial estimate");
const prediction = filter.propagate(x, p, first, last, dt, limit);
if (prediction.stage) throw new Error(prediction.reason);
const update = filter.observe(prediction.state, prediction.prior, g, r, z, noise, threshold, limit);
```

An initial estimate must pass `ready`, including the state, quaternion, and positive pivot checks.  Prediction requires $0<\Delta t\le0.005$ s.  The trial stops at a failed prediction because the retained state describes the previous epoch.  A withheld observation leaves a prediction at the correct epoch for the next increment.

Both calls return `{stage, code, reason, lo, hi, state, prior}`.  The result contains the complete replacement estimate on success and copies of the input state and covariance on failure.  The host rejects oversized arrays and nonnumeric elements before invoking the export.  The bounds `lo` and `hi` refer to squared distance only for an observation at stage 0 or 3 through 7.

| Stage | Meaning of `code` |
|---:|---|
| 0 | Success, code 0 |
| 1 | Invalid observation state (1) or malformed prediction covariance (2) |
| 2 | [Velocity status](#outcomes) |
| 3 | Threshold overlap (0) or outlier (2) |
| 4 | Correction [storage status](#storage-and-transport) |
| 5 | Posterior storage status |
| 6 | Injection failed on input (1), angle (2), or output (3) |
| 7 | Reset covariance storage status |
| 8 | Prediction failed on input (1), angle (2), or output (3) |
| 9 | Propagated covariance storage status |

For each step the scale $s_i$ is the binary64 square root of the incoming variance $P_{ii}$.  The same scales apply to both storage checks in one observation.  The per-operation limit applies to the [stored results](#storage-and-transport) for the numerical matrices that the program computed.  It does not bound accumulated error over an arbitrary sequence of steps.

The [placement proof](Imu/FusionHost.lean) starts with the module's initial store and the host's length caps.  The largest input, for `observe`, uses 2,408 bytes above the initial heap top of 4,096.  Its [allocation bound](Imu/FusionMaster.lean) adds at most 124,000 bytes, giving a top at most 130,504 within two 65,536-byte pages.  The bound covers the modeled allocator and host writes.  The JavaScript process also uses memory outside the module.

## Synthetic roll recording

The [generator](checks/roll.py) supplies one aligned prediction at the start, one inertial source, and one wing receiver.  The [trial matcher](host/schedule.mjs) reads `synthetic-roll-v1` with the exact time mapping in `origin`.  The local clock starts at zero and ends at `recordedThroughUs`.  The two arrays of records use the same clock for arrival times.

| Field | Meaning |
|---|---|
| `origin` | Full GPS week and milliseconds into that week at local time zero |
| `durationUs`, `stepUs` | Final measurement time and nominal sample interval, in microseconds |
| `gnss` | Receiver ID, boot counter, nominal offset in body coordinates, first fix time, and fix period |
| `initial` | State in order $p,v,q,b_g,b_a$ with scalar-first quaternion, and a 15 by 15 prior |
| `threshold`, `limit` | Squared distance limit and relative numerical error limit |
| `samples` | `measuredUs`, `receivedUs`, and `data` containing angular rate in rad/s and specific force in m/s², each in body axes |
| `packets` | Receiver and boot, full GPS week of measurement, `receivedUs`, and a hexadecimal UBX frame |

The trial closes each epoch 250,000 µs after measurement and includes records completed at that time.  Repeated packets within the window withhold the fix.  A late copy appears in the audit and leaves a closed epoch unchanged.  The [version 1 replay](#receiver-replay) checks duplicates across its whole input.  It continues to reproduce the review's [late-copy case](review.md#replay-assumptions).

The generator evaluates the prescribed motion and rounds GNSS velocity to mm/s.  It supplies a synthetic noise matrix without drawing random errors from that matrix.  The calibrated inertial samples and selected fields of the UBX frames test the estimator inputs.  They omit bus transactions, receiver tracking, and the sensor acquisition chain.

The [replay command](roll.mjs) reads a file or standard input (`-`).  With `--json` it writes `synthetic-estimate-v1` containing a trace at each sample.  With `--series` it keeps the trace at multiples of 10,000 µs and requires the sample interval to divide 10,000 µs.  Both modes retain all observation decisions and include the output interval `intervalUs` and SHA-256 digests of the input bytes and the WebAssembly file.

| Result | Meaning |
|---|---|
| `trace` | Measurement and availability times in µs, zero-based sample index, nominal state, and full stored covariance after any correction |
| `epochs` | Scheduled fixes reached during replay, packet indices when available, pre-correction estimate, and decision, with the squared distance interval when computed |
| `discarded` | Records excluded by the matcher, identified by index in `samples` or `packets` |
| `stop` | First unprocessed sample time, its deadline, and the reason, or `null` at the end of the requested trajectory |

The matcher can inspect the complete file for the audit.  Only arrivals through the inclusive deadline can affect an estimate.  A missing or invalid IMU increment ends propagation.  The [replay tests](checks/trial.py) compare a closed prefix and a late duplicate against the same estimates from a complete log.
