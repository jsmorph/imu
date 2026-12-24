# GNSS velocity interface

The [host function](host/velocity.mjs) loads one instance of the [velocity program](dist/velocity.wasm).  A call supplies eight arrays of binary64 numbers and a scalar threshold.  Every input refers to the same measurement epoch.  All matrices use row-major order.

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

The covariance checks require the stated size, finite entries, exact symmetry, and strictly positive lower bounds on all elimination pivots.  A singular matrix fails the test.  Rounding can also leave the sign of a small positive pivot uncertain.  A failed check therefore gives no conclusion about definiteness.

For status 0, `lo` and `hi` bound the squared distance.  Status 0 with verdict 1 returns `lower` and `upper` with 243 entries each.  Every other outcome gives two empty arrays.  The host retains its input arrays and copies both result arrays before releasing the WebAssembly allocations.

| Indices in each array | Quantity |
|---|---|
| 0–14 | Error correction in the five blocks above |
| 15–17 | Corrected reference velocity in navigation axes, m/s |
| 18–242 | Pre-reset covariance, entry `(i,j)` at `18 + 15*i + j` |

Each pair of endpoints bounds one entry of the exact result.  The two endpoint matrices can have different quadratic forms from the exact covariance.  A subsequent prediction needs a rule for representing uncertainty after rounding, an update to the nominal state, and a covariance transformation for the new attitude coordinates.
