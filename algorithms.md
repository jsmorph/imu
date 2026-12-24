# Algorithms and verification

The [velocity update](Imu/Velocity.lean) implements the measurement step of an error-state extended Kalman filter.  It uses the three velocity components from one global navigation satellite system (GNSS) receiver to update a prediction.  On acceptance it returns bounds on all 15 error corrections, the corrected velocity of a reference point on the body, and the full covariance before the attitude reset.

The [replay](replay.mjs) selects one receiver per epoch and starts each update from a recorded prediction.  Each antenna measures velocity at its own location.  The [review](review.md) tests the effect of wing motion on this calculation, shows why the next prediction needs a checked covariance, and measures the cost of a compiled correction on an emulated Cortex-M7.

The [Cessna 172 design](system.md) calls for a simulated recorder and recursive estimation on a computer.  The [wing replay](roll.mjs) starts with one aligned state, then predicts from inertial measurements and corrects with delayed GNSS velocities.  The [simulation plan](simulation.md) covers the [six proposed instruments](hardware.md), installation errors, and faults.

## Recursive wing replay

The [generator](checks/roll.py) prescribes a four-second roll at constant altitude and 50 m/s north.  Both trials use the same inertial samples and a nominal antenna offset of 4 m to the right.  The second trial adds local antenna motion with peak speed 0.25 m/s.  The estimator assumes a rigid mounting in both runs.

```sh
python3 -B checks/roll.py | node roll.mjs -
python3 -B checks/roll.py --flex-speed 0.25 | node roll.mjs -
```

| Estimated downward fuselage velocity (m/s) | Rigid | Moving antenna |
|---|---:|---:|
| After the first fix at 2.000 s | −0.000130 | 0.165679 |
| After the next inertial step at 2.005 s | −0.000131 | 0.165769 |
| Before the second fix at 2.200 s | −0.000133 | 0.169258 |
| After the last fix at 4.000 s | 0.000058 | −0.040137 |

The true downward velocity is zero, and every fix passed the gate.  The first moving-antenna correction assigned about two thirds of the antenna's local speed to the fuselage.  The model gave a standard deviation of 0.099 m/s at that epoch.  The [independent comparison](simulation.md#recursive-results) separates calculation error from the effect of an unmodeled movement.  The trial uses prescribed motion and synthetic packets without instrument noise or an aerodynamic model.

The [recording and result formats](interface.md#synthetic-roll-recording) distinguish measurement time from the time the estimate becomes available.  The host processes 200 inertial intervals per second, with a fixed delay of 250 ms.  Appending `--series` to the Node.js command gives a 100 Hz JSON time series with covariance and decision history.  The `--json` option retains every inertial step.

## Stationary turn

The [example recording](examples/turn.json) simulates a clockwise turn at 90°/s about a stationary point.  At the first epoch the body is level and points north.  Antenna A sits 0.60 m forward, 0.08 m to the right, and 0.15 m above the pivot.  In this turn it moves about 0.94 m/s east and 0.13 m/s south.  Its velocity packet arrives 220 ms after the measurement, 20 ms after the next prediction epoch.

The first command runs the distributed [WebAssembly program](dist/velocity.wasm) with Node.js.  The second repeats the same packets with both antenna offsets set to zero.  Each run compares the squared Mahalanobis distance of the measurement from its prediction with a threshold of 16.266.

```sh
node replay.mjs examples/turn.json
python3 -B checks/fixture.py --omit-offset | node replay.mjs -
```

| Receiver | Measured north, east, down (m/s) | Distance squared with recorded offset | Distance squared with zero offset |
|---|---|---:|---:|
| A | −0.126, 0.942, 0 | 0.00001137, accepted | 31.406, rejected |
| B | 0.172, −0.935, 0 | 0.00000349, accepted | 31.476, rejected |

With receiver A, the estimated east velocity of the pivot changes from zero to about −0.000366 m/s.  The covariance gives a standard deviation of 0.150 m/s for the east velocity error before the update and 0.0707 m/s afterward.  This uncertainty depends on the prior, the noise model, and the accuracy of the linearization.  The two returned bounds enclose the exact updated velocity for the supplied binary64 inputs and differ by less than $2 \times 10^{-15}$ m/s.

## Measurement algorithm

### Observation time and receiver

The [matcher](host/replay.mjs) pairs a u-blox NAV-PVT velocity with a NAV-COV velocity covariance by receiver, restart counter, GPS week, and millisecond of the week.  It uses the prediction at measurement time and the offset in the receiver table.  Earlier recordings without a table supply the offset in each prediction.  Arrival time determines whether each packet falls within the trial delay limit of 250 ms.  Missing or duplicate records, conflicting offsets, invalid fixes, and inconsistent clocks withhold the update.  The [interface](interface.md#receiver-replay) specifies the checks and the metadata the recorder supplies.

### Antenna motion

The reference point has position $p$ and velocity $v$.  The vector $r$ runs from that point to the antenna in body axes.  The rotation $R$ takes body coordinates (forward, right, down) to navigation coordinates (north, east, down).  The model uses the gyro reading $g$ minus bias $b$ for the body's angular rate relative to the navigation frame.  With raw gyros this approximation omits Earth and transport rates.

Differentiating the antenna position $p+Rr$ gives its predicted velocity $h$.  The cross product $w$ gives the antenna's velocity relative to the reference point in body axes.  The innovation $e$ is the difference between the measured velocity $z$ and the prediction.

```math
w=(g-b)\times r,\qquad h=v+Rw,\qquad e=z-h.
```

The error vector contains three components each for position, velocity, attitude, gyro bias, and accelerometer bias, in that order.  For each additive error, the true value equals the nominal value plus the error.  For example, the true gyro bias is $b+\delta b$.  A small attitude error in body axes changes $R$ by $R[\delta\theta]_\times$ to first order, where $[a]_\times x=a\times x$.  The observation matrix $H$ is the derivative of $h$ in these coordinates.

```math
H=\begin{bmatrix}0 & I & -R[w]_\times & R[r]_\times & 0\end{bmatrix}.
```

### Kalman correction and covariance

The prior belief consists of a nominal state and a covariance $P$ for its errors.  The replay takes the velocity block of NAV-COV as the noise covariance $V$ and assumes zero correlation between prior error and measurement noise.  The cross-covariance $C$ and innovation covariance $S$ determine the Kalman gain $K$.

```math
C=PH^\top,\qquad S=HC+V,\qquad KS=C.
```

The correction is $\delta\hat x=Ke$.  The program adds its velocity components to $v$.  Position and accelerometer bias can change through correlations in $P$ even though their columns in $H$ vanish.  With $A=I-KH$, the posterior covariance before the attitude reset equals the Joseph form on the right.

```math
P^+=P-KC^\top=APA^\top+KVK^\top.
```

The [solver](Imu/Solve.lean) uses symmetric elimination to compute the correction, covariance, and squared distance $q=e^\top S^{-1}e$ together.  It forms an 18 × 18 joint covariance matrix and a right-hand side.  The three leading coordinates correspond to the velocity measurement.

```math
\begin{bmatrix}S&C^\top\\ C&P\end{bmatrix}
\qquad
\begin{bmatrix}-e\\0\end{bmatrix}
```

Each of three elimination steps adds the square of the current right-hand-side entry divided by its pivot to a running sum.  The sum gives $q$, the remaining right-hand side gives the correction, and the remaining matrix gives $P^+$.  From the [observation calculation](Imu/Observation.lean) through the [result](Imu/Readout.lean), the program rounds binary64 interval endpoints outward to bound arithmetic error.

### Acceptance rule

The [input checks](Imu/Input.lean) require the specified array sizes, finite values, and a finite nonnegative threshold.  The [covariance check](Imu/Positive.lean) requires finite symmetric inputs and a strictly positive lower bound on every elimination pivot of both $P$ and $V$.  A singular prior fails this test.  Rounding can also leave a small positive pivot unresolved.

| Distance interval $[L,U]$ and threshold $t$ | Result |
|---|---|
| $U\le t$ | Accept if all 243 output intervals pass the arithmetic checks and have finite endpoints. |
| $t<L$ | Reject the observation as an outlier. |
| $L\le t<U$ | Withhold the update because the comparison is inconclusive. |

Every outcome except acceptance returns empty estimate arrays.  The caller keeps the prediction and receives the reason.  The [result layout](interface.md#outcomes) gives the indices and status codes.

### Inertial prediction and attitude correction

The [motion program](Imu/Predict.lean) advances position, velocity, a scalar-first unit quaternion, and two three-axis biases in the [analytic roll trial](simulation.md#first-recursive-comparison).  It averages two inertial readings, subtracts the biases, and evaluates acceleration at the midpoint attitude.  With $A=F\Delta t$ for the [linearized equations](system.md#initialization-and-dynamics), it returns $\Phi=I+A+A^2/2$.  This trial takes gravity as constant and omits Earth rotation and process noise.

The correction adds the position and bias increments, uses the corrected velocity once, and right-multiplies the attitude by the rotation of the estimated error.  It returns the full reset matrix with the [right Jacobian](system.md#correction-and-reset) in its attitude block.  The [motion tests](checks/motion.py) compare these floating-point calculations against a quaternion product, an independent application of $F$ to each basis vector, and a power series for the integrated rotation.

### Reuse of an estimate

The [storage program](Imu/Storage.lean) converts the interval output to a finite correction and a symmetric covariance $B$.  It increases each diagonal by a scaled row sum to cover rounding in every direction.  For the exact matrix $P$ enclosed by the input, successful storage implies $B$ is positive definite and $x^\top B x\ge x^\top P x$ for every $x$.  The [width check](interface.md#storage-and-transport) also limits each $(B_{ii}-P_{ii})/B_{ii}$.

Prediction and reset use the same program to enclose $TBT^\top$ and store the result, with $T$ equal to the numerical transition or reset matrix.  Each check bounds the error of that operation for its input words.  Applying the same transform preserves an existing covariance upper bound.  A changed linearization point, a new observation, or an error in the motion model requires a separate analysis.

The [recursive update](interface.md#recursive-update) combines the operations of one prediction or one observation in a single LeanExe call.  A prediction advances the nominal state and transports the covariance.  An accepted observation computes the velocity update, rounds and checks the correction and posterior, injects the correction, and transports the covariance through the reset.  A failure at any stage returns copies of the input state and covariance.

## Verification

We used [exaspec](https://exaspec.com) to derive the observation matrix, prove the elimination and covariance results, and check the host calls.  We used [LeanExe](https://github.com/exaspec/leanexe/tree/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34) to compile the [Lean implementation](Imu/Compiled.lean) and prove properties of the generated programs.  The numerical theorems concern the exact linearized update on the real values represented by the binary64 inputs.

| Claim | Lean proof |
|---|---|
| For a fixed epoch and decoded packets, the deadline rule uses exactly one valid packet of each type and ignores later arrivals. | [Eligibility and stability](Imu/Deadline.lean) |
| Linearizing specific force and the relative rotation rate gives the velocity, attitude, and bias blocks of $F$ for the flat frame. | [Prediction derivatives](Imu/Dynamics.lean) |
| Under zero nominal acceleration and constant bias errors, the integral solution of the flat-frame error equations exists and is unique. | [Continuous transition](Imu/Continuous.lean) |
| For every correction $d$ and direction $h$, including the zero correction, the derivative of the local quaternion logarithm after reset is $J_r(d)h$.  The exact reset preserves positive definiteness for $\lVert d\rVert<2\pi$. | [Quaternion derivative](Imu/Reset.lean), [rotation matrices](Imu/ResetRotation.lean), and [reset covariance](Imu/ResetCovariance.lean) |
| A moving antenna adds its rotated local velocity to the fixed-offset prediction.  One velocity measurement can also result from a rigid aircraft with a different fuselage velocity. | [Wing motion and the analytic trial](Imu/Wing.lean) |
| Differentiating the antenna position gives $h$ under the stated angular-rate assumption.  The observation matrix gives its derivative with respect to the state errors. | [Rigid-body motion](Imu/Geometry.lean) and [observation matrix](Imu/ObservationModel.lean) |
| Passing both covariance checks implies positive definiteness of $P$ and $V$.  Each valid interval bounds its entry of $e$, $H$, $C$, or $S$. | [Positive pivots](Imu/PositiveProof.lean) and [observation bounds](Imu/ObservationProof.lean) |
| Three elimination steps give the Kalman correction and the Joseph form of the covariance.  When both input covariances pass the checks, the exact posterior covariance is positive definite. | [Elimination](Imu/Elimination.lean), [update](Imu/Update.lean), and [posterior covariance](Imu/Posterior.lean) |
| For symmetric rounded entries and positive scales, the scaled row bound gives a covariance above the exact posterior in every direction.  For any gain $L$, its exact excess covariance over the optimum $K$ equals $(L-K)S(L-K)^\top$. | [Row bound](Imu/RowBound.lean) and [gain error](Imu/Excess.lean) |
| On acceptance, $q\le t$ and all 243 intervals contain the corresponding exact values.  Rejection as an outlier implies $q>t$.  Every withheld update has empty estimate arrays. | [Correction](Imu/CorrectionProof.lean), [readout](Imu/ReadoutProof.lean), and [velocity result](Imu/VelocityProof.lean) |
| The distributed WebAssembly file decodes to the proved module.  From the initial store in LeanExe's WebAssembly model, the allocations, writes, and velocity call give the Lean result without a trap. | [File check](checks/File.lean), [argument placement](Imu/Host.lean), and [compiled call](Imu/Master.lean) |
| Successful compiled storage bounds the correction error or the covariance.  After a successful reset, the stored matrix dominates the transform of the exact velocity posterior for the supplied reset matrix. | [Storage arithmetic](Imu/StorageProof.lean), [compiled calls](Imu/StorageMaster.lean), and [reuse](Imu/Reuse.lean) |
| Each [combined call](dist/fusion.wasm) runs from a fresh store with the modeled argument placements.  A failure returns the original state and prior.  A success returns an estimate that passes the next input check. | [Steps](Imu/FusionProof.lean), [compiled results](Imu/FusionMaster.lean), and [inputs and memory](Imu/FusionHost.lean) |
| For represented inputs in a ready store with enough memory, the three [motion exports](dist/motion.wasm) return their Lean results without a trap.  A successful step passes the state and matrix checks.  A failed step returns empty arrays. | [Motion calls](Imu/MotionMaster.lean) and [file check](checks/File.lean) |
| In LeanExe's model of Clight, the translated program admits an execution from initial memory through initialization, eight allocations with intervening stores, and one velocity call.  Each word uses one 64-bit store or eight byte stores.  The result matches Lean, the heap top is at most 63,888 bytes, and memory occupies one 65,536-byte page. | [Word and byte stores](Imu/NativeMemory.lean) and [native call](Imu/Native.lean) |

The velocity proofs for a fresh store cover eight arrays totaling at most 258 elements.  The proof for a later WebAssembly call assumes a ready allocator with room for the new inputs and the update.  Tests cover the JavaScript and C hosts, result copying and release, and the linked images.  The [development notes](devnotes.md) describe the exaspec requests and the limits of each proof.  The [interface](interface.md) explains why a rounded covariance requires a separate check of positive definiteness.

### Reproduction

Node.js runs the replay and the WebAssembly comparisons.  The tests use Python 3.10 or later.  The [reference calculation](checks/reference.py) uses exact fractions, a three-by-three inverse by cofactors, and the Joseph formula to check the distance and every estimate.  The [replay tests](checks/replay.py) cover the delayed observation, week rollover, conflicting receiver records, and damaged packets.

```sh
python3 -B checks/run.py
python3 -B checks/replay.py
python3 -B checks/review.py
python3 -B checks/wing.py
python3 -B checks/motion.py
python3 -B checks/storage.py
python3 -B checks/fusion.py
python3 -B checks/trial.py
python3 -B checks/continuous.py
```

The proof build also requires Git, Make, and [Elan](https://github.com/leanprover/elan).  Lake uses the [pinned dependencies](lake-manifest.json).  The build audits the axioms, replays the proofs in fresh Lean processes, rebuilds the WebAssembly files, and compares the result bits with Lean.  The audit allowed only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake exe cache get
make test
```

For the velocity update, the [CompCert tests](devnotes.md#native-test) matched WebAssembly bit for bit on AArch64 and an emulated Cortex-M7 for the [test inputs](checks/run.py).  The commands are `make native-test` and `make cortex-test` with the corresponding toolchains.  The [hardware plan](hardware.md) records the linked NUCLEO-F767ZI image sizes and the outstanding board tests.  Field measurements are needed to check the noise model, including gyro noise, timing error, and antenna survey uncertainty.
