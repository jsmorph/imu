# Development notes

## 2026-12-24

### Observation time and antenna motion

The first test uses a rotation about a stationary point with an offset antenna.  A second run assumes the antenna sits at the rotation center.  Comparing the two runs isolates the effect of the antenna geometry.  Replaying the same observation at different arrival times checks the host's use of timestamps.

The project pins [LeanExe](https://github.com/exaspec/leanexe/tree/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34) with Lean 4.36.0.  The [navigation example](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/Demos/Navigation/README.md) uses three position observations and a model of orbital motion.  Its [symmetric elimination code](https://github.com/exaspec/leanexe/tree/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/Library/Numerics/LinearAlgebra/Symmetric) also applies to a velocity observation once the new measurement model and covariance satisfy the premises.

- [x] Specify the observation, the output, and the behavior on failure.
- [x] Check the Lean definitions, the generated code, and the proofs.
- [x] Replay a turn and a delayed observation against an independent calculation.
- [x] Document the hardware assumptions and remaining measurements.

### Geometry check

The first exaspec request specified the two coordinate frames, the antenna offset, and the direction of the rotation.  It asked for the signs of the observation derivatives and a clockwise turn about a stationary point.  The [proofs](Imu/Geometry.lean) derive the velocity from the position of a point on a rigid body and exhibit a family of yaw rotations that satisfies the angular-rate assumption.

Write `[w]× x = w × x`.  A small body rotation changes the attitude on the right, so the attitude block is `−R [(ω − b) × r]×`.  The bias block is `R [r]×` because subtracting a change to the bias reverses the order in the cross product.  The derivative theorem applies to any differentiable attitude curve with that tangent.  The separate expansion for `R (I + [δθ]×)` gives the mixed term for this first-order approximation.

### Fifteen error coordinates

The update uses position, velocity, right-local attitude, gyro bias, and accelerometer bias, in that order.  Each block has three coordinates.  The [observation matrix](Imu/ObservationModel.lean) maps an arbitrary error vector to the derivative proved in the geometry module.  The position and accelerometer bias columns vanish, but the cross-covariance `P Hᵀ` can give those coordinates nonzero corrections.

The [numerical observation](Imu/Observation.lean) forms the innovation and both covariance products with outward rounding.  A distance bound computed from rounded point inputs would omit the error in those operations.  The second exaspec request asked for a proof that three symmetric elimination steps on the joint covariance compute the distance, the correction, and the pre-reset covariance of the linearized model.  A subsequent predictor will need to inject the correction into the nominal state and transform the covariance into the new attitude coordinates.

### Compiled update and covariance validation

Exaspec generalized the elimination argument to an arbitrary state dimension and observation matrix.  The [solver](Imu/Solve.lean) uses three positive pivots of the joint matrix `[[S,Cᵀ],[C,P]]` with right side `[-e,0]`.  The [proof](Imu/Update.lean) identifies the remaining right side with the correction and the trailing matrix with the Joseph covariance.  The squared distance accumulates during the same three steps.

An invalid prior can pass a check of the innovation covariance alone.  The test changes the unobserved position block to an indefinite matrix with positive diagonal entries.  The third exaspec request produced a [covariance check](Imu/Positive.lean) that updates a single array in place.  The [proof](Imu/PositiveProof.lean) relates that loop to the library elimination and proves positive definiteness on success.  Requiring positive pivots for both inputs excludes singular priors.

The compiler bounds the increase of the heap top by [51,552 bytes for the correction](Imu/Bounds.lean) and 5,728 more for input covariance checks.  With a fresh heap starting at 4,096 and 2,512 bytes for eight input arrays, the sum is 63,888 bytes.  The compiled C memory cap is one 65,536-byte page.  A later invocation requires its own memory check because the heap top can stay high after a release.  The WebAssembly tests check the memory size and compare allocation and release counts after each invocation.

The [independent calculation](checks/reference.py) uses exact fractions, the adjugate of a three-by-three matrix, and the Joseph formula.  It derives the observation matrix by applying each unit perturbation to the antenna velocity.  The tests include nonzero correlations across the state, a threshold equal to the exact squared distance, and the failure of individually invalid covariances.  In the equality case the computed bounds straddle the threshold.  A separate check changed one byte of the export name in a copy of the module.  WebAssembly validation accepted the copy, and Lean rejected the changed bytes.

### Posterior covariance and failure reports

The fourth exaspec request established positive definiteness of the exact pre-reset covariance.  The [proof](Imu/Posterior.lean) writes the Joseph quadratic form at `x` as the sum of the prior form at `(I − K H)ᵀ x` and the noise form at `Kᵀ x`.  Both terms can vanish only when `x = 0`, since the first vector plus `Hᵀ` times the second equals `x`.  The argument holds for every gain `K`.

The review found that the original theorem allowed any nonzero status with verdict zero and empty arrays.  The [compiled theorem](Imu/Master.lean) now requires equality with the Lean function as well as the mathematical properties.  The [tests](checks/run.py) reach every status, including loss of a finite posterior bound when an unobserved direction starts at the largest finite binary64 variance.  The independent calculation checks the exact posterior pivots.  The test limit for the width of a covariance entry is `10⁻¹³ √(Pᵢᵢ Pⱼⱼ)`, using the corresponding prior variances.

### Host memory and the generated program

The fifth exaspec request concerned the premises of the compiled theorem.  A caller has to establish that each input array represents its intended value, that earlier arrays survive later allocations, and that the call has room to finish.  The [placement proof](Imu/Host.lean) uses induction on the list of arrays.  For a fresh store, `allocCalls_initial` identifies the allocator calls and `hostCall_runs` proves that the velocity call returns the Lean result.  For a later call, `hostCall_ready_runs` requires room for all input blocks plus 57,280 bytes.  The [JavaScript host](host/velocity.mjs) compiles the module once and creates a new instance per call.

The sixth request reviewed the [native theorem](Imu/Native.lean).  In LeanExe's Lean definition of Clight, `velocity_native` establishes the existence of an execution of the translated program in its own global environment.  It starts with `init_mem`, runs `lx_init`, alternates each of eight `lxf_alloc` calls with stores of the length and array elements, and calls `lxf_velocity`.  The output globals and memory represent the Lean result.  The final runtime status is zero even when the numerical result reports a failed check.

The review found two ways the hosts write a 64-bit word.  The [Cortex-M7 driver](checks/cortex.c) uses a single aligned assignment.  The [native command-line host](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/hosts/native-host.c#L205-L211) writes eight bytes, least significant first.  The [memory proof](Imu/NativeMemory.lean) now covers both store sequences.  The byte proof tracks each prefix of the eight stores, including unchanged bytes outside the prefix.

The proof ends before the host reads and releases the output arrays.  It covers one call with at most 258 input elements in total.  The host source, the generated C interface, linking, startup, and subsequent calls in the same image require separate checks.

### Native test

The [LeanExe native build](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/docs/native-translator.md) uses CompCert's C compiler and Clight generator.  With `CCOMP`, `CLIGHTGEN`, and `CCOMP_STDLIB` set to the compiler, generator, and target runtime directory, `make native-test` checks the translation and compares every result bit with Lean and WebAssembly.  The AArch64 run passed on the test inputs.  The installed compiler and Clight generator identify themselves as version 3.17.  The compiler configuration, assembler, linker, and host code remain part of the execution assumptions.

### Cortex-M7 comparison

With CompCert configured for `armv7m-eabihf`, `make cortex-test` builds images for QEMU's MPS2-AN500 model and the NUCLEO-F767ZI.  The target needs the same environment variables as the native test, the `arm-none-eabi` binutils, and `qemu-system-arm`.  The run used the compiler and generator identifying themselves as 3.17, GNU binutils 2.42, and QEMU 8.2.2.  The [hardware notes](hardware.md#timing-and-memory) give the linked sizes and observed stack use.

The [vector generator](checks/cortex.py) checks the WebAssembly results against the exact calculation before writing the input and expected output bits.  The [C driver](checks/cortex.c) runs the sequence in a single process, compares every result bit, releases the arrays, and checks the page and allocation counters.  The emulated run matched on the full sequence, including both sets of numerical inputs from the example recording.  In separate copies of the test image, changing one bit of the first expected correction bound produced exit code 7, and increasing the last input length to exceed 258 total elements produced exit code 1.  The run gives no bound for an arbitrary sequence of calls.

The [LeanExe alignment check](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/baremetal/armv7m/access-check.sh) reports floating-point loads and stores through general registers.  Those instructions require [word alignment](https://documentation-service.arm.com/static/5f8ff029f86e16515cdbf820#page=65).  The [additional check](checks/arm_access.py) accepts a reported access only when it traces the address to an eight-byte-aligned global used for a double result or for converting between bits and values.  It follows [constant construction with MOVW and MOVT](https://www.st.com/resource/en/programming_manual/dm00237416-stm32f7-series-and-stm32h7-series-cortexm7-processor-programming-manual-stmicroelectronics.pdf#page=94) and register copies along one path.  It discards facts at branch targets, calls, and instructions whose effects it cannot track.  The check relies on GNU disassembly and symbol information.  It runs outside Lean.

### Replay by measurement time

The [replay](interface.md#receiver-replay) matches receiver, boot, GPS week, and time of week before running the velocity update.  The trial accepts delays through 250 ms.  The first observation in the example arrives after the next predicted epoch.  The [tests](checks/replay.py) compare both corrections with the exact reference, reverse the packet order, and repeat the replay with both antenna offsets set to zero.  The unchanged packets then give squared distances above 31 and the filter rejects both.

Review of the recording format identified a possible mismatch between a receiver and its antenna offset.  The recording now associates a fixed offset with each receiver.  A conflicting offset in a prediction withholds the update for that epoch.  A second receiver at the same epoch contributes no observations to the selected receiver's update.  The tests also cover GPS week rollover and local clock reversals.

The receiver supplies the velocity covariance.  Separate contributions from gyro noise, timing error, and antenna survey uncertainty require measurements.  The [hardware plan](hardware.md) identifies what to record.  The host trusts the recorded time mapping and receiver identity, and the numerical proof starts with the arrays supplied to the compiled function.

### Checks for the first update

- [x] Check the distributed WebAssembly file, the fresh-store proof, and both native input layouts.
- [x] Compare both recorded updates with the exact calculation, Lean, WebAssembly, AArch64, and an emulated Cortex-M7.
- [ ] Measure latency and memory on the instrument during concurrent acquisition.
- [ ] Estimate the missing contributions to measurement covariance from recorded data.

### Review before recursive replay

The [velocity review](review.md) covers the calculation at [revision 580ad56](https://github.com/jsmorph/imu/tree/580ad5649f30111d03d868710ff2de00565ba4b0).  I repeated the axiom audit, kernel replay, file checks, host tests, and AArch64 comparison.  The [review cases](checks/review.py) compare the wing observations and the covariance example with the exact calculation.  The bad clock and reflected frame exercise assumptions that the version 1 format assigns to the recording producer.

- [x] Check the decoder against the [MAX-M10S firmware](hardware.md#from-a-receiver-to-an-observation).
- [x] Test the consequences of motion relative to the fuselage and rounding a positive covariance.
- [x] Measure the instructions for one correction independently of the emulator's speed.
- [x] Establish a bound for the covariance used by the next prediction after attitude reset.

The [instruction count](review.md#execution-cost) changed the order of the work.  We will simulate a Cessna 172 recorder, then replay the sensor streams on a computer.  Real-time estimation on the aircraft remains a later target.  The review used synthetic data and an emulated processor.

### Cessna 172 simulation

The [system design](system.md) keeps one estimate at each fixed IMU and reports both at the same fuselage point.  This avoids computing angular acceleration to move an accelerometer reading to a different point.  The [wing comparisons](simulation.md#wing-motion-and-placement) vary displacement, twist, and local velocity because a fixed offset cannot account for those effects.

The first proposed [recursive trial](simulation.md#first-recursive-comparison) specifies the motion directly.  It can test timing, state changes, and arithmetic before a choice of aircraft model.  A flight simulation then supplies coupled maneuvers and loads.  The [flight reference](simulation.md#flight-reference) distinguishes the candidate 172P model from the 172SP data in published comparisons.

- [x] Specify separate files for simulated measurements, reference motion, and fault labels.
- [x] Derive the proposed Earth-relative antenna velocity and its attitude derivative.
- [x] Check the proposed derivatives numerically and compare the correlated update with Gaussian conditioning.
- [x] Ask exaspec for proofs of the [reset and covariance bound](system.md#correction-and-reset), including the rounding steps.
- [x] Compare consecutive compiled predictions and corrections with an independent calculation.
- [ ] Replay raw simulated records under changes to arrival order and source health.

I used central differences to check the proposed error dynamics, moving antenna, magnetic observation, and [right Jacobian](https://arxiv.org/pdf/1812.01537#page=15).  I also compared the update for correlated observation noise against the conditional covariance computed from the inverse joint covariance.  The sampled comparisons agreed within the numerical tolerances.  These exploratory calculations checked the design equations.  The [Lean proofs](algorithms.md#verification) cover the existing fixed-offset update under their stated assumptions.

### Covariance storage

The [storage experiment](review.md#reuse-of-a-covariance) reproduced the negative midpoint and supplied two candidate bounds to the next WebAssembly call.  The scaled row bound adds little variance to the recorded turns but overstates the extreme case by a factor of about 656.  In that diagonal case the Joseph formula with a rounded gain gives a tighter bound.  The first recursive experiment needs a bound on the added variance as well as a positive-definiteness check.

- [x] Compare the scaled row bound against the exact posterior using rational arithmetic.
- [x] Compare both candidate priors on a second independent observation with zero correction.
- [ ] Derive and test a bound for a general rounded gain, including evaluation of the Joseph covariance.

### Rounding the gain and the result

The [recorded turns](review.md#reuse-of-a-covariance) show that an upper bound at the rounded gain can fail after storing the covariance.  The [test](checks/review.py) checks the excess identity at the rounded gain against an independent expression for the optimal covariance.  Keeping the intermediate products exact isolates the effect of the last conversion to binary64.  The largest relative decrease came from east velocity in turn B.

- [x] Check the full matrix identity, including the off-diagonal entries.
- [x] Prove the row bound and the gain identity in Lean.
- [x] Connect the bounds to a state used by a later prediction.

### Analytic wing motion

The [reference model](Imu/Wing.lean) gives the gyro and specific force for the [roll trial](simulation.md#first-recursive-comparison).  The derivative proof uses the matrix product rule from [the rigid calculation](Imu/Geometry.lean) with a time-dependent displacement.  For a nominal offset $r$, position error $\Delta r$, and local velocity $u$, the measurement coincides with a rigid prediction at a fuselage velocity shifted by $R(\omega\times\Delta r+u)$.  This ambiguity applies to a single velocity observation.  Additional observations or a prior on the wing motion can change the inference.

- [x] Check the derivative of the analytic roll, rotation direction, and specific force in the flat model.
- [x] Compare generated velocities with position differences and rerun the compiled update.
- [x] Test the accepted correction and the next prediction against an independent trajectory.

### Motion calls

The [prediction and injection functions](Imu/Predict.lean) share the [quaternion calculation](Imu/Motion.lean).  Each input quaternion must pass $|\lVert q\rVert^2-1|\le10^{-12}$ as evaluated in binary64.  Each prediction step requires $0<\Delta t\le0.005$ s.  The program checks a maximum increment or correction of one radian to limit the range of the series.

For $z=\alpha^2$, the two polynomials have nine terms each.  They approximate $(1-\cos\alpha)/\alpha^2$ and $(\alpha-\sin\alpha)/\alpha^3$, with constant terms $1/2$ and $1/6$.  For $0\le z\le1$ the alternating series bound on truncation in real arithmetic is $z^9/20!$ and $z^9/21!$, respectively.  That estimate excludes floating-point error, and the one-radian limit gives no accuracy guarantee for the state linearization.

The [WebAssembly proof](Imu/MotionMaster.lean) assumes represented inputs, a ready allocator, and 8,192 bytes of free heap for prediction, 4,096 for injection, or 1,024 for rotation.  The [host](host/motion.mjs) starts a fresh instance for each call, releases the results and borrowed inputs, and checks the page size and allocation counts.  The [tests](checks/motion.py) compare Lean with WebAssembly by word and check the results against independent equations and the [analytic trajectory](simulation.md#first-recursive-comparison).

- [x] Compile prediction, correction, and the rotation matrix and check the emitted bytes.
- [x] Measure the effect of halving the prediction interval twice.
- [x] Bound the covariance after prediction and rotation of the attitude errors.

### Exact covariance bounds

We asked exaspec to prove the [row bound](Imu/RowBound.lean) and the [gain comparison](Imu/Excess.lean) and to specialize them to the velocity program.  For the row bound, symmetry of the exact and rounded matrices lets the proof use the smaller of two normalized radii for each pair of indices.  Thus independently rounded radii can differ at $(i,j)$ and $(j,i)$.  Both directions still need to bound the same error.

An arbitrarily large diagonal satisfies the lower bound.  The [small-variance case](review.md#reuse-of-a-covariance) shows why the next call also needs a limit on the excess relative to the stored variance.  We chose to keep the prediction on a wide result and to use the gain comparison for analysis.  Evaluating a second Joseph covariance would require adding the gain to the output.

### Storage arithmetic

The [implementation](Imu/Storage.lean) bounds the scaled distance between each interval and its center.  The [proof](Imu/StorageProof.lean) uses the unknown exact entry in that interval as a witness to the row inequality.  Each stored diagonal must cover the entire row error and stay within the [relative limit](interface.md#storage-and-transport).  For an accepted velocity observation, the [reuse theorem](Imu/Reuse.lean) takes the covariance from entries 18 through 242 of the output and preserves its upper bound through a supplied transform.

The [fraction tests](checks/storage.py) use a relative limit of $10^{-10}$.  With unit prior variances, zero antenna offset, and isotropic noise variance $10^{-3}$, the largest relative excess was $9.0\times10^{-12}$.  At $10^{-8}$ the lower endpoint stayed positive but the result exceeded the limit.  The program withheld that covariance and the one with noise variance $2^{-56}$.  The limit is a test parameter for arithmetic error.

- [x] Check that a positive but wide interval can stop reuse.
- [x] Check the transformation of a dense covariance with exact fractions.
- [x] Compare the repeated predictions and accepted updates with a separate calculation.

### Delayed wing records

The [trial clock](interface.md#synthetic-roll-recording) crosses a GPS week boundary between fixes at 2.000 and 2.200 s.  The second velocity packet arrives 5 ms before the first.  The receiver packets and calibrated IMU samples close 250 ms after each measurement in this experiment.  The [tests](checks/schedule.mjs) compare a closed epoch with its prefix, one additional microsecond of delay, an earlier duplicate, and a late duplicate.

- [x] Keep the original packet replay reproducible.
- [x] Exclude future packets and samples from closed epochs.
- [x] Check the correction at 2.000 s and the first subsequent prediction.

### Prediction and reset derivatives

For estimated attitude $R$, true attitude $A$, and gyro bias error $\delta b_g$, the [prediction proof](Imu/Dynamics.lean) differentiates $E=R^\top A$.  With estimated body rate $u$ it gives $\dot E=E[u-\delta b_g]_\times-[u]_\times E$.  Linearization at identity gives $-[u]_\times\delta\theta-\delta b_g$.  Differentiating the specific force with respect to local attitude and bias gives $-R[f]_\times\delta\theta-R\delta b_a$.

We asked exaspec to prove the right-local reset, including the zero correction.  The [quaternion proof](Imu/Reset.lean) uses the exponential at zero and a continuous extension of $\arctan(x)/x$.  The [matrix proof](Imu/ResetRotation.lean) differentiates the action on each basis vector.  The [covariance proof](Imu/ResetCovariance.lean) covers all cross entries, preserves the upper bound for any real transform, and proves invertibility of the exact reset below $2\pi$ radians.  The validity of the local linearization is a separate question.

### Combined steps and failure

The [combined program](Imu/Fusion.lean) returns both arrays from the same decision.  This prevents a new nominal state from being paired with an old covariance if the last storage check fails.  The [failure proofs](Imu/FusionProof.lean) use equality of Lean arrays, including the bit patterns of floating-point values.  The [compiled specifications](Imu/FusionMaster.lean) imply that every result starting from a valid estimate remains a valid input.  This permits a fresh instance at each step without relying on the previous instance's allocator.

We compared the generated allocation equations for the combined program with those for the separate programs.  Rewriting both sides with their generated `bound_eq` lemmas permits reuse of the earlier proofs without unfolding the generated modules.  The [host proof](Imu/FusionHost.lean) accounts for argument placement and the complete computation.  The single-epoch velocity module retains its one-page initial memory.

The [tests](checks/fusion.py) check all failure stages and compare the returned words, including negative zero, with the incoming words.  One test couples the north velocity and roll errors and enlarges the yaw variance to $10^{12}$ rad².  The observation passes the gate and both pre-reset storage checks, then fails the reset width check.  This artificial scale ratio isolates a late failure in the code.

### Recursive wing trial

The [replay](roll.mjs) uses a new WebAssembly instance for every step and copies the result before releasing all arrays.  Its [test](checks/trial.py) advances a separate estimate using the same initial state and observations.  The reference uses a different calculation of the transition and reset matrices and a rational Joseph update.  A comparison at every step includes the prediction saved immediately before each correction.

The [trial results](simulation.md#recursive-results) separate two discrepancies.  Unmodeled antenna motion changes the inferred fuselage velocity even though the gate passes.  With observations disabled, the discrete transition gives a smaller east-position variance than the continuous calculation.  The numerical width check bounds neither of these errors.

- [x] Compare the state and all covariance entries at both signs of the 1 m and 4 m offsets.
- [x] Check the first estimate after a delayed correction and compare its 100 Hz series with the complete trace.
- [x] Exercise a duplicate at the deadline, a late fix, an outlier, recovery, and loss of an inertial sample.
- [x] Refine the independent quadrature and the prediction interval separately.
- [x] Prove the eligibility rule for a closed epoch.
- [x] Prove the continuous comparison equations.

### Decisions at the recording deadline

We asked exaspec to compare a one-pass [packet accumulator](Imu/Deadline.lean) with a count of matching records on the inclusive interval.  Lean proves both directions of eligibility and stability under later arrivals.  The theorem assumes decoded packets, exact times, and a fixed mapping from each key to one epoch.  Counting occurrences keeps two identical copies from passing as a single record.

We [compared the host decision with Lean](checks/Deadline.lean) using both message types at the measurement time, the deadline, and the neighboring microseconds outside the window.  We also varied the recording cutoff and packet identity.  The test compares the indices of both packets for each accepted pair, since a wrong association can preserve the decision.

The directory guides link each program with its host, its tests, and the [proof index](algorithms.md#verification).  The root guide gives the two runnable examples.  The detailed algorithms and the numerical assumptions now share one [reference](algorithms.md).

### Instrument connections

The [signal diagram](model/system.svg) follows the proposed short SPI runs, coaxial antenna feeds, and separate differential links to the magnetometers.  I checked the proposed MCU ports against the [MB1137 header table](https://www.st.com/resource/en/user_manual/dm00244518-stm32-nucleo144-boards-mb1137-stmicroelectronics.pdf#page=70).  The board revision, alternate functions, jumpers, pull-ups, and power distribution require physical checks.

### Continuous reference for the roll

The [variance comparison](simulation.md#continuous-covariance-comparison) found a smaller east-position variance in the sampled calculation than in the continuous reference.  To check the reference, we used exaspec to [derive the integral solution](Imu/Continuous.lean) from a differentiable rotation, fixed bias errors, and zero nominal acceleration.  Lean checked the initial values, derivatives, and uniqueness.  The sampled calculation still needs a separate bound for the integration error.

### Uninstalled recorder

The [bench model](model/README.md) uses the [published dimensions](hardware.md#bench-model) for the main board and sensor packages.  I grouped the headers on a common carrier because some instruments need pins from both sides of the recorder.  I checked the binary file's geometry, face orientation, normal lengths, and part names, then inspected rendered views from both sides and above.  A second build reproduced the same bytes.

The [offline viewer](model/explore.html) embeds the same geometry and diagram as the individual files.  In Chromium I selected the receiver channels, isolated the header carrier under the recorder, and checked the top and oblique views.  The GLB and SVG downloads matched the originals byte for byte.  The [generator](model/assembly.mjs) rebuilds the model and viewer.  The [still image](model/assembly.png) comes from a separate render of that geometry.

### Replay on the computer display

The [display geometry](model/computer.mjs) comes from the [simulated recorder](checks/roll.py) and the [recursive filter](dist/fusion.wasm).  The plot uses the full 200 Hz trace.  The [100 Hz output](interface.md#synthetic-roll-recording) keeps every other sample.  Each plotted correction joins the prediction and the updated velocity at the same measurement time.  The two estimates coincide until the first fix at two seconds.  I read the line segments back from the GLB, inverted the display placement and axis scales, and compared both traces with the command-line replay.  The largest difference in velocity was below $10^{-6}$ m/s.  That comparison measures drawing precision.
