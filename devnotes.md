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

### Native test

The [LeanExe native build](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/docs/native-translator.md) uses CompCert's C compiler and Clight generator.  With `CCOMP`, `CLIGHTGEN`, and `CCOMP_STDLIB` set to the compiler, generator, and target runtime directory, `make native-test` checks the translation and compares every result bit with Lean and WebAssembly.  The AArch64 run passed on the test inputs.  The installed compiler and Clight generator identify themselves as version 3.17.  The compiler configuration, assembler, linker, and host code remain part of the execution assumptions.

### Cortex-M7 comparison

With CompCert configured for `armv7m-eabihf`, `make cortex-test` builds images for QEMU's MPS2-AN500 model and the NUCLEO-F767ZI.  The target needs the same environment variables as the native test, the `arm-none-eabi` binutils, and `qemu-system-arm`.  The run used the compiler and generator identifying themselves as 3.17, GNU binutils 2.42, and QEMU 8.2.2.  The [hardware notes](hardware.md#timing-and-memory) give the linked sizes and observed stack use.

The [vector generator](checks/cortex.py) checks the WebAssembly results against the exact calculation before writing the input and expected output bits.  The [C driver](checks/cortex.c) runs the sequence in a single process, compares every result bit, releases the arrays, and checks the page and allocation counters.  The emulated run matched on the full sequence.  The test gives no bound for an arbitrary sequence of calls.

The [LeanExe alignment check](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/baremetal/armv7m/access-check.sh) reports floating-point loads and stores through general registers.  Those instructions require [word alignment](https://documentation-service.arm.com/static/5f8ff029f86e16515cdbf820#page=65).  The [additional check](checks/arm_access.py) accepts a reported access only when it traces the address to an eight-byte-aligned global used for a double result or for converting between bits and values.  It follows [constant construction with MOVW and MOVT](https://www.st.com/resource/en/programming_manual/dm00237416-stm32f7-series-and-stm32h7-series-cortexm7-processor-programming-manual-stmicroelectronics.pdf#page=94) and register copies along one path.  It discards facts at branch targets, calls, and instructions whose effects it cannot track.  The check relies on GNU disassembly and symbol information.  It runs outside Lean.

### Replay by measurement time

The [replay](interface.md#receiver-replay) matches receiver, boot, GPS week, and time of week before running the velocity update.  The trial accepts delays through 250 ms.  The first observation in the example arrives after the next predicted epoch.  The [tests](checks/replay.py) compare both corrections with the exact reference, reverse packet order, repeat the replay with one receiver, and omit the first antenna offset to force rejection.

The receiver supplies the velocity covariance.  Separate contributions from gyro noise, timing error, and antenna survey uncertainty require measurements.  The [hardware plan](hardware.md) identifies what to record.  The host trusts the recorded time mapping and receiver identity, and the numerical proof starts with the arrays supplied to the compiled function.
