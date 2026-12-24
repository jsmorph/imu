# Simulating a Cessna 172 recorder

The [navigation system](system.md) can be tested with synthetic input at every port.  A flight model supplies motion, the instrument models turn motion into timestamped bytes, and a recorder model delivers those bytes to replay.  A separate evaluation compares the estimated motion and uncertainty against the known trajectory.  Predicting error on a particular aircraft also requires measurements of that installation.

The [wing test](review.md#motion-at-a-wing-station) uses an [analytic trajectory](checks/wing.py) with [proofs of the reference equations](Imu/Wing.lean).  The [inertial predictor](Imu/Predict.lean) uses the same motion over four seconds.  The flight dynamics and device models below are proposed work.  The repository has no flight simulator dependency.

## Flight reference

### Three sources of motion

| Motion source | Purpose | Independent check |
|---|---|---|
| Analytic trajectories | Rest on the rotating Earth, constant velocity, rotation about a fixed point, roll reversal, and a coordinated turn in steady wind | Compare derivatives, signs, conservation of speed, and changes of frame with closed-form solutions. |
| Six-degree-of-freedom simulation | Generate coupled translation and rotation from controls, atmosphere, propulsion, and ground contact. | Check selected [NASA flight dynamics cases](https://ntrs.nasa.gov/citations/20150001263), halve the integration step, and compare maneuver statistics with flight data. |
| Published flight-test comparisons | Constrain the range of plausible responses for a specified configuration. | Match model, loading, trim, controls, and atmospheric conditions before comparing rates, periods, damping, or climb performance. |

[JSBSim](https://github.com/JSBSim-Team/jsbsim/tree/eee3eb08cc2a7d7e0974cdbfcffc98257a457564) is a candidate source of motion.  Its [`c172x` file](https://github.com/JSBSim-Team/jsbsim/blob/eee3eb08cc2a7d7e0974cdbfcffc98257a457564/aircraft/c172x/c172x.xml) describes a 1982 172P and gives a limited account of validation.  The [current Skyhawk](https://cessna.txtav.com/en/piston/cessna-skyhawk) has an 11 m span, a 180 hp engine, and a two-blade propeller.  The run manifest must identify the model variant, loading, fuel, center of gravity, propulsion, and geometry.  Combining current specifications with the older aircraft file would create a different model.

[Auburn's Cessna 172 calibration study](https://auetd.auburn.edu/handle/10415/10282) includes plots of roll response, long- and short-period pitch motion, and coupled yaw and roll in Appendix C.  Its flight-test package concerns a 172SP and is proprietary.  The plots identify useful tests and approximate time scales.  A comparison with the 172P model would involve both airframe differences and modeling error.

### Reference quantities and units

The flight generator exports time, Earth-fixed position and velocity, body attitude, inertial body rates, angular acceleration, and specific force at a known point.  It also records control inputs, wind, air density, engine speed, fuel, and the transform from the simulated center of gravity to the fixed fuselage point.  Fuel and loading can change the center of gravity.  The recorder reference point stays fixed on the airframe.

JSBSim's [propagation code](https://github.com/JSBSim-Team/jsbsim/blob/eee3eb08cc2a7d7e0974cdbfcffc98257a457564/src/models/FGPropagate.cpp) distinguishes Earth-relative `p,q,r` from inertial `pi,qi,ri`.  The rate gyro measures the latter.  GNSS velocity uses motion relative to Earth.  The adapter converts feet to meters, checks rotation direction with three basis vectors, and compares the derivative of each antenna's Earth-fixed position with its generated velocity.  Checking [accelerometer output](https://github.com/JSBSim-Team/jsbsim/blob/eee3eb08cc2a7d7e0974cdbfcffc98257a457564/src/models/flight_control/FGAccelerometer.cpp) at rest catches a gravity sign error or a second subtraction of gravity.

In the flat, still-air comparison, a speed $V$ of 50 m/s at bank angle $\phi=30$° gives a level coordinated turn of radius $V^2/(g\tan\phi)\approx442$ m and rate $g\tan\phi/V\approx6.49$°/s.  The load factor is $1/\cos\phi\approx1.155$.  Adding steady wind changes ground velocity and track.  It preserves air-relative speed and heading history in this test.  An estimate that treats course as heading or sustained load as vertical fails this comparison.

## Wing motion and placement

The simulator assigns each sensor location, or station, a nominal position, a displacement, and a local rotation relative to the fuselage.  Let $r(t)$ be the full body-coordinate displacement from the reference point and $\omega$ the body rate relative to Earth.  The rotation $R$ maps body vectors to the [fixed navigation axes](system.md#frames-and-prediction).  Differentiating $Rr$ in those axes gives the station's relative velocity and acceleration.

```math
\begin{aligned}
\Delta v &= R(\omega\times r+\dot r),\\
\Delta a &= R\left(\dot\omega\times r+\omega\times(\omega\times r)
                   +2\omega\times\dot r+\ddot r\right).
\end{aligned}
```

The accelerometer model converts total Earth-relative acceleration to specific force at the station, using gravity and the Coriolis term from the [prediction equations](system.md#initialization-and-dynamics).  A wing IMU also senses local rotation and its rate.  A magnetometer rotates with its mount, and a GNSS antenna measures the motion of its phase center.  One wing displacement can therefore affect all three instruments at once.

The first flexibility tests vary symmetric bending, differential bending, and twist separately.  A later model can drive each mode with load factor, gusts, control motion, and harmonics of engine rotation using $\ddot q+2\zeta\omega_n\dot q+\omega_n^2 q=F(t)$ for unit modal mass.  Each station's displacement and twist follow from the same mode amplitudes and their spatial shapes.  Mode frequencies, damping, and amplitudes are sweep parameters until estimates exist for the aircraft and mounting.  A rigid-body flight model supplies the excitation.  A one-way response model omits feedback of bending into the aerodynamics.

| Simulated placement | Question to resolve |
|---|---|
| Both IMUs close to the fuselage reference, two nearby antennas | How much error comes from the estimator and timing with small offsets? |
| Same IMUs, antennas at ±1 m and then ±4 m laterally | How does the benefit of a longer baseline compare with rotation, velocity error from flex, and sensitivity to time skew? |
| Magnetometers in the cabin, then on opposite wings | Which local field disturbances change with lighting, wiring, engine speed, and the operation of electrical loads? |
| One IMU moved outboard | How much apparent acceleration and angular rate would a rigid mounting assumption assign to the fuselage? |

The ±4 m case is a numerical experiment.  A recorder on the centerline with a 2 m cable limit cannot reach these stations.  The long-span case therefore needs a model of antenna cable delay and loss or of a remote device with its own clock and data link.  The ±1 m cases retain the original cable constraint.

### Baseline angle

Two ordinary receiver fixes give a noisy difference of positions.  An optional comparison uses a compatible [moving-base carrier-phase pair](https://content.u-blox.com/sites/default/files/ZED-F9P_IntegrationManual_UBX-18010802.pdf#page=22) with matched epochs, correction transport, ambiguity status, vector accuracy, and validity flags.  The simulator varies baseline orientation and includes loss and reacquisition of the fixed solution.  This observation requires a different receiver capability from the [MAX-M10S velocity packets](hardware.md#from-a-receiver-to-an-observation).

A vertical difference of 0.05 m across a horizontal 8 m span tilts the observed baseline by $\arctan(0.05/8)\approx0.36$°.  Its length increases by only $\sqrt{8^2+0.05^2}-8\approx0.00016$ m.  The comparison tests a plausible length reading with a biased roll observation.  A fore-aft displacement gives the analogous horizontal direction error.  Equal movement of both antennas can leave the baseline unchanged while shifting both absolute positions.

## Instrument models

Each device starts with a continuous signal at its own station.  A run draws mounting and calibration errors once, varies temperature and bias over time, and adds noise at the input to the specified filter.  The device model applies clipping and quantization, then produces status flags and bytes at its own clock rate.  The estimator gets nominal calibration data with stated uncertainties.  The scorer retains the true calibration.

### Gyros and accelerometers

The IMU inputs are inertial angular rate and specific force in the sensor's axes.  Each triad has a scale and cross-axis matrix, a temperature-dependent bias, a drifting component, and white noise.  A slowly varying bias can follow a random walk or a first-order process with a finite correlation time.  The [continuous noise model](https://github.com/ethz-asl/kalibr/wiki/IMU-Noise-Model) distinguishes measurement noise from bias random walk.  Conversion to discrete noise depends on the bandwidth, sample interval, and choice of one-sided or two-sided spectrum.  A check on a long stationary run compares the spectrum, sample correlation, and Allan deviation with the intended values.

One trial uses the ICM-42688-P in low-noise mode at 200 Hz with 16-bit samples.  The [gyro and accelerometer tables](https://product.tdk.com/system/files/dam/doc/product/sensor/mortion-inertial/imu/data_sheet/ds-000347-icm-42688-p-v1.6.pdf#page=11) give typical sensitivities and noise densities.  The [second-order filter tables](https://product.tdk.com/system/files/dam/doc/product/sensor/mortion-inertial/imu/data_sheet/ds-000347-icm-42688-p-v1.6.pdf#page=32) give a 47 Hz cutoff at −3 dB, a 49.1 Hz noise bandwidth, and an 8.0 ms group delay at zero frequency for bandwidth code 3.  The last column assumes flat one-sided noise over the equivalent bandwidth and excludes quantization and bias.

| Input | Range and sensitivity | Density at 10 Hz | Estimated RMS noise |
|---|---|---|---|
| Angular rate | ±1,000°/s, 32.8 counts per °/s | 0.0028°/s/√Hz | 0.020°/s |
| Acceleration, X and Y | ±8 g, 4,096 counts per g | 65 µg/√Hz | 0.0045 m/s² |
| Acceleration, Z | Same range and sensitivity | 70 µg/√Hz | 0.0048 m/s² |

The filter delay spans 1.6 sample intervals at low frequency.  The model needs a frequency response as well as a time shift for vibration tests.  At a trial 2,400 rpm, shaft rotation contributes 40 Hz and two blade passages per revolution contribute 80 Hz.  A surviving 160 Hz harmonic aliases to 40 Hz at 200 samples/s.  The generator resolves vibration before filtering and decimation, varies the coupling to each mount, and checks convergence at twice the internal rate.  Matching the tabulated bandwidth and delay alone leaves the rejection at 160 Hz uncertain.

### Satellite navigation

The first receiver model adds shared and independent errors to each antenna's position and velocity.  For unit-variance independent processes $c,u_A,u_B$, the mixture $\sqrt{\rho}\,c+\sqrt{1-\rho}\,u_i$ gives pairwise correlation $\rho$ for $0\le\rho\le1$.  A matrix factor gives the position and velocity errors their scales and directional correlations.  The tests vary correlation time, receiver smoothing, outages, errors during reacquisition, and disagreement between the generated error distribution and the covariance the receiver reports.  With $\rho=0.8$ and equal standard deviations, averaging two errors retains about 95% of one receiver's standard deviation.

A more detailed generator would project satellite positions and velocities onto both antennas, with a separate clock error per receiver.  It would simulate [range and Doppler](https://gssc.esa.int/navipedia/index.php/GNSS_Basic_Observables), common atmospheric delays, loss of visibility during a bank, antenna patterns, and [reflections](https://gssc.esa.int/navipedia/index.php/Multipath) from the ground and airframe.  An independent navigation solution would turn those observations into fixes, covariances, and validity flags.  Predicting a particular receiver's tracking, internal filtering, and reacquisition performance requires measurements of that receiver.

The [MAX-M10S configuration](hardware.md#acquisition) uses GPS and Galileo at 5 Hz.  The simulated port sends [SPG 5.10](hardware.md#from-a-receiver-to-an-observation) NAV-PVT and NAV-COV frames with the specified integer scales, binary32 covariance entries, byte order, and checksums.  These frames occupy 100 and 72 bytes.  At 115,200 bit/s with one start bit, eight data bits, and one stop bit per byte, they take 14.93 ms together on each port, before other messages or queueing.  Receiver processing delay and transmission time are separate parameters.

### Magnetic field

The nominal field comes from [WMM2025](https://www.ncei.noaa.gov/products/world-magnetic-model) at the simulated location, height, and date.  The simulator rotates the vector into each sensor's axes and applies a [hard-iron offset and soft-iron matrix](https://www.nxp.com/docs/en/application-note/AN4246.pdf).  It adds shared local anomalies and separate fields from simulated currents in lighting, strobes, flap motors, and wiring.  The estimator evaluates the field at its estimated position and time and uses a calibration fitted on separate motion.  The tests include [weak horizontal fields](https://www.ncei.noaa.gov/products/world-magnetic-model/accuracy-limitations-error-model) and errors in the assumed declination.

For the LIS2MDL, [the sensitivity](https://www.st.com/resource/en/datasheet/lis2mdl.pdf#page=4) is typically 0.15 µT per count.  At 20 Hz in high-resolution mode with the low-pass filter enabled, [table 9](https://www.st.com/resource/en/datasheet/lis2mdl.pdf#page=11) gives a 5 Hz bandwidth and 0.3 µT RMS noise.  The simulation varies warm-up, conversion delay, clipping, stale samples, and overrun.  A difficult test rotates both local fields by 6° about the vertical, preserving magnitude, dip, and mutual agreement.  The scorer measures undetected heading error and any evidence of the rotation from the other sensors.

## Recorder and replay tests

The recorder simulation has separate clocks for each instrument and for the recorder.  Each simulated clock has an offset, frequency error, drift with temperature, jitter, counter width, and reset history.  The simulator emits both 1 Hz pulse trains, GPS week and time-of-week messages, IMU data-ready edges, FIFO contents, and magnetometer status.  Replay estimates the clock mappings from these records.  A pulse with two plausible second labels must leave time unresolved.

The transport model schedules serial bytes, bus transfers, interrupts, and writes into bounded queues.  It records the time the last byte becomes available to the host.  Tests change the service time, block the recorder during a write, drop part of a frame, exhaust a FIFO, wrap a counter, and reset one receiver during GPS week rollover.  The scorer accounts for each input byte or reported loss and checks the age of every observation used.

### First recursive comparison

In the first analytic trial the fuselage starts with prescribed alignment, moves north at 50 m/s, and rolls about its forward axis.  With time in seconds, the roll angle is $\phi(t)=(\pi/12)\sin(t-2)$ radians.  At $t=2$ s it crosses level at 15°/s, reproducing the [wing test](review.md#motion-at-a-wing-station) in a flat, nonrotating frame.  The trajectory specifies motion directly and imposes no aerodynamic trim condition.

At a lateral station $y$, the test uses a body-down displacement $z(t)=(u/5)\sin(5(t-2))$ m with peak speed $u$ in m/s.  The two trials set $u$ to 0 and 0.25.  At 2 s the displacement vanishes in both trials, but the down velocities differ by 0.25 m/s.  The angular frequency of 5 rad/s defines a repeatable disturbance.  Estimating the response of a wing at that frequency requires separate evidence.

The [Lean calculation](Imu/Wing.lean) differentiates the antenna position for any differentiable displacement and specializes the result to this trial.  The [numerical check](checks/wing.py) samples the first four seconds at 200 Hz, with lateral stations at ±1 and ±4 m.  A central difference with a 10 µs step on each side differed from the generated velocity by at most $1.7\times10^{-9}$ m/s on the test machine.  This comparison checks the Python calculation of the reference motion.

```sh
python3 -B checks/wing.py
python3 -B checks/motion.py
python3 -B checks/review.py
```

The [inertial comparison](checks/motion.py) starts at the exact pose and integrates synthetic endpoint samples without corrections.  It compares every output with the prescribed trajectory.  The angle column uses twice the Euclidean distance between the quaternions with matching signs, which equals $4\sin(\Delta\theta/4)$ for a rotation discrepancy $\Delta\theta$.

| Sample rate (Hz) | Peak position error (m) | Peak velocity error (m/s) | Peak angle measure |
|---:|---:|---:|---:|
| 200 | $2.14\times10^{-5}$ | $1.98\times10^{-5}$ | $1.04\times10^{-6}$ |
| 400 | $5.35\times10^{-6}$ | $4.94\times10^{-6}$ | $2.60\times10^{-7}$ |
| 800 | $1.34\times10^{-6}$ | $1.23\times10^{-6}$ | $6.51\times10^{-8}$ |

All three errors fell by a factor near four at each halving of the step.  The comparison measures numerical error during smooth single-axis rotation at uniform speed in a flat, nonrotating frame.  The inertial readings have exact times, constant gravity, no noise, no bandwidth limit, and no bias.  The results give no estimate of Cessna 172 navigation accuracy.

The [trial generator](checks/roll.py) writes a `synthetic-roll-v1` recording.  The simulated clock starts 2.1 seconds before a GPS week boundary.  The velocity packet measured at 2.200 s arrives at 2.215 s, before the packet measured at 2.000 s.  The [matcher](host/schedule.mjs) uses receiver, boot, full week, and time of week to associate the records.

The [timing tests](checks/schedule.mjs) compare decisions using the entire recording with decisions using only the records that arrived by a deadline.  A recording that ends before the deadline leaves the epoch pending, even if both packets have arrived.  The test uses exact microsecond labels and a known GPS mapping.  It excludes oscillator drift, uncertain acquisition time, and clock recovery.

```sh
python3 -B checks/roll.py | node checks/schedule.mjs
```

The [deadline comparison](checks/Deadline.lean) runs the [Lean rule](Imu/Deadline.lean) on the packets decoded by the host.  The host and Lean agreed on the decision and, for eligible observations, both source packet indices.  The cases vary arrival and recording times at the window boundaries, packet order across the week change, duplicate messages, validity flags, receiver, boot, and week.  This test shares the decoder and checks selected inputs.  The Lean proof covers the decision rule on decoded records.

```sh
lake build Imu.Deadline
python3 -B checks/roll.py | node checks/schedule.mjs --cases | lake env lean --run checks/Deadline.lean
```

| Trial event | Expected result |
|---|---|
| A right-wing velocity fix for 2.000 s finishes arriving at 2.220 s, after the 2.200 s measurement epoch. | At 2.250 s the update uses the 2.000 s prediction.  The next prediction includes the correction and the covariance reset. |
| Move the last byte to 2.250000 s, then 2.250001 s on the same exact test clock. | The first pair remains eligible.  The second misses the trial deadline by 1 µs and leaves the prediction intact. |
| Append a duplicate after the deadline. | The audit reports the late copy.  All decisions through the deadline agree with the original replay. |
| Add local motion to the right antenna while keeping the same fuselage trajectory. | The scorer measures how much of that motion the estimator assigns to the fuselage, including cases that pass the gate. |

### Recursive results

The [estimator](host/trial.mjs) uses a single [LeanExe call](Imu/Fusion.lean) per prediction and another per observation.  The trial starts from the prescribed state and a diagonal prior.  Initial standard deviations per axis are 1.5 m, 0.15 m/s, 0.04 rad, 0.004 rad/s, and 0.04 m/s².  Biases stay constant between observations and the test adds no process noise.  It sets the gate to 16.266 and the [storage limit](interface.md#storage-and-transport) to $10^{-10}$.

The first GNSS correction at 2.000 s is available at 2.250 s.  Each run uses one receiver at a signed offset $y$ from the fuselage, with positive $y$ to the right.  All fixes passed the gate.  The table gives the inferred downward velocity of the fuselage in m/s, whose true value was zero.

| $y$ (m) | Rigid, after first fix | Moving, after first fix | Moving, next sample | Moving, before second fix | Moving, after final fix |
|---:|---:|---:|---:|---:|---:|
| −4 | 0.000132 | 0.16594 | 0.16603 | 0.16953 | −0.03640 |
| −1 | −0.000133 | 0.16659 | 0.16668 | 0.17019 | −0.03753 |
| 1 | 0.000134 | 0.16685 | 0.16695 | 0.17046 | −0.03828 |
| 4 | −0.000130 | 0.16568 | 0.16577 | 0.16926 | −0.04014 |

The imposed motion is identical at each station.  Comparing these rows measures the estimator's response to offset and rounding with that disturbance held fixed.  Ranking installations requires a model or measurements of local motion at each station.  The trial also holds the receiver covariance fixed without drawing random GNSS errors.  The resulting standard deviations describe the filter's model, and the runs cannot establish probability of coverage.

The [reference estimator](checks/trial.py) advances its own state and covariance from the initial conditions.  It applies the error equations to basis vectors, uses quaternion products and a series for the reset, and evaluates the [Joseph covariance](checks/reference.py) with exact fractions on its binary64 observation inputs.  It rounds back to binary64 between operations and symmetrizes each propagated covariance.  It omits the production code's diagonal allowance.  Across both motion cases at all four stations, the largest differences at any step were $7.4\times10^{-13}$ m in position, $3.5\times10^{-13}$ m/s in velocity, and $3.7\times10^{-11}$ in a covariance entry divided by the product of the two reference standard deviations.

```sh
python3 -B checks/trial.py --placements
python3 -B checks/continuous.py
```

### Continuous covariance comparison

The [continuous comparison](checks/continuous.py) omits GNSS, retains the same initial covariance, and propagates the small errors along the prescribed trajectory.  Let $R(t)$ take body coordinates to navigation coordinates, $g$ denote downward gravity, and $h=R\delta\theta$.  With no acceleration of the origin, $Rf=-g$.  For constant bias errors, the [flat-frame derivatives](Imu/Dynamics.lean) give $\dot h=-R\delta b_g$ and $\delta\dot v=[g]_\times h-R\delta b_a$.

```math
\begin{aligned}
M_k(t)&=\int_0^t\frac{(t-s)^k}{k!}R(s)\,ds,\\
h(t)&=h(0)-M_0(t)\delta b_g,\qquad \delta\theta(t)=R(t)^\top h(t),\\
\delta v(t)&=\delta v(0)+[g]_\times(t h(0)-M_1(t)\delta b_g)-M_0(t)\delta b_a,\\
\delta p(t)&=\delta p(0)+t\delta v(0)+[g]_\times(t^2 h(0)/2-M_2(t)\delta b_g)-M_1(t)\delta b_a.
\end{aligned}
```

The [continuous solution](Imu/Continuous.lean) has the prescribed initial value and satisfies all 15 linear error equations.  The Lean proof derives the moment derivatives and proves uniqueness for a differentiable attitude with $R^\top R=I$ and $\dot R=R[u]_\times$, where $u$ is the body rate.  Expressing the velocity equation in terms of specific force also uses $\det R=1$.  The proof covers exact real integrals.  Quadrature and comparison with the sampled filter are numerical tests.

Applying these equations to each basis vector gives the transition $\Phi$ at four seconds.  The reference covariance is $\Phi P_0\Phi^\top$.  For each entry the test divides the difference between stored and reference covariances by the corresponding reference standard deviations.  Doubling the Simpson quadrature from 2,048 to 4,096 subintervals changed the scaled reference entries by at most $4.2\times10^{-15}$.  This checks convergence numerically.

| Sample rate (Hz) | Largest absolute scaled difference | Relative east-position variance difference |
|---:|---:|---:|
| 200 | $3.72\times10^{-6}$ | $-1.78\times10^{-7}$ |
| 400 | $9.31\times10^{-7}$ | $-4.46\times10^{-8}$ |
| 800 | $2.33\times10^{-7}$ | $-1.11\times10^{-8}$ |

The stored variance of east position is below the continuous reference at every tested rate.  The difference falls by a factor near four each time the step halves.  The [storage guarantee](Imu/StorageProof.lean) bounds rounding for the discrete transform supplied to the call.  Extending it to continuous motion requires an allowance for the difference between the two transitions.

### Flight comparisons

A full trial starts cold on the ground and proceeds through taxi, engine run-up, takeoff, climb, a banked turn, descent, approach, flare, and rollout.  Repeated runs vary loading, crosswind, gusts, and [Dryden turbulence](https://ntrs.nasa.gov/citations/20190000875).  A test of navigation error holds the controls and flight trajectory fixed across estimators.  A later test with estimated state driving the controls would change the trajectory and require separate comparisons.

| Trial | Measurements |
|---|---|
| Start at rest, then repeat with a moving start and no credible heading source | Time to align each field, false declarations of rest or heading, and uncertainty before alignment |
| Remove one or both GNSS streams for 1, 5, 10, or 30 s, restoring them during roll | Error at outage end, time to first usable fix, rejected observations, jump on recovery, and time without valid output |
| Add an east position step to one receiver, then a shared slow drift to both | Detection delay, false isolation, and error while both sources agree |
| Freeze one gyro, clip an accelerometer, then remove both IMUs | Switch time, change at the common reference point, and any inertial output declared valid after coverage ends |
| Switch electrical loads and bend or twist the wings | Heading error, vertical velocity error, and changes in acceptance by placement and flight phase |

### Evidence from a run

A manifest identifies the reference model and revision, input files, units, scenario, integration step, seeds by process, estimator build, and all trial settings.  Separate files hold the reference trajectory and injected faults, the recording, the solution and decision trace, and the scores.  Replay reads only the recording, declared configuration, and any allowed initial conditions.  Repeating it on the same build must reproduce the decisions and result bits.  Changing the hidden reference or fault labels must leave the replay unchanged.

At each requested 10 ms interval, the scorer compares positions and velocities at the same fuselage point and state time.  Attitude error is the angle of the relative rotation.  The scorer reports bias, RMS error, the 95th percentile of error magnitude, worst excursions, and the fraction of requested times with a valid result for each field.  It also measures publication delay, losses, and the duration of undetected errors.  Error during declared validity and time without a result appear together.

The statistical checks compare innovations with their predicted covariance before gating and test for correlation across epochs.  A second comparison measures coverage of the reported uncertainty and computes the squared Mahalanobis distance of the true error in the observable coordinates.  For a calibrated linear Gaussian case, the squared distance for three velocity components has a [99.9th percentile of 16.266](https://www.itl.nist.gov/div898/handbook/eda/section3/eda3674.htm).  Selection, gating, and repeated use of correlated samples change the distribution.  Comparisons use independent flights for confidence intervals, separate calibration and evaluation runs, and the same random draws for competing estimators within each run.

Synthetic data can expose errors in the calculation, timing, and source selection.  Flight accuracy, the distribution of mounting motion, magnetic interference, and the receiver's response to real signals remain unmeasured.  Later recordings with an independent reference would let us compare the simulated spectra, delays, and errors with the installation.
