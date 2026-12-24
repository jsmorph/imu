# Cessna 172 navigation system

The proposed Cessna 172 recorder captures simulated measurements from two inertial measurement units (IMUs), two global navigation satellite system (GNSS) receivers, and two magnetometers.  A computer replays the recording to estimate the motion of a fixed point on the fuselage.  The [first recursive trial](README.md#recursive-wing-replay) uses one IMU, one wing receiver, and a prescribed initial state.  The full recorder, source selection, and onboard execution remain open.

The [100 Hz output](interface.md#synthetic-roll-recording) includes estimates, uncertainty, source records, and reasons for accepting or withholding each update.  The [execution measurements](review.md#execution-cost) favor recording first and running the estimator on a computer.  The [simulation plan](simulation.md) defines how to test motion, timing, and failures against known trajectories.

## Recording and replay

| Stage | Inputs and outputs | Responsibility |
|---|---|---|
| Flight and instruments | A scenario produces a reference trajectory and a separate stream of device bytes, clock edges, and interrupts. | A simulator independent of the estimator controls the aircraft, environment, instrument errors, and faults. |
| Recorder | Each port produces records in arrival order, with capture times, sequence numbers, and device status. | The host copies bytes and clock readings, reports overflow, and records configuration changes. |
| Time and calibration | Decoded observations carry an acquisition interval, a time estimate with uncertainty, units, coordinate frames, and a source identity. | Checked functions validate frame contents, clock evidence, scale factors, axis maps, and mounting data. |
| Two estimates | Each IMU drives its own prediction, corrections, bias estimates, covariance, and health history. | LeanExe computes the state transitions.  A single caller supplies inputs, checks results, and retains the last complete state. |
| Selection and output | One estimate supplies each published solution at a stated time and reference point. | The selector reports valid quantities, source changes, reset history, and disagreement. |
| Evaluation | A separate process compares saved estimates and decisions with the hidden reference. | The evaluator has access to errors, fault labels, and true wing motion that replay cannot see. |

### Time and record identity

The recording header identifies the format, time bases, device models and settings, physical ports, installation, and calibration revisions.  The replay log adds the estimator build and parameter set.  A length-delimited record carries its type, device and boot IDs, sequence, raw device time if present, local edge time if available, completion time, status, original payload, and a cyclic redundancy check.  A configuration change starts a new interval of applicability.  A gap or truncated record remains visible in replay.

The host extends the recorder's monotonic counter across wraps and separates resets.  For each device and boot, replay estimates an offset and rate from paired clock observations.  It checks the rate, fit error, age, and uncertainty against the configured clock model.  Ambiguous wraps, pulse identities, or restart boundaries invalidate the affected association.  The [receiver protocol](hardware.md#from-a-receiver-to-an-observation) distinguishes GPS time, UTC, and the next pulse.  IMU and magnetic sample times also depend on acquisition and filter delay.

The [version 1 replay](interface.md#receiver-replay) uses complete files and recorded predictions.  The recursive trial groups records by measurement time, excludes records received after each deadline, and constructs its own predictions.  The proposed recorder will process the same decisions from a bounded queue in arrival order.  An end-of-run audit can identify a later duplicate without changing a prior decision.

### Event order

For a trial delay $L=250$ ms, replay closes measurement epoch $t$ when the recorder clock reaches $t+L$.  It processes all records received at the deadline before closing the epoch.  Both NAV-PVT and NAV-COV must match receiver, boot, GPS week, and epoch within that window.  A duplicate within $[t,t+L]$ withholds the pair.  An arrival before $t$ indicates a clock inconsistency.  Replay records late arrivals separately and freezes the time mapping for every closed epoch.  A truncated recording leaves any unclosed epochs pending.

Each estimate advances in measurement order.  At a common time it finishes the inertial increment, evaluates eligible GNSS records, then processes the magnetic observation.  A measurement between samples requires a split of the measured interval with the same total duration, motion, and consistent process noise.  A missing increment ends continuous propagation at the last covered time.  Within one measurement type, source identity and sequence determine the order.  The audit records every observation consumed or withheld.

At 200 Hz the trial delay spans 50 IMU intervals per estimate.  Queues also need room for a sample on each boundary, clock uncertainty, and arrival bursts.  In the first replay a solution carries the time it describes and the later time it became available.  An onboard implementation could estimate current motion by propagating a copy of the delayed state and covariance through buffered IMU increments.  Only the delayed state accepts corrections.

## Frames and prediction

The reference point $O$ is fixed to the fuselage.  Each IMU has a measured displacement $r_i$ from $O$ in body axes, forward, right, down.  A proposed configuration places both IMUs near $O$ and compares fuselage and wing stations for the other instruments.  A second configuration puts an IMU on a moving wing to measure the error of treating it as fixed.

The navigation axes point north, east, and down at one fixed [WGS 84](https://earth-info.nga.mil/?action=wgs84&dir=wgs84) origin and rotate with Earth.  Position is a displacement from that origin, computed through Earth-centered, Earth-fixed coordinates in binary64.  Receiver velocity and both covariance blocks rotate from the local axes at the fix into these fixed axes.  Output at a different location uses the local vertical and true north there.  This distinction avoids treating a long level flight as motion in a flat plane.

Each estimate carries the position $p$ and velocity $v$ of its own fixed IMU, a unit Hamilton quaternion with scalar first, and gyro and accelerometer biases $b_g,b_a$.  Its matrix $R$ maps body to navigation axes.  The 15 errors follow the [existing ordering](interface.md#inputs), with $R_{\rm true}=R\operatorname{Exp}(\delta\theta)$, where $\operatorname{Exp}(u)$ means the rotation generated by $[u]_\times$.  The [reflection case](review.md#replay-assumptions) requires checks of orthogonality, positive determinant, and the installation's axis map.

### Initialization and dynamics

At a simulated stationary start, low rate variance, stable specific force, and independent evidence of rest support tilt initialization.  The gyro bias estimate subtracts the predicted Earth rate in body coordinates once attitude is available.  Heading needs a credible calibrated field or a measured baseline with enough independent tilt information.  A fresh GNSS observation initializes the position and velocity of the IMU after correcting for the antenna displacement.  Initial uncertainty includes alignment, survey, and measurement errors.  Replay marks the initializing observation as used.  A moving start with inadequate orientation evidence reports the unaligned components and waits for more information.

Let $g_m$ be calibrated body rate relative to inertial axes, $a_m$ measured specific force, and $\Omega$ Earth's angular velocity in the fixed navigation axes.  Effective gravity $\gamma(p)$ includes centrifugal acceleration.  The nominal equations use the body rate $\omega$ relative to Earth for motion of an antenna.

```math
\begin{aligned}
u &= g_m-b_g,& f &= a_m-b_a,& \omega &= u-R^\top\Omega,\\
\dot R &= R[u]_\times-[\Omega]_\times R,&
\dot p &= v,&
\dot v &= R f+\gamma(p)-2[\Omega]_\times v .
\end{aligned}
```

Prediction uses measured sample intervals, midpoint force and attitude, and a checked quaternion normalization.  The bias means stay fixed between corrections under a random walk model.  The simulation tests changing angular rate and force against a finer integration to measure the need for corrections to integrated rotation and velocity.  The level, stationary case has upward specific force and zero acceleration in Earth-fixed coordinates.

The linearization holds the calibrated IMU samples fixed.  For the right attitude error, Earth rotation cancels in the derivative of $R^\top R_{\rm true}$.  The following blocks determine the continuous error matrix $F$, with zeros elsewhere.

```math
\begin{aligned}
F_{pv}&=I,& F_{vp}&=\partial_p\gamma,& F_{vv}&=-2[\Omega]_\times,\\
F_{v\theta}&=-R[f]_\times,& F_{v b_a}&=-R,&
F_{\theta\theta}&=-[u]_\times,& F_{\theta b_g}&=-I .
\end{aligned}
```

The [derivative proof](Imu/Dynamics.lean) covers the flat case with constant gravity and zero Earth rate.  With coefficients held at the midpoint, $\Phi=\exp(F\Delta t)$ and $P^-=\Phi P\Phi^\top+Q_d$.  The noise matrix $G$ maps accelerometer noise into velocity by $-R$, gyro noise into attitude by $-I$, and bias random walks into the bias coordinates by $I$.  For continuous white noise of intensity $Q_c$, the reference process covariance is $Q_d=\int_0^{\Delta t}\exp(Fs)GQ_cG^\top\exp(F^\top s)\,ds$.  The proposed implementation compares a sparse approximation with that reference across the supported interval range.  Separate tests cover correlations introduced by filtering, resampling, and splitting an increment.

## Observation models

### Moving antenna

Let $r(t)$ run from the active IMU to the phase center of the chosen antenna in body coordinates.  The derivative $\dot r$ describes motion relative to the body.  The predicted position $h_p$ and velocity $h_v$ use the antenna's full relative velocity $a$ expressed in body axes.

```math
a=\omega\times r+\dot r,\qquad h_p=p+Rr,\qquad h_v=v+Ra .
```

The observation matrices $H_p,H_v$ hold $r,\dot r$ fixed.  The Earth rate in body coordinates changes with attitude.  This change contributes the second term in the attitude block of $H_v$.

```math
\begin{aligned}
H_p&=[I,\ 0,\ -R[r]_\times,\ 0,\ 0],\\
H_v&=[0,\ I,\ -R[a]_\times+R[r]_\times[R^\top\Omega]_\times,\ R[r]_\times,\ 0].
\end{aligned}
```

The [proved velocity model](Imu/Geometry.lean) uses a supplied rate relative to the navigation frame and a fixed offset.  Setting $\Omega=0$ and $\dot r=0$ here recovers that calculation.  Feeding an Earth-rate correction computed with the nominal attitude into the current program would leave out the extra attitude derivative.  The extended equations need their own proof and numerical bounds.

The displacement and rate derivatives of $h_v$ are $R[\omega]_\times$ and $R$.  A measured or estimated wing displacement and rate could enter the observation with their own uncertainty.  When they are unknown, the simulation compares a rigid assumption, a model of their uncertainty, and withholding that source.  The evaluator alone has access to the true motion of the wing.

### GNSS uncertainty

The velocity update currently uses the NAV-COV velocity block.  A flight model also needs the uncertainties in angular rate, time, antenna survey, and motion of the mount.  For example, a time uncertainty with variance $\sigma_t^2$ contributes $\dot h_v\dot h_v^\top\sigma_t^2$ to first order if it is independent.  A fixed survey error persists across epochs.  Treating it as a new draw at every fix understates the effect of that error over a flight.

If the gyro sample also drove prediction, the state error and observation noise can be correlated.  Write the innovation as $e=H\delta x+n$, with $N=\operatorname{Cov}(\delta x,n)$ and $V=\operatorname{Cov}(n)$.  For the optimal linear correction the gain $K$ solves the following equations.

```math
\begin{aligned}
C &= PH^\top+N,& S &= HPH^\top+HN+N^\top H^\top+V,\\
KS&=C,& P^+&=P-KC^\top .
\end{aligned}
```

For any gain, $A=I-KH$ maps the prior error into the posterior error $A\delta x-Kn$.  Its covariance is $APA^\top+KVK^\top-ANK^\top-KN^\top A^\top$.  The [current proof](Imu/Update.lean) assumes $N=0$.  The extension requires a valid joint covariance of $(\delta x,n)$ and a proof with both cross terms.

NAV-COV supplies separate position and velocity blocks.  One experiment alternates position and velocity on a fixed schedule, using one block per epoch.  A second uses a joint update with a declared six-dimensional noise model.  Sequential use of both blocks with an independence assumption requires the same justification as a joint block-diagonal model.  A position update also checks `invalidLlh`, `posCovValid`, and the height reference.  If the measured latitude and longitude define the axes used to convert velocity, their uncertainty enters the conversion as well.

### Heading and magnetic observations

A calibrated magnetometer supplies a field vector in body axes.  The proposed yaw observation compares its horizontal direction after rotation into local axes with the expected field at the estimated location and date.  It wraps the angular difference and checks horizontal strength, magnitude, dip, direction, age, and disagreement between instruments.  When the horizontal component is too small or the field is suspect, yaw propagates with increasing uncertainty.

Let $T$ rotate body coordinates into local north, east, down axes, $m$ be the measured body field, and $b$ the expected local field.  Define $D(b)=\operatorname{atan2}(b_E,b_N)$.  Holding position, local axes, and expected field fixed gives the innovation and the attitude block of its linearization.

```math
e=\operatorname{wrap}_{[-\pi,\pi)}(D(b)-D(Tm)),\qquad
H_\theta=-\frac{[-b_E,\ b_N,\ 0]}{b_N^2+b_E^2}[b]_\times T.
```

For a yaw-only correction, the gain has nonzero entries only along local down expressed in the body attitude coordinates.  For $\ell=T^\top[0,0,1]^\top$, the projected gain has $K_\theta'=\ell\ell^\top K_\theta$, with all other rows of $K'$ zero.  The covariance calculation uses $K'$ in the Joseph formula.  The shortcut $P-KC^\top$ relies on the optimal gain equation and generally fails after projection.  A common rotation of both fields can preserve magnitude, dip, and agreement.  The simulator checks the resulting heading error against an independent reference.

A separate simulated receiver pair can supply the three-dimensional vector between two antennas using carrier phase.  Its predicted value is $R(r_B-r_A)$ with uncertainty in the baseline, including bending.  One vector leaves rotation about that vector unobserved.  A transverse wing baseline during a bank requires the full vector model.  Its horizontal bearing alone does not give aircraft yaw.

## State changes and publication

### Correction and reset

A candidate starts from an intact prediction.  Acceptance requires a valid observation, positive covariance pivots, a conclusive gate, finite bounds, and an interval width within a declared error budget.  A failed or inconclusive measurement leaves a valid prediction available.  An invalid prediction ends the estimate's validity.  A numerical failure and evidence of a faulty sensor have separate status codes.

The candidate adds the estimated position and bias errors and takes velocity directly from the corrected output.  Adding the velocity correction to that output would count it twice.  For attitude correction $d$, the new rotation is $R\operatorname{Exp}(d)$.  The covariance needs the derivative of $\operatorname{Log}(\operatorname{Exp}(-d)\operatorname{Exp}(\delta\theta))$ at $\delta\theta=d$.  For [right-local errors](https://arxiv.org/abs/1711.02508), its attitude block is the [right Jacobian in equation 143](https://arxiv.org/pdf/1812.01537#page=15), with $D=[d]_\times$ and $\alpha=\lVert d\rVert$.

```math
J_r=I-\frac{1-\cos\alpha}{\alpha^2}D+
            \frac{\alpha-\sin\alpha}{\alpha^3}D^2,\qquad
P_{\rm reset}=J P^+J^\top .
```

The reset matrix $J$ has attitude block $J_r$.  Its other diagonal blocks are identities and its off-diagonal blocks vanish.  The [quaternion proof](Imu/Reset.lean) covers $J_r(0)=I$ and the derivative of the local logarithm.  A [second proof](Imu/ResetRotation.lean) gives the tangent of the product of the two rotation matrices.  The [exact reset](Imu/ResetCovariance.lean) preserves positive definiteness for $\alpha<2\pi$.  The [implemented approximation](devnotes.md#motion-calls) has a smaller test range.  The reset transforms all cross-covariances.  A failed reset discards the candidate before changing the stored state.

The [scaled row bound](Imu/RowBound.lean) addresses the [negative midpoint](review.md#reuse-of-a-covariance).  It starts with a finite symmetric rounded matrix $M$ and the enclosed exact matrix $P_\star$.  For positive scales $s_i$ in the units of each coordinate, the endpoints give upper bounds $E_{ij}\ge |(P_\star-M)_{ij}|/(s_i s_j)$.  The calculation rounds upper bounds and the final diagonal sums upward.

```math
B=M+\operatorname{diag}\left(s_i^2\sum_j E_{ij}\right).
```

For any vector $x$, bounding each product with $2|s_i x_i s_j x_j|\le s_i^2x_i^2+s_j^2x_j^2$ gives $x^\top(P_\star-M)x\le x^\top(B-M)x$.  Thus $B$ dominates $P_\star$ as a quadratic form, and is positive definite if $P_\star$ is.  The [storage program](interface.md#storage-and-transport) checks finiteness, positive pivots, and the added variance against a budget.  This argument covers rounding of one covariance.  Mean rounding, a changed linearization point, repeated propagation, and model error need separate analysis.

The [stress case](review.md#reuse-of-a-covariance) justifies a second comparison using the Joseph covariance $P(K_0)$ at a representable gain $K_0$.  For the optimal gain $K$ with $KS=C$, expanding the covariance and canceling the linear terms gives $P(K_0)-P(K)=(K_0-K)S(K_0-K)^\top$.  This difference is positive semidefinite for positive definite $S$.  The [proof](Imu/Excess.lean) uses the gain equation and symmetry, even if the innovation matrix is singular.  The first recursive test uses the row bound from the existing output.  A general implementation still needs a way to obtain the gain, enclose the Joseph calculation, and control the rounding of the stored result.  The current velocity export returns the correction and covariance without the gain.

### Selection and recovery

A source has an identity, last valid time, self-test result, error history, and eligibility state.  Both estimates see the same eligible observations, with at most one receiver and one magnetic source selected for an epoch.  Each estimate tests the observations against its own prediction.  The estimates share information, so the output uses one complete estimate and its covariance.  The other supplies a comparison.

| Evidence | Proposed response |
|---|---|
| Missing or clipped IMU increment, bad calibration, or invalid covariance | Stop that estimate at its last valid time.  Use the other estimate if it can supply the requested fields at the requested time. |
| Persistent disagreement without a known cause | Flag the affected fields and withhold disputed observations.  Isolate one source only with additional evidence such as a bad clock, failed self-test, or independent observation. |
| Transient changes in relative performance | Keep the active source until the alternative meets a declared margin for a specified duration.  Require fresh evidence through a recovery interval before returning. |
| Both GNSS receivers lost | Propagate with available aids.  Age each correction and withdraw each field as its age or error budget expires. |
| Both magnetic sources disturbed | Hold magnetic corrections.  Propagate yaw and report the age and uncertainty of heading. |
| Both IMUs lost | Withdraw inertial pose.  A fresh GNSS-only solution identifies the antenna as its reference point. |
| Repeated rejections after reacquisition | Evaluate a new alignment from a window of consistent observations.  On explicit reset report the cause, change in state, new covariance, and reset count. |

For fixed IMU offset $r_i$, output converts to $p_O=p_i-Rr_i$ and $v_O=v_i-R(\omega\times r_i)$.  It transforms the covariance with the corresponding derivatives and includes the rate and mounting uncertainties.  A switch compares both results at the same time, origin, and reference point and records the jump.

Each result records the state time, publication time, clock validity, origin, reference point, sources, correction ages, reasons, and reset count.  Position, ellipsoidal height, local velocity, and attitude each carry an uncertainty and validity flag.  Attitude output uses a scalar-first quaternion in local axes and ZYX angles where defined.  Internal units are SI with angles in radians.

True heading comes from the horizontal projection of the forward axis and course from horizontal ground velocity.  Each angle requires a well-resolved projection.  Magnetic heading subtracts east-positive declination from true heading and wraps the result.  A mean-sea-level height requires a named geoid conversion.  The six instruments supply no direct measurement of airspeed or ground clearance.

## Delivery and verification

Each step produces a recording, a decision trace, and a comparison with the reference.  The proposed exaspec requests separate the mathematical statement, the numerical bounds, and the compiled execution.  The [combined WebAssembly proofs](algorithms.md#verification) cover one prediction or observation per fresh instance and show that the returned estimate remains valid for the next call.  The host copies the result and releases the arrays.  Reusing a single instance requires a separate proof of the allocator state across calls.

| Step | Demonstration | Evidence needed before advancing |
|---|---|---|
| 1. One recursive estimate | Start aligned, roll through level flight, receive a delayed wing velocity, then use its correction in the next prediction. | Prove the frame signs, reset derivative, stored covariance bound, and unchanged prediction on failure.  Compare every transition with an independent calculation. |
| 2. Simulated recorder | Replay a stationary start, taxi, climb, and turn from raw events.  Delay, repeat, or drop one message and restart one device. | Prove unique use, time order, and identical past decisions for identical arrival histories.  Test clock recovery and bounds on queues. |
| 3. Position and heading | Run a route with crosswind, a GNSS outage, and a rotated magnetic field. | Check geodetic conversion, observation derivatives, noise assumptions, projected-gain covariance, and loss of heading observability. |
| 4. Redundancy | Compare wing and fuselage placements.  Fail one IMU, recover it, then fail both. | Prove selection requires a valid estimate and that a source change preserves the reference point.  Measure false selections, missed faults, jumps, and time without a valid solution. |
| 5. Onboard feasibility | Replay identical bytes through a bounded implementation and compare the results with desktop execution. | Prove bounds across repeated calls and check the compiled images.  A physical timing and acquisition test follows when hardware is available. |

The aircraft variant, station coordinates, cable routes, and hardware remain open.  The simulation varies these inputs and reports the error, delay, and availability for each case.  Operational thresholds for position, attitude, outages, recovery, and deadlines require an intended use and supporting measurements.
