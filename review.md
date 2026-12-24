# Review of the velocity update

The [program at revision 580ad56](https://github.com/jsmorph/imu/tree/580ad5649f30111d03d868710ff2de00565ba4b0) computes one GNSS velocity correction from a supplied prediction.  The output intervals contained the exact distance, 15 corrections, three corrected velocities, and pre-reset covariance in the accepted review cases.  A wing can move relative to the fuselage, a covariance midpoint can have a negative variance, and one compiled correction exceeds the instruction budget of a 5 ms frame on the proposed microcontroller.

## Motion at a wing station

The [review cases](checks/review.py) use the distributed WebAssembly program and check the results against [exact arithmetic](checks/reference.py).  At the test instant, the fuselage points north with wings level, moves north at 50 m/s, and rolls right at 15°/s.  The antennas sit 4 m on either side of the reference point.  The vertical velocities have opposite signs because positive body roll moves the right wing down.

```sh
python3 -B checks/review.py
```

| Right antenna model | Measured down (m/s) | Squared distance | Estimated fuselage down (m/s) |
|---|---:|---:|---:|
| Correct fixed offset | 1.047 | 0.00000105 | −0.00012 |
| Offset omitted | 1.047 | 29.71 | Withheld |
| Left offset assigned to right | 1.047 | 118.03 | Withheld |
| Additional local motion of 0.25 m/s down, fixed offset assumed | 1.297 | 1.68 | 0.15127 |

The last case passes the gate at 16.266 even though the true fuselage down velocity is zero.  The measurement contains an extra velocity component that the rigid model assigns in part to translation.  The offset and speed are sensitivity tests.  A receiver's tracking bandwidth and the wing's response determine how much of such motion appears in a flight recording.

## Reuse of a covariance

An accepted update can enclose a positive variance whose interval has a negative midpoint.  The stress case uses an identity prior, zero residual, zero offset, and measurement covariance $2^{-56} I_3$.  Each measured velocity component has exact posterior variance $1/(2^{56}+1)$ in the chosen units.  For north velocity the returned interval is approximately $[-9.33,9.10]\times10^{-15}$ and its midpoint is $-2^{-53}$.

The [positive-definiteness proof](Imu/Posterior.lean) applies to the exact matrix.  The program returned status 2 when the next call used the midpoint matrix.  A recursive implementation needs a proved rule for representing the posterior, a change of attitude coordinates, and another check after rounding.  This case tests arithmetic at an extreme variance ratio and gives no estimate of its frequency in service.

The [scaled row bound](system.md#correction-and-reset) uses the enclosing intervals to increase the diagonal of the midpoint matrix.  The test takes the prior standard deviations as scales and sums exact fractions before rounding each diagonal upward.  In both [recorded turns](algorithms.md#stationary-turn) and the stress case, exact elimination gave strictly positive pivots for the difference between the stored matrix and the exact posterior.  The largest relative increase of any variance in either recorded turn was $3.1\times10^{-14}$.  In the stress case the bound gave a north velocity variance about 656 times the exact value.

For this stress case the three measurements separate into scalar problems.  The exact gain $1/(1+2^{-56})$ rounds to $k=1$ in binary64.  The Joseph variance $(1-k)^2+k^2\,2^{-56}$ then equals $2^{-56}$, a relative increase of $2^{-56}$ over the optimum.  The [test](checks/review.py) supplied each bound in turn as the prior for a second, independent zero-innovation observation.  The compiled program accepted both priors.  The corrections vanish in this example, so it isolates covariance storage from attitude reset and propagation.

For the recorded turns, rounding the gain and rounding the covariance have different effects.  The test rounds each exact gain entry to binary64, evaluates the Joseph formula with exact fractions, and checks the [excess covariance identity](system.md#correction-and-reset) entry by entry.  It then rounds each final variance to the nearest binary64 value.  All changes in the table are relative to the corresponding exact variance at the optimal gain.

| Recorded turn | Largest increase from rounding the gain | Smallest signed change after storing the variance | Affected coordinate |
|---|---:|---:|---|
| A | $1.64\times10^{-32}$ | $-8.08\times10^{-17}$ | Gyro bias, body X |
| B | $8.22\times10^{-33}$ | $-8.32\times10^{-17}$ | East velocity |

A negative change on the diagonal disproves an upper bound on the covariance in that coordinate direction.  The change in these examples is below one part in $10^{16}$.  A proof of the bound needs to cover the arithmetic used to store the matrix, even with an accurate gain.

## Replay assumptions

The [matcher](host/replay.mjs) uses all records in the file to decide which observations qualify.  The [recording format](interface.md#receiver-replay) assigns responsibility for the clock mapping and mounting geometry to the producer.  The review changed the example recording in three separate runs.

| Change | Observed result | Requirement for a recorder |
|---|---|---|
| Reduce 200 ms between GPS epochs to 1 µs on the local clock, retaining the arrival delays and both validity flags | Both accepted | Check the clock rate and offset against captured edges and a declared drift bound. |
| Change the first rotation's last diagonal entry from +1 to −1 | Accepted with determinant −1 | Check handedness as well as orthogonality and the measured axis map. |
| Append a copy of A's velocity packet one second after its measurement | A withheld as a duplicate | Distinguish whole-file diagnostics from decisions made with the packets available by a deadline. |

I checked the [decoder](host/ubx.mjs) against [SPG 5.10](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=91), the firmware in the [MAX-M10S data sheet](https://content.u-blox.com/sites/default/files/MAX-M10S_DataSheet_UBX-20035208.pdf#page=2).  The earlier guide cited SPG 5.30.  The message lengths, offsets, units, and flags used for NAV-COV and [NAV-PVT](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=98) agree with 5.10.  The receiver must be configured to emit NAV-COV, whose UART1 output rate defaults to [zero](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=166).

## Execution cost

The first [stationary turn test](checks/run.py) took 23,937,211 emulated Arm instructions inside `lxf_velocity` and its callees.  The [Cortex-M7](https://documentation-service.arm.com/static/6100245a9ebe3a7dbd3a79fc#page=1) can issue at most two instructions per cycle.  At the [STM32F767ZI maximum clock](https://www.st.com/en/microcontrollers-microprocessors/stm32f767zi.html) of 216 MHz, 5 ms allows 1,080,000 cycles.  Even an ideal two instructions per cycle would require about 55 ms for this path.

The [trace](checks/instructions.sh) runs the image from `make cortex-test` in QEMU 8.2.2, with [one instruction per translation block](https://www.qemu.org/docs/master/system/invocation.html).  It counts entries from the first instruction of the function until control returns to the C driver.  It includes conditional instruction slots, excludes input placement and result copying, and compares the serial report with the ordinary run.  The compiler produced the same velocity object for both board images.

```sh
make cortex-test
bash checks/instructions.sh
```

The two largest contributions came from the [binary64 helpers](Imu/Compiled.lean) for finiteness and outward rounding.  The table counts instructions in each symbol, excluding its callees.  The CompCert division routine also handles remainders used in matrix indexing.

| Symbol in this build | Operation | Instructions in case 0 |
|---|---|---:|
| `lxf_3` | Finite-value test | 3,658,640 |
| `lxf_6` | Interval endpoint | 3,611,721 |
| `__compcert_i64_udivmod` | Unsigned 64-bit division and remainder | 2,676,730 |

Summing the disassembled instruction counts of executed blocks gave the same result.  A third run used [QEMU instruction counting](https://www.qemu.org/docs/master/devel/tcg-icount.html) and the emulated board timer around the call, including argument setup.  It gave about 23.94 million instructions.  These measurements estimate work for one input and build.  A physical execution time, a worst-case bound, and the cost of a complete filter require separate tests.

The 5 ms period belongs to IMU sampling.  A 5 Hz receiver produces an observation every 200 ms, so a scheduled implementation could spread work over multiple sampling intervals.  Ten updates of that size per second across two estimates would require about 239 million instructions per second before inertial prediction, magnetic updates, logging, and transfers.  The first system therefore records simulated samples and computes the estimates on a computer.
