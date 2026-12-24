# Hardware and measurement plan

The [Cessna 172 design](system.md) uses a simulated recorder and desktop replay first.  The [instrument models](simulation.md#instrument-models) use the devices and rates below as reference configurations.  Each IMU drives a separate estimate, with its own accelerometer and gyro biases.  Both estimates report motion at the same fuselage point, even if the selected receiver or IMU changes.

The [system diagram](model/README.md) shows both channels, including the 2 m magnetometer option.  A [PCA9615](https://www.nxp.com/docs/en/data-sheet/PCA9615.pdf) at each end converts the clock and data lines between I²C and differential pairs.  The bench checks include pull-ups, termination, bus timing, interference from nearby currents, and power at the remote boards.

## Acquisition

| Proposed device | Connection on the NUCLEO-F767ZI | Target rate | Evidence to record |
|---|---|---:|---|
| Two [ICM-42688-P units](https://www.invensense.tdk.com/en-us/products/6-axis/icm-42688-p) | SPI4 and SPI5, separate data-ready lines | 200 Hz each | Raw readings, scale, axis mapping, device time, capture time, temperature, gaps, and clipping |
| Two [MAX-M10S receivers](https://content.u-blox.com/sites/default/files/MAX-M10S_DataSheet_UBX-20035208.pdf) | UART4 and USART6, pulse inputs on TIM2 channels 1 and 3 | 5 Hz each | Receiver identity, time of observation, time of arrival, fix status, covariance, and antenna offset |
| Two [LIS2MDL magnetometers](https://www.st.com/resource/en/datasheet/lis2mdl.pdf) | I²C1 and I²C2 | 20 Hz each | Raw field vectors, calibration version, mounting rotation, and current draw of nearby loads |

The [board manual, table 21](https://www.st.com/resource/en/user_manual/dm00244518-stm32-nucleo144-boards-mb1137-stmicroelectronics.pdf#page=70) identifies the header pins for the MB1137 board.  The proposed serial links leave USART3 available for diagnostics.  The bench checks include the board revision, pin functions, solder bridges, signal levels, and timing under simultaneous transfers.  The placement plan keeps SPI connections short and uses coaxial cable to reach the GNSS antennas.

The [placement comparison](simulation.md#wing-motion-and-placement) includes antennas and magnetometers on the wings.  The first configuration limits cables to 2 m.  Stations 4 m from the centerline require different connections.  Those trials include wing motion, timing error, and transmission losses.

The MAX-M10S [rate table](https://content.u-blox.com/sites/default/files/MAX-M10S_DataSheet_UBX-20035208.pdf#page=4) lists a 3 Hz maximum for the default GPS, Galileo, and BeiDou B1I combination at normal performance.  GPS with Galileo supports the proposed 5 Hz rate.  Each recording needs the receiver configuration, firmware version, and measured distribution of intervals between fixes.

## Bench model

The [uninstalled assembly](model/README.md) groups the SPI instruments and GNSS receivers around the recorder.  Coax runs to the antennas, and each differential link ends beside a magnetometer.  The [replay computer](model/computer.mjs) illustrates offline processing.  Its screen plots the estimated downward fuselage velocity for two [simulated rolls](simulation.md#recursive-results).  The [signal diagram](model/system.svg) shows the recording that passes between stages.

| Part | Dimension used in the model |
|---|---|
| [MB1137, figure 6](https://www.st.com/resource/en/user_manual/dm00244518-stm32-nucleo144-boards-mb1137-stmicroelectronics.pdf#page=15) | 70 × 133.34 mm board, 2.54 mm header pitch |
| [MAX-M10S, mechanical specifications](https://content.u-blox.com/sites/default/files/MAX-M10S_DataSheet_UBX-20035208.pdf#page=17) | 10.1 × 9.7 × 2.5 mm module |
| [ICM-42688-P, package drawing](https://product.tdk.com/system/files/dam/doc/product/sensor/mortion-inertial/imu/data_sheet/ds-000347-icm-42688-p-v1.6.pdf#page=56) | 2.5 × 3 × 0.91 mm body |
| [LIS2MDL, figure 10](https://www.st.com/resource/en/datasheet/lis2mdl.pdf#page=28) | 2 × 2 × 0.7 mm body |
| [PCA9615, package outline](https://www.nxp.com/docs/en/data-sheet/PCA9615.pdf#page=21) | 3 × 3 mm body, 0.5 mm lead pitch |

The carrier under the recorder represents connections to both expansion headers.  A harness identifies a signal group, and its drawn leads omit pin assignments and internal routing.  The supports, power supply, antenna housings, carrier boards, connectors, and computer illustrate possible arrangements.  The shortened cables and bench positions supply no geometry to the estimator.  A build requires selected parts, a wiring diagram, clearance checks, and measured installation offsets.

## From a receiver to an observation

The [MAX-M10S data sheet](https://content.u-blox.com/sites/default/files/MAX-M10S_DataSheet_UBX-20035208.pdf#page=2) lists ROM SPG 5.10 for both variants.  In the [SPG 5.10 interface description](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=98), UBX-NAV-PVT reports north, east, and down velocity in millimeters per second.  The host converts each component to meters per second and retains the original signed integers.  The same component names in [UBX-NAV-VELNED](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=113) use centimeters per second.  A decoder must identify the message type before applying a scale.

[UBX-NAV-COV](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=91) supplies separate symmetric position and velocity covariance matrices.  Each has its own validity flag.  A velocity observation needs the matching receiver and measurement epoch, a valid velocity covariance, and a check of the matrix before use.  A joint position and velocity update would also require a model of the correlations between those two blocks.

The replay takes the full GPS week and the clock mapping from the acquisition log.  The NAV-PVT fields `validDate`, `validTime`, `fullyResolved`, and `tAcc` describe UTC.  A recorder can check the GPS week and time of week against [UBX-NAV-TIMEGPS](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=109) with `weekValid` and `towValid` set.  The recorder must also associate each receiver port with the surveyed antenna named in the [mounting table](interface.md#receiver-replay).

The host must distinguish the receiver's measurement epoch, the capture of a pulse edge, and the arrival of a packet.  [UBX-TIM-TP](https://content.u-blox.com/sites/default/files/u-blox-M10-SPG-5.10_InterfaceDescription_UBX-21035062.pdf#page=120) describes the next pulse.  For this message, u-blox recommends 1 Hz for both the measurement and the pulse.  The proposed 5 Hz navigation mode needs a separate test of pulse association.  Reconstructing the observation time requires the receiver's week and time of week, the pulse history, and the local timer.  A receiver restart or counter wrap must preserve the distinction between observations on either side of the change.

## Timing and memory

The proposed [STM32F767ZI](https://www.st.com/en/microcontrollers-microprocessors/stm32f767zi.html) supports double precision.  At 216 MHz a 5 ms sampling interval permits 1,080,000 cycles for both filters, transfers, and logging.  The [LeanExe board startup code](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/baremetal/armv7m/nucleo-f767zi/board.S#L26-L29) keeps the 16 MHz reset clock, which permits 80,000 cycles over the same interval.  A timing record needs the configured clock and the longest observed execution under concurrent traffic.

The [instruction count for one velocity correction](review.md#execution-cost) exceeds what this processor can issue in 5 ms even at 216 MHz.  The simulated recorder handles acquisition while a computer runs the estimator during replay.  An onboard estimator would need a schedule for prediction, slower corrections, and simultaneous recording.

The [linker script](https://github.com/exaspec/leanexe/blob/390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34/baremetal/armv7m/nucleo-f767zi/link.ld) places global data and stacks in 128 KiB of tightly coupled memory.  The [test image](checks/cortex.sh) reserves 108 KiB there, leaving 20 KiB.  Its flash image occupies 200,136 bytes, including the test vectors, startup code, and initial values of writable data.

| NUCLEO-F767ZI section | Bytes | Contents |
|---|---:|---|
| `.data` | 136 | Initialized globals |
| `.bss` | 65,640 | One 65,536-byte page and other zero-initialized globals |
| `.stack` | 44,816 | 32 KiB main stack, 4 KiB exception stack, 4 KiB guard, and alignment |

The [test driver](checks/cortex.c) ran under QEMU on the MPS2-AN500 Cortex-M7 model.  The stack fill pattern changed over 1,568 bytes, equal to the static bound for `main` on both builds.  The final heap top after the test sequence was 33,184 bytes.  A physical run on the NUCLEO-F767ZI remains outstanding.  Scheduling the updates requires measurements of cycle counts, allocation, stack use, and missed samples on the board with the sensors active.

## Later field tests

A surveyed stationary turn checks the sign and scale of the antenna correction.  Reversing the turn changes the sign of the predicted antenna velocity.  Repeating it with both receivers tests whether the two corrected results refer to the same pivot.  The uncertainty model must account for time alignment, gyro noise, and survey error, including correlations when the same gyro reading also drives prediction.

The proposed fault tests include a field rotation that preserves magnetic strength and dip, a silent IMU, and a GNSS outage during a turn.  Each run records the selected sources, the age of the last observation, the estimated uncertainty, and the error against the reference.  A shared magnetic disturbance can leave both compasses in agreement.  The acceptance criteria for heading, position, and maximum outage duration depend on the intended platform.
