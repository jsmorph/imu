# Recorder and replay

The [3D assembly](assembly.glb) shows the proposed recorder and both instrument channels on a bench.  In the top view with the Ethernet jack facing down, A is on the left and B on the right.  The cable runs are shortened.  [Hardware dimensions and assumptions](../hardware.md#bench-model) distinguish the published dimensions from the illustrative parts.

![Recorder with both instrument channels on separate supports](assembly.png)

The [signal diagram](system.svg) follows each channel to the recorder and the recording to desktop replay.  The [print version](system.pdf) fits a landscape A3 sheet.  The [wing trial](../simulation.md#recursive-results) uses one inertial unit and one receiver.

![Signal paths from each sensor to the recorder, then to desktop replay](system.svg)

## Reproduction

```sh
node model/assembly.mjs
```

The [assembly source](assembly.mjs) specifies dimensions in millimeters.  The [geometry functions](geometry.mjs) write a binary [glTF 2.0](https://registry.khronos.org/glTF/specs/2.0/glTF-2.0.html) file in meters with Y up.  Each named part carries a channel and description in its node metadata.
