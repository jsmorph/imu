# Inertial recorder and replay

The [offline viewer](explore.html) contains the [3D model](assembly.glb) and [signal diagram](system.svg).  The downloaded HTML file opens locally in a browser with WebGL 2 and gzip decompression.  **Recorder assembly** and **Replay computer** show each side separately.  **Isolate** keeps one part or channel in view.

![Uninstalled recorder and computer displaying two simulated rolls](bench.png)

**Down velocity** shows the [wing trial](../simulation.md#recursive-results) at measurement time.  The first fix at 2 s gives a fuselage estimate of 0.166 m/s down with a moving antenna.  The true downward velocity is zero.  The [recorder detail](assembly.png) uses [illustrative mounts and shortened cables](../hardware.md#bench-model).

The [A3 diagram](system.pdf) traces both channels through a common recorder.  The trial uses one inertial unit and one receiver.  The computer replays their records offline.

![Signal paths from each sensor to the recorder, then to desktop replay](system.svg)

## Reproduction

```sh
node model/assembly.mjs
```

The [generator](assembly.mjs) builds the GLB and [viewer](viewer.html.in) with Node.js and Python 3.10 or later.  The [geometry functions](geometry.mjs) convert millimeters to meters with Y up for [glTF 2.0](https://registry.khronos.org/glTF/specs/2.0/glTF-2.0.html).  The [display](computer.mjs) plots the compiled filter's output for both runs.
