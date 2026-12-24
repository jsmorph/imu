# Recorder and replay

The [offline viewer](explore.html) opens as a local file in a browser with WebGL 2 and gzip decompression.  It embeds the [3D assembly](assembly.glb) and [signal diagram](system.svg).  Selecting a part identifies its function.  **Isolate** shows a single part or channel, including connections under the recorder.

![Recorder with both instrument channels on separate supports](assembly.png)

The [bench layout](../hardware.md#bench-model) shortens the cables and uses illustrative carriers.  The [A3 diagram](system.pdf) follows both channels through recording and desktop replay.  The [wing trial](../simulation.md#recursive-results) uses one inertial unit and one receiver.

![Signal paths from each sensor to the recorder, then to desktop replay](system.svg)

## Reproduction

```sh
node model/assembly.mjs
```

The [assembly source](assembly.mjs) uses millimeters and builds the [viewer](viewer.html.in) with Node.js.  The [geometry functions](geometry.mjs) write a binary [glTF 2.0](https://registry.khronos.org/glTF/specs/2.0/glTF-2.0.html) file in meters with Y up.  Each named part carries a channel and description in its node metadata.
