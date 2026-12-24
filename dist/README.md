# WebAssembly programs

| Module | Exports used by the host |
|---|---|
| [Combined steps](fusion.wasm) | `ready`, `propagate`, `observe` |
| [Velocity update](velocity.wasm) | `velocity` |
| [Inertial motion](motion.wasm) | `rotation`, `predict`, `inject` |
| [Covariance storage](storage.wasm) | `correction`, `covariance`, `transport` |

The [JavaScript host](../host/README.md) also uses `alloc` and `release`.  From the project root, `make file-test` rebuilds each module and compares the bytes with the files here.  The [file proofs](../checks/File.lean) relate those bytes to the [verified modules](../algorithms.md#verification).
