# Lean programs and proofs

[The root module](../Imu.lean) imports the programs and proofs.  [Fusion](Fusion.lean) combines [inertial prediction](Predict.lean), the [GNSS correction](Velocity.lean), and [covariance storage](Storage.lean).  The [step proofs](FusionProof.lean) establish the success and failure results.  The [compiler proofs](FusionMaster.lean) and [argument placement](FusionHost.lean) extend them to WebAssembly.  The [proof index](../algorithms.md#verification) lists the assumptions for each result.

```sh
lake -R build Imu
```
