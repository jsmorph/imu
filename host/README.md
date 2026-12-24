# Replay and WebAssembly calls

The [trial](trial.mjs) uses the [measurement schedule](schedule.mjs) and the [combined program](fusion.mjs) to advance a single estimate.  The [recorded-prediction replay](replay.mjs) uses the [velocity program](velocity.mjs) at each recorded epoch.  Both decode [UBX packets](ubx.mjs) and follow the [input formats and result codes](../interface.md).

The [array functions](arrays.mjs) place binary64 values in a fresh instance, copy the results, and check allocation counts after release.  The [motion](motion.mjs) and [storage](storage.mjs) modules expose the separate operations for tests.  The [verification table](../algorithms.md#verification) distinguishes the modeled calls from the JavaScript code.
