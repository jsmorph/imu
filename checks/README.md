# Verification and numerical tests

From the project root, `make test` audits the [axioms](Axioms.lean), replays the proofs, checks the [distributed files](File.lean), and compares executions.  The [deadline test](Deadline.lean) checks the host's packet decisions against Lean.  The [recursive test](trial.py) advances a separate estimate through every sample and correction.  The [continuous comparison](continuous.py) measures time-step error against the prescribed roll.  Both Python commands run with Node.js and Python 3.10 or later.

```sh
python3 -B checks/trial.py --placements
python3 -B checks/continuous.py
```

The [build instructions](../algorithms.md#reproduction) list the Lean and native tests.  The [reference calculation](reference.py) uses fractions for one velocity update.  The [review](../review.md) describes the failure cases and the limits of the tests.
