# Python proof smoke test

The Python 3.14 CI job checks three small public functions covering negative indexing,
optional results, string normalization, signed division and remainders. The differential
run executes this trusted module and the generated Dafny code with seed 731 and 48
samples per function. A mismatch, skipped function or zero tested inputs fails the run.
A separate automatic proof run rejects axioms and checks each target against
[the reviewed public baseline](baseline.json). Only target identity and proof status
affect the regression check. Obligation counts are shown for context.

## Compare supplied reports

On a trusted runner, compare two schema 1 reports from `leesh verify check --auto --report`
covering the same project and scope. Run once per project from the Leesh repository root.

```sh
uv run --no-project --python 3.14 python -m benchmarks.compare_proofs \
  "$BASELINE_REPORT" "$CANDIDATE_REPORT"
```

This command reads local JSON files, prints aggregate counts, and exits 0 on success,
1 on a regression or 2 for invalid or missing reports. A lost proof, a removed target
or a new failure or blocker fails the comparison even if total coverage improves.
Unchanged failures and blockers are allowed. There is no percentage threshold.

Keep private reports outside the checkout and public CI. They can include identifiers,
source excerpts and counterexamples. The public workflow uses only the example module
and keeps generated units and its candidate report in the runner temporary directory.
See [consumer proof benchmarks](../../docs/proof-benchmarks.md) for running local checkouts.
