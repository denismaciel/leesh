# Python proof regression benchmarks

Use `benchmarks/python_proofs.py` on a machine with local backend checkouts and
Dafny. The runner reads the checkouts without importing their Python packages.
It runs each consumer separately in its backend directory with an absolute
`--root`, a temporary output directory and a temporary JSON report. It removes
generated files when that run finishes.

- **OpenLexi** selects every `core.py` and `policy.py` recursively under
  `src/openlexi/domains`.
- **Coverwatch** runs workspace-wide `verify check --auto`, using the consumer's
  own core layer classification.

The unit of comparison is the verifier's target identifier, a relative file path
and top-level function name. Record the consumer revisions, Leesh binary revision
and Dafny version alongside benchmark results. Pin consumer revisions when
measuring translator changes. For Python callers of Finilei rules, configure
the [Finilei adapter](../adapters/finilei/README.md) before running and record
the compiler revision. Keep that setting consistent between runs. The audit
report names each rule module translated by the adapter.

## Establish a local baseline

Run from the Leesh checkout. Set `OPENLEXI_BACKEND` and `COVERWATCH_BACKEND`
to backend directories. Use `LEESH_DAFNY` for a Dafny executable outside PATH.

```sh
nix develop -c cargo build --manifest-path rust/Cargo.toml
uv run --no-sync python benchmarks/python_proofs.py \
  --openlexi "$OPENLEXI_BACKEND" --coverwatch "$COVERWATCH_BACKEND" \
  --write-baseline benchmarks/target/proof-baseline.json
```

The default binary is `rust/target/debug/leesh-rust`. Override it with
`--binary PATH` or `LEESH_RUST_BINARY`. The defaults are `--jobs 4 --timeout 12`.
The timeout is passed through to the verifier for individual solver runs.

Keep baselines and reports private. Baselines contain target names and outcomes
only. Raw verifier reports can contain source excerpts and counterexamples.
`benchmarks/target/` is ignored by Git.

## Run continuously

On a private CI worker with access to both checkouts, restore the reviewed
baseline and run the following command on each candidate revision.

```sh
uv run --no-sync python benchmarks/python_proofs.py \
  --openlexi "$OPENLEXI_BACKEND" --coverwatch "$COVERWATCH_BACKEND" \
  --baseline benchmarks/target/proof-baseline.json
```

The comparison lists changed targets and exits 1 if any target disappears,
loses a verified result or changes into a failure or blocker. A newly added
failed or blocked target also fails the comparison. Unchanged known failures
remain visible in the totals. A new success cannot offset a regression elsewhere.
Both runs must cover the same consumers. Review removals and changed results
before explicitly replacing the baseline.

Use `--top-blockers 10` to rank common translation blockers separately for
each consumer. The runner matches diagnostics against fixed labels and counts
each blocked target at most once. Unrecognized diagnostics stay in the
blocked total. The ranking is approximate and leaves the gate unchanged.
The same option ranks file and line locations shared by multiple blocked
targets. A shared location can point to a helper used by many callers. Fixing
it may expose another blocker. The report prints no source excerpts. Baselines still contain only target statuses.

Add `--min-verified-percent 80` to require at least 80% of **all targets in each
consumer** to have successful proofs. The gate uses unrounded ratios. It also
works without a baseline. Use `--fail-on-failure` to reject any failed or blocked
target, including known ones. Without a baseline operation or percentage gate,
that strict failure policy is the default.

To compare completed runs without invoking the solver again, pass the schema 1
JSON files produced by `leesh verify check --auto --report FILE`. Use the same
file selection as the original run.

```sh
uv run --no-sync python benchmarks/python_proofs.py \
  --openlexi-report "$OPENLEXI_REPORT" --coverwatch-report "$COVERWATCH_REPORT" \
  --baseline benchmarks/target/proof-baseline.json --min-verified-percent 80
```

## Interpret the counts

| Outcome | Meaning |
| --- | --- |
| Verified | Dafny passed the generated unit with at least one verified obligation. |
| No obligations | Translation succeeded but there were no verified obligations. |
| Failed | The verifier reported failure, even if some obligations passed. |
| Blocked | Translation or checking could not complete for this target. |

Each target contributes once to the denominator. The runner reports Dafny
obligation counts separately for passing and failing units. They can include
shared helpers more than once. A verified unit establishes its generated
obligations under the report's assumptions and preconditions. It does not
establish a complete behavioral specification or equivalence to Python.

Exit 0 means the selected gates passed or an explicit baseline write succeeded.
Exit 1 means a gate failed. Exit 2 indicates a setup, report or tool error.
Empty reports, duplicate targets, unknown statuses and reported trusted axioms
are errors. A failed gate does not replace the baseline.
