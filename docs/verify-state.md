# Check concurrent Python transitions with TLC

See [Python inference](inference.md) to discover transitions and model a shared register.

`leesh verify state` checks all interleavings of **finite actor queues**. It calls a
pure Python function to build a table of reachable transitions. It then generates a
TLA+ model whose scheduler controls delivery and retries. TLC checks invariants,
event ordering, idempotency and deadlocks. Each function call is atomic. Split an
operation into separate read and write events to model a race between those steps.

Use `--allow-exec` only with trusted models. Importing the file, generating tables
and replaying failures all execute Python with your account's permissions. Use
synthetic data because generated files and failure reports include model values.

## Try duplicate invoice delivery

The [example](examples/verify_state_delivery.py) has two workers charging the same
invoice and another worker indexing a second invoice. Run it from the Leesh checkout
with `tlc` available on PATH.

```sh
leesh verify state docs/examples/verify_state_delivery.py \
  --allow-exec --retries 2 --check-idempotency --out /tmp/ledger-model
```

With Nix, prefix the command with `nix shell nixpkgs#tlaplus -c`. With a Java runtime
and a local TLA+ tools JAR, use `--tlc-jar /path/to/tla2tools.jar` or set
`LEESH_TLC_JAR`. The example reaches 4 distinct ledgers and 64 configurations,
including each actor's progress and retry count. On success, Leesh checks that
TLC and Python reached the same number of configurations.

To reproduce a double charge, copy the example to `/tmp/bug.py` and remove the
two lines that return early when `event in state.paid`. Run the check and replay
the saved schedule in Python.

```sh
leesh verify state /tmp/bug.py --allow-exec --out /tmp/ledger-bug
leesh verify state /tmp/bug.py --allow-exec --replay /tmp/ledger-bug/counterexample.json
```

Both commands exit with code 1. The trace shows two charges for one invoice after
the primary and backup workers both deliver it. Replay checks every saved step
against the current model, including permission to deliver the event, actor, event,
retry count, resulting state and final violation. It needs no TLC installation.

## Define a model

| Name | Contract |
| --- | --- |
| `INITIAL` | Initial application state. |
| `ACTORS` | Dictionary of actor names to nonempty tuples of events, in delivery order. |
| `transition(state, actor, event)` | A single function marked with `@leesh_core.transition(...)` can also supply this step. Returns the next application state for one atomic delivery. |
| `enabled(state, actor, event)` | Optional boolean guard. Defaults to true for both first deliveries and retries. |
| `invariant(state)` or `is_valid_state(state)` | Optional boolean safety property checked on the initial state and every reachable state. |
| `ORDER` | Optional tuple of pairs of event references. Each reference is `(actor_name, zero_based_index)`. |

The functions must be deterministic and depend only on their arguments. A model
can import application functions using the active Python environment and files
beside the model. Represent state and events with `None`, booleans, integers,
strings, UUIDs, enums, tuples, frozensets or frozen dataclasses composed of these values.
Equality uses types and stored fields, including fields excluded from dataclass
comparison. Keep all relevant information in these values. The compiler relies
on purity and caches transitions by state and event position.

For example, `ORDER = ((("producer", 1), ("indexer", 0)),)` requires the producer's
second event to arrive before the indexer's first. **ORDER checks a property.**
Use `enabled` to model any actual restrictions that prevent early delivery. TLC
reports a deadlock when unfinished queues have no possible delivery or retry.

## Bounds and results

- `--retries N` permits zero through N additional deliveries of each event before
  that actor advances to its next event. Other actors may run between deliveries.
  The default is zero.
- `--check-idempotency` checks that every enabled retry leaves the entire state
  unchanged, including retries after another actor runs. It defaults to one retry
  and requires at least one. Repeated events explicitly listed in queues count as
  new deliveries. Use an invariant to check deduplication across workers.
- `--max-states` defaults to 10,000 distinct state and cursor configurations.
  Exceeding it stops generation with an error. `--timeout` limits TLC to 60
  seconds by default. Python execution is outside that timeout.
- `--out DIR` writes `LeeshState.tla`, `LeeshState.cfg`, `states.json` and, on
  a reproduced failure, `counterexample.json`. Use a fresh directory per run.
  `--emit-only` skips TLC and defaults to the `verify-state` directory.
- Exit 0 means TLC passed the bounded model, or generation succeeded in
  `--emit-only` mode. Exit 1 means a counterexample reproduced in Python.
  Exit 2 indicates a model, tool, bound or replay error.

A successful check covers the given queues, guards and retry limits. Unbounded
liveness, arbitrary inputs, delivery after a later event on the same actor, and
concurrency inside an atomic transition remain outside the model.
