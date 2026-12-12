# Verified Python profile (experimental)

Start with one decision module. Move I/O into a boundary and pass time, configuration
and other dependencies as immutable values. Add this to `leesh.toml`.

```toml
[workspace]
profile = "verified"
```

```sh
leesh check --no-baseline src/app/domains/orders/core.py
leesh verify setup
leesh verify check --auto --forbid-all-axioms src/app/domains/orders/core.py
leesh verify check --python-tests tests/test_orders.py
```

The profile enables strict typing, immutable signatures, Python quality and
domain modeling. It leaves `strict` and `record_style` independent. The new rules
apply to the core layer. Explicit paths let you pilot a module before running
the commands across your workspace.

| Rule | What to fix |
| --- | --- |
| LIT601 | Mutable literals, mutable constructors and writes to shared state. Use immutable values and local rebinding. |
| LIT602 | Explicit raises outside initialization, asynchronous work, executable module setup and methods outside supported hooks. Return error values and move effects to boundaries. |
| LIT603 | Translation or proof audit failures, including opaque types and unresolved calls. Simplify the function or isolate unsupported operations. |

`check` preflights top-level functions without starting a solver. A clean lint
result still requires a proof run. `--auto` generates obligations for operations
such as indexing, division, construction and assertions. With the profile,
matches must cover every possible input, even if a return follows the match.
Loops and recursion need supported translations and provable bounds or
termination. Review failures, blocked targets and targets without obligations
separately. A pass establishes only the generated properties under the modeled
input types and preconditions. Use [existing tests](python-test-domains.md)
to express intended behavior.

## Optional runtime

Install from this checkout with `uv pip install ./leesh-core`. Import directly
from `leesh_core`. Keep the library and verifier from the same revision because
the verifier embeds the scalar definitions. It does not inspect installed wheels.

```python
from leesh_core import PositiveInt, invariant, record, transition


@record
class Balance:
    amount: int

    @invariant
    def valid(self) -> bool:
        return self.amount >= 0


@transition(lambda old, new: new.amount >= old.amount)
def deposit(balance: Balance, amount: PositiveInt) -> Balance:
    return Balance(balance.amount + amount.value)
```

Parse external scalars with `positive_int` or `nonempty_string` and match
`Ok(value=x)` and `Err(error=reason)` at the boundary. The return type is
`Result[T, E]`. Direct construction checks invariants. Python annotations alone
do not validate a caller's arguments. Keep subclass instances and custom
objects outside the modeled scalar domain.

- A plain `@record` has typed fields and optional single-return `@invariant`
  methods. Direct record parameters supply assumptions. Construction and calls
  generate obligations. Runtime scalar checks distinguish booleans from integers.
- `@requires` receives all arguments in declaration order, including defaults.
  `@ensures` receives the result. `@transition` receives the first argument and
  result of the same state type. Use simple boolean lambdas over those values.
  The supported call inside a predicate is the builtin `len`. Failed runtime
  predicates raise `ContractError`, including under `python -O`.
- `FrozenMap` snapshots a mapping. `SortedTuple[int]` checks nondecreasing
  order. `UniqueTuple` checks distinct hashable elements, modeled for integers,
  strings or booleans. Use direct annotations on parameters and returns.
  Records and collections freeze only the outer structure.
- The scalar parsers are translated from Python. The verifier models the
  behavior of decorators and collection constructors. Their implementation,
  Python's object model and the translator remain trusted. There is no general
  proof of arbitrary imports, unused methods, nested refinements or deep immutability.

## Check retries and concurrency

The [delivery example](examples/verified_delivery.py) uses one Python function
for both checks. Install the runtime in the same environment as Leesh and put
`tlc` on PATH. Only use `--allow-exec` with trusted code.

```sh
leesh verify check --auto --forbid-all-axioms docs/examples/verified_delivery.py
leesh verify state docs/examples/verified_delivery.py --allow-exec --retries 2 --check-idempotency
```

Dafny proves monotonicity for integer inputs. TLC checks 28 reachable
configurations of the two finite actor queues. Each delivery is atomic. Split
operations into smaller steps to model races. See [state checking](verify-state.md)
for bounds, counterexamples and replay.
