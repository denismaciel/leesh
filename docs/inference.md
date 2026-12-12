# Infer properties from Python

Start with the [placement example](examples/placement_machine.py). It uses
a frozen dataclass, an enum, two functions and an ordinary boolean predicate.
No decorators or external specifications are required beyond Python's
`@dataclass`. Choose a command based on the question you need to answer.

| Question | Command after `leesh verify state FILE` | Engine |
| --- | --- | --- |
| What can each function return, and under which guards? | `--infer` | Python source analysis |
| What happens if I repeat any action in any order? | `--explore --allow-exec` | Python finite exploration |
| Does every transition preserve the invariant? | `--induct` | Dafny |
| Can inferred facts strengthen the induction? | `--explore --allow-exec --induct` | Python and Dafny |
| Can these queues interleave unsafely? | `--discover --allow-exec` | Python and TLC |
| Can another writer invalidate a read? | `--service increment --storage register --allow-exec` | Python and TLC |

Only run `--allow-exec` on trusted modules with synthetic data. It runs Python
with your account permissions. Inputs, states and failures appear in reports.
Source inspection and standalone induction do not import the application.

## Discover decisions and inspect outcomes

```sh
leesh verify state docs/examples/placement_machine.py --infer
```

Discovery selects top-level synchronous functions whose first parameter names
a record and whose return annotation includes the same type directly or in
a `|` union. The record can be local or directly imported from a Python module
in the same source tree. Check the names. Aliases, factories, methods, untyped
functions and indirect updates can escape discovery. A matching signature can
also belong to a helper you never intend to call independently.

The JSON describes each candidate's source lines, branch conditions, local
assignments and return expressions. For `return state` and direct
`dataclasses.replace` returns it lists updates and the remaining declared
fields. `preserves` intersects those remaining fields across all recognized
paths. Unsupported control flow or excessive branching marks a summary
incomplete. These are candidate facts. Constructor normalization, decorators
and aliasing can change behavior.

## Explore, then prove

```sh
leesh verify setup
leesh verify state docs/examples/placement_machine.py --explore --allow-exec
leesh verify state docs/examples/placement_machine.py --induct
leesh verify state docs/examples/placement_machine.py --explore --allow-exec --induct
```

Exploration starts with the frozen record `INITIAL`. Each discovered function
can run repeatedly. Boolean and ordinary enum parameters give finite domains.
For other arguments supply a nonempty `ACTIONS` tuple covering every function,
for example `ACTIONS = (("deposit", 1), ("withdraw", 2))`. The current runtime
dispatcher uses positional arguments and exact concrete types. A declared
alternative return type such as `Placement | BindingError` means a rejected
event leaves the state unchanged. Use this convention only for pure decisions.

The example reaches three states and six edges. Each edge contains the source
index, event, destination index and whether the call returned an alternative
outcome. Breadth-first exploration checks `invariant(state)`, when defined,
and records a shortest violating path. Closure covers all finite sequences
over the selected actions. The default limit is 10,000 states and actions
each, with a separate cap of one million edges. Exceeding a limit stops
the check. An explicit sample of amounts only covers those amounts.

Leesh looks for relationships between enum or boolean tags and fields that
are sometimes absent. For example, every reachable quoted placement has a
selection. Try removing `or state.selection is None` from the guard in `bind`.
Standalone induction now fails because the stated business rule allows a
quoted input without a selection. Combined exploration and induction discover
the missing fact and prove the stronger invariant.

Induction generates Python assertions in an isolated project. Dafny must check
the initial value and every discovered transition for arbitrary typed arguments
under the modeled preconditions. The joint predicate must hold before and after
each successful step. Leesh also checks the inferred preserved fields. It never
assumes a sampled fact without checking the base case and preservation.
A failed step can expose an unreachable input and may require a stronger
invariant. This proof is about the listed transitions. It cannot establish that
a business rule is correct or that all real entry points were modeled.

The first version of induction requires one self-contained state type,
`INITIAL`, and either a top-level predicate (`invariant` or `is_valid_state`) or discovered facts. Imports
are limited to dataclasses, enum, typing, future annotations, leesh_core and `from uuid import UUID`.
The [Python translator's limits](verify.md) still apply. In particular,
unsupported constructs can block proof even when Python exploration works.

## Check actual actor queues

Add `ACTORS = {"broker": (("quote",),), "customer": (("bind",),)}` to a
copy of the example and run `leesh verify state FILE --discover --allow-exec`.
Each event starts with a function name followed by its arguments in declaration order,
including keyword-only parameters. Provide concrete UUIDs in `ACTIONS` or
`ACTORS` for execution. Induction treats UUIDs as opaque values with equality.
Existing [scheduler controls](verify-state.md) apply. Use separate models for
repeatable actions and scheduled queues. Exploration rejects scheduler guards
and ordering constraints to avoid silently discarding their meaning.

## Model a stale write

```sh
leesh verify state docs/examples/register_service.py --service increment --storage register --allow-exec
leesh verify state docs/examples/register_service.py --service increment --storage atomic --allow-exec
```

The [service](examples/register_service.py) reads a value, calls a synchronous
pure update, then saves its result. The first command should fail. Two workers
can read version zero and the second save can overwrite the first. Version
checks flag stale writes even if the stored value changed back. The second
command treats a whole call as atomic and should pass. **Atomicity is an input
assumption.** Verify it independently against your actual storage and locking.

Leesh recognizes a single shared register, a single argument per call and the
specific get/update/save shape shown. It executes module setup, the pure update
and any invariant. It never invokes the service or repository. Multiple keys,
transaction APIs, internal retries and other awaits need an explicit model.

## Propagate refinements through calls

In ordinary `verify check --auto` proofs, Leesh carries record invariants
through nested fields, tuples, sequences, optionals and successful returns.
For a plain frozen dataclass it also recognizes a single `__post_init__`
rejection such as `if self.premium <= 0: raise ValueError()`. The constructor
and callers must establish the resulting positive-premium condition.
Inference stops at recursive back-edges, maps and arbitrary unions.
Loops constructing refined collections may need an explicit loop invariant.
