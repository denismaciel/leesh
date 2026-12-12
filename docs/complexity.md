# Branch complexity (experimental)

`leesh complexity` measures syntactic branching per function. With `--prove` it
also checks which `if` guards in a file can be removed without changing results.

## Metrics

```bash
leesh complexity                          # whole --root (default: current directory)
leesh complexity src --top 50             # text lists the 50 most complex (default 15, 0 = all)
leesh complexity src --format json        # JSON always lists every function
```

No manifest is needed. Files are parsed and never imported. Directories such as
`.venv`, `build` and `__pycache__` are skipped. Methods and nested functions are
reported separately (`C.m`, `C.m.inner`), with paths relative to `--root`.

```json
{
  "functions": [
    {
      "path": "src/app/jobs.py", "name": "advance", "line": 12, "column": 1,
      "branches": 4, "complexity": 5, "max_nesting": 2,
      "decisions": [{"line": 14, "column": 5, "kind": "If"}]
    }
  ],
  "totals": {
    "files": 1, "functions": 1, "branches": 4, "complexity": 5,
    "max_complexity": 5, "max_nesting": 2, "parse_errors": 0
  },
  "errors": []
}
```

- `branches` counts one decision per `If` (including `elif`), `IfExp`, `BoolOp`,
  `match_case`, `For`, `AsyncFor`, `While`, `ExceptHandler` and `comprehension`.
  Each appears in `decisions` with a 1-based line and column.
- `complexity` is McCabe complexity, 1 plus the decisions. A `BoolOp` adds one per
  extra operand and a comprehension adds one plus one per `if` filter.
- `max_nesting` is the deepest nested block (`if`, loops, `try`, `with`, `match`).
  An `elif` stays at the depth of its `if`.

The command exits with `0` when clean, `1` on parse errors or ratchet regressions
and `2` on invalid paths or baselines. Counts are syntactic and say nothing about
whether a path is needed.

## Ratchet

```bash
leesh complexity src --format json > complexity.json   # complete, error-free baseline
leesh complexity src --baseline complexity.json --max-complexity 15
```

With both options, a function fails when its complexity is above the cap and it
is new or more complex than in the baseline. Existing functions above the cap
that did not grow pass. `--max-complexity` alone fails every function above the
cap. `--baseline` alone uses a cap of 0, so any growth fails.

The baseline must be a complete `--format json` run from the same `--root`
without parse errors. Text output lists regressions after the table. JSON output
is the full inventory plus a `ratchet` object with `max_complexity`, `baseline`
and `regressions` (`path`, `name`, `line`, `before`, `after`). `before` is `null`
for new functions.

## Proving branches removable

```bash
leesh complexity src/app/review.py --prove [--timeout 30] [--format text|json]
```

The report keeps the native `functions`, `totals` and `errors` and adds one row
per `if` in `decisions`, with `line`, `function`, `status`, `reason`, `remove` and
`action`.

`remove: "then"` replaces the `if` with its else body. `"else"` replaces it with
its then body, and the else body includes any `elif` chain. `null` on a removable
row means the guard has no `else`, so only the condition goes and the then body
runs unconditionally.

| `status` | Evidence | `remove` |
| --- | --- | --- |
| `unreachable` | proof that the condition is false on every path reaching it | `then` |
| `implied` | proof that the condition is true on every path reaching it | `else`, or `null` without `else` |
| `equivalent` | proof that the rewrite returns the same result for every input | `then`, `else` or `null` |
| `significant` | concrete inputs where each of the two deletions changes the result, shown in `reason` | `null` |
| `unknown` | no proof and no pair of witnesses, an unsupported function, a timeout or a contradicted proof | `null` |

The three removable statuses rest on a formal proof over every input of the
analysed subset. `significant` rests on concrete evidence. It shows that the
then-arm deletion and the else-arm (or guard) deletion each change the result
for some input, and claims nothing about other rewrites.

The command exits with `0` when nothing is removable, `1` when at least one row
is removable and `2` on errors. Source the running Python cannot parse, such as
syntax newer than the interpreter, is an error.

### Supported subset (v0.31.0)

- Only top-level functions with at least one `if`. Methods, nested functions and
  async functions get no proof.
- Positional or keyword-only parameters without defaults, annotated `int` or `bool`.
- Results of type `int` or `bool`, or a string literal in every `return`. Distinct
  strings are treated as labels and encoded injectively as integers in an isolated
  copy. Witnesses show the original labels. The result annotation is not checked
  for label functions, and string operations are not supported.
- Bodies of assignments, `if`, `return` and side-effect-free expressions using
  `+`, `-`, `*`, comparisons, `and`, `or`, `not` and conditional expressions.
  Integers are mathematical integers with no other arithmetic semantics.
- At most 400 AST nodes, nesting depth 48 and 24 `if` statements per function.
  Functions with `#@` contracts and modules that could rebind `int` or `bool`
  are reported as `unknown`.

The file is parsed and never imported or executed. Each function is checked in
its own isolated harness by `leesh verify check --auto --forbid-all-axioms`, with
`--timeout` applying per function. A false canary assertion guards against vacuous
proofs. A bounded concrete search cross-checks every proof, and a contradiction
turns the verdict into `unknown`.

`--prove` checks each guard of the code as written. It gives no estimate of the
minimum number of branches a function could have.

### Apply one removal, then recheck

Each verdict assumes every other guard stays in place. Two removals that are each
safe alone can be unsafe together.

```python
def fee(amount: int) -> int:
    if amount < 0:  # A
        return 0
    if amount < 0:  # B duplicates A
        return 0
    return amount
```

`B` is `unreachable` because `A` returns first. `A` is `equivalent` because `B`
returns the same result. Deleting both changes `fee(-1)` from `0` to `-1`. Apply
one removal, rerun `--prove` and repeat. When any row is removable, the text
report ends with a warning and JSON sets `"apply_one_then_recheck": true`.

### Witnesses for a label policy

This anonymized analogue has the shape of a production function that mapped two
counts to three labels.

```python
def review_state(*, open_items: int, approvals: int) -> str:
    if open_items == 0:
        return "empty"
    if approvals == 0:
        return "waiting"
    return "ready"
```

Both guards came back `significant`. The inputs `(0, 0)`, `(1, 0)` and `(1, 1)`
gave witnesses for both deletions.

| Rewrite | Witness | Original | Rewrite |
| --- | --- | --- | --- |
| delete first guard | `(0, 0)` | `"empty"` | `"waiting"` |
| run first then-arm always | `(1, 0)` | `"waiting"` | `"empty"` |
| delete second guard | `(1, 0)` | `"waiting"` | `"ready"` |
| run second then-arm always | `(1, 1)` | `"ready"` | `"waiting"` |

Each witness is an input to judge. A witness the domain allows is a real case,
and the guard should stay, ideally named by a type or an explicit outcome. A
witness the domain forbids means the boundary accepts too much. Tighten parsing
so the input cannot be constructed, rerun `--prove` and remove the guard once it
is `implied`.

## Workflow

1. Record a baseline on the main branch with `leesh complexity --format json > complexity.json`.
2. Pick the most complex functions in the modules you are changing.
3. Run `--prove` on each file. Apply one removable rewrite as its `action` says,
   run the tests and rerun `--prove`. Treat `unknown` as no information.
4. Judge each `significant` witness as described above.
5. Compare against the baseline from step 1 and gate CI with
   `--baseline complexity.json --max-complexity N`.

## Field study

A pilot on a private production codebase. All names and code here are
illustrative stand-ins.

One scan covered 3,053 production files, 26,762 functions and 66,454
function-level syntactic branches. Ten production modules were then rewritten in
two steps, first as a verification-heavy draft and then with typed variants
replacing flag combinations.

| Ten modules | Branches | Max complexity |
| --- | --- | --- |
| Original (before the pilot) | 306 | — |
| Verification-heavy draft | 333 | 41 |
| Typed variants | 314 | 37 |

The typed pass removed 19 branches from the draft. The same modules still had 8
more branches than the original. A comparison against the draft alone would have
reported a gain that did not exist.

Part of the growth is legitimate. The original code handled several states and
error cases implicitly, and the rewrite made them explicit. Nothing here shows
that 314 is minimal.

### Phase and optional identifier become distinct states

A phase plus an optional identifier allowed four combinations. Two were invalid,
and every reader re-checked them.

```python
@dataclass(frozen=True)
class Job:
    phase: Phase  # QUEUED or PENDING
    ticket: str | None  # set once pending


def advance(job: Job) -> Job:
    if job.phase is Phase.QUEUED:
        if job.ticket is not None:
            raise ValueError("queued job has a ticket")
        return submit(job)
    if job.ticket is None:
        raise ValueError("pending job has no ticket")
    return poll(job.ticket)
```

Distinct types make the invalid combinations unconstructible, and the guards go.

```python
@dataclass(frozen=True)
class Queued: ...


@dataclass(frozen=True)
class Pending:
    ticket: str


def advance(job: Queued | Pending) -> Queued | Pending:
    match job:
        case Queued():
            return submit(job)
        case Pending(ticket=ticket):
            return poll(ticket)
```

### Missing receipt and no-op become separate cases

`None` meant both "nothing to do" and "a receipt should exist and is missing", so
one branch hid an error.

```python
def settle(receipt: Receipt | None) -> Outcome:
    if receipt is None:
        return Outcome.UNCHANGED
    ...
```

Separate cases add a variant and a branch and make the error visible to readers,
tests and the prover.

```python
@dataclass(frozen=True)
class NoChange: ...


@dataclass(frozen=True)
class MissingReceipt:
    order: OrderId


def settle(step: Receipt | NoChange | MissingReceipt) -> Outcome: ...
```
