# Formal Verification (`leesh verify`) — Experimental

`leesh verify` translates pure, strictly typed Python modules annotated with zero-runtime `# @` (or `#@`) specification comments into **Dafny 4.11** and discharges their contracts with Z3.

Because `leesh check` already keeps `core` modules pure, typed, frozen, and acyclic, `leesh verify` operates directly on normal Python source files — no custom dialect, no runtime dependencies, and no changes to executable code.

> **Experimental:** `leesh verify` is opt-in and does not affect `leesh check`. The specification DSL and supported Python subset may evolve across minor releases.

## Quick start

1. **Inspect a module** (no Dafny installation required):

```bash
leesh verify inspect src/app/domains/orders/core.py
```

`inspect` checks every function and class method independently, printing whether each callable is `READY`, `ASSUME_PURE`, or `BLOCKED` (with exact `file:line` blockers), along with generated Dafny signatures, union constructors, module constants, dataclass properties, and time units.

2. **Install Dafny** (needed only for `leesh verify check`):

```bash
leesh verify setup
```

`setup` downloads the pinned self-contained Dafny `4.11.0` release (bundling both the .NET runtime and Z3 — no separate `.NET` or `z3` install needed), verifies its SHA-256 checksum, and caches it under `~/.cache/leesh/dafny/4.11.0/`. Alternatively, pass `--auto-setup` (or set `[verify].auto_setup = true`), or install Dafny via Nix (`pkgs.dafny`), Homebrew (`brew install dafny`), or CI (`dafny-lang/setup-dafny`).

3. **Annotate pure functions with Ruff-friendly `# @` specs:**

```python
from dataclasses import dataclass
from enum import StrEnum


class CloseRejection(StrEnum):
    ALREADY_CLOSED = "already_closed"


@dataclass(frozen=True)
class Task:
    closed: bool
    owner: str | None = None


# @ verify
# @ ensures task.closed => result.CloseRejection?
# @ ensures not task.closed => result.Task? and result.task.closed
# @ ensures not task.closed and task.owner is not None => len(task.owner) >= 0
def close_task(task: Task) -> Task | CloseRejection:
    if task.closed:
        return CloseRejection.ALREADY_CLOSED
    return Task(closed=True, owner=task.owner)
```

4. **Verify:**

```bash
leesh verify check            # all #@ / # @ verify modules in workspace
leesh verify check --changed  # only git-modified modules (and modified .verify.dfy sidecars)
leesh verify summary          # fast trust summary (verified vs skipped vs trusted axioms)
```

With no path arguments, `leesh verify check` auto-discovers every `.py` file under workspace `src/` roots (including `[[packages]]` subpackages) that contains `# @ verify` or `#@ verify`, emits `.dfy.gen` files into `.leesh-cache/verify/` by default, runs Dafny in parallel, maps verification errors back to Python `file:line` locations, and prints Pythonic counterexamples on failure.

## Commands

| Command | Description | Requires Dafny? |
| --- | --- | --- |
| `leesh verify inspect [paths...]` | Report per-callable `READY` / `BLOCKED` / `ASSUME_PURE` status, Dafny signatures, constants, properties, and auto-axioms | No |
| `leesh verify summary [paths...] [--changed [BASE]]` | Print per-module trust table: verified callables, skipped callables, sidecar `.verify.dfy`, and 3-category trusted axioms (`auto_axioms`, `# @ assume_pure`, generated axioms) | No |
| `leesh verify trust [paths...] [--write \| --check]` | Generate or verify `verify-trust.lock` to audit and lock all trusted axioms across the workspace | No |
| `leesh verify lint [paths...] [--changed [BASE]] [--strict]` | Meta-lint sidecars and specs (`VER001` orphan/stale `.verify.dfy`, `VER002` proof escapes including multiline & parenthesized vacuous contracts, `VER003` BFS-unreachable ghost helpers) | No |
| `leesh verify stub <paths...>` | Print exact lowered Dafny datatypes, constants, and callable signatures for authoring `<stem>.verify.dfy` | No |
| `leesh verify gen [paths...] [--out DIR] [--changed [BASE]]` | Emit `.dfy.gen` files without invoking Dafny (defaults to `[verify].out_dir` or `verify/`) | No |
| `leesh verify check [paths...] [--changed [BASE]] [--summary] [--analyze-proofs] [--auto-setup] [--no-counterexamples] [--out DIR] [--jobs N] [--timeout SECS] [--forbid-auto-axioms] [--forbid-all-axioms] [--dafny PATH]` | Run `VER001`/`VER002` meta-lint, generate `.dfy.gen`, and run `dafny verify` in parallel; defaults to `.leesh-cache/verify/` when `--out` is omitted | Yes |
| `leesh verify mutate [paths...] [--max-mutants N] [--fail-on-survivor]` | Run IR-level spec mutation testing to catch weak or under-constrained contracts | Yes |
| `leesh verify setup [--force]` | Download, SHA-256 verify, and cache pinned self-contained Dafny `4.11.0` | No |

### Dafny binary resolution order

`leesh verify check` resolves the Dafny executable in this order:

1. `--dafny <path>` CLI flag
2. `LEESH_DAFNY` or `DAFNY_BIN` environment variable
3. `[verify].dafny` in `leesh.toml`
4. `dafny` on `PATH`
5. Managed cache from `leesh verify setup` (`~/.cache/leesh/dafny/4.11.0/`)
6. When `--auto-setup` or `[verify].auto_setup = true` is set, automatically runs `leesh verify setup` and uses the cached binary.

## `# @` Specification DSL

All annotations live in standard Python comments prefixed with `# @` (Ruff-format-safe) or `#@`. Multi-line continuations indent 2+ spaces after `@` (or span balanced `{ ... }` braces for `assert ... by { ... }` and `spec` blocks).

| Directive | Placement | Purpose |
| --- | --- | --- |
| `# @ verify` | Above `def` / `@property` / `@classmethod` / `@staticmethod` or top of body | Marks a callable for verification (including `@staticmethod` on non-dataclass service classes). If any `verify` marker exists in a file, only marked callables (and their callees) are lowered; otherwise all top-level functions and `@classmethod`/`@staticmethod` helpers are lowered. |
| `# @ requires <expr>` | On a callable | Precondition (Pythonic DSL or raw Dafny). |
| `# @ ensures <expr>` | On a callable | Postcondition; `result` binds to the return value (`result[0]`/`result.0` for tuples). On class methods and `@property`s, `self.` is rewritten to `this.`. |
| `# @ invariant <expr>` | Above or at top of `for`/`while` body | Loop invariant. |
| `# @ decreases <expr>` | On a loop or recursive function | Termination measure. |
| `# @ assert <expr>` | Inside a function/method body | Inline proof assertion (supports `assert P by { Lemma(...); }`). |
| `# @ assume_pure` | On a helper callable | Models the callable as an uninterpreted pure `{:axiom}` function (useful for leaf regex/hash/external helpers). |
| `# @ spec <decl>` | Module level | Emits a raw Dafny ghost helper, predicate, or lemma into the module (`predicate`/`function` automatically receive `ghost`). |
| `# @ // <text>` | Inside spec blocks | Spec comment. |

### Pythonic contract syntax

Inside `requires`, `ensures`, `invariant`, `decreases`, and `assert` (before any `by { ... }` proof block), you may write either Pythonic expressions or raw Dafny — both can be mixed freely:

- Boolean & logic: `and`, `or`, `not`, `not in`, `True`, `False`, `=>` (implication), `<=>` (iff), `implies(a, b)`
- Options with flow-sensitive unwrapping: `x is None`, `x is not None`, and after `x is not None` on the left of `and` / `=>`, bare `x` or `x.field` automatically unwraps to `x.value` / `x.value.field`
- Collections & numeric casts: `len(xs)` → `|xs|`, `//` → `PyFloorDiv`, `float(n)` / `Decimal(n)` → `((n) as real)`, tuple indexing `result[0]` → `result.0`
- Quantifiers: `all(x > 0 for x in xs)`, `any(i == k for i in range(n))`

### Sidecar `<stem>.verify.dfy` proof files

Keep inline Python annotations short (just `requires` / `ensures`) and put ghost predicates, helper lemmas, or multi-line proof scripts in a sibling `<stem>.verify.dfy` file next to `<stem>.py` (e.g., `rate_limiting.verify.dfy` beside `rate_limiting.py`). `leesh verify` automatically discovers and merges `<stem>.verify.dfy` directly into the generated module, maps any diagnostics back to `<stem>.verify.dfy:<line>`, and `--changed` transitively re-verifies any dependent verified `.py` module when either a sibling `.verify.dfy` or an imported workspace `.py` module changes.

Legacy companion files at `<out_dir>/<module_rel_path>.dfy` (or `verify/<module_rel_path>.dfy` in cache mode) that `include "<name>.dfy.gen"` remain supported (and are verified with `--verify-included-files`).

### Counterexamples on failure

When verification fails, `leesh verify check` automatically re-runs Dafny with `--extract-counterexample` and prints a concise Pythonic `Counterexample (best-effort):` block showing failing inputs and changed variables at mapped `file:line` steps. Disable with `--no-counterexamples` or `[verify].counterexamples = false`.

### Verification meta-linter & sidecar stubs

`leesh verify check` automatically enforces proof-hygiene rules before invoking Dafny (also runnable standalone without Dafny via `leesh verify lint`):

- **`VER001` (error):** Orphan `.verify.dfy` sidecars without a paired `.py` file, or stale sidecars whose `.py` file has no `# @ verify` markers.
- **`VER002` (error):** Proof-bypassing escapes in `.verify.dfy` or `# @` specs (`assume`, `{:verify false}`, manual `{:axiom}`, `requires false`, `ensures true`). Suppress an intentional escape with `// leesh:allow-proof-escape: <reason>` on the same or preceding line.
- **`VER003` (warning, error with `leesh verify lint --strict`):** Ghost predicates/functions in `.verify.dfy` not reachable (via BFS) from specs or lemmas.
- **`--analyze-proofs`:** Optional flag on `leesh verify check` forwarding Dafny's contradictory-assumption (vacuity), redundant-`requires`, and dead-branch analysis.
- **`leesh verify stub <file.py>`:** Prints the exact lowered Dafny datatypes, constants, and callable signatures for copy-pasteable `.verify.dfy` authoring.
- **Trust ledger (`leesh verify trust --write / --check`):** Records every trusted axiom across three categories (`auto_axioms`, explicit `# @ assume_pure`, generated axioms) into `verify-trust.lock` and fails CI if new axioms appear without review (or pass `--forbid-all-axioms` to disallow all axioms).
- **Spec mutation testing (`leesh verify mutate`):** Mutates lowered IR expressions/conditions (`--max-mutants`, `--fail-on-survivor`) to verify that contracts actually reject buggy implementations.
- **Differential execution fuzzer (`python -m leesh.verify_diff`):** Compiles generated Dafny via `dafny translate py` and fuzzes it against real Python implementations to catch semantic modeling drift.

### Pytest runtime contract bridge (`--leesh-verify`)

Dafny proves *"if callers satisfy `# @ requires`, then `# @ ensures` holds."* To verify that real Python callers uphold `# @ requires` and that runtime Python behavior matches the Dafny model, pass `--leesh-verify` to `pytest` (opt-in; zero overhead when omitted, zero production dependency):

```bash
pytest --leesh-verify
```

During the test run, `leesh.pytest_verify` wraps `# @ verify` callables (functions, frozen/slotted dataclass methods, `@classmethod`, `@staticmethod`, `@property`, `@x.setter`) and evaluates runtime-evaluable `# @ requires` and `# @ ensures` clauses dynamically against real calls and exceptions (`Result.Ok?` / `Result.Err?`), gracefully skipping Dafny-only ghost predicates. Supports pre-call mutable argument snapshots, Dafny-renamed parameter bindings (`result_`, `py_*`), `//` floor division, module-consistent `timedelta` units, non-swallowable violation session failure, `pytest-xdist` stats aggregation, `--leesh-verify-assume-pure`, `--leesh-verify-report-skips`, `--leesh-verify-min-coverage`, and `@pytest.mark.leesh_allow_requires_violation`.

## Supported Python subset & prelude

`leesh verify` targets pure `core` Python:

- **Types:** `int`, `bool`, `str`, `float` / `Decimal` (modeled as mathematical `real`), `None`, `T | None` (`Option<T>`), `bytes` (`Bytes`), `uuid.UUID` (`UUID`, including `uuid.uuid5` and `NAMESPACE_*`), `datetime.date` (`Date`), `datetime.datetime` (`DateTime`), `datetime.timedelta` (`TimeDelta`, auto-scaled to seconds or microseconds), `datetime.time` (`Time`), `StrEnum` / `Enum` (including methods, `@classmethod`, `.value`), `@dataclass(frozen=True)` and frozen/pure Pydantic `BaseModel` / `StrictModel` (with defaults, methods, `@property`, `@classmethod`, `@staticmethod`, `ClassVar`, `dataclasses.replace`), `typing.Annotated[T, ...]`, `Literal[...]` (with automatic parameter domain preconditions), PEP 695 `type` aliases (including generic `type Alias[T] = ...`), nested/flattened tagged unions (`A | B`, preserving `Option<NamedAlias>`), `tuple`, `Sequence`, `Collection`, `frozenset`/`set`, `Mapping`/`dict`/`frozendict`.
- **Control flow & expressions:** `if`/`elif`/`else`, `match`/`case` (enums, `Option<Enum>`, class patterns with capture-variable `if` guards, guarded-arm exhaustiveness, OR-patterns with shared bindings and sub-union narrowing/coercion, `assert_never`), `isinstance` & `None` narrowing, sub-union return widening, `for` / `while` / `enumerate` / `zip` / `reversed`, `try: UUID(x) except ValueError:`, `raise` → `Result<T, E>` monadic lowering, local sequence subscript assignment (`xs[-1] = val`), list/set/dict comprehensions, `any`/`all`/`sum` (including `bool`)/`min`/`max` (with `default=None`)/`sorted` (including lexicographic tuples)/`abs`, lexicographic tuple comparisons (`UuidLt`/`StrLt`), `set(...)` (`SeqToSet`) and `set.intersection`/`.union`/`.difference`/`.update`, `dict.setdefault`/`fromkeys`/`|`/`**d`/`.items()`, `(*a, *b)` unpacking, string operations (`Lower`/`Upper`/`Casefold`, `StartsWith`/`EndsWith`/`ContainsStr`, `Strip`/`Rstrip`/`Lstrip`, `SplitFirst`, `rsplit`, `rpartition`, `removeprefix`, `removesuffix`, `isalnum`), and auto-stubbing of unverified imported pure leaf helpers.
- **Built-in arithmetic lemmas:** `PyIntFromRealOfInt`, `PyIntFromRealLeInt`, `RealMulBounds`, `IntMulMono`, and `RealDivMono` are emitted automatically for real-arithmetic modules (Z3 `4.12.1` and `4.16.0` portable; skipped if overridden in user specs).
- **Soundness guardrails:** `verify` targets and callables with `requires`/`ensures` are **never** silently downgraded to `{:axiom}` if lowering fails. Opaque/JSON truthiness uses `PyTruthy<T>` rather than `.Some?`. Use `--forbid-auto-axioms` (or `[verify].forbid_auto_axioms = true`) to reject any auto-stubbed leaf helpers in CI.

### Known modeling caveats

- `float` and `Decimal` are modeled as exact mathematical `real` values in Dafny (IEEE-754 `NaN`/`Infinity` and finite-precision rounding drift are outside the `real` model).
- `datetime` values are modeled as integer UTC timestamps (seconds by default, or microseconds whenever a module uses `milliseconds`/`microseconds`); IANA timezone/DST transitions (`ZoneInfo`) are not modeled.

## Configuration

Configure defaults in `leesh.toml` under `[verify]` — see [Configuration reference](configuration.md#formal-verification).
