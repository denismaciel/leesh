# Formal Verification (`leesh verify`) — Experimental

`leesh verify` translates pure, strictly typed Python modules annotated with zero-runtime `#@` specification comments into **Dafny 4.11** and discharges their contracts with Z3.

Because `leesh check` already keeps `core` modules pure, typed, frozen, and acyclic, `leesh verify` operates directly on normal Python source files — no custom dialect, no runtime dependencies, and no changes to executable code.

> **Experimental:** `leesh verify` is opt-in and does not affect `leesh check`. The `#@` specification DSL and supported Python subset may evolve across minor releases.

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

`setup` downloads the pinned self-contained Dafny `4.11.0` release (bundling both the .NET runtime and Z3 — no separate `.NET` or `z3` install needed), verifies its SHA-256 checksum, and caches it under `~/.cache/leesh/dafny/4.11.0/`. Alternatively, install Dafny via Nix (`pkgs.dafny`), Homebrew (`brew install dafny`), or CI (`dafny-lang/setup-dafny`).

3. **Annotate pure functions with `#@` specs:**

```python
from dataclasses import dataclass
from enum import StrEnum


class CloseRejection(StrEnum):
    ALREADY_CLOSED = "already_closed"


@dataclass(frozen=True)
class Task:
    closed: bool


#@ verify
#@ ensures task.closed ==> result.CloseRejection?
#@ ensures !task.closed ==> result.Task? && result.task.closed
def close_task(task: Task) -> Task | CloseRejection:
    if task.closed:
        return CloseRejection.ALREADY_CLOSED
    return Task(closed=True)
```

4. **Verify:**

```bash
leesh verify check
```

With no path arguments, `leesh verify check` auto-discovers every `.py` file under workspace `src/` roots (including `[[packages]]` subpackages) that contains `#@ verify`, emits `.dfy.gen` files into `.leesh-cache/verify/` by default, runs Dafny in parallel, and maps any verification errors back to Python `file:line` locations.

## Commands

| Command | Description | Requires Dafny? |
| --- | --- | --- |
| `leesh verify inspect [paths...]` | Report per-callable `READY` / `BLOCKED` / `ASSUME_PURE` status, Dafny signatures, constants, properties, and auto-axioms | No |
| `leesh verify gen [paths...] [--out DIR]` | Emit `.dfy.gen` files without invoking Dafny (defaults to `[verify].out_dir` or `verify/`) | No |
| `leesh verify check [paths...] [--out DIR] [--jobs N] [--timeout SECS] [--forbid-auto-axioms] [--dafny PATH]` | Generate `.dfy.gen` and run `dafny verify` in parallel; defaults to `.leesh-cache/verify/` when `--out` is omitted | Yes |
| `leesh verify setup [--force]` | Download, SHA-256 verify, and cache pinned self-contained Dafny `4.11.0` | No |

### Dafny binary resolution order

`leesh verify check` resolves the Dafny executable in this order:

1. `--dafny <path>` CLI flag
2. `LEESH_DAFNY` or `DAFNY_BIN` environment variable
3. `[verify].dafny` in `leesh.toml`
4. `dafny` on `PATH`
5. Managed cache from `leesh verify setup` (`~/.cache/leesh/dafny/4.11.0/`)

## `#@` Specification DSL

All annotations live in standard Python comments prefixed with `#@`. Multi-line continuations indent 2+ spaces after `#@` (or span balanced `{ ... }` braces for `#@ assert ... by { ... }` and `#@ spec` blocks).

| Directive | Placement | Purpose |
| --- | --- | --- |
| `#@ verify` | Above `def` / `@property` / `@classmethod` or top of body | Marks a callable for verification. If any `#@ verify` exists in a file, only marked callables (and their callees) are lowered; otherwise all top-level functions are lowered. |
| `#@ requires <expr>` | On a callable | Precondition in Dafny expression syntax. |
| `#@ ensures <expr>` | On a callable | Postcondition; `result` binds to the return value (`result.0`, `result.1` for tuples). On class methods and `@property`s, `self.` is rewritten to `this.`. |
| `#@ invariant <expr>` | Above or at top of `for`/`while` body | Loop invariant. |
| `#@ decreases <expr>` | On a loop or recursive function | Termination measure. |
| `#@ assert <expr>` | Inside a function/method body | Inline proof assertion (supports `assert P by { Lemma(...); }`). |
| `#@ assume_pure` | On a helper callable | Models the callable as an uninterpreted pure `{:axiom}` function (useful for leaf regex/hash/external helpers). |
| `#@ spec <decl>` | Module level | Emits a Dafny ghost helper, predicate, or lemma into the module (`predicate`/`function` automatically receive `ghost`). |
| `#@ // <text>` | Inside `#@` blocks | Spec comment. |

### Companion `.dfy` proof files

Most modules verify cleanly from inline `#@` comments alone with zero committed `.dfy` files. When a module needs extensive manual proofs, place a companion `.dfy` file at `<out_dir>/<module_rel_path>.dfy` (or `verify/<module_rel_path>.dfy` in default cache mode) that `include`s the generated `<name>.dfy.gen`. `leesh verify check` detects the companion file automatically and verifies it instead of overwriting manual proofs.

## Supported Python subset & prelude

`leesh verify` targets pure `core` Python:

- **Types:** `int`, `bool`, `str`, `float` / `Decimal` (modeled as mathematical `real`), `None`, `T | None` (`Option<T>`), `bytes` (`Bytes`), `uuid.UUID` (`UUID`), `datetime.date` (`Date`), `datetime.datetime` (`DateTime`), `datetime.timedelta` (`TimeDelta`, auto-scaled to seconds or microseconds), `datetime.time` (`Time`), `StrEnum` / `Enum` (including methods, `@classmethod`, `.value`), `@dataclass(frozen=True)` (with defaults, methods, `@property`, `@classmethod`, `ClassVar`, `dataclasses.replace`), PEP 695 `type` aliases, tagged unions (`A | B`), `tuple`, `Sequence`, `Collection`, `frozenset`/`set`, `Mapping`/`dict`/`frozendict`.
- **Control flow & expressions:** `if`/`elif`/`else`, `match`/`case` (enums, `Option<Enum>`, class patterns with guards, OR-patterns with shared bindings, `assert_never`), `isinstance` & `None` narrowing, sub-union return widening, `for` / `while` / `enumerate` / `zip`, `raise` → `Result<T, E>` monadic lowering, list/set/dict comprehensions, `any`/`all`/`sum`/`min`/`max`/`sorted`/`abs`, `dict.setdefault`/`fromkeys`/`|`/`**d`/`.items()`, `(*a, *b)` unpacking, string operations (`Lower`/`Upper`/`Casefold`, `StartsWith`/`EndsWith`/`ContainsStr`, `Strip`/`Rstrip`/`Lstrip`, `SplitFirst`).
- **Soundness guardrails:** `#@ verify` targets and callables with `#@ ensures`/`#@ requires` are **never** silently downgraded to `{:axiom}` if lowering fails. Opaque/JSON truthiness uses `PyTruthy<T>` rather than `.Some?`. Use `--forbid-auto-axioms` (or `[verify].forbid_auto_axioms = true`) to reject any auto-stubbed leaf helpers in CI.

### Known modeling caveats

- `float` and `Decimal` are modeled as exact mathematical `real` values in Dafny (IEEE-754 `NaN`/`Infinity` and finite-precision rounding drift are outside the `real` model).
- `datetime` values are modeled as integer UTC timestamps (seconds by default, or microseconds whenever a module uses `milliseconds`/`microseconds`); IANA timezone/DST transitions (`ZoneInfo`) are not modeled.

## Configuration

Configure defaults in `leesh.toml` under `[verify]` — see [Configuration reference](configuration.md#formal-verification).
