# Configuration

leesh reads `leesh.toml` at the workspace root. Without one it uses the
defaults: every package is a `server` with the `domains` layout. Every section
is optional, and unknown keys are errors.

A manifest that cannot be loaded is reported as `LIT003` at `leesh.toml:1`
and `leesh check` exits with status 2. Entries that load but no longer match
the workspace (stale or overlapping overrides, exceeded budgets, unused ignores,
allowances that match no module, stale baseline entries) are ordinary `LIT003`
findings.

## Workspace and packages

See the [verified profile](verified-profile.md) for the optional `profile = "verified"` setting.

```toml
[workspace]
kind = "server"            # default kind for every package
layout = "domains"         # default layout for every package
strict = false             # opt-in strict rules (LIT309 unit-test adapter imports, LIT404 record methods, LIT405, LIT406)
strict_typing = false      # LIT210–212, LIT216–217
python_quality = false     # broad suppressions under LIT307 and LIT310–314
immutable_signatures = false # LIT213–215
domain_modeling = false    # LIT407, LIT409, LIT411–413
record_style = false       # LIT408, LIT410
dead_code = false          # opt-in static analyzability & deterministic dead-code rules (LIT501-LIT515)
override_budget = 0        # files that may use [[overrides]]
dependency_override_budget = 0
effectful_types = ["example.clock.Clock"]          # extends LIT207's catalog
clock_modules = ["example.integrations.clock"]     # may read wall time (LIT201)
baseline = "leesh-baseline.json"                 # known findings; see Adoption

[[packages]]
path = "packages/sdk"      # a directory with a pyproject.toml
kind = "client"
layout = "boundary"
```

Every directory with a `pyproject.toml` is a package, found automatically;
`[[packages]]` only changes its kind or layout. A file belongs to the deepest
package that contains it. Module names come from the package's `src/`
directory.

Kinds:

- `server`: an application. Its top-level modules are server modules.
- `client`: code shipped to consumers, such as an SDK. May not import server
  modules (LIT103).
- `library`: anything else.

## Enabling individual checks

Use rule codes or names to add checks to the defaults and enabled workspace
groups. For example, to require keyword-only calls for ambiguous arguments
and dataclass fields and detect unread private attributes, use

```toml
[rules]
enable = ["LIT407", "positional-record", "LIT515"]
```

This leaves slots and the rest of the dead-code analysis optional.
`--dead-code` still enables the entire dead-code group. Selecting LIT307,
LIT309 or LIT404 also enables that rule's optional stricter checks. A group
set to false still allows individual opt-ins. Rule selection cannot turn off
existing checks. Unknown rules are manifest errors. LIT108 needs configured
shape boundaries, and LIT601–603 require the verified profile.

LIT501, LIT502 and LIT503 check each file independently. LIT513 also uses
small per-module summaries of functions returning falsy constants. LIT510,
LIT511, LIT512 and LIT514 build a workspace reachability graph. LIT514
uses this graph to recognize callbacks and interface implementations.
LIT515 uses a separate attribute analysis.

LIT218, LIT315 and LIT316 are individually opt-in. Enable LIT218 to require
narrowing instead of unchecked casts to Literal types in application code.
In tests, LIT315 detects casts that disguise a missing dependency and LIT316
detects direct allocation of workspace classes with `__new__`.

LIT219, LIT317 and LIT318 are also individually opt-in. LIT219 rejects a
catch-all that hides enum members, so a new member produces a type error at
each decision. LIT317 reports work awaited while a transaction is open, such
as an HTTP request. LIT318 replaces `model_copy(update=...)` with
`copy.replace`, whose field names and types mypy and ty can check. It needs
Python 3.13 or newer.

## Choosing stricter Python checks

The five switches below are independent. Each works with either value of
`workspace.strict`. Enable one group at a time and inspect `leesh report`
before recording a baseline.

| Workspace key | What to review |
| --- | --- |
| `strict_typing` | Blanket type suppressions, explicit aliases and locals containing `Any`, callbacks with unchecked arguments, closed union matches, and missing shell or adapter API annotations. |
| `python_quality` | Broad `contextlib.suppress`, missing exception causes, implicit zip truncation, simple return paths, import-time I/O and assertions used to validate raw inputs. |
| `domain_modeling` | Interchangeable positional arguments, ambiguous result pairs and records, string comparisons with local enums and shell flags that select behavior. |
| `immutable_signatures` | Mutable collections and string-keyed object bags in public module-level core functions. Read-only interfaces such as `Sequence` restrict what a function can do through the interface. They do not freeze the original data. |
| `record_style` | Keyword-only fields and slots on module-level core dataclasses. Review callers before changing constructors. Slots can affect serialization and inheritance. |

For example, `def transfer(source: AccountId, target: AccountId) -> Transfer`
passes a type check even when a caller swaps the arguments. With
`domain_modeling`, LIT407 asks for `def transfer(*, source: AccountId, target: AccountId) -> Transfer`.
The rule compares simple annotation names in public module-level core functions.

Leesh follows module-local alias chains and quoted annotations. It does not
expand imported alias bodies or substitute generic type parameters. LIT216
checks a leading match on a parameter whose union members are local classes.
Use explicit cases and optionally finish with `case _ as rest: assert_never(rest)`.
For more complex narrowing and inferred types, run a Python type checker as well.

## Layouts

A layout is an ordered list of globs, each mapped to a layer. The last matching
glob wins. Globs are matched against the path relative to the package root:
`*` matches within one directory, `**` matches any number of directories, and
`?` and `[...]` work as usual.

Built-in layouts: `domains`, `hexagonal`, `flat`, `boundary` (every source file
is a boundary) and `test-support` (every source file is test code). Run
`leesh classify` to see which glob matched each file.

In `domains` and `flat`, a conventional module can grow into a package of the
same name without a manifest change: `domains/orders/core/pricing.py` is core
like `domains/orders/core.py`, and `ports/`, `service/`, `model/`, `policy/`,
`event/`, `boundary/` and, in `flat`, `cli/` follow their module's layer. A file
takes its package's layer whatever its own name, so `core/ports.py` is core;
only `persistence/` reclassifies files below it. In `domains`, a top-level
`db/` package is an adapter, except `db/unit_of_work` (module or package), which
is a transaction. Fakes live next to the code they imitate: `fakes.py`,
`fake.py` and `fakes/` anywhere under the package are `test`, so only test code
may import them (LIT101). In `domains` and `projections`
the package must sit inside a domain, so a domain named `policy` or `event` is
not affected.

Every layout includes these conventional patterns, after the built-in layout's
own globs:

| Glob | Layer |
| --- | --- |
| `tests/**/*.py` | `test` |
| `conftest.py`, `tests/**/conftest.py`, `tests/**/{integration,integrations,persistence,e2e,contract,smoke,adapters,fixtures,helpers,fakes,testing}/**/*.py`, `tests/**/*_{integration,e2e}_test.py`, `tests/**/test_*_{integration,e2e}.py` | `integration_test` |
| `scripts/**/*.py`, `examples/**/*.py` | `boundary` |
| `migrations/**/*.py` | `transaction` |

and ends with `src/**/__init__.py` as `marker`, which no layout glob can
change (use an override).

Define your own layout, optionally on top of a built-in one. Its globs come
after the base layout's and the conventional patterns, so they win, and can
reclassify tests, scripts or migrations:

```toml
[workspace]
layout = "orders"

[layouts.orders]
extends = "hexagonal"
layers = [
  { glob = "src/*/clock.py", layer = "adapter" },
  { glob = "src/*/ops.py", layer = "boundary" },
]
```

Without `extends`, only the conventional patterns and the listed globs apply.
Built-in layouts cannot be redefined.

## Custom layers

A custom layer follows a built-in layer's rules but has its own name, so it can
have its own dependency, import and call policy. Layouts, overrides and every
per-layer table accept it:

```toml
# Temporal workflow code: dispatches activities like a router, replays deterministically.
[layers.workflow]
base = "router"
deterministic = true       # LIT201 bans every nondeterministic source, as in core

[layouts.app]
extends = "domains"
layers = [{ glob = "src/*/workflows/**/workflow.py", layer = "workflow" }]
```

Until the manifest names it, a custom layer takes its base layer's entry in
`[layer_dependencies]`, `[forbidden_imports]` and `[forbidden_calls]`, and
`[extend_forbidden_imports]` applies to it as to any layer. When imported, it
counts as its base layer: a layer that may import routers may import
workflows. `leesh classify` shows it as `workflow (a router)`.

## Policy

Each of these sections replaces the built-in entry for every layer it names and
leaves the other layers alone.

```toml
# Layers each layer may import. "*" removes the restriction.
[layer_dependencies]
shell = ["core", "port", "shell", "adapter"]
router = "*"

# Top-level packages each layer may not import (LIT102).
[forbidden_imports]
core = ["httpx", "requests", "sqlalchemy", "pydantic"]
router = []

# Packages added to the lists above (or to the defaults) instead of replacing
# them. "*" adds to every layer.
[extend_forbidden_imports]
"*" = ["legacy_app"]

# Functions each layer may not call (LIT306), by resolved name; a trailing ".*"
# bans a whole module. Empty by default.
[forbidden_calls]
workflow = ["time.sleep", "builtins.open"]

# Naming conventions for LIT401 and LIT402, and the bases classes may extend
# (LIT403). allowed_bases replaces the default list; extend_allowed_bases adds
# to it. A trailing ".*" allows every name in a module.
[conventions]
predicate_prefixes = ["is_", "has_", "can_"]
outcome_suffixes = ["NotFound", "Denied"]
extend_allowed_bases = ["ast.NodeVisitor", "fastapi.HTTPException"]
```

The defaults are in [`rust/src/workspace.rs`](../rust/src/workspace.rs).

Workspace modules that a layer may always import, whatever their own layer,
are declared with a reason. Omit `layers` to allow every importer; a trailing
`.*` covers a module tree. An entry matching no workspace module is a `LIT003`
finding:

```toml
[[allowed_dependencies]]
layers = ["shell", "router"]
modules = ["example.database.repositories", "example.database.errors"]
reason = "The repository facade is the persistence port until domains own ports"
```

## Domains

A module under `<package>/domains/<name>/` belongs to domain `<name>`.
`[domains]` declares which domains each one may import (LIT104):

```toml
[domains]
billing = ["orders", "customers"]
orders = ["customers"]
customers = []
```

Importing an undeclared domain is a finding, so without this table domains
cannot import each other at all. A declared dependency opens only the other
domain's core and shell modules (`core.py`, `model.py`, `service.py`, ...);
its ports, `persistence/` and boundaries stay private. Values in `shared/`
and read models in `projections/` are not domains and need no entry.

The graph is validated when the manifest loads: every domain a dependency
names needs its own entry, even with no dependencies, and a cycle such as
`billing -> orders -> billing` is a manifest error. A declared domain with no
`domains/<name>/` package is a `LIT003` finding.

## Overrides

A file that cannot move yet can be given a layer explicitly. Overrides need a
reason and an issue, may set an optional `review_by = "YYYY-MM-DD"` date
(expired dates fail with `LIT003`), must be scoped below a package area (no
`src/**/*.py`), and count against `override_budget`:

```toml
[workspace]
override_budget = 1

[[overrides]]
package = "packages/api"   # default "."
glob = "src/api/legacy.py"
layer = "shell"
reason = "Split into domains/orders after the billing migration"
issue = "API-123"
```

A known layer violation can be recorded as one exact edge while it is removed.
Dependency overrides count against `dependency_override_budget`:

```toml
[workspace]
dependency_override_budget = 1

[[dependency_overrides]]
importer = "src/example/domains/orders/core.py"
imported = "src/example/app/contracts.py"
reason = "Move the application-owned type into the orders domain"
issue = "EX-124"
```

## Adoption

Two tools let an existing codebase adopt leesh before it is clean.

`[[ignore]]` switches rules off where you have decided not to apply them yet.
Each entry names rules by code or name, optionally limited to path globs
(relative to the workspace root) and layers, and needs a reason. Optional
`review_by = "YYYY-MM-DD"` and `max_count = N` cap temporary ignores so they
cannot silently grow or live forever. `LIT001` and `LIT003` cannot be ignored,
and an entry that suppresses nothing in a full check is a `LIT003` finding:

```toml
[[ignore]]
rules = ["mocking"]
layers = ["test"]
reason = "The suite moves from unittest.mock to fakes separately"

[[ignore]]
rules = ["LIT201"]
paths = ["src/example/legacy/**"]
reason = "Legacy billing is replaced in EX-200"
```

A baseline records the findings you already have. Set `workspace.baseline`,
then run `leesh baseline` to write it: a JSON file keyed by file, rule and
message (not line), one entry per line, safe to commit. `leesh check` then
reports only findings beyond it, and a `LIT003` finding when entries no longer
match, until `leesh baseline --prune` drops them. `--prune` never adds
entries, so the baseline only shrinks; `leesh check --no-baseline` shows
everything. `leesh report` ranks the findings, new and baselined, by rule,
layer edge, target and directory; `--rule LIT101` focuses it on one rule.

## Dead code

Set `workspace.dead_code = true` (or pass `--dead-code` to `check`, `report`,
or `baseline`) to enable the `LIT5xx` static analyzability and deterministic
dead-code rules.

Production roots are discovered automatically from each package's
`pyproject.toml` (`[project.scripts]`, `[project.gui-scripts]`,
`[project.entry-points]`), top-level `__init__.py` exports for `library` and
`client` packages, `migrations/**`, `scripts/**`, `examples/**`,
`__main__.py`, executable `boundary` entry modules (`main.py`, `asgi.py`,
`wsgi.py`, `cli.py`, `worker.py`, `server.py`, `app.py`, `scheduler.py`), and
modules with `if __name__ == "__main__":`. Test roots come from pytest files
(`test_*.py`, `*_test.py`, `conftest.py`) and pytest plugins declared via
`pytest_plugins` or `-p` in `pytest.ini` / `pyproject.toml`.

Declare additional runtime entrypoints (such as ASGI apps or dynamically
loaded plugin modules) or explicit keep-list symbols in `[dead_code]`. Entries
that match no workspace module or symbol, or whose `review_by` date has passed,
are reported as `LIT003`:

```toml
[workspace]
dead_code = true

[dead_code]
entrypoints = [
  "example.app.asgi:application",
  "example.plugins.*:PLUGIN",
]

[[dead_code.keep]]
symbols = ["example.app.tasks:nightly_cleanup"]
reason = "Invoked by systemd timer outside Python"
review_by = "2027-01-01"
```

Generated modules are regenerated rather than edited, so dead-code rules
report nothing inside them and treat everything they define as a production
root (what generated code uses stays live). A module counts as generated when
its leading comments or module docstring contain `@generated`, `do not edit`,
`auto-generated`, or a line starting with `Generated by`; list other generated
files as globs relative to the workspace root:

```toml
[dead_code]
generated = ["src/example/api/client_gen/**"]
```

`leesh opportunities` skips the same generated modules, marked or listed here
when `leesh.toml` sits at its `--root`, so their repetition never ranks.

Dataclass fields of serialized or public contracts (persisted payloads,
package API records) are read outside the workspace; list those classes, or
whole modules, so their fields are never reported:

```toml
[dead_code]
serialized = ["example.documents.layout:DocumentLayout", "example.reports.*"]
```

Code is also referenced from files Leesh does not parse: templates, Makefiles,
YAML, or scripts outside the workspace root. `text_references` lists globs
(relative to the workspace root; leading `..` is allowed) of such files.
Identifiers after a `.` (`{{ report.title }}`, `obj.method(`) keep same-named
members of every class, and dotted names or `module:attr` specs
(`pkg.mod.Symbol`, `from pkg.mod import Symbol`) that name a workspace module
or symbol are production roots. The default is Jinja templates
(`**/*.j2`, `**/*.jinja`, `**/*.jinja2`); setting the key replaces it:

```toml
[dead_code]
text_references = ["**/*.j2", "Makefile", "../scripts/**/*.py", "../devenv/**/*.py"]
```

In `--format json` output, `LIT510`-`LIT512` findings in production code carry
`test_only` (true when only tests or test-support code reach the definition)
and, when known, a `reason`: the test code that reaches it (and, for a match
by attribute name on a value of unknown type, the reading code), or a dead
definition that still uses it, so dead chains can be removed top-down.
Functions with a `# @ verify` contract or named in the module's `.verify.dfy`
sidecar are still reported when unused, with the reason noting the contract.

## Persisted and API shapes

`[shape_boundaries]` enables [LIT108 `persisted-api-shape`](rules.md#lit108):
a class reachable from a persisted root (a JSON column document, a stored
payload, a replayed workflow payload) must not also be reachable from an API
root (an HTTP or MCP schema). Both lists are required.

```toml
[shape_boundaries]
persisted = [
  "src/example/db/**",                         # documents and every shape db imports
  "src/example/features/**/flows/**",          # workflow steps and their payloads
  "example.shared.drafts:DraftDocument",       # stored outside db/
]
api = ["src/example/entrypoints/schemas/**", "src/example/entrypoints/api/**"]
imports = ["src/example/db/**"]                # also seed the shapes these modules import
signatures = ["src/example/features/**/flows/**"]  # every function signature, not only decorated ones
seed_exclude = ["src/example/models/**"]       # domain values: reachable, never seeded by import
keywords = ["response_model", "input_model", "output_model", "payload", "model"]  # the default
include_enums = false                          # the default
exempt = ["example.shared.pagination:Page"]    # never reported
```

`persisted` and `api` take file globs relative to the workspace root or
`module:Class`. A root module seeds the public shape classes it defines, the
types in the signatures of its decorated module-level functions (routes,
tasks; FastAPI `Depends`/`Security` parameters excluded), the values of
`keywords` arguments and `TypeAdapter(...)` arguments. Modules matching
`signatures` seed every module-level function signature, and modules matching
`imports` seed the shape classes they import, except those defined in
`seed_exclude` files. Reachability follows field annotations and bases that
declare fields. See the rule for what counts as a shape.

## Formal verification

Configure defaults for the experimental `leesh verify` subcommands in `[verify]` (all keys are optional; CLI flags override `leesh.toml`):

```toml
[verify]
dafny = "/path/to/dafny"     # optional override (also LEESH_DAFNY / DAFNY_BIN / PATH / leesh verify setup)
out_dir = "verify"           # optional; check defaults to .leesh-cache/verify/ when omitted
jobs = 4                     # parallel Dafny workers for `leesh verify check`
timeout_seconds = 30         # forwarded to Dafny as --verification-time-limit
forbid_auto_axioms = false   # fail check if any leaf helper is auto-stubbed as {:axiom}
auto_setup = false           # automatically run `leesh verify setup` when dafny is not found
counterexamples = true       # extract Pythonic counterexamples on verification failure
```

See [Formal verification guide](verify.md) for full details.
