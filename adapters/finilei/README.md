# Verify Python calls into Finilei

Leesh can follow a literal rule import through a Python wrapper and compile the
referenced module with Finilei 0.6.0. The optional adapter reads typed bytecode
and produces a model of supported pure functions. Leesh parses that model and
checks the caller and the reachable model together in Dafny. It never evaluates
the generated Python or imports the application during verification.

## Setup

Use a trusted checkout of Finilei 0.6.0 and a Rust toolchain supporting
edition 2024. From the Leesh source root, run

```bash
mkdir -p "$HOME/.local/bin"
adapters/finilei/build.sh /path/to/finilei "$HOME/.local/bin/leesh-finilei"
export LEESH_FINILEI_ADAPTER="$HOME/.local/bin/leesh-finilei"
uv run pytest -q tests/test_verify_finilei.py
```

If the test interpreter has the Finilei 0.6.0 wheel installed, the suite
also compares Python runtime results with generated Dafny on a synthetic
module. That test executes only the local test fixture and skips when the
runtime is unavailable.

The variable must point to an absolute path. **Leesh executes this binary with
your permissions** and passes it the rule file path. Set it only for a trusted
adapter. Unset the variable to disable the integration. No private compiler
dependency is required to build the main Leesh binary.

## Example

Given a module at `policies/numbers.fini` under a Python source root

```text
pub def double(n: Int) -> Int:
    n * 2
```

the following `test_numbers.py` needs no proof annotations.

```python
import importlib


def load_rules(package: str, name: str):
    return importlib.import_module(f"{package}.{name}")


numbers = load_rules("policies", "numbers")


def test_double(n: int) -> None:
    assert numbers.double(n) == n + n
```

Run `leesh verify check --python-tests test_numbers.py --report audit.json`.
Change the right side to `n + n + 1` to see the assertion fail.

The wrapper can live in an imported module. Leesh checks the wrapper body,
parameter names and import binding. Both arguments must be string literals.
Ambiguous files, shadowed names, unsupported functions and arbitrary dynamic
loaders stay blocked. The Finilei compiler resolves the rule's own imports.

## Coverage and trust

The translator supports positional scalar parameters, pure calls, forward
branches, integer arithmetic, text operations, selected collection
operations, enum constructors and matches with positional payloads, and
multiple typed Option and Result signatures in one module. For lists of
known length, the adapter can follow exact and prefix patterns, destructure
tails and invoke statically resolved callbacks without captures. The usual
recursion and instruction limits apply. Python callers can construct Some
and Nothing for modeled payloads and narrow wrappers with isinstance. The
adapter checks both directions of enum conversion. Python-to-Finilei
conversion requires a public zero-field constructor for each source member,
all in the same enum.

The model distinguishes Finilei whitespace from Python's four extra
information separators. A missing Python enum member creates a proof
obligation that the corresponding error cannot occur.

General recursion, effectful functions, foreign calls, arbitrary closures,
struct patterns, recursive payloads, division and many native operations
remain unsupported.
Translation has depth, instruction and expression limits. To inspect supported
functions and individual refusal reasons, run the adapter on a trusted file.

```bash
"$LEESH_FINILEI_ADAPTER" policies/numbers.fini
```

The compiler, the adapter's instruction semantics and the correspondence to
the installed runtime are trusted. A successful proof does not certify those
components. Reports list `finilei_modules` and `adapter_assumption` per affected
target. Locations marked `(translated model)` refer to lines in the adapter
output. Standard Python source locations still refer to the caller.
