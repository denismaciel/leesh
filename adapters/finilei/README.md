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
uv run pytest -q tests/test_verify_finilei{,_structs,_lists,_text,_parse_int}.py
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

## Decimal integers

`std.text.parse_int` accepts an optional leading minus and one or more
ASCII digits. Invalid input returns `Nothing`. The adapter generates a
recursive fold over shorter prefixes, with arbitrary precision and a
separate sign step. Dafny checks termination and indexing. Integer
remainder accepts a positive literal divisor.

## Structs and lists

The adapter models supported structs as frozen records. Two struct declarations
remain distinct even when their fields match. Python callers can construct
public structs using positional or named fields. Finilei field reads and
record updates preserve declaration order. An update creates a new record
and leaves the original unchanged. Opaque, generic and recursive structs
remain unsupported.

For a Finilei `List[T]` parameter, the Python runtime accepts a list or tuple
of compatible elements. A Finilei function returns a Python **tuple**, including
for list fields in returned records. For example, given the following rule

```text
pub def push(xs: List[Int], n: Int) -> List[Int]:
    append(xs, n)
```

a Python test can check `assert rules.push([1], 2) == (1, 2)`. Direct Python
construction of structs or enum variants with list fields remains blocked
because those constructors store the original argument without converting it
to a tuple.

List element types can be `Int`, `String`, `Bool` or supported named types.
The adapter handles `length`, `append`, `concat`, `map`, `filter` and the bundled
`std.list.any` and `std.list.all`. Callbacks must be statically resolved and
pure. They may capture values the adapter can translate.

List patterns can check an exact length or match a prefix and bind the tail.
The adapter checks whether exact lengths and a prefix pattern together cover
every possible length. For integer lists, `get` with `std.option.unwrap_or`
uses the fallback for negative and out-of-range indices. A match on the
lookup result requires a known integer list and a constant index.
The adapter unrolls folds over known elements. For dynamic lists it recognizes
boolean folds starting at `False` with `acc or predicate(item)` or at `True`
with `acc and predicate(item)`. The predicate cannot depend on the accumulator.

For `fold(chars(text), initial, step)` the adapter can also model a pure,
monomorphic step with no captures. It generates a recursive function on
strictly shorter text prefixes. Dafny checks termination and index bounds.
Other dynamic folds stay blocked.

Text operations include `starts_with`, `substring`, `split` and straight-line
`split_once` calls. An empty separator produces a single element for `split`
and `Nothing` for `split_once`. Substring indices clamp to the text bounds.

For `std.int.pow(2, exponent)`, Finilei 0.6.0 checks the estimated size before
computing the power. The adapter returns `Some(2 ** exponent)` for exponents
from 0 through 6806 and `Nothing` outside that range. Other bases stay blocked.

## Coverage and trust

The translator also supports positional scalar parameters, pure calls,
forward branches, integer arithmetic, text operations, enum constructors
and matches with positional payloads, and multiple typed Option and Result
signatures in one module. Finilei matches can unpack typed `Ok` and `Err`
payloads, including records. Branches returning different tags stay separate
until the consumer can inspect the tag within the original branch guards.
Python callers can construct Some and Nothing for
modeled payloads and narrow wrappers with isinstance. The adapter checks both
directions of enum conversion. Python-to-Finilei conversion requires a public
zero-field constructor for each source member, all in the same enum.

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
