# Python test domains

Run `leesh verify check --python-tests tests/test_limits.py` to prove the assertions in each top-level `test_*` function. Use `--function test_bounds` to select one test. Leesh reads the Python AST, turns supported input domains into Dafny preconditions and checks the assertions for every value in the resulting domain. It never imports or executes the test module.

```python
from hypothesis import given, strategies as st


@given(st.lists(st.integers(1, 4), min_size=1, max_size=5), st.text(min_size=2))
def test_bounds(rows: list[int], title: str) -> None:
    assert rows[0] > 0
    assert len(rows) <= 5
    assert len(title) >= 2
```

A plain test with typed parameters ranges over the full modeled types. A decorated test must have one supported decorator, an explicit annotation for every input and no fixtures, defaults, variadic arguments or keyword-only or positional-only parameters. Give all strategies by name or all by position. Import aliases are resolved statically.

## Supported Hypothesis strategies

| Strategy | Annotation and domain |
| --- | --- |
| `integers()` | `int` with optional inclusive literal endpoints, positional or named `min_value` and `max_value`. Use `None` for an open end. |
| `booleans()` | Both values of `bool`. |
| `text()` | `str` over Unicode scalar values. An optional nonempty literal alphabet restricts every character. |
| `lists(elements)` | `list[T]` where each element satisfies the strategy for `T`. |
| `just(value)` and `sampled_from(values)` | A literal integer, boolean, string or enum member, or a nonempty list or tuple of such values. `sampled_from(State)` covers every member of a local `enum.Enum` with distinct literal values. |
| `one_of(a, b)` | Union of the strategy domains for the same annotated type. A literal list or tuple of strategies also works. |
| `builds(Record, ...)` | Local `@dataclass(frozen=True)` with explicit strategies for every field. Supply positional and named arguments as for the generated constructor. Use simple fields without hooks, inheritance or defaults. |

Both `text` and `lists` support named `min_size` and `max_size`. Sizes are inclusive and nonnegative. The verifier uses mathematical integers and finite sequences. Integer literals must fit its signed magnitude range. Draw probabilities and shrinking order do not affect a proof.

### Composite draws

```python
from hypothesis import given, strategies as st


@st.composite
def intervals(draw):
    low = draw(st.integers(min_value=-3))
    high = draw(st.integers(min_value=low))
    return low, high


@given(intervals())
def test_ordered(pair: tuple[int, int]) -> None:
    assert pair[0] >= -3
    assert pair[0] <= pair[1]
```

Use a top-level composite with one draw parameter. Return each draw exactly once, directly, as a fixed tuple, or in a frozen record. A single named integer endpoint may refer to a previous integer draw. Computed expressions, filters, branches, hidden draws, nested composites and additional composite arguments are unsupported. Place imports and type declarations before the tests since composite bodies resolve globals later.

## Pytest tables

```python
import pytest


@pytest.mark.parametrize("x, y", [(1, 2), (3, 4)])
def test_linked(x: int, y: int) -> None:
    assert y == x + 1
```

The two cases above permit the pairs `(1, 2)` and `(3, 4)` only. Leesh preserves the relationship between columns. Use literal parameter names and a nonempty list or tuple of literal rows with the same scalar types as `just`. For one parameter, use `@pytest.mark.parametrize("n", [-1, 2])`. Indirect parameters, marks, dynamic cases and stacked decorators are unsupported.

## Scope and diagnostics

Leesh assumes imports resolve as written and the program does not monkey-patch its dependencies. Use direct imports, simple declarations and ordinary functions. Wildcard imports, ambiguous bindings and executable module statements can block domain inference. Empty domains, mismatched annotations and unsupported strategies produce a blocked result.

For a failed assertion with complete concrete `int` or `bool` inputs, Leesh can print a candidate call. A Hypothesis candidate calls `.hypothesis.inner_test(...)` to bypass generation. A pytest candidate calls the test directly. Check the candidate in the original Python environment before keeping it as a regression test.
