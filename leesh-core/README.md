# leesh-core

Immutable values and executable contracts for Python 3.12+. No runtime dependencies.
Install from the Leesh checkout with `uv pip install ./leesh-core`.

```python
from leesh_core import Err, Ok, PositiveInt, positive_int, ensures


@ensures(lambda result: result > 0)
def double(count: PositiveInt) -> int:
    return count.value * 2


match positive_int(3):
    case Ok(value=count):
        print(double(count))
    case Err(error=message):
        print(message)
```

Use the parsers on external scalar data. Direct construction checks the value
and raises on invalid input. Contracts run even with Python optimization enabled.
Frozen records and collections are shallow. Use immutable elements throughout.

See the Leesh repository's [verified profile guide](../docs/verified-profile.md)
for the supported proof subset and its trust assumptions.
