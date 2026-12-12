"""Generate the Unicode 16 tables embedded in Python proofs with CPython 3.14."""

from __future__ import annotations

import sys
import unicodedata
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Literal

OUT = Path(__file__).resolve().parents[1] / "rust/src/verify/unicode"


def scalars() -> Iterator[str]:
    for n in range(0x110000):
        if not 0xD800 <= n <= 0xDFFF:
            yield chr(n)


def mapping(transform: Callable[[str], str]) -> Iterator[str]:
    for c in scalars():
        result = transform(c)
        if c != result:
            if not 1 <= len(result) <= 3 or "\0" in result:
                raise ValueError(f"unrepresentable case mapping for {c!r}")
            yield c + result.ljust(3, "\0")


def sigma_context(c: str) -> int:
    # Ask CPython whether c supplies a preceding cased letter or is ignored
    # when scanning backwards from a potential final sigma.
    if (c + "Σ").lower().endswith("ς"):
        return 1
    if ("A" + c + "Σ").lower().endswith("ς"):
        return 2
    return 0


def ranges(classify: Callable[[str], int]) -> Iterator[str]:
    start = end = value = 0
    for c in scalars():
        code = ord(c)
        current = int(classify(c))
        if current != value or code != end + 1:
            if value:
                yield chr(start) + chr(end) + chr(value)
            start, value = code, current
        end = code
    if value:
        yield chr(start) + chr(end) + chr(value)


def write(name: str, rows: Iterator[str]) -> None:
    data = "".join(" ".join(f"{ord(c):x}" for c in row) + "\n" for row in rows)
    (OUT / f"{name}.txt").write_text(data, encoding="ascii")


def decompositions(form: Literal["NFD", "NFKD"]) -> Iterator[str]:
    # The first scalar counts index records. Offsets are relative to the payload.
    records: list[str] = []
    payload: list[str] = []
    offset = 0
    for c in scalars():
        if 0xAC00 <= ord(c) <= 0xD7A3:
            continue  # Hangul is algorithmic.
        expansion = unicodedata.normalize(form, c)
        if c != expansion:
            records.append(c + chr(offset) + chr(len(expansion)))
            payload.append(expansion)
            offset += len(expansion)
    if max(offset, len(records)) >= 0xD800:
        raise ValueError("decomposition index exceeds scalar storage")
    yield chr(len(records))
    yield from records
    yield from payload


def compositions() -> Iterator[str]:
    # Direct pairs preserve intermediate starters. The round trip removes
    # composition exclusions, including non-starter decompositions.
    for c in scalars():
        if 0xAC00 <= ord(c) <= 0xD7A3:
            continue
        parts = unicodedata.decomposition(c).split()
        if len(parts) == 2 and not parts[0].startswith("<"):
            pair = "".join(chr(int(part, 16)) for part in parts)
            if unicodedata.normalize("NFC", pair) == c:
                yield pair + c


def main() -> None:
    if sys.implementation.name != "cpython" or unicodedata.unidata_version != "16.0.0":
        raise RuntimeError("Run with CPython 3.14 and Unicode 16.0.0")
    for transform in (str.lower, str.upper, str.casefold):
        write(transform.__name__, mapping(transform))
    for predicate in (str.isalnum, str.isdigit, str.isalpha, str.isdecimal, str.isnumeric):
        write(predicate.__name__, ranges(predicate))
    write("combining", ranges(unicodedata.combining))
    write("canonical", decompositions("NFD"))
    write("compatibility", decompositions("NFKD"))
    write("composition", iter(sorted(compositions())))
    write("sigma", ranges(sigma_context))


if __name__ == "__main__":
    main()
