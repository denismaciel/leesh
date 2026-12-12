"""Exact integer normalization through source-visible float converters."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CONVERTER = """\
from decimal import Decimal

def convert(raw: object) -> float:
    if isinstance(raw, (str, int, float, Decimal)):
        try:
            return float(raw)
        except OverflowError as exc:
            raise ValueError("overflow") from exc
    raise ValueError("expected number")
"""

MODEL = """\
import math
from dataclasses import dataclass
from conversions import convert

@dataclass(frozen=True)
class Range:
    kind: str
    low: float | None
    high: float | None

    def __post_init__(self) -> None:
        if self.low is not None:
            object.__setattr__(self, "low", convert(self.low))
        if self.high is not None:
            object.__setattr__(self, "high", float(self.high))
        self.validate()

    def validate(self) -> None:
        bounds = [v for v in (self.low, self.high) if v is not None]
        if not bounds:
            return
        if self.kind not in {"count", "dollars"}:
            raise ValueError("wrong kind")
        if not all(math.isfinite(x) for x in bounds):
            raise ValueError("nonfinite")
        if len(bounds) == 2 and bounds[0] > bounds[1]:
            raise ValueError("reversed")

def test_range() -> None:
    span = Range("count", 1, 3)
    assert span.low is not None
    assert span.low == 1.0
"""


def check(project: Project, source: str, converter: str = CONVERTER) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"conversions.py": converter, "test_bounds.py": source})
    result = project.run(
        "verify",
        "check",
        "--python-tests",
        "--dafny",
        dafny,
        "--forbid-all-axioms",
        "test_bounds.py",
    )
    return result.returncode, result.stdout + result.stderr


@pytest.mark.parametrize("high", ["3", "None"])
def test_checked_conversion(project: Project, high: str) -> None:
    status, output = check(project, MODEL.replace("1, 3", f"1, {high}"))
    assert status == 0 and "PASS" in output, output


def test_bad_postcondition_fails(project: Project) -> None:
    status, output = check(project, MODEL.replace("low == 1", "low == 2"))
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("1, 3", "4, 3"),
        ("1, 3", "9007199254740993, None"),
        ('Range("count"', 'Range("text"'),
        ("convert(self.low)", "convert(self.high)"),
        ("math.isfinite(x)", "math.isnan(x)"),
        ("math.isfinite(x) for x", "math.isfinite(math) for math"),
        ("import math", "import math\nmath = other"),
        ("if not all(", "all = valid\n        if not all("),
        ("return float(raw)", "return float(raw) + 1"),
        ("return float(raw)", "log(raw)\n            return float(raw)"),
        ("def convert", "@wrapper\ndef convert"),
        ("int, float", "float"),
        ("def convert", "float = custom\ndef convert"),
        ("def convert", "isinstance = custom\ndef convert"),
        ("as exc:", "as float:"),
        ("from exc", "from exc\n        finally:\n            log(raw)"),
    ],
)
def test_invalid_or_unmodeled_conversion_blocked(project: Project, change: tuple[str, str]) -> None:
    assert change[0] in MODEL + CONVERTER
    status, output = check(project, MODEL.replace(*change), CONVERTER.replace(*change))
    assert status == 1 and "BLOCKED" in output, output


@pytest.mark.parametrize("module", ["math", "decimal"])
def test_workspace_shadow_blocks_stdlib_assumptions(project: Project, module: str) -> None:
    project.write({f"{module}.py": "Decimal = str\ndef isfinite(value):\n    return False\n"})
    status, output = check(project, MODEL)
    assert status == 1 and "BLOCKED" in output and "Range.__post_init__" in output, output
