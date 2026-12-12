from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
MODEL = """\
    from collections.abc import Sequence
    from dataclasses import dataclass
    from enum import StrEnum

    class Mode(StrEnum):
        SIMPLE = "simple"
        CUSTOM = "custom"

    @dataclass(frozen=True)
    class Column:
        size: int
        kind: str = "text"
        tags: Sequence[str] | None = None
        mode: Mode = Mode.SIMPLE
        minimum: int | None = None
        maximum: int | None = None

        def __post_init__(self) -> None:
            object.__setattr__(self, "tags", tuple(self.tags) if self.tags is not None else None)
            self._validate()
            self._bounds()
            self._check_size()

        def _validate(self) -> None:
            if self.mode is Mode.CUSTOM:
                self.custom()
            if self.kind == "text":
                if self.tags is not None and not self.valid_tags():
                    raise ValueError("invalid tags")
            else:
                self.custom()

        def _bounds(self) -> None:
            present = [v for v in (self.minimum, self.maximum) if v is not None]
            if not present:
                return
            self.custom()

        def _check_size(self) -> None:
            assert self.size >= 0

    def make(x: int) -> Column:
        return Column(x * x)
"""


def check(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({CORE: source})
    result = project.run(
        "verify",
        "check",
        "--auto",
        "--function",
        "make",
        "--out",
        str(project.root / "out"),
        "--dafny",
        dafny,
        CORE,
    )
    return result.returncode, result.stdout + result.stderr


def test_specialized_path_checks_record_and_reachable_guard(project: Project) -> None:
    status, output = check(project, MODEL)
    assert status == 0 and "PASS" in output, output
    code = next((project.root / "out").rglob("make.dfy.gen")).read_text()
    assert ".mode == Mode.CUSTOM" in code
    assert ".tags.Some?" in code
    assert ".minimum.None?" in code
    assert ".size >= 0" in code


def test_specialization_does_not_skip_later_assertions(project: Project) -> None:
    status, output = check(project, MODEL.replace("Column(x * x)", "Column(x)"))
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("Column(x * x)", "Column(x * x, mode=Mode.CUSTOM)"),
        ("Column(x * x)", 'Column(x * x, kind="number")'),
        ("Column(x * x)", "Column(x * x, minimum=0)"),
        ("Column(x * x)", 'Column(x * x, tags=["tag"])'),
        ("Column(x * x)", 'Column(x * x, kind="a" if x else "b")'),
        ("else None)", "else ())"),
        ("self.custom()", "yield 1"),
        ("self.custom()", "Mode = other"),
        ("self._check_size()", "self.__post_init__()"),
        ("assert self.size >= 0", "self._check_size()"),
        ("assert self.size >= 0", "unknown(self)"),
        ('CUSTOM = "custom"', 'CUSTOM = "simple"'),
        ("def _check_size", "@property\n        def _check_size"),
        ("if not present:", "if present:"),
    ],
)
def test_specialization_refuses_unsafe_or_dynamic_paths(
    project: Project, change: tuple[str, str]
) -> None:
    status, output = check(project, MODEL.replace(*change))
    assert status == 1 and "BLOCKED" in output, output
