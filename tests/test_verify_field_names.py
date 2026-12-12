"""Static dataclass field-name projection preserves Python declaration order."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

SOURCE = """\
    from dataclasses import dataclass, fields as dataclass_fields, field
    from typing import ClassVar

    @dataclass(frozen=True, kw_only=True)
    class Record:
        title: str
        tag: ClassVar[str] = "shared"
        method: int
        cached: bool = field(init=False, default=True)

        @classmethod
        def names(cls) -> list[str]:
            return [member.name for member in dataclass_fields(cls)]

    def check() -> bool:
        names = Record.names()
        assert len(names) == 3
        assert names[0] == "title"
        assert names[1] == "method"
        assert names[2] == "cached"
        return True
"""


def verify(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"field_names.py": source})
    p = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "field_names.py"
    )
    return p.returncode, p.stdout + p.stderr


def test_classmethod_projection(project: Project) -> None:
    status, output = verify(project, SOURCE)
    assert status == 0 and "1 passed" in output, output


def test_direct_projection_rejects_wrong_order(project: Project) -> None:
    status, output = verify(
        project,
        SOURCE.replace(
            "from typing import ClassVar",
            "import dataclasses as dc\n    from typing import ClassVar",
        )
        .replace("Record.names()", "[m.name for m in dc.fields(Record)]")
        .replace('"title"', '"method"'),
    )
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("class Record:", "class Record(object):"),
        (
            "class Record:",
            "class Base:\n        key: str\n    @dataclass(frozen=True)\n    class Record(Base):",
        ),
        ("from typing import ClassVar", "from typing import ClassVar\n    dataclass_fields = 1"),
        ("@classmethod", "@staticmethod"),
        ("title: str", "__title: str"),
        ("dataclass_fields(cls)", "dataclass_fields(1)"),
        ("dataclass_fields(cls)", "dataclass_fields(cls, cls)"),
        ("dataclass_fields(cls)", "dataclass_fields(cls) if False"),
        ("def names(cls)", "def names(cls, dataclass_fields: int = 0)"),
        ("return [member.name", "cls = 1\n            return [member.name"),
        ("class Record:", "class Record:\n        count: int\n        count: int"),
        ("return [member.name", "dataclass_fields: int\n            return [member.name"),
    ],
)
def test_invalid_projection_blocked(project: Project, before: str, after: str) -> None:
    status, output = verify(project, SOURCE.replace(before, after))
    assert status != 0 and "blocked" in output.lower(), output
