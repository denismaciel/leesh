from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
MODEL = "src/example/domains/orders/model.py"
RECORD = """\
    from dataclasses import dataclass

    @dataclass(frozen=True, slots=True)
    class Candidate[T]:
        value: T

    @dataclass(frozen=True, slots=True)
    class Resolved[T]:
        source: Candidate[T]
        active: bool

        @property
        def value(self) -> T:
            return self.source.value

        @classmethod
        def make(cls, value: T) -> Resolved[T]:
            return cls(Candidate(value), True)
"""


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def verify(project: Project, dafny: str, source: str, model: str = RECORD) -> tuple[int, str]:
    project.write(
        {
            MODEL: model,
            CORE: "from example.domains.orders.model import Resolved\n" + textwrap.dedent(source),
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    return result.returncode, result.stdout + result.stderr


def test_nested_record_properties_bind_owner_types(project: Project, dafny: str) -> None:
    status, output = verify(
        project,
        dafny,
        """
        def project(n: Resolved[int], s: Resolved[str]) -> int:
            assert n.value + 1 == n.source.value + 1
            assert len(s.value) == len(s.source.value)
            return n.value + len(s.value)
        """,
    )
    assert status == 0, output
    assert "PASS" in output


def test_specialized_property_is_proved(project: Project, dafny: str) -> None:
    status, output = verify(
        project,
        dafny,
        """
        def project(n: Resolved[int]) -> int:
            assert n.value == 1
            return n.value
        """,
    )
    assert status == 1, output
    assert "assertion might not hold" in output, output


def test_classmethod_with_unique_specialization(project: Project, dafny: str) -> None:
    status, output = verify(
        project,
        dafny,
        """
        def project(n: int) -> Resolved[int]:
            result = Resolved.make(n)
            assert result.value == n
            return result
        """,
    )
    assert status == 0, output


@pytest.mark.parametrize(
    ("code", "reason"),
    [
        ("def bad(n: Resolved) -> int: return 1", "explicit type arguments"),
        (
            "def bad(n: Resolved[int], s: Resolved[str]) -> Resolved[int]: return Resolved.make(1)",
            "ambiguous class reference",
        ),
        ("def bad(n: Resolved[int] | Resolved[str]) -> int: return 1", "same runtime class"),
        ("def bad(n: Resolved[int], s: Resolved[str]) -> int: return s.value", "type mismatch"),
        ("def bad(n: Resolved[int, str]) -> int: return 1", "expects 1 type argument"),
        (
            "def bad(n: Resolved[int]) -> bool: return isinstance(n, Resolved)",
            "explicit type arguments",
        ),
    ],
)
def test_block_ambiguous_instantiations(
    project: Project, dafny: str, code: str, reason: str
) -> None:
    status, output = verify(project, dafny, code)
    assert status == 1, output
    assert "BLOCKED" in output and reason in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("@property", "@unknown"),
        ("@property", "@property\n        @classmethod"),
        ("def value(self)", "def __getattribute__(self)"),
        ("def value(self)", "def active(self)"),
        ("frozen=True", "frozen=False"),
        ("from dataclasses import dataclass", "from other import dataclass"),
        (
            "from dataclasses import dataclass",
            "from dataclasses import dataclass\n    from other import property",
        ),
        ("source: Candidate[T]", "source: Resolved[list[T]]"),
    ],
)
def test_block_unsafe_records(project: Project, dafny: str, change: tuple[str, str]) -> None:
    status, output = verify(
        project,
        dafny,
        "def bad(n: Resolved[int]) -> bool: return n.active",
        RECORD.replace(*change),
    )
    assert status == 1 and "BLOCKED" in output, output


def test_newtype_record_uses_runtime_base(project: Project, dafny: str) -> None:
    status, output = verify(
        project,
        dafny,
        """
        from typing import NewType
        FieldId = NewType("FieldId", str)

        def get_id(record: Resolved[FieldId]) -> FieldId:
            value = FieldId(record.value)
            assert len(value) == len(record.source.value)
            return value
        """,
    )
    assert status == 0, output


@pytest.mark.parametrize(
    ("declarations", "body"),
    [
        ("from typing import NewType", "return isinstance(record.value, FieldId)"),
        ("from typing import NewType", "return FieldId(5) == '5'"),
        ("from typing import NewType", "return FieldId(x='abc') == 'abc'"),
        ("from other import NewType", "return True"),
        ("from typing import NewType\nstr = int", "return True"),
        ("from typing import NewType\nNewType = other", "return True"),
    ],
)
def test_block_invalid_newtype(project: Project, dafny: str, declarations: str, body: str) -> None:
    status, output = verify(
        project,
        dafny,
        declarations
        + '\nFieldId = NewType("FieldId", str)\n'
        + f"def bad(record: Resolved[FieldId]) -> bool: {body}\n",
    )
    assert status == 1 and "BLOCKED" in output, output
