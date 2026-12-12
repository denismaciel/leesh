"""Refining a broad return annotation must retain all body obligations."""

from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


RULES = """\
    from enum import Enum

    class State(Enum):
        OPEN = "open"
        CLOSED = "closed"

    def opened() -> State:
        return State.OPEN

    def closed() -> State:
        return State.CLOSED

    def is_open(state: State) -> bool:
        return state == State.OPEN
"""


@pytest.mark.parametrize("valid", [True, False])
@pytest.mark.parametrize(
    "implementation",
    [
        "if active:\n    return rules.opened()\nreturn rules.closed()",
        "return State.OPEN if active else State.CLOSED",
    ],
)
def test_preserve_enum_at_caller(
    project: Project, dafny: str, valid: bool, implementation: str
) -> None:
    project.write(
        {
            "rules.py": RULES,
            "core.py": "import rules\nfrom rules import State\n"
            "\ndef stage(active: bool) -> object:\n"
            + textwrap.indent(implementation, "    ")
            + "\n\ndef check(active: bool) -> bool:\n"
            + "    result = rules.is_open(stage(active))\n"
            + f"    assert result {'==' if valid else '!='} active\n"
            + "    return result\n",
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("other", ["return None", "return 1", "pass", "return rules.opened(1)"])
def test_incompatible_or_missing_return_stays_blocked(
    project: Project, dafny: str, other: str
) -> None:
    project.write(
        {
            "rules.py": RULES,
            "core.py": f"""\
                import rules

                def stage(active: bool) -> object:
                    if active:
                        return rules.opened()
                    {other}

                def check(active: bool) -> bool:
                    return rules.is_open(stage(active))
            """,
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "BLOCKED" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_returned_constructor_guard(project: Project, dafny: str, valid: bool) -> None:
    project.write(
        {
            "core.py": f"""\
                from dataclasses import dataclass

                @dataclass(frozen=True)
                class Count:
                    n: int

                    def __post_init__(self) -> None:
                        if self.n < 0:
                            raise ValueError()

                def make(n: int) -> object:
                    return Count({"0 if n < 0 else n" if valid else "n"})

                def check(n: int) -> int:
                    value = make(n)
                    return value.n
            """,
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_match_preserves_unreachable_obligation(project: Project, dafny: str, valid: bool) -> None:
    project.write(
        {
            "rules.py": RULES,
            "core.py": f"""\
                import rules
                from dataclasses import dataclass
                from enum import Enum
                from typing import assert_never

                class Origin(Enum):
                    OPEN = "open"
                    CLOSED = "closed"

                @dataclass(frozen=True)
                class Active:
                    id: int

                @dataclass(frozen=True)
                class Archived:
                    origin: Origin

                def stage(state: Active | Archived) -> object:
                    match state:
                        case Active():
                            return rules.opened()
                        case Archived(origin=Origin.OPEN):
                            return rules.opened()
                        case Archived(origin=Origin.{"CLOSED" if valid else "OPEN"}):
                            return rules.closed()
                        case Archived():
                            raise ValueError("invalid origin")
                        case _ as impossible:
                            assert_never(impossible)

                def check(state: Active | Archived) -> bool:
                    return rules.is_open(stage(state))
            """,
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_specialized_projection(project: Project, dafny: str, valid: bool) -> None:
    project.write(
        {
            "core.py": f"""
                from dataclasses import dataclass
                from enum import Enum

                class State(Enum):
                    active = "a"
                    closed = "b"

                @dataclass(frozen=True)
                class Missing:
                    pass

                @dataclass(frozen=True)
                class Found:
                    state: State

                def payload(obj: object) -> object:
                    if isinstance(obj, Missing):
                        return None
                    if isinstance(obj, Found):
                        state: object = obj.state
                        return state
                    raise TypeError("unknown variant")

                def identity(value: object) -> object:
                    return value

                def check(item: Found | Missing, n: int) -> bool:
                    state = payload(item)
                    assert identity(n) == n
                    if isinstance(item, Found):
                        assert state {"==" if valid else "!="} item.state
                        return True
                    assert state is None
                    return False
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output
