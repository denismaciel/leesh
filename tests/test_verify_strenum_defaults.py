from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

MODE = """\
from enum import StrEnum

class Mode(StrEnum):
    SHARED = "shared"
    OWN = "own"

def text(raw: object) -> str:
    if not isinstance(raw, str):
        raise ValueError()
    return raw

"""


@pytest.mark.parametrize(("data", "expected"), [("{}", "SHARED"), ('{"mode": "own"}', "OWN")])
def test_enum_default(project: Project, data: str, expected: str) -> None:
    status, output = verify(
        project,
        MODE
        + f"""
def outer() -> Mode:
    data: dict[str, object] = {data}
    value = Mode(text(data.get("mode", Mode.SHARED)))
    assert value == Mode.{expected}
    return value
""",
    )
    assert status == 0, output


@pytest.mark.parametrize("value", ['"unknown"', "None"])
def test_invalid_input_is_not_defaulted(project: Project, value: str) -> None:
    status, output = verify(
        project,
        MODE
        + f"""
def parse(data: dict[str, object]) -> Mode:
    return Mode(text(data.get("mode", Mode.SHARED)))

def outer() -> bool:
    data: dict[str, object] = {{"mode": {value}}}
    try:
        parsed = parse(data)
    except ValueError:
        assert False
        return False
    return True
""",
    )
    assert status != 0 and "BLOCKED" not in output, output


def test_erased_identity_is_unknown(project: Project) -> None:
    status, output = verify(
        project,
        MODE
        + """
def outer() -> bool:
    data: dict[str, object] = {}
    raw = data.get("mode", Mode.SHARED)
    if isinstance(raw, str):
        assert not isinstance(raw, Mode)
    return True
""",
    )
    assert status != 0 and "BLOCKED" in output, output


def test_custom_enum_is_not_erased(project: Project) -> None:
    source = MODE.replace('    OWN = "own"', '    def __str__(self): return "other"')
    status, output = verify(
        project,
        source
        + """
def outer() -> str:
    data: dict[str, object] = {}
    return text(data.get("mode", Mode.SHARED))
""",
    )
    assert status != 0 and "BLOCKED" in output, output
