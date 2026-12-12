"""Structural recursion over finite dynamic collections."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

HELPER = """\
from collections.abc import Mapping
from dataclasses import dataclass

def freeze(value: object) -> object:
    if isinstance(value, Mapping):
        return frozendict({key: freeze(item) for key, item in value.items()})
    if isinstance(value, (list, tuple)):
        return tuple(freeze(item) for item in value)
    return value
"""

MODEL = """
@dataclass(frozen=True)
class Snapshot:
    data: Mapping[str, object] | None

    def __post_init__(self) -> None:
        object.__setattr__(self, "data", frozendict({
            k: freeze(v) for k, v in self.data.items()
        }) if self.data is not None else None)
"""


@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_mapping_and_tuple_tags(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        HELPER
        + f"""
def outer(raw: object) -> bool:
    frozen = freeze(raw)
    if isinstance(raw, Mapping):
        assert isinstance(frozen, Mapping)
        assert not isinstance(frozen, dict)
    if isinstance(raw, list):
        assert {"not " if valid else ""}isinstance(frozen, list)
    if isinstance(raw, str):
        assert isinstance(frozen, str)
    return True
""",
    )
    assert (status == 0) == valid and "BLOCKED" not in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_updated_record_contains_frozen_values(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        HELPER
        + MODEL
        + f"""
def outer(raw: object) -> Snapshot:
    data: dict[str, object] = {{"key": raw}}
    result = Snapshot(data)
    assert result.data is not None
    assert "key" in result.data
    if isinstance(raw, list):
        assert {"not " if valid else ""}isinstance(result.data["key"], list)
    return result
""",
    )
    assert (status == 0) == valid and "BLOCKED" not in output, output


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("key: freeze(item)", "key: item"),
        ("item in value.items()", "item in value.items() if key"),
        ("for item in value)", "for item in value if item)"),
        ("for item in value)", "for item in [])"),
        ("return value", "return 1"),
        ("k: freeze(v)", "v: freeze(k)"),
        ("k: freeze(v)", "k: freeze(k)"),
        ("def freeze", "tuple = list\ndef freeze"),
        ("def freeze", "isinstance = bool\ndef freeze"),
        ("def freeze", "@other\ndef freeze"),
        ("(list, tuple)", "(list, set)"),
    ],
)
def test_wrong_or_shadowed_freeze_is_blocked(project: Project, old: str, new: str) -> None:
    source = (
        HELPER
        + MODEL
        + """
def outer(data: dict[str, object]) -> Snapshot:
    return Snapshot(data)
"""
    )
    assert old in source
    status, output = verify(project, source.replace(old, new))
    assert status != 0 and "BLOCKED" in output, output
