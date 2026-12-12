"""Checked post-init freezes with unique strings and per-key sequences."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

MODEL = """\
from collections.abc import Mapping, Sequence
from dataclasses import dataclass

@dataclass(frozen=True, kw_only=True)
class Catalog:
    keys: Sequence[str] = ()
    members: Mapping[str, Sequence[str]] = frozendict()

    def __post_init__(self) -> None:
        if len(self.keys) != len(set(self.keys)):
            raise ValueError("keys must be unique")
        allowed = set(self.keys)
        result: dict[str, tuple[str, ...]] = {}
        for label, group in self.members.items():
            if label not in allowed:
                raise ValueError(f"unknown key {label!r}")
            row = tuple(group)
            if len(row) != len(set(row)):
                raise ValueError(f"duplicate member of {label!r}")
            result[label] = row
        object.__setattr__(self, "keys", tuple(self.keys))
        object.__setattr__(self, "members", frozendict(result))
"""

CLIENT = """\
def test_constructor() -> None:
    data = Catalog(keys=["b", "a"], members={"a": ["x", "y"], "b": ["x"]})
    assert data.keys[0] == "b"
    assert data.members["a"][1] == "y"
    assert len(data.members["b"]) == 1
    assert len(Catalog().members) == 0
"""


def check(project: Project, source: str = CLIENT, model: str = MODEL) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {"catalog.py": model, "test_catalog.py": "from catalog import Catalog\n\n" + source}
    )
    p = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_catalog.py",
    )
    return p.returncode, p.stdout + p.stderr


def test_freeze_preserves_order_and_values(project: Project) -> None:
    status, output = check(project)
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    "arguments",
    [
        'keys=["a", "a"]',
        'keys=["a"], members={"b": []}',
        'keys=["a"], members={"a": ["x", "x"]}',
    ],
)
def test_invalid_constructor_fails_even_without_field_read(
    project: Project, arguments: str
) -> None:
    source = f"def test_invalid() -> None:\n    data = Catalog({arguments})\n    assert True\n"
    status, output = check(project, source)
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("len(set(self.keys))", "len(set(self.members))"),
        ("allowed = set(self.keys)", "allowed = set(self.members)"),
        ("label not in allowed", "label in allowed"),
        ("row = tuple(group)", "row = tuple(self.keys)"),
        ("len(set(row))", "len(set(group))"),
        ("result[label] = row", 'result["constant"] = row'),
        ("result[label] = row", "result[label] = row\n            extra_check(label)"),
        ("result[label] = row", "result[label] = row\n        else:\n            extra_check()"),
        ("tuple(self.keys)", "tuple(self.members)"),
        ("frozendict(result)", "frozendict(self.members)"),
        ("group in self", "allowed in self"),
        ("{label!r}", "{lookup(label)!r}"),
        ("= {}", '= {"k": ()}'),
        ("row = tuple(group)", "tuple = tuple(group)"),
        ("@dataclass", "set = custom\n@dataclass"),
        ("@dataclass", "frozendict = custom\n@dataclass"),
        ("Sequence[str]", "list[str]"),
    ],
)
def test_near_misses_blocked(project: Project, before: str, after: str) -> None:
    assert before in MODEL
    status, output = check(project, model=MODEL.replace(before, after))
    assert status == 1 and "BLOCKED" in output, output


def test_tuple_children_cannot_equal_lists(project: Project) -> None:
    source = """\
def test_invalid() -> None:
    data = Catalog(keys=["a"], members={"a": ["x"]})
    assert data.members == {"a": ["x"]}
"""
    status, output = check(project, source)
    assert status == 1 and "mapping equality requires known Python sequence classes" in output, (
        output
    )
