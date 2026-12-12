from __future__ import annotations

import pytest
from conftest import Project
from test_verify_post_init_paths import check

PROPERTY = """
from dataclasses import dataclass

@dataclass(frozen=True)
class Field:
    choices: tuple[str, ...] | None
    size: int
    enabled: bool = True

    @property
    def names(self) -> frozenset[str]:
        return frozenset(name for pair in self.choices or () for name in (pair,))

    @property
    def active(self) -> bool:
        return self.enabled and not self.names

    def __post_init__(self) -> None:
        if not self.active:
            raise ValueError()
        assert self.size > 0

def make(n: int) -> Field:
    return Field(None, n * n + 1)
"""


@pytest.mark.parametrize("choices", ["None", "()"])
@pytest.mark.parametrize("valid", [True, False])
def test_empty_property_keeps_later_checks(project: Project, choices: str, valid: bool) -> None:
    source = PROPERTY.replace("Field(None,", f"Field({choices},")
    status, output = check(project, source if valid else source.replace("n * n + 1", "n"))
    assert (status == 0) == valid and "BLOCKED" not in output, output


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("Field(None,", 'Field(("a",),'),
        ("or ()", 'or ("a",)'),
        ("@dataclass", "property = staticmethod\n@dataclass"),
        ("@dataclass", "frozenset = list\n@dataclass"),
        ("not self.names", "self.active"),
        ("return frozenset", "assert False\n        return frozenset"),
        ("return frozenset", "return all"),
        ("@property", "@staticmethod"),
    ],
)
def test_property_near_misses(project: Project, old: str, new: str) -> None:
    status, output = check(project, PROPERTY.replace(old, new))
    assert status != 0 and "BLOCKED" in output, output


@pytest.mark.parametrize("safe", [True, False])
def test_optional_snapshot_and_guard(project: Project, safe: bool) -> None:
    source = """
from dataclasses import dataclass
from collections.abc import Mapping

@dataclass(frozen=True)
class Config:
    values: tuple[str, ...] | None
    ids: Mapping[str, str] | None
    limit: int | None

    def __post_init__(self) -> None:
        object.__setattr__(self, "values", tuple(self.values) if self.values is not None else None)
        object.__setattr__(self, "ids", frozendict(self.ids) if self.ids is not None else None)
        if self.limit is not None and self.limit < 0:
            raise ValueError()

def make(xs: tuple[str, ...] | None, ids: Mapping[str, str] | None, n: int) -> Config:
    return Config(xs, ids, n * n)
"""
    status, output = check(project, source if safe else source.replace("n * n", "n"))
    assert (status == 0) == safe and "BLOCKED" not in output, output
