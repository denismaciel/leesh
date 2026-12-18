"""Choosing one check must preserve every existing workspace guarantee."""

import pytest
from conftest import ManifestError, Project

CORE = "src/example/domains/orders/core.py"
SERVICE = "src/example/domains/orders/service.py"
RECORD = """from dataclasses import dataclass

@dataclass(frozen=True)
class Quote:
    price: int = 0

def fee(price: int, rate: int) -> int:
    return price * rate
"""


@pytest.mark.parametrize(
    ("selection", "expected"),
    [
        ("", set()),
        ('"LIT407"', {"LIT407"}),
        ('"positional-record", "LIT407"', {"LIT407", "LIT408"}),
        ('"LIT410"', {"LIT410"}),
        ('"LIT406"', {"LIT406"}),
    ],
)
def test_independent_rules(project: Project, selection: str, expected: set[str]) -> None:
    project.manifest(f"[rules]\nenable = [{selection}]\n")
    assert set(project.lint(CORE, RECORD)) == expected


def test_selection_adds_to_groups_and_default_rules(project: Project) -> None:
    project.manifest('[workspace]\nrecord_style = true\n[rules]\nenable = ["LIT407"]\n')
    assert set(project.lint(CORE, RECORD + "\ndef missing(x): return x\n")) == {
        "LIT407",
        "LIT408",
        "LIT410",
        "LIT209",
    }


def test_unread_attribute_without_dead_code(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT515"]\n')
    assert project.lint(
        SERVICE,
        """class Store:
    def __init__(self, clock, unused):
        self._clock = clock
""",
    ) == ["LIT515"]


def test_dead_code_rule_without_unread_attributes(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT510"]\n')
    assert project.lint(
        SERVICE,
        """class Store:
    def __init__(self, clock):
        self._clock = clock
""",
    ) == ["LIT510"]


def test_individual_quality_rule_preserves_default_broad_exception_check(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT311"]\n')
    findings = project.lint(
        SERVICE,
        """from contextlib import suppress

def f(a, b):
    with suppress(Exception):
        list(zip(a, b))
    try:
        risky()
    except Exception:
        pass
""",
    )
    assert sorted(findings) == ["LIT307", "LIT311"]


@pytest.mark.parametrize(
    ("config", "error"),
    [
        ('enable = ["LIT999"]', "unknown rule"),
        ('enable = ["LIT108"]', "shape_boundaries"),
        ('enable = ["LIT603"]', "verified profile"),
        ('enable = "LIT407"', "array"),
        ('disable = ["LIT001"]', "unknown rules field"),
    ],
)
def test_invalid_rule_selection(project: Project, config: str, error: str) -> None:
    project.manifest(f"[rules]\n{config}\n")
    with pytest.raises(ManifestError, match=error):
        project.lint(CORE, RECORD)


def test_slots_preserve_cached_property_storage(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT410"]\n')
    assert (
        project.lint(
            CORE,
            """from dataclasses import dataclass
from functools import cached_property as cached

@dataclass(frozen=True)
class Quote:
    price: int

    @cached
    def total(self) -> int:
        return self.price * 2
""",
        )
        == []
    )
