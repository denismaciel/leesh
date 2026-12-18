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


@pytest.mark.parametrize("rule", ["LIT501", "LIT502", "LIT503", "LIT513"])
def test_local_dead_code_rules_run_independently(project: Project, rule: str) -> None:
    project.manifest(f'[rules]\nenable = ["{rule}"]\n')
    assert project.lint(
        SERVICE,
        """__all__ = list()

def run(repo, name):
    repo.save()
    return getattr(repo, name)
    print("unreachable")
""",
    ) == [rule]


def test_unused_parameters_keep_cross_file_callback_exemptions(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT514", "LIT513"]\n')
    project.write(
        {
            "src/example/app/main.py": (
                "from example.domains.orders.service import direct, callback\n"
                "direct(1)\n"
                "cb = callback\n"
                "cb(1)\n"
            ),
            SERVICE: (
                "def direct(forgotten: int) -> int:\n    return 1\n    return 2\n"
                "def callback(required: int) -> int:\n    return 1\n"
                "def dead(unused: int) -> int:\n    return 1\n"
            ),
        }
    )
    assert project.codes(SERVICE) == ["LIT514", "LIT513"]


def test_contract_escape_checks_are_individually_opt_in(project: Project) -> None:
    project.write(
        {
            CORE: """
from typing import Literal
Region = Literal["us","eu"]
class Client: pass
""",
            SERVICE: """
from typing import cast as narrow, Literal
from example.domains.orders.core import Region as Market

def read(value: str):
    return narrow("Market", value), narrow(Literal["us"],value), narrow(str,value)
""",
            "tests/test_orders.py": """
from typing import Any, cast
from example.domains.orders.core import Client
class Value:
    def __new__(cls):
        return object.__new__(cls)

def test_factory():
    cast("Any", None)
    cast(Client,None)
    cast(Client | None,None)
    cast(Any,Client())
    Client.__new__(Client)
    object.__new__(Client)
    object.__new__(object)
""",
        }
    )
    path = "tests/test_orders.py"
    assert project.codes(path) == []
    assert project.codes(SERVICE) == []
    for code, expected in (("LIT315", ["Any", "Client"]), ("LIT316", ["Client", "Client"])):
        project.manifest(f'[rules]\nenable = ["{code}"]\n')
        assert [f.target for f in project.findings(path)] == expected
        assert project.codes(SERVICE) == []
    project.manifest('[rules]\nenable = ["LIT218"]\n')
    assert [f.target for f in project.findings(SERVICE)] == ["Region", "Literal"]
    assert project.codes(path) == []
