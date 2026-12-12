from __future__ import annotations

import pytest
from conftest import ManifestError, Project
from test_verify_results import verify

CORE = "src/example/domains/orders/core.py"
PROFILE = '[workspace]\nprofile = "verified"\n'


@pytest.mark.parametrize(
    "setting",
    [
        'profile = "strict"',
        "profile = true",
        'profile = "verified"\nimmutable_signatures = false',
        'profile = "verified"\nstrict_typing = false',
    ],
)
def test_profile_config(project: Project, setting: str) -> None:
    with pytest.raises(ManifestError):
        project.manifest("[workspace]\n" + setting).lint(CORE, "")


def test_verified_pure_code_needs_no_solver(project: Project) -> None:
    project.manifest(PROFILE)
    assert (
        project.lint(
            CORE,
            """
    def total(xs: tuple[int, ...]) -> int:
        result = 0
        for item in xs:
            result += item
        return result
    """,
        )
        == []
    )
    assert not list(project.root.rglob("*.dfy.gen"))


@pytest.mark.parametrize(
    ("code", "source"),
    [
        ("LIT601", "def score() -> int:\n    values = [1]\n    return len(values)"),
        ("LIT602", "def fail() -> int:\n    raise ValueError('bad')"),
        ("LIT602", "cache = build()"),
        ("LIT603", "def value(x: int) -> int:\n    return missing(x)"),
        ("LIT603", "def work() -> int:\n    return eval('42')"),
        (
            "LIT603",
            "def load(x: int) -> int:\n    return x\n\ndef hidden() -> int:\n    return missing()",
        ),
    ],
)
def test_verified_rejects(project: Project, code: str, source: str) -> None:
    assert code not in project.lint(CORE, source)
    assert code in project.manifest(PROFILE).lint(CORE, source)


def test_boundary_can_do_io(project: Project) -> None:
    assert "LIT603" not in project.manifest(PROFILE).lint(
        "src/example/app/main.py", "def main() -> None:\n    print('ok')"
    )


def test_unknown_external_type(project: Project) -> None:
    assert "LIT603" in project.manifest(PROFILE).lint(
        CORE, "from third_party import Token\ndef echo(x: Token) -> Token:\n    return x"
    )


def test_method_cannot_evade_proof_selection(project: Project) -> None:
    assert "LIT602" in project.manifest(PROFILE).lint(
        CORE, "class Tool:\n    def run(self) -> int:\n        return missing()"
    )


def test_profile_understands_runtime(project: Project) -> None:
    project.manifest(PROFILE).write(
        {
            CORE: """
        from leesh_core import record, invariant, transition

        @record
        class Balance:
            amount: int

            @invariant
            def valid(self) -> bool:
                return self.amount >= 0

        @transition(lambda before, after: after.amount >= before.amount)
        def deposit(balance: Balance, amount: int) -> Balance:
            return Balance(balance.amount + amount)
        """
        }
    )
    assert project.findings(CORE) == []


def test_profile_requires_match_coverage_even_with_fallback_return(project: Project) -> None:

    source = """\
def outer(n: int) -> int:
    match n:
        case 0:
            return 0
    return 1
"""
    project.manifest(PROFILE)
    status, output = verify(project, source)
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("complete", [True, False])
def test_optional_enum_coverage(project: Project, complete: bool) -> None:
    project.manifest(PROFILE)
    source = """\
from enum import StrEnum

class Source(StrEnum):
    WEB = "web"
    CLI = "cli"
    API = "api"
    TASK = "task"

def outer(source: Source | None) -> int:
    match source:
        case Source.WEB:
            return 0
        case Source.CLI:
            return 1
        case Source.API | Source.TASK | None:
            return 2
    return 3
"""
    if not complete:
        source = source.replace("Source.TASK | ", "")
    status, output = verify(project, source)
    assert (status == 0) == complete and "BLOCKED" not in output, output
