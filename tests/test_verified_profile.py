from __future__ import annotations

import pytest
from conftest import ManifestError, Project

CORE = "src/example/domains/orders/core.py"
PROFILE = '[workspace]\nprofile = "verified"\n'


@pytest.mark.parametrize(
    "setting",
    [
        'profile = "strict"',
        "profile = true",
        'profile = "verified"\nstrict = false',
        'profile = "verified"\nstrict_typing = false',
    ],
)
def test_profile_config(project: Project, setting: str) -> None:
    with pytest.raises(ManifestError):
        project.manifest("[workspace]\n" + setting).lint(CORE, "")


def test_verified_pure_code_needs_no_solver(
    project: Project, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("LEESH_DAFNY", "/unavailable")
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
