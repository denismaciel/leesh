from __future__ import annotations

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
MODEL = "src/example/domains/orders/model.py"
RECORDS = """\
    from dataclasses import dataclass

    @dataclass(frozen=True)
    class Applied[T]:
        value: T

    @dataclass(frozen=True)
    class Rejected:
        reason: str

    type Decision[X] = Applied[X] | Rejected
"""


def test_generic_dataclass_specializes_fields_through_an_imported_alias(project: Project) -> None:
    project.write(
        {
            MODEL: RECORDS,
            CORE: """\
                from example.domains.orders.model import Applied, Decision

                def accept(item: int) -> Decision[int]:
                    return Applied(item)

                def repeat(item: int) -> Decision[int]:
                    return Applied(value=item)
            """,
        }
    )
    out = project.root / "gen"
    result = project.run("verify", "gen", "--out", str(out), CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    text = (out / "example/domains/orders/core.dfy.gen").read_text()
    assert "Applied(value: int)" in text
    assert "{:axiom}" not in text


@pytest.mark.parametrize(
    ("code", "reason"),
    [
        (
            "def bad() -> Decision[int]: return Applied('oops')",
            "type mismatch: expected `int`, got `string`",
        ),
        (
            "def bad(x: Applied[int], y: Applied[str]) -> int: return x.value",
            "conflicting dataclass",
        ),
        (
            "def bad(x: Applied[int], y: Applied) -> int: return x.value",
            "conflicting dataclass",
        ),
        (
            "def bad(x: Applied[int, str]) -> int: return 0",
            "expects 1 type argument(s), got 2",
        ),
    ],
)
def test_specialization_fails_closed(project: Project, code: str, reason: str) -> None:
    project.write(
        {
            MODEL: RECORDS,
            CORE: f"from example.domains.orders.model import Applied, Decision\n{code}\n",
        }
    )
    result = project.run("verify", "gen", CORE)
    assert result.returncode == 2
    assert reason in result.stderr


def test_specialization_does_not_ignore_custom_behavior(project: Project) -> None:
    project.write(
        {
            CORE: """\
                from dataclasses import dataclass

                @dataclass(frozen=True)
                class Record[T]:
                    value: T

                    def __post_init__(self) -> None:
                        raise ValueError()

                def make() -> Record[int]:
                    return Record(1)
            """,
        }
    )
    result = project.run("verify", "gen", CORE)
    assert result.returncode == 2
    assert "field-only dataclass" in result.stderr


def test_dynamic_module_is_only_blocking_when_referenced(project: Project) -> None:
    project.write(
        {
            MODEL: """\
                from importlib import import_module
                from types import ModuleType

                def load_rules(name: str) -> ModuleType:
                    return import_module(name)
            """,
            CORE: """\
                from example.domains.orders.model import load_rules
                rules = load_rules("dynamic_rules")

                def identity(value: int) -> int:
                    return value

                def dynamic(value: int) -> int:
                    return rules.evaluate(value)
            """,
        }
    )
    result = project.run("verify", "inspect", CORE)
    assert result.returncode == 0
    assert "1 READY, 1 BLOCKED" in result.stdout
    assert "unsupported stdlib type `types.ModuleType`" in result.stdout
