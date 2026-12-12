from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
PKG = "src/example/calculations"


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def test_qualified_values_and_reexported_functions(project: Project, dafny: str) -> None:
    project.write(
        {
            f"{PKG}/__init__.py": """\
                from .source import INCREMENT as A
                from .source import increase as bump
                """,
            f"{PKG}/source.py": """\
                INCREMENT = 3
                def increase(value: int, step: int = INCREMENT) -> int:
                    return value + step
                """,
            "src/example/other.py": "A = 5\n",
            CORE: """\
                from example import calculations as c
                import example.other as other
                def check(x: int) -> int:
                    assert c.bump(x) == x + c.A
                    assert c.bump(value=x, step=other.A) == x + 5
                    return c.A
                """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "1 passed" in result.stdout
    project.write(
        {
            f"{PKG}/source.py": """\
        INCREMENT = 3
        def increase(value: int, step: int = INCREMENT) -> int:
            return value - step
        """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 1, result.stdout
    assert "assertion might not hold" in result.stderr


def test_parameter_shadows_import(project: Project, dafny: str) -> None:
    project.write(
        {
            f"{PKG}/__init__.py": "A = 3\n",
            CORE: """\
                from dataclasses import dataclass
                from example import calculations as c
                @dataclass(frozen=True)
                class Value:
                    A: int
                def check(c: Value) -> int:
                    assert c.A == 3
                    return c.A
                """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 1, result.stdout
    assert "assertion might not hold" in result.stderr


@pytest.mark.parametrize(
    ("init", "message"),
    [
        ("from .left import A\nfrom .right import A\n", "ambiguous module binding"),
        (
            "from .left import A\nif condition:\n    from .right import A\n",
            "ambiguous module binding",
        ),
        ("from .left import *\nfrom .right import A\n", "ambiguous module binding"),
        ("from example import calculations as c\nA = c.A\n", "cyclic qualified constant"),
    ],
)
def test_ambiguous_or_cyclic_exports_are_blocked(
    project: Project, dafny: str, init: str, message: str
) -> None:
    project.write(
        {
            f"{PKG}/__init__.py": init,
            f"{PKG}/left.py": "A = 3\n",
            f"{PKG}/right.py": "A = 4\n",
            CORE: """\
                from example import calculations as c
                def check() -> int:
                    return c.A
                """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 1
    assert "BLOCKED" in result.stderr
    assert message in result.stderr


def test_package_attribute_can_hide_submodule(project: Project, dafny: str) -> None:
    project.write(
        {
            "src/example/__init__.py": "calculations = None\n",
            f"{PKG}/__init__.py": "A = 1\n",
            CORE: """\
                from example import calculations as c
                def check() -> int:
                    return c.A
                """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 1
    assert "ambiguous submodule import" in result.stderr


def test_qualified_call_checks_preconditions(project: Project, dafny: str) -> None:
    project.write(
        {
            f"{PKG}/__init__.py": """\
                #@ requires value > 0
                def check_positive(value: int) -> int:
                    return value
                """,
            CORE: """\
                import example.calculations
                def check(x: int) -> int:
                    return example.calculations.check_positive(x)
                """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 1, result.stdout
    assert "precondition" in result.stderr, result.stderr
