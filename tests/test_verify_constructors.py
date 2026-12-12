from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
MODEL = "src/example/domains/orders/model.py"
RECORD = """\
    from dataclasses import dataclass

    @dataclass(frozen=True)
    class Amount:
        value: int

        def __post_init__(self) -> None:
            if self.value < 0:
                raise ValueError("negative amount")
"""


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


@pytest.mark.parametrize(
    ("expr", "valid"),
    [
        ("Amount(value=x * x)", True),
        ("Amount(x)", False),
        ("replace(Amount(0), value=x)", False),
        ("replace(Amount(0), value=x * x)", True),
        ("replace(Amount(-1), value=0)", False),
    ],
)
def test_auto_proves_guards_at_each_construction(
    project: Project, dafny: str, expr: str, valid: bool
) -> None:
    project.write(
        {
            MODEL: RECORD,
            CORE: f"""\
                from dataclasses import replace
                from example.domains.orders.model import Amount

                def make(x: int) -> Amount:
                    return {expr}
            """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0, output
        assert "PASS" in output
    else:
        assert result.returncode == 1, output
        assert "assertion might not hold" in output, output


def test_python_test_proves_constructor_before_test_assertion(project: Project, dafny: str) -> None:
    project.write(
        {
            MODEL: RECORD,
            CORE: """\
                from example.domains.orders.model import Amount

                def test_identity(x: int) -> None:
                    amount = Amount(x)
                    assert amount.value == x
            """,
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1, output
    assert "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "hook",
    [
        "def __post_init__(self): pass",
        "def __init__(self, value: int): pass",
        "__post_init__ = validate",
        "def __post_init__(self):\n            if not valid(self.value): raise ValueError()",
    ],
)
def test_unsupported_construction_is_blocked(project: Project, dafny: str, hook: str) -> None:
    project.write(
        {
            MODEL: RECORD.split("def __post_init__")[0] + hook,
            CORE: """\
                from example.domains.orders.model import Amount

                def make() -> Amount:
                    return Amount(0)
            """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1, output
    assert "BLOCKED" in output and "unsupported Python dataclass construction" in output, output


def test_contract_mode_keeps_existing_constructor_translation(project: Project) -> None:
    project.write(
        {
            MODEL: RECORD,
            CORE: """\
                from example.domains.orders.model import Amount

                #@ verify
                def make(x: int) -> Amount:
                    return Amount(x)
            """,
        }
    )
    out = project.root / "gen"
    result = project.run("verify", "gen", "--out", str(out), CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    text = (out / "example/domains/orders/core.dfy.gen").read_text()
    assert "Amount(x)" in text and "post_init_value" not in text


@pytest.mark.parametrize(
    ("expr", "valid"),
    [("1", True), ("0", False), ("11", False)],
)
def test_inferred_integer_guard_and_assertion(
    project: Project, dafny: str, expr: str, valid: bool
) -> None:
    project.write(
        {
            MODEL: """\
                from dataclasses import dataclass

                @dataclass(frozen=True)
                class Amount:
                    value: int
                    limit: int

                    def __post_init__(self) -> None:
                        if self.value <= 0:
                            raise ValueError()
                        assert -1 <= self.value <= self.limit
            """,
            CORE: f"""\
                from example.domains.orders.model import Amount

                def check() -> None:
                    assert isinstance(Amount({expr}, 10), Amount)
            """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("expr", "valid"),
    [
        ('Span(1, 4, "abc")', True),
        ('Span(-1, 2, "abc")', False),
        ('Span(1, 1, "")', False),
        ('Span(1, 5, "abc")', False),
        ('replace(Span(1, 4, "abc"), quote="a")', False),
        ("Proposal((1, 2))", True),
        ("Proposal(())", False),
    ],
)
def test_inferred_span_and_proposal_guards(
    project: Project, dafny: str, expr: str, valid: bool
) -> None:
    cls = "Proposal" if expr.startswith("Proposal") else "Span"
    project.write(
        {
            MODEL: """\
                from dataclasses import dataclass

                @dataclass(frozen=True)
                class Span:
                    start: int
                    end: int
                    quote: str

                    def __post_init__(self) -> None:
                        if self.start < 0 or self.end <= 0 or not self.quote:
                            raise ValueError("Invalid span")
                        if self.end - self.start != len(self.quote):
                            raise ValueError("Wrong length")

                @dataclass(frozen=True)
                class Proposal:
                    changes: tuple[int, ...]

                    def __post_init__(self) -> None:
                        if not self.changes:
                            raise ValueError("Empty")
            """,
            CORE: f"""\
                from dataclasses import replace
                from example.domains.orders.model import Proposal, Span

                def check() -> None:
                    assert isinstance({expr}, {cls})
            """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("binding", ["def len(text: str) -> int: return 0", "from other import *"])
def test_shadowed_len_in_guard_is_blocked(project: Project, dafny: str, binding: str) -> None:
    project.write(
        {
            CORE: f"""\
                from dataclasses import dataclass

                {binding}

                @dataclass(frozen=True)
                class Label:
                    text: str

                    def __post_init__(self) -> None:
                        if len(self.text) == 0:
                            raise ValueError("Empty")

                def make() -> Label:
                    return Label("abc")
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "unrecognized __post_init__ guard" in output, output
