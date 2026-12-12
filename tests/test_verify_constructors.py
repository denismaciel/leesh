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


@pytest.mark.parametrize(
    ("expr", "expected", "valid"),
    [
        ('Label(" a ")', "a", True),
        ('Label(" a ")', " a ", False),
        ('Label(" ")', "", False),
        ('Label("  a ")', "a", False),
        ('Label(" ab")', "ab", False),
        ('replace(Label("a"), text=" b")', "b", True),
        ('replace(Label("a"), text=" ")', "", False),
        ('Label("a", "ab")', "a", False),
    ],
)
def test_normalization_keeps_guard_order(
    project: Project, dafny: str, expr: str, expected: str, valid: bool
) -> None:
    project.write(
        {
            MODEL: """\
                from dataclasses import dataclass

                @dataclass(frozen=True)
                class Label:
                    text: str
                    description: str | None = None

                    def __post_init__(self) -> None:
                        if not self.text.strip() or len(self.text) > 3:
                            raise ValueError("invalid input")
                        object.__setattr__(self, "text", self.text.strip())
                        if len(self.text) > 1 or len(self.description or "") > 1:
                            raise ValueError("invalid output")
            """,
            CORE: f"""\
                from dataclasses import replace
                from example.domains.orders.model import Label

                def check() -> None:
                    label = {expr}
                    assert label.text == {expected!r}
            """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


FROZEN = """\
    from collections.abc import Mapping
    from dataclasses import dataclass

    _LIMIT = 2

    @dataclass(frozen=True)
    class Snapshot:
        values: tuple[int, ...]
        labels: frozenset[int]
        ids: Mapping[str, int]

        def __post_init__(self) -> None:
            object.__setattr__(self, "values", tuple(self.values))
            object.__setattr__(self, "labels", frozenset(self.labels))
            object.__setattr__(self, "ids", frozendict(self.ids))
            if len(self.values) > _LIMIT:
                raise ValueError("too long")
"""


def check_snapshot(
    project: Project, dafny: str, statement: str, model: str = FROZEN
) -> tuple[int, str]:
    project.write(
        {
            MODEL: model,
            CORE: f"""\
                from example.domains.orders.model import Snapshot

                def check() -> None:
                    snap = Snapshot((1, 2), frozenset([1]), {{"a": 1}})
                    {statement}
            """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    return result.returncode, result.stdout + result.stderr


def test_freezing_preserves_collection_values(project: Project, dafny: str) -> None:
    status, output = check_snapshot(
        project, dafny, 'assert snap.values[1] == 2 and 1 in snap.labels and snap.ids["a"] == 1'
    )
    assert status == 0 and "PASS" in output, output
    status, output = check_snapshot(
        project, dafny, "assert len(snap.values) == 2", FROZEN.replace("_LIMIT = 2", "_LIMIT = 1")
    )
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("tuple(self.values)", "tuple(self.labels)"),
        ("tuple(self.values)", "sorted(self.values)"),
        ("tuple[int, ...]", "list[int]"),
        ("_LIMIT = 2", "object = other"),
        ("_LIMIT = 2", "frozendict = other"),
        ("_LIMIT = 2", "_LIMIT = 2\n    _LIMIT = 3"),
        ('"values", tuple', '"labels", tuple'),
        ('"ids", frozendict(self.ids)', '"ids", frozendict()'),
    ],
)
def test_block_unmodeled_hooks(project: Project, dafny: str, change: tuple[str, str]) -> None:
    status, output = check_snapshot(project, dafny, "assert True", FROZEN.replace(*change))
    assert status == 1 and "BLOCKED" in output, output
    assert "Snapshot.__post_init__" in output and "model.py:" in output, output


@pytest.mark.parametrize(
    "statement",
    [
        "alias = snap.ids; alias['x'] = 1",
        "alias = snap.ids; alias.setdefault('x', 1)",
        "alias = snap.labels; alias.add(9)",
        "alias = snap.labels; alias.update([9])",
        "alias = snap.values; alias[1] = 9",
    ],
)
def test_block_mutation_of_frozen_aliases(project: Project, dafny: str, statement: str) -> None:
    status, output = check_snapshot(project, dafny, statement)
    assert status == 1 and "BLOCKED" in output and "borrowed" in output, output


@pytest.mark.parametrize(
    ("expr", "valid"),
    [
        ('Block("address", "suite")', True),
        ('Block("address", None)', False),
        ('Block("card", "suite")', False),
        ('Block("card", None)', True),
    ],
)
def test_check_optional_presence(project: Project, dafny: str, expr: str, valid: bool) -> None:
    project.write(
        {
            CORE: f"""\
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Block:
            kind: str
            part: str | None

            def __post_init__(self) -> None:
                if (self.kind == "address") != (self.part is not None):
                    raise ValueError("missing address part")

        def check() -> Block:
            return {expr}
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


def test_local_collection_writes_stay_supported(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
        def copy(xs: list[int]) -> int:
            counts: dict[int, int] = {}
            seen: set[int] = set()
            for item in xs:
                counts[item] = counts.get(item, 0) + 1
                if item not in seen:
                    seen.add(item)
            return len(counts) + len(seen)
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.parametrize(
    "body",
    [
        "seen = {1}; other = seen; seen.add(2)",
        "seen = {1}; other = seen; seen -= {1}",
        "counts = {1: 2}; other = counts; counts[1] = 3",
        "counts = {1: 2}; other = counts; counts.setdefault(2, 3)",
    ],
)
def test_block_observable_local_collection_mutations(
    project: Project, dafny: str, body: str
) -> None:
    project.write({CORE: f"def check() -> None:\n    {body}\n"})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "possible alias" in output, output


@pytest.mark.parametrize(
    "expr",
    [
        "snap.labels is labels",
        "snap.ids is not ids",
        "snap is snap",
        "snap.values is items",
        "text is not text.strip()",
    ],
)
def test_block_identity_of_value_objects(project: Project, dafny: str, expr: str) -> None:
    project.write(
        {
            MODEL: FROZEN,
            CORE: f"""\
            from example.domains.orders.model import Snapshot

            def check(text: str) -> bool:
                items = (1, 2)
                labels = frozenset([1])
                ids = {{"a": 1}}
                snap = Snapshot(items, labels, ids)
                return {expr}
        """,
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "Python object identity" in output, output


def test_singleton_identity_still_supported(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
        from enum import Enum

        class State(Enum):
            CLOSED = "closed"
            OPEN = "open"

        def check(state: State, enabled: bool | None) -> None:
            assert state is State.CLOSED or state is State.OPEN
            assert enabled is None or enabled is True or enabled is False
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr
