from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

TEST = "tests/test_domains.py"
IMPORTS = "from hypothesis import given, strategies as st\n"


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def verify(project: Project, dafny: str, source: str, *, failure: str | None = None) -> None:
    project.write({TEST: IMPORTS + textwrap.dedent(source)})
    result = project.run(
        "verify", "check", "--python-tests", "--dafny", dafny, str(project.root / TEST)
    )
    output = result.stdout + result.stderr
    if failure:
        assert result.returncode == 1, output
        assert failure in output, output
    else:
        assert result.returncode == 0, output
        assert "PASS" in output


def test_positional_sequences(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        @given(st.lists(st.integers(1, 4), min_size=1, max_size=5), st.text(min_size=2))
        def test_bounds(rows: list[int], title: str):
            assert rows[0] > 0
            assert len(rows) <= 5
            assert len(title) >= 2
        """,
    )


def test_literal_alphabet(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        @given(word=st.text(alphabet="a", min_size=1, max_size=1))
        def test_alphabet(word: str):
            assert word == "a"
        """,
    )


def test_list_domain_includes_endpoint(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        @given(st.lists(st.integers(-2, 4), min_size=1))
        def test_boundary(xs: list[int]):
            assert xs[0] < 4
        """,
        failure="assertion might not hold",
    )


@pytest.mark.parametrize(
    ("expr", "annotation"),
    [
        ("st.text(min_size=-1)", "str"),
        ("st.text(alphabet=alphabet)", "str"),
        ("st.text(min_size=2, max_size=1)", "str"),
        ("st.lists(st.integers())", "list[bool]"),
        ("st.lists(st.integers(), unique=True)", "list[int]"),
        ("st.lists(st.integers())", "str"),
        ("st.text()", "list[int]"),
    ],
)
def test_block_invalid_sequences(project: Project, dafny: str, expr: str, annotation: str) -> None:
    verify(
        project,
        dafny,
        f"@given({expr})\ndef test_invalid(x: {annotation}):\n    assert True",
        failure="BLOCKED",
    )


def test_correlated_pytest_cases(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        import pytest as pt

        @pt.mark.parametrize("x, y, label", [(1, 2, "ab"), (3, 4, "cd")])
        def test_linked(label: str, y: int, x: int):
            assert y == x + 1
            assert len(label) == 2
        """,
    )


def test_literal_pytest_failure(project: Project, dafny: str) -> None:
    project.write(
        {
            TEST: """\
        import pytest
        @pytest.mark.parametrize("n", [-1, 2])
        def test_positive(n: int):
            assert n > 0
    """
        }
    )
    result = project.run(
        "verify", "check", "--python-tests", "--dafny", dafny, str(project.root / TEST)
    )
    assert result.returncode == 1, result.stdout
    assert "test_positive(n=-1)" in result.stderr, result.stderr


def test_record_and_enum_subset(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        from enum import Enum
        from dataclasses import dataclass

        class State(Enum):
            NEW = "new"
            USED = "used"
            GONE = "gone"

        @dataclass(frozen=True)
        class Row:
            state: State
            count: int

        @given(st.builds(Row, st.sampled_from([State.NEW, State.USED]), count=st.integers(1, 3)))
        def test_record(row: Row):
            assert row.count > 0
            assert row.state != State.GONE
        """,
    )


def test_one_of_preserves_disjoint_intervals(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        from hypothesis.strategies import integers as ints, one_of
        @given(one_of(ints(max_value=-1), ints(min_value=1)))
        def test_nonzero(n: int):
            assert n != 0
        """,
    )


@pytest.mark.parametrize(
    "decorator",
    [
        '@pytest.mark.parametrize("n", [])',
        '@pytest.mark.parametrize("n", [True])',
        '@pytest.mark.parametrize("n", [1], indirect=True)',
        '@pytest.mark.parametrize("n, n", [(1, 1)])',
        '@pytest.mark.parametrize("m", [1])',
        '@pytest.mark.parametrize("n", [f()])',
        "@given(st.one_of())",
        "@given(st.one_of(st.integers(), st.text()))",
        "@given(st.sampled_from([]))",
        "@given(st.just(False))",
    ],
)
def test_block_invalid_cases(project: Project, dafny: str, decorator: str) -> None:
    verify(
        project,
        dafny,
        f"import pytest\n{decorator}\ndef test_invalid(n: int):\n    assert True",
        failure="BLOCKED",
    )


def test_dependent_composite(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        @st.composite
        def intervals(draw):
            low = draw(st.integers(min_value=-3))
            high = draw(st.integers(min_value=low))
            return low, high

        @given(intervals())
        def test_ordered(pair: tuple[int, int]):
            assert pair[0] >= -3
            assert pair[0] <= pair[1]
        """,
    )


def test_composite_record(project: Project, dafny: str) -> None:
    verify(
        project,
        dafny,
        """
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Flags:
            active: bool
            count: int

        @st.composite
        def flags(draw):
            n = draw(st.one_of(st.just(1), st.just(2)))
            return Flags(count=n, active=draw(st.booleans()))

        @given(flags())
        def test_flags(item: Flags):
            assert item.count >= 1
        """,
    )


@pytest.mark.parametrize(
    "change",
    [
        "return a, a",
        "return a, a + 1",
        "return a, draw(st.integers(min_value=a, max_value=1))",
        "return a, draw(st.integers(min_value=unknown))",
        "return a, draw(st.integers(min_value=a))\n    a = 0",
    ],
)
def test_block_invalid_composites(project: Project, dafny: str, change: str) -> None:
    verify(
        project,
        dafny,
        f"@st.composite\ndef pair(draw):\n    a = draw(st.integers())\n    {change}\n"
        "@given(pair())\ndef test_pair(xs: tuple[int, int]):\n    assert True",
        failure="BLOCKED",
    )


@pytest.mark.parametrize(
    "before",
    [
        "from other import given",
        "from other import strategies as st",
        "import fake as list",
        "st.lists = fake",
        "from other import *",
    ],
)
def test_block_ambiguous_names(project: Project, dafny: str, before: str) -> None:
    verify(
        project,
        dafny,
        f"{before}\n@given(st.lists(st.integers()))\n"
        "def test_invalid(x: list[int]):\n    assert True",
        failure="BLOCKED",
    )


def test_unrelated_bad_domain_does_not_invalidate_selected_target(
    project: Project, dafny: str
) -> None:
    project.write(
        {
            TEST: IMPORTS
            + textwrap.dedent("""
        @given(st.integers(3, 1))
        def test_invalid(n: int):
            assert False

        @given(st.one_of([st.just(1), st.just(2)]))
        def test_valid(n: int):
            assert n > 0
    """)
        }
    )
    result = project.run(
        "verify",
        "check",
        "--python-tests",
        "--dafny",
        dafny,
        "--function",
        "test_valid",
        str(project.root / TEST),
    )
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.parametrize(
    "source",
    [
        """
        from dataclasses import dataclass
        @dataclass(frozen=True)
        class Row:
            item: int
            def __post_init__(self):
                raise ValueError()
        @given(st.builds(Row, st.integers()))
        def test_row(row: Row):
            assert True
        """,
        """
        from enum import Enum
        class State(Enum):
            NEW = 0
            OLD = 0
        @given(st.sampled_from(State))
        def test_state(x: State):
            assert True
        """,
        """
        @st.composite
        def values(draw):
            return draw(st.integers())
        @given(values())
        def test_values(n: int):
            assert True
        st = fake
        """,
    ],
)
def test_block_ambiguous_types_or_late_rebinding(project: Project, dafny: str, source: str) -> None:
    verify(project, dafny, source, failure="BLOCKED")
