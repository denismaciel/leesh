from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify


@pytest.mark.parametrize(
    ("op", "result"), [("|=", "left or right"), ("&=", "left and right"), ("^=", "left != right")]
)
def test_bool_update(project: Project, op: str, result: str) -> None:
    status, output = verify(
        project,
        f"""def outer(left: bool, right: bool) -> bool:
    flag = left
    flag {op} right
    assert flag == ({result})
    return flag
""",
    )
    assert status == 0, output


@pytest.mark.parametrize(("start", "op"), [(True, "|="), (False, "&="), (False, "^=")])
def test_eager_rhs(project: Project, start: bool, op: str) -> None:
    status, output = verify(
        project,
        f"""def risky(n: int) -> bool:
    if n < 0:
        raise ValueError()
    return True


def outer(n: int) -> bool:
    flag = {start}
    flag {op} risky(n)
    return flag
""",
    )
    assert status == 1 and "assertion might not hold" in output, output


def test_inner_short_circuit(project: Project) -> None:
    status, output = verify(
        project,
        """def outer(xs: list[int]) -> bool:
    flag = False
    flag |= len(xs) > 0 and xs[0] > 0
    return flag
""",
    )
    assert status == 0, output


def test_nested_any(project: Project) -> None:
    status, output = verify(
        project,
        """def outer(rows: list[list[int]]) -> bool:
    flag = False
    flag |= any(n > 0 for row in rows for n in row)
    assert len(rows) != 0 or not flag
    return flag
""",
    )
    assert status == 0, output


@pytest.mark.parametrize(
    ("start", "rhs"),
    [("True", "n"), ("n", "True"), ("True", "n and True"), ("False", "n or False")],
)
def test_non_boolean_operands_blocked(project: Project, start: str, rhs: str) -> None:
    status, output = verify(
        project,
        f"""def outer(n: int) -> bool:
    flag = {start}
    flag |= {rhs}
    return bool(flag)
""",
    )
    assert status != 0 and "augmented assignment" in output, output
