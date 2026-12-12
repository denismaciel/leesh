from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
EMPTY = "groups: dict[int, list[int]] = {}"
APPEND = "groups.setdefault(key, []).append(1)"


def verify(project: Project, body: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    source = (
        "def group(key: int, values: list[int], borrowed: dict[int, list[int]]) -> int:\n"
        + textwrap.indent(body + "\nreturn 0", "    ")
    )
    project.write({CORE: source})
    result = project.run(
        "verify", "check", "--auto", "--out", str(project.root / "out"), "--dafny", dafny, CORE
    )
    return result.returncode, result.stdout + result.stderr


@pytest.mark.parametrize("valid", [True, False])
def test_buckets_preserve_order_and_are_independent(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""{EMPTY}
{APPEND}
groups.setdefault(key + 1, []).append(3)
groups.setdefault(key, []).append(2)
assert len(groups[key]) == 2
assert groups[key][0] == {1 if valid else 2}
assert groups[key][1] == 2
assert len(groups[key + 1]) == 1
assert groups[key + 1][0] == 3""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


def test_loop_can_accumulate_buckets(project: Project) -> None:
    status, output = verify(
        project,
        f"""{EMPTY}
for n in values:
    if n > 0:
        groups.setdefault(n, []).append(n)
if key in groups:
    assert len(groups[key]) > 0""",
    )
    assert status == 0 and "PASS" in output, output


def test_key_evaluated_once_before_item(project: Project) -> None:
    status, output = verify(
        project,
        f"""{EMPTY}
if len(values) < 2:
    return 0
groups.setdefault(values[0], []).append(values[1])""",
    )
    assert status == 0 and "PASS" in output, output
    code = next((project.root / "out").rglob("group.dfy.gen")).read_text()
    assert code.count("values[0]") == 1
    assert code.index("sd'key") < code.index("!in groups") < code.index("values[1]")


@pytest.mark.parametrize(
    "statement",
    [
        "groups.setdefault(values[0], []).append(1)",
        "groups.setdefault(key, []).append(values[0])",
    ],
)
def test_bucket_expressions_must_be_total(project: Project, statement: str) -> None:
    status, output = verify(project, f"{EMPTY}\n{APPEND}\n{statement}")
    assert status == 1 and "index out of range" in output, output


@pytest.mark.parametrize(
    "body",
    [
        "borrowed.setdefault(key, []).append(1)",
        f"groups = borrowed\n{APPEND}",
        f"groups = {{key: values}}\n{APPEND}",
        f"{EMPTY}\ngroups[key] = values\n{APPEND}",
        f"{EMPTY}\nother = groups\n{APPEND}",
        f"{EMPTY}\n{APPEND}\nother = groups[key]\n{APPEND}",
        f"{EMPTY}\n{APPEND}\nother = groups.get(key)\n{APPEND}",
        f"{EMPTY}\nfor key in values:\n    {APPEND}\n    alias = groups[key]",
        f"{EMPTY}\nif key:\n    groups = borrowed\n{APPEND}",
        f"{EMPTY}\ngroups.setdefault(key, values).append(1)",
        f"{EMPTY}\ngroups.setdefault(key, [values[0]]).append(1)",
        f"{EMPTY}\ngroups.setdefault(key, []).append(len(groups))",
        f"{EMPTY}\ngroups.setdefault(len(groups), []).append(1)",
        f"{EMPTY}\nfor groups in [borrowed]:\n    {APPEND}",
        f"{EMPTY}\ndef captured():\n    {APPEND}",
        f"later = lambda: groups[key]\n{EMPTY}\n{APPEND}",
        f"{EMPTY}\n{APPEND}\ngroups[key].append(2)",
        f"{EMPTY}\nalias = groups.setdefault(key, [])\n{APPEND}",
        f"{EMPTY}\ngroups.setdefault(key, []).extend(values)",
        "groups: dict[list[int], list[int]] = {}\ngroups.setdefault(values, []).append(1)",
    ],
)
def test_aliased_or_unsupported_bucket_write_is_blocked(project: Project, body: str) -> None:
    status, output = verify(project, body)
    assert status == 1 and "BLOCKED" in output, output


def test_nonempty_invariant_does_not_invent_entries(project: Project) -> None:
    status, output = verify(
        project,
        f"""{EMPTY}
for n in values:
    groups.setdefault(n, []).append(n)
assert key in groups""",
    )
    assert status == 1 and "assertion might not hold" in output, output


def test_grouping_through_nested_loops(project: Project) -> None:
    status, output = verify(
        project,
        f"""{EMPTY}
for n in values:
    for m in values:
        groups.setdefault(n, []).append(m)
if key in groups:
    assert len(groups[key]) > 0""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize("initial", ["{}", "{key: -1}"])
def test_counter_invariant_must_hold_at_entry(project: Project, initial: str) -> None:
    status, output = verify(
        project,
        f"""counts: dict[int, int] = {initial}
for value in values:
    count = counts.get(value, 0)
    assert count >= 0
    counts[value] = count + 1""",
    )
    if initial == "{}":
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "invariant" in output, output


KEY = """\
from dataclasses import dataclass, field

@dataclass(frozen=True, slots=True)
class Key:
    digits: str
    formatted: str
"""


def verify_record(project: Project, model: str, body: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    source = (
        "from example.domains.orders.model import Key\n"
        "def group(first: Key) -> int:\n"
        "    groups: dict[Key, list[int]] = {}\n"
        "    groups.setdefault(first, []).append(1)\n"
        + textwrap.indent(body + "\nreturn 0", "    ")
    )
    project.write({CORE: source, "src/example/domains/orders/model.py": model})
    result = project.run("verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, CORE)
    return result.returncode, result.stdout + result.stderr


@pytest.mark.parametrize("valid", [True, False])
def test_frozen_key_uses_all_fields(project: Project, valid: bool) -> None:
    status, output = verify_record(
        project,
        KEY,
        f"""same = Key(first.digits, first.formatted)
other = Key(first.digits, first.formatted + "x")
assert len(other.formatted) == len(first.formatted) + 1
assert other != first
groups.setdefault(same, []).append(2)
groups.setdefault(other, []).append(3)
assert len(groups[first]) == {2 if valid else 1}
assert len(groups[other]) == 1
assert groups[first][1] == 2""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "model",
    [
        KEY.replace("frozen=True", "frozen=False"),
        KEY.replace("slots=True", "eq=False"),
        KEY.replace("slots=True", "unsafe_hash=True"),
        KEY.replace("slots=True", "**options"),
        KEY.replace("formatted: str", "formatted: list[str]"),
        KEY.replace("formatted: str", "formatted: str = field(compare=False)"),
        KEY.replace("formatted: str", "formatted: str = field(hash=False)"),
        KEY.replace("@dataclass", "@other\n@dataclass"),
        KEY.replace("@dataclass", "dataclass = custom\n@dataclass"),
        KEY.replace("class Key:", "class Key(Base):"),
        KEY + "    def __hash__(self): return 1\n",
        KEY + "    def __eq__(self, other): return True\n",
        KEY + "    __hash__ = None\n",
        KEY + "Key.__hash__ = None\n",
        KEY + 'setattr(Key, "__eq__", custom)\n',
        KEY + "class Derived(Key): pass\n",
        KEY + "Alias = Key\nclass Derived(Alias): pass\n",
    ],
)
def test_custom_or_unsafe_key_is_blocked(project: Project, model: str) -> None:
    status, output = verify_record(project, model, "assert len(groups[first]) == 1")
    assert status == 1 and "BLOCKED" in output, output


def test_record_key_does_not_permit_bucket_aliases(project: Project) -> None:
    status, output = verify_record(
        project, KEY, "alias = groups[first]\ngroups.setdefault(first, []).append(2)"
    )
    assert status == 1 and "BLOCKED" in output, output
