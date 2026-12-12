"""Formal branch-complexity analysis on a small pure int/bool subset."""

from __future__ import annotations

import json
import os
import shutil
import sys
import textwrap
from dataclasses import dataclass
from pathlib import Path

import pytest

from leesh._native import _binary_path
from leesh.complexity_proof import analyze

FAKE = """\
import json, sys
from pathlib import Path

here = Path(__file__).resolve().parent
args = sys.argv[1:]
(here / "fake-log.json").write_text(
    json.dumps({"argv": args, "source": Path("machine.py").read_text()})
)
config = json.loads((here / "fake-config.json").read_text())
mode = config["mode"]
if mode == "noreport":
    sys.exit(3)
passing = set(config["passing"])
names = [args[i + 1] for i, a in enumerate(args) if a == "--function"]
rows = []
for name in names:
    ok = mode == "vacuous" or (name in passing and name != "leesh_cx_canary")
    rows.append(
        {"target": f"machine.py::{name}", "status": "passed" if ok else "failed", "verified": ok}
    )
Path(args[args.index("--report") + 1]).write_text(json.dumps({"targets": rows}))
"""

CLAMP = """\
def clamp(x: int) -> int:
    if x > 10:
        return 10
    if x > 20:
        return 20
    return x
"""


@dataclass
class Fake:
    """Stand-in verifier that reports chosen targets as proved; it never imports the subject."""

    binary: Path

    @property
    def log(self) -> Path:
        return self.binary.with_name("fake-log.json")

    def __call__(self, passing: tuple[str, ...] = (), mode: str = "") -> Path:
        config = {"passing": list(passing), "mode": mode}
        self.binary.with_name("fake-config.json").write_text(json.dumps(config))
        return self.binary


@pytest.fixture
def fake(tmp_path: Path) -> Fake:
    if os.name == "nt":
        pytest.skip("fake verifier relies on a POSIX shebang script")
    folder = tmp_path / "bin"
    folder.mkdir()
    binary = folder / "leesh-rust"
    binary.write_text(f"#!{sys.executable}\n{FAKE}", encoding="utf-8")
    binary.chmod(0o755)
    return Fake(binary)


def write(folder: Path, source: str) -> Path:
    path = folder / "subject.py"
    path.write_text(textwrap.dedent(source), encoding="utf-8")
    return path


def by_line(rows: list[dict[str, object]]) -> dict[object, dict[str, object]]:
    return {row["line"]: row for row in rows}


def test_dead_guard_after_prior_guard_and_significant_guard(tmp_path: Path, fake: Fake) -> None:
    marker = tmp_path / "executed"
    path = write(tmp_path, f"open({str(marker)!r}, 'w').close()\n\n" + CLAMP)
    before = path.read_bytes()
    rows = by_line(analyze(path, fake(("leesh_cx_0_1_dead",))))
    assert rows[6] == {
        "line": 6,
        "function": "clamp",
        "status": "unreachable",
        "reason": "condition is false on every path reaching it",
        "remove": "then",
    }
    assert rows[4]["status"] == "significant"
    assert rows[4]["remove"] is None
    assert "x=11" in str(rows[4]["reason"])
    assert not marker.exists()
    assert path.read_bytes() == before
    log = json.loads(fake.log.read_text())
    assert "--forbid-all-axioms" in log["argv"]
    assert "--auto" in log["argv"]
    assert "assert not x > 20" in log["source"]
    assert "open(" not in log["source"]
    assert "def leesh_cx_canary" in log["source"]


def test_unproved_branch_without_full_witness_is_unknown(tmp_path: Path, fake: Fake) -> None:
    rows = by_line(analyze(write(tmp_path, CLAMP), fake()))
    assert rows[2]["status"] == "significant"
    assert rows[4]["status"] == "unknown"


def test_implied_guard(tmp_path: Path, fake: Fake) -> None:
    source = """\
    def sign(x: int) -> int:
        if x >= 0:
            return 1
        if x < 0:
            return -1
        return 0
    """
    rows = by_line(analyze(write(tmp_path, source), fake(("leesh_cx_0_1_implied",))))
    assert rows[4]["status"] == "implied"
    assert rows[4]["remove"] is None


def test_equivalent_arm_removal(tmp_path: Path, fake: Fake) -> None:
    source = """\
    def pick(x: int, flag: bool) -> int:
        y = x
        if x == 0 and flag:
            y = 0
        else:
            y = x
        return y
    """
    rows = analyze(write(tmp_path, source), fake(("leesh_cx_0_0_then",)))
    assert rows == [
        {
            "line": 3,
            "function": "pick",
            "status": "equivalent",
            "reason": "removing the then-arm preserves results",
            "remove": "then",
        }
    ]


def test_proof_contradicted_by_concrete_input_is_unknown(tmp_path: Path, fake: Fake) -> None:
    rows = by_line(analyze(write(tmp_path, CLAMP), fake(("leesh_cx_0_0_dead",))))
    assert rows[2]["status"] == "unknown"
    assert "contradicted" in str(rows[2]["reason"])


def test_vacuous_verifier_yields_unknown(tmp_path: Path, fake: Fake) -> None:
    rows = analyze(write(tmp_path, CLAMP), fake(mode="vacuous"))
    assert {r["status"] for r in rows} == {"unknown"}
    assert all("canary" in str(r["reason"]) for r in rows)


def test_tool_failure_yields_unknown(tmp_path: Path, fake: Fake) -> None:
    rows = analyze(write(tmp_path, CLAMP), fake(mode="noreport"))
    assert {r["status"] for r in rows} == {"unknown"}
    missing = analyze(write(tmp_path, CLAMP), tmp_path / "missing")
    assert all("not found" in str(r["reason"]) for r in missing)


def test_unsafe_functions_are_unknown_and_never_run(tmp_path: Path, fake: Fake) -> None:
    marker = tmp_path / "executed"
    source = f"""\
    open({str(marker)!r}, 'w').close()

    def effect(x: int) -> int:
        if x > 0:
            print(x)
        return x

    @cache
    def decorated(x: int) -> int:
        if x > 0:
            return 1
        return 0

    def untyped(x):
        if x:
            return 1
        return 0

    def loop(x: int) -> int:
        while x > 0:
            x -= 1
        if x == 0:
            return 1
        return 0

    def division(x: int) -> int:
        if x // 2 > 0:
            return 1
        return 0

    def maybe_unbound(x: int) -> int:
        if x > 0:
            y = 1
        if y > 0:
            return 1
        return 0

    def mixed(x: int, b: bool) -> int:
        if b + x > 0:
            return 1
        return 0

    def global_read(x: int) -> int:
        if x > LIMIT:
            return 1
        return 0

    #@ requires x > 0
    def contracted(x: int) -> int:
        if x > 0:
            return 1
        return 0

    async def coroutine(x: int) -> int:
        if x > 0:
            return 1
        return 0
    """
    path = write(tmp_path, source)
    before = path.read_bytes()
    rows = analyze(path, fake(mode="vacuous"))
    names = {r["function"] for r in rows}
    assert names == {
        "effect",
        "decorated",
        "untyped",
        "loop",
        "division",
        "maybe_unbound",
        "mixed",
        "global_read",
        "contracted",
        "coroutine",
    }
    assert all(r["status"] == "unknown" and r["remove"] is None for r in rows)
    assert all(str(r["reason"]).startswith("unsupported:") for r in rows)
    assert not fake.log.exists()
    assert not marker.exists()
    assert path.read_bytes() == before


@pytest.mark.parametrize(
    "prefix",
    ["int = str\n", "from numbers import *\n", "import builtins\n", "class bool: ...\n"],
)
def test_module_shadowing_is_unknown(tmp_path: Path, fake: Fake, prefix: str) -> None:
    rows = analyze(write(tmp_path, prefix + "\n" + CLAMP), fake(mode="vacuous"))
    assert rows and {r["status"] for r in rows} == {"unknown"}
    assert not fake.log.exists()


LABEL = """\
from categories import Category


def label(*, a: int, b: int) -> Category:
    if a == 0:
        return "empty"
    if b == 0:
        return "second"
    return "other"
"""


def test_keyword_only_string_labels_are_encoded_in_isolated_copies(
    tmp_path: Path, fake: Fake
) -> None:
    path = write(tmp_path, LABEL)
    before = path.read_bytes()
    rows = by_line(analyze(path, fake()))
    assert rows[5]["status"] == rows[7]["status"] == "significant"
    assert "(a=0, b=0) gives 'empty', variant gives 'second'" in str(rows[5]["reason"])
    assert "'other'" in str(rows[7]["reason"])
    assert path.read_bytes() == before
    harness = json.loads(fake.log.read_text())["source"]
    assert "def leesh_cx_0_f(a: int, b: int) -> int:" in harness
    assert "empty" not in harness
    assert "Category" not in harness
    assert "*" not in harness


def test_string_label_proof_uses_int_encoding(tmp_path: Path, fake: Fake) -> None:
    source = """\
    def kind(*, a: int) -> str:
        if a > 0:
            return "pos"
        if a <= 0:
            return "rest"
        return "never"
    """
    rows = by_line(analyze(write(tmp_path, source), fake(("leesh_cx_0_1_implied",))))
    assert rows[4]["status"] == "implied"


@pytest.mark.parametrize(
    "source",
    [
        "def f(x: int) -> str:\n    if x > 0:\n        return 'a'\n    return x\n",
        "def f(s: str) -> str:\n    if s == 'a':\n        return 'a'\n    return 'b'\n",
        "def f(x: int) -> str:\n    if x > 0:\n        return f'{x}'\n    return 'b'\n",
        "def f(*, x: int = 0) -> int:\n    if x > 0:\n        return 1\n    return 0\n",
        "def f(x: int) -> int:\n    if x > 0:\n        return 'a'\n    return 0\n",
        f"def f(x: int) -> int:\n    if x > {2**70}:\n        return 1\n    return 0\n",
    ],
)
def test_unsupported_labels_and_literals_are_unknown(
    tmp_path: Path, fake: Fake, source: str
) -> None:
    rows = analyze(write(tmp_path, source), fake(mode="vacuous"))
    assert rows and all(str(r["reason"]).startswith("unsupported:") for r in rows)
    assert not fake.log.exists()


def test_bounded_search_covers_every_parameter(tmp_path: Path, fake: Fake) -> None:
    source = """\
    def f(a: int, b: int, c: int, d: int) -> int:
        if a > 5:
            return 1
        return 0

    def tier(x: int) -> int:
        if x > 10000:
            return 5
        if x > 1000:
            return 4
        if x > 100:
            return 3
        if x > 10:
            return 2
        if x > 1:
            return 1
        return 0
    """
    rows = analyze(write(tmp_path, source), fake())
    assert len(rows) == 6
    assert {r["status"] for r in rows} == {"significant"}


def test_repeated_squaring_stays_bounded(tmp_path: Path, fake: Fake) -> None:
    squares = "    x = x * x\n" * 30
    source = f"def f(x: int) -> int:\n{squares}    if x > 1:\n        return 1\n    return 0\n"
    rows = analyze(write(tmp_path, source), fake())
    assert [r["status"] for r in rows] == ["unknown"]


@pytest.mark.parametrize("arms", [30, 200])
def test_large_functions_are_rejected_before_cloning(tmp_path: Path, fake: Fake, arms: int) -> None:
    body = "".join(f"    if x == {i}:\n        return {i}\n" for i in range(arms))
    rows = analyze(write(tmp_path, f"def f(x: int) -> int:\n{body}    return -1\n"), fake())
    assert len(rows) == arms
    assert all(r["status"] == "unknown" for r in rows)
    assert all("exceeds" in str(r["reason"]) or "branches" in str(r["reason"]) for r in rows)
    assert not fake.log.exists()


@pytest.mark.skipif(not _binary_path().is_file(), reason="native leesh binary not built")
@pytest.mark.skipif(
    not (os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")),
    reason="Dafny unavailable",
)
def test_native_verifier_proves_dead_guard(tmp_path: Path) -> None:
    rows = by_line(analyze(write(tmp_path, CLAMP), _binary_path(), timeout=300))
    assert rows[4]["status"] == "unreachable", rows
    assert rows[2]["status"] == "significant", rows
