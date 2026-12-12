from __future__ import annotations

import json
import textwrap
from pathlib import Path

from conftest import run_cli


def inventory(root: Path, *args: str) -> tuple[int, dict]:
    process = run_cli("complexity", *args, "--root", str(root), "--format", "json")
    return process.returncode, json.loads(process.stdout)


def write(root: Path, relative: str, source: str) -> Path:
    path = root / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(textwrap.dedent(source), encoding="utf-8")
    return path


def test_single_file_without_manifest(tmp_path: Path) -> None:
    path = write(
        tmp_path,
        "pkg/m.py",
        """\
        import does_not_exist

        def f(xs):
            if a and b:
                return [x for x in xs if x]
            elif c:
                pass
            return 1 if a else 2
        """,
    )
    code, payload = inventory(tmp_path, str(path))
    assert code == 0
    [f] = payload["functions"]
    assert f["path"] == "pkg/m.py"
    assert (f["name"], f["line"], f["column"]) == ("f", 3, 1)
    assert [d["kind"] for d in f["decisions"]] == ["If", "BoolOp", "comprehension", "If", "IfExp"]
    assert f["decisions"][0] == {"line": 4, "column": 5, "kind": "If"}
    assert f["branches"] == 5
    assert f["complexity"] == 1 + 1 + 1 + 2 + 1 + 1
    assert f["max_nesting"] == 1
    assert payload["totals"] == {
        "files": 1,
        "functions": 1,
        "branches": 5,
        "complexity": 7,
        "max_complexity": 7,
        "max_nesting": 1,
        "parse_errors": 0,
    }
    assert payload["errors"] == []


def test_methods_and_nested_functions_counted_once(tmp_path: Path) -> None:
    write(
        tmp_path,
        "m.py",
        """\
        class C:
            def m(self):
                def inner():
                    while x:
                        pass
                for y in z:
                    try:
                        pass
                    except E:
                        pass

        async def g(x):
            match x:
                case 1:
                    pass
                case _:
                    async for y in x:
                        pass
        """,
    )
    code, payload = inventory(tmp_path)
    assert code == 0
    rows = [
        (f["name"], f["branches"], f["complexity"], f["max_nesting"]) for f in payload["functions"]
    ]
    assert rows == [("C.m", 2, 3, 2), ("C.m.inner", 1, 2, 1), ("g", 3, 4, 2)]
    assert payload["totals"]["branches"] == 6


def test_directory_scan_skips_ignored_and_is_deterministic(tmp_path: Path) -> None:
    write(tmp_path, "b.py", "def b():\n    pass\n")
    write(tmp_path, "a.py", "def a():\n    pass\n")
    write(tmp_path, ".venv/x.py", "def hidden():\n    pass\n")
    write(tmp_path, "env/pyvenv.cfg", "")
    write(tmp_path, "env/y.py", "def hidden():\n    pass\n")
    first = inventory(tmp_path)
    assert first == inventory(tmp_path)
    assert [f["path"] for f in first[1]["functions"]] == ["a.py", "b.py"]


def test_parse_errors_exit_nonzero(tmp_path: Path) -> None:
    write(tmp_path, "bad.py", "def broken(:\n")
    write(tmp_path, "ok.py", "def ok():\n    pass\n")
    code, payload = inventory(tmp_path)
    assert code == 1
    assert payload["errors"] == [
        {"path": "bad.py", "line": 1, "column": 12, "message": "invalid syntax"}
    ]
    assert payload["totals"]["parse_errors"] == 1
    assert [f["name"] for f in payload["functions"]] == ["ok"]


BUSY = "def busy(x):\n    if x:\n        pass\n    if x:\n        pass\n"  # complexity 3


def record(root: Path) -> Path:
    process = run_cli("complexity", "--root", str(root), "--format", "json")
    assert process.returncode == 0, process.stderr
    baseline = root.parent / f"{root.name}-baseline.json"
    baseline.write_text(process.stdout, encoding="utf-8")
    return baseline


def test_ratchet_fails_only_new_or_worsened_functions(tmp_path: Path) -> None:
    root = tmp_path / "w"
    write(root, "m.py", BUSY)
    baseline = record(root)
    ratchet = ("--baseline", str(baseline), "--max-complexity", "2")

    assert inventory(root, *ratchet)[0] == 0  # existing, unchanged, over cap

    write(root, "m.py", BUSY + "    if x:\n        pass\n")
    write(root, "n.py", "def fresh(x):\n    return 1 if x else 2\n")  # new, at cap
    write(root, "o.py", BUSY.replace("busy", "added"))  # new, over cap
    code, payload = inventory(root, *ratchet)
    assert code == 1
    assert payload["ratchet"] == {
        "max_complexity": 2,
        "baseline": True,
        "regressions": [
            {"path": "m.py", "name": "busy", "line": 1, "before": 3, "after": 4},
            {"path": "o.py", "name": "added", "line": 1, "before": None, "after": 3},
        ],
    }

    text = run_cli("complexity", "--root", str(root), "--top", "1", *ratchet)
    assert text.returncode == 1
    assert "2 complexity regressions (max 2, baseline)" in text.stdout
    assert "m.py:1 busy: 3 -> 4" in text.stdout
    assert "o.py:1 added: new -> 3" in text.stdout  # hidden by --top 1 in the table


def test_ratchet_cap_alone_is_absolute_and_baseline_alone_caps_at_zero(tmp_path: Path) -> None:
    root = tmp_path / "w"
    write(root, "m.py", BUSY)
    code, payload = inventory(root, "--max-complexity", "2")
    assert code == 1
    assert payload["ratchet"]["regressions"][0]["before"] is None
    assert inventory(root, "--max-complexity", "3")[0] == 0

    baseline = record(root)
    assert inventory(root, "--baseline", str(baseline))[0] == 0
    write(root, "n.py", "def tiny():\n    pass\n")
    code, payload = inventory(root, "--baseline", str(baseline))
    assert code == 1
    assert [r["name"] for r in payload["ratchet"]["regressions"]] == ["tiny"]


def test_ratchet_rejects_invalid_baselines(tmp_path: Path) -> None:
    root = tmp_path / "w"
    write(root, "m.py", BUSY)
    good = json.loads(record(root).read_text(encoding="utf-8"))

    def rejected(payload: object) -> str:
        path = tmp_path / "bad.json"
        text = payload if isinstance(payload, str) else json.dumps(payload)
        path.write_text(text, encoding="utf-8")
        process = run_cli("complexity", "--root", str(root), "--baseline", str(path))
        assert process.returncode == 2, process.stdout
        return process.stderr

    assert "invalid complexity baseline" in rejected("{not json")
    assert "incomplete" in rejected({**good, "functions": []})
    errored = {**good, "errors": [{"path": "x.py", "line": 1, "column": 1, "message": "e"}]}
    assert "parse errors" in rejected(errored)
    moved = {**good, "functions": [{**good["functions"][0], "path": "elsewhere/m.py"}]}
    assert "different --root" in rejected(moved)
    absolute = {**good, "functions": [{**good["functions"][0], "path": "/abs/m.py"}]}
    assert "not relative" in rejected(absolute)


def test_help_mentions_prove_and_ratchet() -> None:
    process = run_cli("complexity", "--help")
    assert process.returncode == 0
    for option in ("--prove", "--baseline", "--max-complexity"):
        assert option in process.stdout


def test_text_format_ranks_top(tmp_path: Path) -> None:
    write(
        tmp_path,
        "m.py",
        "def simple():\n    pass\n\ndef busy(x):\n    if x:\n        pass\n",
    )
    process = run_cli("complexity", "--root", str(tmp_path), "--top", "1")
    assert process.returncode == 0
    lines = process.stdout.splitlines()
    assert "m.py:4 busy" in lines[1]
    assert len(lines) == 3
    assert lines[-1].startswith("2 functions in 1 files: 1 branches")
