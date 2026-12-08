from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


def test_verify_inspect_reports_ready_and_blocked(project: Project) -> None:
    project.write(
        {
            CORE: (
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n\n"
                "def unsupported_eval(code: str) -> int:\n"
                "    return eval(code)\n"
            )
        }
    )

    result = project.run("verify", "inspect", CORE)
    assert result.returncode == 0
    assert "READY" in result.stdout
    assert "clamp_positive" in result.stdout
    assert "BLOCKED" in result.stdout
    assert "unsupported_eval" in result.stdout


def test_verify_gen_writes_dfy_gen_file(project: Project) -> None:
    project.write(
        {
            CORE: (
                "#@ verify\n"
                "#@ ensures result >= 0\n"
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n"
            )
        }
    )

    out_dir = project.root / "verify-out"
    result = project.run("verify", "gen", "--out", str(out_dir), CORE)
    assert result.returncode == 0
    generated = out_dir / "example/domains/orders/core.dfy.gen"
    assert generated.is_file()
    text = generated.read_text()
    assert "function clamp_positive" in text
    assert "ensures result >= 0" in text


def test_verify_check_empty_workspace_auto_discovery(project: Project) -> None:
    project.write({CORE: "VALUE = 1\n"})

    result = project.run("verify", "check")
    assert result.returncode == 0
    assert "No files with #@ verify" in result.stdout


def test_verify_config_section_is_validated_by_check(project: Project) -> None:
    project.manifest(
        "[verify]\n"
        'out_dir = "verify"\n'
        "jobs = 2\n"
        "timeout_seconds = 15\n"
        "forbid_auto_axioms = true\n"
        "auto_setup = false\n"
        "counterexamples = true\n"
    )
    project.write({CORE: "VALUE = 1\n"})

    assert project.run("check").returncode == 0

    project.manifest("[verify]\nunknown_option = true\n")
    bad = project.run("check")
    assert bad.returncode == 2
    assert "LIT003" in bad.stderr


def test_verify_ruff_spaced_pythonic_dsl_sidecar_and_summary(project: Project) -> None:
    project.write(
        {
            CORE: (
                "# @ verify\n"
                "# @ ensures result >= 0 and IsBounded(result, limit)\n"
                "# @ ensures fallback is not None and value < 0 => result >= 0\n"
                "def clamp_to_limit(value: int, limit: int, fallback: int | None) -> int:\n"
                "    if limit <= 0:\n"
                "        return 0\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return limit if value > limit else value\n"
            ),
            "src/example/domains/orders/core.verify.dfy": (
                "predicate IsBounded(v: int, limit: int) {\n  limit <= 0 ==> v == 0\n}\n"
            ),
        }
    )

    summary = project.run("verify", "summary")
    assert summary.returncode == 0, summary.stdout + summary.stderr
    assert "Trust summary:" in summary.stdout
    assert "1 verified" in summary.stdout
    assert "+sidecar" in summary.stdout

    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        return

    checked = project.run("verify", "check", "--dafny", dafny, "--summary")
    assert checked.returncode == 0, checked.stdout + checked.stderr
    assert "PASS" in checked.stdout
    assert "Trust summary:" in checked.stdout


def test_verify_check_emits_pythonic_counterexample_on_failure(project: Project) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("dafny not installed in test environment")

    project.write(
        {
            CORE: (
                "# @ verify\n"
                "# @ requires limit > 0\n"
                "# @ ensures result => price <= limit\n"
                "def within_limit(price: int, limit: int) -> bool:\n"
                "    return price >= 0\n"
            )
        }
    )

    failed = project.run("verify", "check", "--dafny", dafny)
    assert failed.returncode == 1
    assert "FAIL" in failed.stderr
    assert "Counterexample (best-effort):" in failed.stderr
    assert "price" in failed.stderr and "limit" in failed.stderr


def test_verify_check_runs_dafny_when_available(project: Project) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("dafny not installed in test environment")

    project.write(
        {
            CORE: (
                "#@ verify\n"
                "#@ ensures result >= 0\n"
                "#@ ensures value >= 0 ==> result == value\n"
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n"
            )
        }
    )

    result = project.run("verify", "check", "--dafny", dafny)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "PASS" in result.stdout
