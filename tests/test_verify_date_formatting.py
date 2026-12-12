from __future__ import annotations

import os
import shutil
import subprocess
import sys
from datetime import date

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def test_numeric_dates_match_python(project: Project, dafny: str) -> None:
    dates = [
        date.min,
        date(400, 2, 29),
        date(999, 12, 31),
        date(1900, 3, 1),
        date(1970, 1, 1),
        date(2000, 2, 29),
        date(2100, 3, 1),
        date.max,
    ]
    project.write(
        {
            CORE: """\
                from datetime import date, datetime

                def render(d: date, t: datetime) -> str:
                    return f"{d:%Y-%m-%d} " + d.strftime("%m/%d/%Y %Y%m%d %% %y") + f" {t:%Y%m%d}"
            """
        }
    )
    out = project.root / "gen"
    result = project.run("verify", "check", "--auto", "--out", str(out), "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    generated = next(out.rglob("render.dfy.gen")).read_text()
    assert "{:axiom}" not in generated
    main = ["method Main() {"]
    expected = []
    for d in dates:
        days = (d - date(1970, 1, 1)).days
        main.append(f'  print render({days}, {days * 86400 + 86399}), "\\n";')
        # CPython before 3.14 can delegate %Y padding to the platform.
        if sys.version_info >= (3, 14):
            expected.append(f"{d.isoformat()} {d:%m/%d/%Y %Y%m%d %% %y}")
        else:
            year = str(d.year).zfill(4)
            expected.append(f"{d.isoformat()} {d:%m/%d}/{year} {year}{d:%m%d %% %y}")
        expected[-1] += " " + d.isoformat().replace("-", "")
    harness = project.root / "calendar.dfy"
    harness.write_text(generated.rsplit("}", 1)[0] + "\n".join([*main, "}", "}"]))
    run = subprocess.run(
        [dafny, "run", "--target:py", str(harness)],
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert run.returncode == 0, run.stdout + run.stderr
    assert run.stdout.splitlines()[-len(dates) :] == expected


@pytest.mark.parametrize("valid", [True, False])
def test_numeric_format_has_checked_length(project: Project, dafny: str, valid: bool) -> None:
    project.write(
        {
            CORE: f"""\
                from datetime import date

                def check(d: date) -> None:
                    assert len(d.strftime("%m/%d/%Y")) == {10 if valid else 8}
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "expr",
    [
        'd.strftime("%B")',
        'd.strftime("%-d")',
        'd.strftime("%")',
        "d.strftime(fmt)",
        'f"{d:%B}"',
        "stamp.isoformat()",
        "stamp.date().isoformat()",
    ],
)
def test_nonportable_date_formats_blocked(project: Project, dafny: str, expr: str) -> None:
    project.write(
        {
            CORE: f"""\
                from datetime import date, datetime

                def render(d: date, stamp: datetime, fmt: str) -> str:
                    return {expr}
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "BLOCKED" in output, output


def test_contract_keeps_date_prelude(project: Project) -> None:
    project.write(
        {
            CORE: """\
                from datetime import date

                #@ verify
                def render(d: date) -> str:
                    return d.isoformat()
            """
        }
    )
    out = project.root / "gen"
    result = project.run("verify", "gen", "--out", str(out), CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    text = (out / "example/domains/orders/core.dfy.gen").read_text()
    assert "function {:axiom} FormatDateIso(d: Date): string" in text
    assert "type Date = int" in text


def test_formatting_overflow_cannot_wrap_the_year(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
                from datetime import date, timedelta

                def render() -> str:
                    return (date.max + timedelta(days=1)).isoformat()
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "FAIL" in output and "subset" in output, output
