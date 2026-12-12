"""Compare two completed automatic proof reports without logging target details."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from benchmarks.python_proofs import Report, compare


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args(argv)
    reports = []
    for label, path in (("baseline", args.baseline), ("candidate", args.candidate)):
        try:
            report = Report.load(path)
        except (OSError, ValueError, TypeError, RecursionError):
            # Report errors can contain private paths, identifiers and source text.
            print(f"Invalid or unreadable {label} proof report", file=sys.stderr)
            return 2
        report.summarize(label)
        reports.append(report.targets)
    regressions = compare("Per-target", reports[0], reports[1], details=False)
    print(f"Regressions: {regressions}")
    return int(regressions > 0)


if __name__ == "__main__":
    raise SystemExit(main())
