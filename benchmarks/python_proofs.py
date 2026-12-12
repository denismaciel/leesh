"""Compare per-function Python proof outcomes on local OpenLexi and Coverwatch checkouts."""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CONSUMERS = ("openlexi", "coverwatch")


class Outcome(StrEnum):
    PASSED = "passed"
    EMPTY = "empty"
    FAILED = "failed"
    BLOCKED = "blocked"


type Outcomes = dict[str, Outcome]


# Only emit fixed labels. A diagnostic can contain paths, source, argument
# values or counterexamples, none of which belong in a reusable summary.
_BLOCKERS = (
    ("dynamic import in", "dynamic imports"),
    ("unsupported scalar Option(", "Finilei options"),
    ("unsupported scalar Named(", "Finilei named types"),
    ("unsupported scalar List(", "Finilei lists"),
    ("unsupported variant constructor", "Finilei constructors"),
    ("unsupported named type constructor", "Finilei constructors"),
    ("unsupported wrapper constructor", "Finilei constructors"),
    ("unsupported struct model", "Finilei records"),
    ("unsupported instruction CallValue", "Finilei callbacks"),
    ("unresolved Finilei wrapper type", "Finilei wrappers"),
    ("unsupported instruction MakeRecord", "Finilei records"),
    ("unsupported Finilei export", "Finilei exports"),
    ("Finilei translation failed", "Finilei compilation"),
    ("expected a Finilei variant", "Finilei interop"),
    ("unsupported Python dataclass construction", "dataclass construction"),
    ("trusted axiom in Python proof", "trusted axioms"),
    ("callback has no statically verified", "unknown callbacks"),
    ("expected a workspace callback", "unknown callbacks"),
    ("expected a named callback", "unknown callbacks"),
    ("unsupported callback signature", "callback signatures"),
    ("variadic parameters", "variadic functions"),
    ("Python object identity", "object identity"),
    ("raising call", "raising helpers"),
    ("unsupported stdlib value", "standard library values"),
    ("unsupported `int(...)` conversion", "numeric conversions"),
    ("unsupported `float(...)` conversion", "numeric conversions"),
    ("flattening comprehension", "comprehensions"),
    ("type mismatch", "type mismatch"),
    ("unsupported method call", "method calls"),
    ("unsupported imported call", "imported calls"),
    ("unsupported stdlib call", "standard library calls"),
    ("unsupported stdlib type", "standard library types"),
    ("unsupported attribute access", "attribute access"),
    ("unsupported generic type", "generic types"),
    ("generic dataclass", "generic types"),
    ("unresolved callable", "unresolved names"),
    ("unsupported numeric date format", "date formatting"),
    ("multi-generator", "comprehensions"),
    ("comprehension iterable", "comprehensions"),
    ("list mutation requires a fresh local list", "collection aliasing"),
    ("unsupported non-literal value", "nonliteral values"),
    ("unresolved identifier", "unresolved names"),
    ("unresolved type", "unresolved types"),
    ("opaque value", "opaque values"),
    ("opaque union", "opaque values"),
    ("runtime list/dict test", "runtime container checks"),
    ("unsupported runtime isinstance", "runtime type checks"),
    ("possible alias or rebinding", "collection aliasing"),
    ("mutation of possibly borrowed", "collection aliasing"),
    ("unsupported expression in pure", "expressions"),
    ("unsupported `try`", "exception handling"),
    ("cannot be called inside a nested expression", "nested method calls"),
    ("unsupported re.", "regular expressions"),
    ("resolution/type errors detected", "Dafny resolution"),
)


def blocker_category(diagnostic: object) -> str | None:
    if isinstance(diagnostic, str):
        for fragment, label in _BLOCKERS:
            if fragment in diagnostic:
                return label
    return None


@dataclass(frozen=True)
class Report:
    targets: Outcomes
    verified_obligations: int
    partial_obligations: int
    blockers: Counter[str]
    locations: Counter[str]

    @classmethod
    def load(cls, path: Path) -> Report:
        raw = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(raw, dict) or raw.get("schema") != 1 or raw.get("mode") != "auto":
            raise ValueError(f"{path}: expected an --auto report with schema 1")
        if not isinstance(raw.get("targets"), list) or not raw["targets"]:
            raise ValueError(f"{path}: missing or empty target list")
        outcomes: Outcomes = {}
        blockers: Counter[str] = Counter()
        locations: Counter[str] = Counter()
        complete = partial = 0
        for row in raw["targets"]:
            if not isinstance(row, dict):
                raise ValueError(f"{path}: malformed target")
            name = row.get("target")
            if not isinstance(name, str) or not name or name in outcomes:
                raise ValueError(f"{path}: invalid or duplicate target {name!r}")
            status = Outcome(row.get("status"))
            count = row.get("verified", 0 if status == Outcome.BLOCKED else None)
            if type(count) is not int or count < 0:
                raise ValueError(f"{name}: invalid obligation count")
            if row.get("axioms"):
                raise ValueError(f"{name}: trusted axioms in Python proof")
            if status == Outcome.PASSED and count == 0:
                status = Outcome.EMPTY
            if count and status in (Outcome.EMPTY, Outcome.BLOCKED):
                raise ValueError(f"{name}: inconsistent obligation count")
            outcomes[name] = status
            diagnostic = row.get("diagnostic")
            if status == Outcome.BLOCKED and isinstance(diagnostic, str):
                if category := blocker_category(diagnostic):
                    blockers[category] += 1
                if match := re.match(r"([\w./-]+\.py:[1-9][0-9]*):", diagnostic):
                    locations[match[1]] += 1
            if status == Outcome.PASSED:
                complete += count
            else:
                partial += count
        return cls(outcomes, complete, partial, blockers, locations)

    def summarize(self, label: str) -> int:
        counts = Counter(self.targets.values())
        total = len(self.targets)
        passed = counts[Outcome.PASSED]
        print(
            f"{label}: {passed}/{total} verified ({passed / total:.2%}), "
            f"{counts[Outcome.EMPTY]} no obligations, {counts[Outcome.FAILED]} failed, "
            f"{counts[Outcome.BLOCKED]} blocked. "
            f"Dafny obligations verified on passing targets: {self.verified_obligations}, "
            f"on failing targets: {self.partial_obligations}"
        )
        return passed


def run_check(name: str, backend: Path, binary: Path, jobs: int, timeout: int) -> Report:
    root = backend.resolve(strict=True)
    paths: list[Path] = []
    if name == "openlexi":
        domains = root / "src/openlexi/domains"
        paths = sorted(p for p in domains.rglob("*.py") if p.name in ("core.py", "policy.py"))
        if not paths:
            raise ValueError(f"{root}: no OpenLexi core.py or policy.py files found")
    with tempfile.TemporaryDirectory(prefix="leesh-proof-bench-") as work:
        report = Path(work) / "report.json"
        result = subprocess.run(
            [
                binary.resolve(strict=True),
                "verify",
                "check",
                "--auto",
                "--report",
                report,
                "--jobs",
                str(jobs),
                "--timeout",
                str(timeout),
                "--out",
                Path(work) / "generated",
                "--root",
                root,
                *paths,
            ],
            cwd=root,
            text=True,
            capture_output=True,
            check=False,
        )
        if result.returncode not in (0, 1) or not report.is_file():
            raise RuntimeError(
                f"{name}: verification exited {result.returncode} without a usable report"
            )
        data = Report.load(report)
        failed = any(s in (Outcome.FAILED, Outcome.BLOCKED) for s in data.targets.values())
        if bool(result.returncode) != failed:
            raise RuntimeError(f"{name}: verifier exit status disagrees with report")
        return data


def load_baseline(path: Path) -> dict[str, Outcomes]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if (
        not isinstance(data, dict)
        or data.get("schema") != 1
        or not isinstance(data.get("consumers"), dict)
    ):
        raise ValueError(f"{path}: expected proof benchmark baseline schema 1")
    baseline = {}
    for name, targets in data["consumers"].items():
        if name not in CONSUMERS or not isinstance(targets, dict) or not targets:
            raise ValueError(f"{path}: invalid consumer {name!r}")
        baseline[name] = {target: Outcome(status) for target, status in targets.items()}
    return baseline


def compare(name: str, before: Outcomes, after: Outcomes, *, details: bool = True) -> int:
    regressions = 0
    for target in sorted(before.keys() | after.keys()):
        old, new = before.get(target), after.get(target)
        if old == new:
            continue
        if new is None or new in (Outcome.FAILED, Outcome.BLOCKED) or old == Outcome.PASSED:
            regressions += 1
            label = "REGRESSION"
        else:
            label = "CHANGE"
        if details:
            print(f"{label} {name} {target}: {old or 'new'} -> {new or 'removed'}")
    previous = {key for key, status in before.items() if status == Outcome.PASSED}
    current = {key for key, status in after.items() if status == Outcome.PASSED}
    exposed = sum(
        status == Outcome.FAILED and before.get(key) == Outcome.BLOCKED
        for key, status in after.items()
    )
    print(
        f"{name} proof changes: {len(current - previous)} gained, "
        f"{len(previous - current)} lost, {exposed} previously blocked now failing"
    )
    return regressions


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in CONSUMERS:
        source = parser.add_mutually_exclusive_group()
        source.add_argument(f"--{name}", type=Path, metavar="BACKEND")
        source.add_argument(f"--{name}-report", type=Path, metavar="JSON")
    parser.add_argument(
        "--binary",
        type=Path,
        default=os.environ.get("LEESH_RUST_BINARY", ROOT / "rust/target/debug/leesh-rust"),
    )
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=12)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--baseline", type=Path, help="check for target regressions")
    mode.add_argument("--write-baseline", type=Path, help="save local target statuses")
    parser.add_argument(
        "--top-blockers",
        type=int,
        default=0,
        metavar="N",
        help="show the N most frequent translation blockers per consumer",
    )
    parser.add_argument("--min-verified-percent", type=float, metavar="PERCENT")
    parser.add_argument(
        "--fail-on-failure", action="store_true", help="reject all failed or blocked targets"
    )
    args = parser.parse_args(argv)
    if args.top_blockers < 0:
        parser.error("--top-blockers must be nonnegative")
    threshold = args.min_verified_percent
    if threshold is not None and not 0 <= threshold <= 100:
        parser.error("--min-verified-percent must be between 0 and 100")
    if min(args.jobs, args.timeout) < 1:
        parser.error("--jobs and --timeout must be positive")
    try:
        sources = {
            name: (getattr(args, name), getattr(args, name + "_report"))
            for name in CONSUMERS
            if getattr(args, name) or getattr(args, name + "_report")
        }
        if not sources:
            parser.error("supply at least one consumer checkout or report")
        baseline = load_baseline(args.baseline) if args.baseline else {}
        if args.baseline and baseline.keys() != sources.keys():
            raise ValueError("baseline and current run must cover the same consumers")
        failed = False
        snapshots: dict[str, Outcomes] = {}
        totals: Counter[Outcome] = Counter()
        for name, (backend, path) in sources.items():
            report = (
                Report.load(path)
                if path
                else run_check(name, backend, args.binary, args.jobs, args.timeout)
            )
            snapshots[name] = report.targets
            totals.update(report.targets.values())
            passed = report.summarize(name)
            if args.top_blockers:
                ranked = sorted(report.blockers.items(), key=lambda item: (-item[1], item[0]))
                for category, count in ranked[: args.top_blockers]:
                    print(f"  {count:5d}  {category}")
                for location, count in sorted(
                    report.locations.items(), key=lambda item: (-item[1], item[0])
                )[: args.top_blockers]:
                    if count > 1:
                        print(f"  {count:5d}  shared location {location}")
            if threshold is not None and 100 * passed < threshold * len(report.targets):
                gap = math.ceil(threshold * len(report.targets) / 100) - passed
                print(
                    f"BELOW TARGET {name}: requires {threshold:g}% verified "
                    f"({gap} more verified targets needed)"
                )
                failed = True
            if args.baseline:
                failed |= compare(name, baseline[name], report.targets) > 0
            if args.fail_on_failure or not (
                args.baseline or args.write_baseline or threshold is not None
            ):
                for target, status in sorted(report.targets.items()):
                    if status in (Outcome.FAILED, Outcome.BLOCKED):
                        print(f"{status.upper()} {name} {target}")
                        failed = True
        print(
            f"Total: {totals.total()} targets, {totals[Outcome.PASSED]} verified, "
            f"{totals[Outcome.EMPTY]} no obligations, {totals[Outcome.FAILED]} failed, "
            f"{totals[Outcome.BLOCKED]} blocked"
        )
        if args.write_baseline and not failed:
            args.write_baseline.parent.mkdir(parents=True, exist_ok=True)
            args.write_baseline.write_text(
                json.dumps({"schema": 1, "consumers": snapshots}, sort_keys=True, indent=2) + "\n",
                encoding="utf-8",
            )
        return int(failed)
    except (OSError, RuntimeError, ValueError, TypeError) as exc:
        print(f"proof benchmark: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
