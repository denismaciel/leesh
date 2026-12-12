"""Prove which branches of a Python file can be removed, keeping native complexity metrics."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from dataclasses import asdict, dataclass
from pathlib import Path

from leesh.complexity_proof import analyze

REMOVABLE = ("unreachable", "implied", "equivalent")
# `remove` names the arm to delete; None on a removable row means "drop only the guard".
_REMOVES: dict[str, tuple[str | None, ...]] = {
    "unreachable": ("then",),
    "implied": ("else", None),
    "equivalent": ("then", "else", None),
    "significant": (None,),
    "unknown": (None,),
}


@dataclass(frozen=True)
class Decision:
    line: int
    function: str
    status: str
    reason: str
    remove: str | None

    @classmethod
    def parse(cls, row: object) -> Decision:
        if not isinstance(row, dict):
            raise ValueError(f"proof row is not an object: {row!r}")
        line, function, status = row.get("line"), row.get("function"), row.get("status")
        reason, remove = row.get("reason") or "", row.get("remove")
        if type(line) is not int or not isinstance(function, str) or not isinstance(reason, str):
            raise ValueError(f"proof row has invalid line, function or reason: {row!r}")
        if not isinstance(status, str) or remove not in _REMOVES.get(status, ()):
            raise ValueError(f"proof row has invalid status or remove: {row!r}")
        return cls(line, function, status, reason, remove)

    @property
    def action(self) -> str:
        why = {
            "unreachable": "the condition is never true",
            "implied": "the condition is always true here",
            "equivalent": "results are the same either way",
        }.get(self.status)
        if self.status == "significant":
            return "keep: concrete inputs show removing either arm changes the result"
        if why is None:
            return "review manually: the prover could not decide"
        if self.remove == "then":
            return f"delete the condition and then arm, keep any else body: {why}"
        if self.remove == "else":
            return f"delete the condition and else arm, keep the then body: {why}"
        return f"delete only the condition, run the then body unconditionally: {why}"


def _metrics(path: Path, binary: Path, root: Path | None, timeout: int) -> dict[str, object]:
    command = [str(binary), "complexity", str(path), "--format", "json"]
    if root is not None:
        command += ["--root", str(root)]
    result = subprocess.run(command, capture_output=True, text=True, timeout=timeout, check=False)
    if result.returncode != 0:
        detail = (result.stderr or result.stdout).strip()[-500:]
        raise RuntimeError(f"native complexity failed ({result.returncode}): {detail}")
    payload = json.loads(result.stdout)
    if not isinstance(payload, dict) or not isinstance(payload.get("functions"), list):
        raise RuntimeError("native complexity returned no functions list")
    return payload


RECHECK = (
    "apply one removal, then rerun --prove: each proof assumes the rest of the "
    "function is unchanged, so one deletion can invalidate another (e.g. duplicate guards)"
)


def render_json(path: Path, metrics: dict[str, object], decisions: list[Decision]) -> str:
    rows = [{**asdict(d), "action": d.action} for d in decisions]
    recheck = any(d.status in REMOVABLE for d in decisions)
    report = {"path": str(path), **metrics, "apply_one_then_recheck": recheck, "decisions": rows}
    return json.dumps(report, indent=2)


def render_text(path: Path, metrics: dict[str, object], decisions: list[Decision]) -> str:
    lines = [str(path)]
    functions = metrics["functions"]
    for function in functions if isinstance(functions, list) else []:
        if isinstance(function, dict):
            lines.append(
                f"  {function.get('name')} (line {function.get('line')}): "
                f"complexity {function.get('complexity')}, branches {function.get('branches')}, "
                f"max nesting {function.get('max_nesting')}"
            )
    for d in sorted(decisions, key=lambda d: d.line):
        reason = f" ({d.reason})" if d.reason else ""
        lines += [f"  line {d.line} in {d.function}: {d.status}{reason}", f"    -> {d.action}"]
    removable = sum(d.status in REMOVABLE for d in decisions)
    lines.append(f"{removable} removable of {len(decisions)} decisions")
    if removable:
        lines.append(f"Warning: {RECHECK}")
    return "\n".join(lines)


def _run(args: argparse.Namespace, binary: Path) -> int:
    if args.timeout < 1:
        raise ValueError("--timeout must be positive")
    path = args.file.resolve()
    if not path.is_file():
        raise ValueError(f"no such file: {args.file}")
    if not binary.is_file():
        raise RuntimeError(f"bundled executable missing: {binary}")
    metrics = _metrics(path, binary, args.root, args.timeout)
    try:
        rows = analyze(path, binary, timeout=args.timeout)
    except SyntaxError as exc:
        raise ValueError(
            f"Python {sys.version_info.major}.{sys.version_info.minor} cannot parse "
            f"{args.file} (line {exc.lineno}): {exc.msg}; the file may need a newer Python"
        ) from exc
    decisions = [Decision.parse(row) for row in rows]
    render = render_json if args.format == "json" else render_text
    print(render(path, metrics, decisions))
    return 1 if any(d.status in REMOVABLE for d in decisions) else 0


def main(argv: list[str], binary: Path) -> int:
    parser = argparse.ArgumentParser(prog="leesh complexity", description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--prove", action="store_true", required=True)
    parser.add_argument("--timeout", type=int, default=30, help="solver timeout in seconds")
    parser.add_argument("--format", choices=("text", "json"), default="text")
    parser.add_argument("--root", type=Path, help="project root passed to native metrics")
    args = parser.parse_args(argv)
    try:
        return _run(args, binary)
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired) as exc:
        print(f"leesh complexity: {exc}", file=sys.stderr)
        return 2
