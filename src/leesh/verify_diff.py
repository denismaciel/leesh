"""Differential execution fuzzer comparing Dafny-translated Python against real Python.

Compiles a verified module's `.dfy.gen` model to executable Python via
`dafny translate py`, generates adversarial boundary and seeded random typed
inputs from Python type annotations, filters candidates through executable
`#@ requires` preconditions, and compares Python execution outcomes against
the compiled Dafny model.
"""

from __future__ import annotations

import argparse
import ast
import asyncio
import dataclasses
import importlib
import importlib.util
import inspect
import json
import keyword
import math
import os
import random
import re
import shutil
import sys
import tempfile
import types
from collections.abc import Callable, Collection, Generator, Iterable, Mapping, Sequence
from collections.abc import Set as AbstractSet
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass, fields, is_dataclass
from datetime import UTC, date, datetime, time, timedelta
from decimal import Decimal
from enum import Enum
from fractions import Fraction
from pathlib import Path
from typing import (
    Annotated,
    Any,
    Final,
    Literal,
    TypeAliasType,
    Union,
    get_args,
    get_origin,
    get_type_hints,
)
from uuid import UUID, uuid5

from leesh.pytest_verify import CallableContracts, extract_module_contracts

_HYPOTHESIS_STRATEGIES: Final[Any] = (
    importlib.import_module("hypothesis.strategies")
    if importlib.util.find_spec("hypothesis") is not None
    else None
)

__all__ = [
    "DafnyDatatype",
    "DafnyField",
    "DafnyFunctionSig",
    "DafnyModuleSchema",
    "DafnyParam",
    "DafnyType",
    "DafnyVariant",
    "Divergence",
    "DivergenceKind",
    "FunctionDiffReport",
    "ModuleDiffReport",
    "diff_module",
    "generate_boundary_values",
    "main",
    "parse_dafny_module",
    "parse_dafny_type",
    "preprocess_dafny_for_py",
]

DivergenceKind = Literal["VALUE_MISMATCH", "UNMODELED_EXCEPTION", "MODEL_EXCEPTION"]
FunctionStatus = Literal[
    "passed",
    "diverged",
    "skipped_axiom",
    "skipped_unfuzzable",
    "skipped_missing",
]

_PRELUDE_AXIOMS: Final[frozenset[str]] = frozenset(
    {
        "CollapseWhitespace",
        "FormatDateIso",
        "IntToString",
        "Lstrip",
        "MapKeysSeq",
        "ParseUuid",
        "PyTruthy",
        "RealToString",
        "ReplaceStr",
        "Rstrip",
        "SetToSeq",
        "Strip",
        "StripCasefold",
        "Uuid5",
        "UuidHex",
        "UuidLt",
        "UuidOrd",
        "UuidToString",
    }
)

_PRELUDE_HELPERS: Final[frozenset[str]] = frozenset(
    {
        "AsciiLowerChar",
        "AsciiUpperChar",
        "Casefold",
        "ContainsStr",
        "DateOf",
        "DedupeSeq",
        "EndsWith",
        "FindSubstr",
        "IsAlnum",
        "IsEmptyOrNone",
        "JoinStr",
        "Lower",
        "MathCeil",
        "MaxInt",
        "MaxReal",
        "MinInt",
        "MinReal",
        "PowInt",
        "PyFloorDiv",
        "PyIntFromReal",
        "Rpartition",
        "RsplitFirst",
        "SeqReversed",
        "SeqToSet",
        "SlicePrefix",
        "SliceSuffix",
        "SplitFirst",
        "StartsWith",
        "StrLt",
        "StrOrNone",
        "Upper",
        "Weekday",
    }
)

_DAFNY_RESERVED: Final[frozenset[str]] = frozenset(
    {
        "abstract",
        "allocated",
        "as",
        "assert",
        "assume",
        "bool",
        "break",
        "by",
        "calc",
        "case",
        "char",
        "class",
        "codatatype",
        "const",
        "constructor",
        "continue",
        "datatype",
        "decreases",
        "else",
        "ensures",
        "exists",
        "expect",
        "export",
        "extends",
        "false",
        "for",
        "forall",
        "fresh",
        "function",
        "ghost",
        "if",
        "imap",
        "import",
        "in",
        "include",
        "inductive",
        "int",
        "invariant",
        "is",
        "iset",
        "iterator",
        "label",
        "least",
        "lemma",
        "map",
        "match",
        "method",
        "modifies",
        "modify",
        "module",
        "multiset",
        "nameonly",
        "nat",
        "new",
        "newtype",
        "null",
        "object",
        "old",
        "opaque",
        "opened",
        "ord",
        "predicate",
        "print",
        "provides",
        "reads",
        "real",
        "refines",
        "requires",
        "result",
        "return",
        "returns",
        "reveal",
        "reveals",
        "seq",
        "set",
        "static",
        "string",
        "then",
        "this",
        "trait",
        "true",
        "twostate",
        "type",
        "unchanged",
        "var",
        "while",
        "witness",
        "yield",
        "yields",
    }
)

_UUID_NAMESPACES: Final[Mapping[str, str]] = types.MappingProxyType(
    {
        "UUID_NAMESPACE_DNS": "6ba7b810-9dad-11d1-80b4-00c04fd430c8",
        "UUID_NAMESPACE_URL": "6ba7b811-9dad-11d1-80b4-00c04fd430c8",
        "UUID_NAMESPACE_OID": "6ba7b812-9dad-11d1-80b4-00c04fd430c8",
        "UUID_NAMESPACE_X500": "6ba7b814-9dad-11d1-80b4-00c04fd430c8",
    }
)

_INT_BOUNDARY_SEEDS: Final[tuple[int, ...]] = (
    0,
    1,
    -1,
    2,
    -2,
    100,
    -100,
    2**53 + 3,
)

_FLOAT_BOUNDARY_SEEDS: Final[tuple[float, ...]] = (
    0.0,
    -0.0,
    1.0,
    -1.0,
    0.5,
    1e-9,
    float("nan"),
    float("inf"),
    float("-inf"),
)

_DECIMAL_BOUNDARY_SEEDS: Final[tuple[Decimal, ...]] = (
    Decimal("0"),
    Decimal("1"),
    Decimal("-1"),
    Decimal("0." + "9" * 29),
    Decimal("Infinity"),
    Decimal("-Infinity"),
    Decimal("NaN"),
)

_STR_BOUNDARY_SEEDS: Final[tuple[str, ...]] = (
    "",
    " ",
    "a",
    "abc",
    "ABC",
    "ß",
    "É",
    "İ",
    "Σ",
    "ΟΣ",
    "ΟΣΑ",
    "ÁΣ́",
    "ÁΣ́B",
    "𐐀",
    "ﬃ",
    "²",
    "Ⅻ",
    "٣",
    "a@b.com",
    "../etc/passwd",
)

_BYTES_BOUNDARY_SEEDS: Final[tuple[bytes, ...]] = (
    b"",
    b"a",
    b"\x00\xff",
    b"hello",
)

_UUID_BOUNDARY_SEEDS: Final[tuple[UUID, ...]] = (
    UUID(int=0),
    UUID("12345678-1234-5678-1234-567812345678"),
    UUID("ffffffff-ffff-ffff-ffff-ffffffffffff"),
)

_DATE_BOUNDARY_SEEDS: Final[tuple[date, ...]] = (
    date(1970, 1, 1),
    date(2025, 1, 1),
    date(2025, 6, 15),
    date.min,
    date.max,
)

_DATETIME_BOUNDARY_SEEDS: Final[tuple[datetime, ...]] = (
    datetime(1970, 1, 1, 0, 0, 0, tzinfo=UTC),
    datetime(2025, 1, 1, 12, 30, 0, tzinfo=UTC),
    datetime(2025, 6, 15, 23, 59, 59, tzinfo=UTC),
    datetime(1970, 1, 1, 0, 0, 0),
    datetime(2025, 1, 1, 0, 0, 0),
    datetime(2025, 6, 15, 12, 0, 0),
)

_TIME_BOUNDARY_SEEDS: Final[tuple[time, ...]] = (
    time(0, 0, 0),
    time(12, 0, 0),
    time(23, 59, 59),
)

_TIMEDELTA_BOUNDARY_SEEDS: Final[tuple[timedelta, ...]] = (
    timedelta(0),
    timedelta(seconds=1),
    timedelta(days=1),
    timedelta(microseconds=1),
    timedelta(days=-1),
)

_MODULE_DECL_RE: Final[re.Pattern[str]] = re.compile(r"^\s*module\s+([A-Za-z_]\w*)\s*\{")
_ABSTRACT_TYPE_RE: Final[re.Pattern[str]] = re.compile(
    r"^(\s*)type\s+([A-Za-z_]\w*)\s*\([^)]*\)\s*$"
)
_BODYLESS_CONST_RE: Final[re.Pattern[str]] = re.compile(
    r"^(\s*)const\s+(UUID_NAMESPACE_(?:URL|DNS|OID|X500))\s*:\s*UUID\s*$"
)
_AXIOM_DECL_RE: Final[re.Pattern[str]] = re.compile(
    r"^(\s*)(static\s+)?(function|predicate|method)\s+\{:axiom\}\s+([A-Za-z_]\w*)(.*)$"
)
_ENUM_VALUE_HELPER_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Z]\w*_value$")
_ENUM_PARSE_HELPER_RE: Final[re.Pattern[str]] = re.compile(r"^Parse[A-Z]\w*$")
_DATATYPE_HEADER_RE: Final[re.Pattern[str]] = re.compile(
    r"^\s*datatype\s+([A-Za-z_]\w*)(?:<([^>]*)>)?\s*=(.*)$"
)
_FN_HEADER_RE: Final[re.Pattern[str]] = re.compile(
    r"^\s*(ghost\s+)?(static\s+)?(function|predicate|method)\s+(\{:axiom\}\s+)?([A-Za-z_]\w*)(?:<[^>]*>)?\s*\("
)
_STR_LITERAL_RE: Final[re.Pattern[str]] = re.compile(r'"((?:[^"\\]|\\.)*)"')


# ---------------------------------------------------------------------------
# Internal exceptions & safe outcome capture (zero broad `except Exception:`)
# ---------------------------------------------------------------------------


class _NonFiniteValueError(ValueError):
    """Raised when a Python float/Decimal is NaN or Inf and cannot be converted to Dafny real."""


class _UnimplementedAxiomError(RuntimeError):
    """Raised when a compiled Dafny model calls an unbound user {:axiom} function."""


class _ConversionError(TypeError):
    """Raised when a Python value cannot be converted to the expected Dafny type."""


class _GenerationError(RuntimeError):
    """Raised when a typed value cannot be synthesized for a parameter."""


@dataclass(slots=True)
class _OutcomeCapture:
    """Context manager that captures any Exception without a broad `except Exception:` block."""

    error: Exception | None = None

    def __enter__(self) -> _OutcomeCapture:
        self.error = None
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc_val: BaseException | None,
        exc_tb: types.TracebackType | None,
    ) -> bool:
        if exc_val is not None and isinstance(exc_val, Exception):
            self.error = exc_val
            return True
        return False


@dataclass(frozen=True, slots=True)
class _CommandResult:
    returncode: int
    stdout: str
    stderr: str


# ---------------------------------------------------------------------------
# Public schema and report data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class DafnyType:
    """Parsed representation of a Dafny type expression."""

    kind: str
    args: tuple[DafnyType, ...] = ()

    def format(self) -> str:
        if self.kind == "tuple":
            return "(" + ", ".join(a.format() for a in self.args) + ")"
        if self.args:
            return f"{self.kind}<{', '.join(a.format() for a in self.args)}>"
        return self.kind


@dataclass(frozen=True, slots=True)
class DafnyField:
    name: str
    dafny_type: DafnyType
    has_default: bool = False


@dataclass(frozen=True, slots=True)
class DafnyVariant:
    name: str
    fields: tuple[DafnyField, ...] = ()


@dataclass(frozen=True, slots=True)
class DafnyParam:
    name: str
    dafny_type: DafnyType
    has_default: bool = False


@dataclass(frozen=True, slots=True)
class DafnyFunctionSig:
    name: str
    kind: Literal["function", "predicate", "method"]
    is_axiom: bool
    params: tuple[DafnyParam, ...]
    return_type: DafnyType
    requires: tuple[str, ...] = ()
    ensures: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class DafnyDatatype:
    name: str
    type_params: tuple[str, ...]
    variants: tuple[DafnyVariant, ...]
    methods: tuple[DafnyFunctionSig, ...] = ()

    @property
    def is_single_record(self) -> bool:
        return len(self.variants) == 1 and self.variants[0].name == self.name


@dataclass(frozen=True, slots=True)
class DafnyModuleSchema:
    module_name: str
    time_unit_us: bool
    datatypes: Mapping[str, DafnyDatatype]
    functions: Mapping[str, DafnyFunctionSig]
    abstract_types: tuple[str, ...]
    prelude_axioms: tuple[str, ...]
    user_axioms: tuple[str, ...]
    mined_strings: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Divergence:
    function_name: str
    kind: DivergenceKind
    inputs_repr: Mapping[str, str]
    python_outcome: str
    dafny_outcome: str
    details: str
    minimized: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "kind": self.kind,
            "inputs": dict(self.inputs_repr),
            "python_outcome": self.python_outcome,
            "dafny_outcome": self.dafny_outcome,
            "details": self.details,
            "minimized": self.minimized,
        }


@dataclass(frozen=True, slots=True)
class FunctionDiffReport:
    name: str
    status: FunctionStatus
    tested_inputs: int
    precondition_filtered: int = 0
    non_finite_checked: int = 0
    skip_reason: str | None = None
    divergences: tuple[Divergence, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "status": self.status,
            "tested_inputs": self.tested_inputs,
            "precondition_filtered": self.precondition_filtered,
            "non_finite_checked": self.non_finite_checked,
            "skip_reason": self.skip_reason,
            "divergences": [d.to_dict() for d in self.divergences],
        }


@dataclass(frozen=True, slots=True)
class ModuleDiffReport:
    module_path: str
    dfy_gen_path: str
    dafny_module_name: str
    seed: int
    samples_per_function: int
    axiom_functions: tuple[str, ...]
    functions: tuple[FunctionDiffReport, ...]
    errors: tuple[str, ...] = ()

    @property
    def total_divergences(self) -> int:
        return sum(len(fn.divergences) for fn in self.functions)

    @property
    def has_divergences(self) -> bool:
        return self.total_divergences > 0 or bool(self.errors)

    def to_dict(self) -> dict[str, Any]:
        return {
            "module_path": self.module_path,
            "dfy_gen_path": self.dfy_gen_path,
            "dafny_module_name": self.dafny_module_name,
            "seed": self.seed,
            "samples_per_function": self.samples_per_function,
            "axiom_functions": list(self.axiom_functions),
            "total_divergences": self.total_divergences,
            "functions": [fn.to_dict() for fn in self.functions],
            "errors": list(self.errors),
        }

    def format_human(self) -> str:
        lines: list[str] = [
            f"leesh verify-diff: {self.module_path} (Dafny module: {self.dafny_module_name}, "
            f"seed={self.seed}, samples={self.samples_per_function})"
        ]
        if self.axiom_functions:
            lines.append(f"  user {{:axiom}} functions: {', '.join(self.axiom_functions)}")
        for err in self.errors:
            lines.append(f"  ERROR: {err}")
        for fn in self.functions:
            tag = fn.status.upper()
            extra_parts: list[str] = [f"tested={fn.tested_inputs}"]
            if fn.precondition_filtered:
                extra_parts.append(f"filtered={fn.precondition_filtered}")
            if fn.non_finite_checked:
                extra_parts.append(f"non_finite={fn.non_finite_checked}")
            if fn.skip_reason:
                extra_parts.append(f"reason={fn.skip_reason}")
            lines.append(f"  [{tag}] {fn.name} ({', '.join(extra_parts)})")
            for div in fn.divergences:
                min_tag = " [minimized]" if div.minimized else ""
                lines.append(f"    DIVERGENCE {div.kind}{min_tag}: {div.details}")
                args_str = ", ".join(f"{k}={v}" for k, v in div.inputs_repr.items())
                lines.append(f"      witness: ({args_str})")
                lines.append(f"      python:  {div.python_outcome}")
                lines.append(f"      dafny:   {div.dafny_outcome}")
        summary = (
            f"Summary: {len(self.functions)} callable(s), {self.total_divergences} divergence(s)"
        )
        if self.errors:
            summary += f", {len(self.errors)} error(s)"
        lines.append(summary)
        return "\n".join(lines)


# ---------------------------------------------------------------------------
# Subprocess runner via asyncio (no `subprocess` import in shell layer)
# ---------------------------------------------------------------------------


async def _exec_command_async(
    argv: Sequence[str],
    cwd: Path | None,
    extra_env_pairs: tuple[tuple[str, str], ...],
) -> _CommandResult:
    cmd = list(argv)
    if extra_env_pairs and os.name != "nt":
        env_bin = shutil.which("env")
        if env_bin is not None:
            assignments = [f"{k}={v}" for k, v in extra_env_pairs]
            cmd = [env_bin, *assignments, *cmd]
    proc = await asyncio.create_subprocess_exec(
        *cmd,
        cwd=str(cwd) if cwd is not None else None,
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE,
    )
    stdout_bytes, stderr_bytes = await proc.communicate()
    return _CommandResult(
        returncode=proc.returncode if proc.returncode is not None else 1,
        stdout=stdout_bytes.decode("utf-8", errors="replace"),
        stderr=stderr_bytes.decode("utf-8", errors="replace"),
    )


def _run_command(
    argv: Sequence[str],
    *,
    cwd: Path | None = None,
    extra_env_pairs: tuple[tuple[str, str], ...] = (),
) -> _CommandResult:
    return asyncio.run(_exec_command_async(argv, cwd, extra_env_pairs))


def _find_leesh_binary() -> Path | None:
    name = "leesh-rust.exe" if os.name == "nt" else "leesh-rust"
    bundled = Path(__file__).parent / "_bin" / name
    if bundled.is_file():
        return bundled
    found = shutil.which("leesh")
    return Path(found) if found is not None else None


def _find_dafny_binary(explicit: str | Path | None) -> Path | None:
    if explicit is not None:
        candidate = Path(explicit)
        return candidate if candidate.is_file() else None
    found = shutil.which("dafny")
    if found is not None:
        return Path(found)
    cached = Path.home() / ".cache" / "leesh" / "dafny" / "4.11.0" / "dafny" / "dafny"
    if cached.is_file():
        return cached
    return None


def _detect_project_root(module_path: Path, explicit_root: Path | None) -> Path:
    if explicit_root is not None:
        return explicit_root.resolve()
    cur = module_path.resolve().parent
    for parent in (cur, *cur.parents):
        if (parent / "leesh.toml").is_file() or (parent / "pyproject.toml").is_file():
            return parent
    return module_path.resolve().parent


# ---------------------------------------------------------------------------
# Dafny type parser & .dfy.gen parser / preprocessor
# ---------------------------------------------------------------------------


def _split_top_level(text: str, sep: str) -> list[str]:
    parts: list[str] = []
    depth_angle = 0
    depth_paren = 0
    depth_bracket = 0
    depth_brace = 0
    in_str = False
    escaped = False
    start = 0
    for idx, ch in enumerate(text):
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "<":
            depth_angle += 1
        elif ch == ">" and depth_angle > 0:
            depth_angle -= 1
        elif ch == "(":
            depth_paren += 1
        elif ch == ")" and depth_paren > 0:
            depth_paren -= 1
        elif ch == "[":
            depth_bracket += 1
        elif ch == "]" and depth_bracket > 0:
            depth_bracket -= 1
        elif ch == "{":
            depth_brace += 1
        elif ch == "}" and depth_brace > 0:
            depth_brace -= 1
        elif (
            ch == sep
            and depth_angle == 0
            and depth_paren == 0
            and depth_bracket == 0
            and depth_brace == 0
        ):
            parts.append(text[start:idx])
            start = idx + 1
    parts.append(text[start:])
    return parts


def parse_dafny_type(raw: str) -> DafnyType:
    """Parse a Dafny type string such as `Result<Unit, BindingValidationError>`."""
    text = raw.strip()
    if text.startswith("(") and text.endswith(")"):
        inner = text[1:-1].strip()
        if not inner:
            return DafnyType("Unit")
        elems = [parse_dafny_type(part) for part in _split_top_level(inner, ",") if part.strip()]
        if len(elems) == 1:
            return elems[0]
        return DafnyType("tuple", tuple(elems))
    lt_idx = text.find("<")
    if lt_idx != -1 and text.endswith(">"):
        head = text[:lt_idx].strip()
        inner = text[lt_idx + 1 : -1]
        args = tuple(
            parse_dafny_type(part) for part in _split_top_level(inner, ",") if part.strip()
        )
        return DafnyType(head, args)
    return DafnyType(text)


def _strip_dafny_line_comment(line: str) -> str:
    in_str = False
    escaped = False
    for idx, ch in enumerate(line):
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "/" and idx + 1 < len(line) and line[idx + 1] == "/":
            return line[:idx]
    return line


def _find_matching_delim(text: str, open_idx: int, open_ch: str, close_ch: str) -> int:
    depth = 0
    in_str = False
    escaped = False
    for idx in range(open_idx, len(text)):
        ch = text[idx]
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return idx
    return -1


def _parse_field_or_param_list(text: str) -> tuple[DafnyField, ...]:
    trimmed = text.strip()
    if not trimmed:
        return ()
    result: list[DafnyField] = []
    for raw_item in _split_top_level(trimmed, ","):
        item = raw_item.strip()
        if not item:
            continue
        has_default = False
        default_split = _find_top_level_token(item, ":=")
        if default_split != -1:
            has_default = True
            item = item[:default_split].strip()
        colon_idx = _find_top_level_char(item, ":")
        if colon_idx == -1:
            continue
        name = item[:colon_idx].strip()
        ty_str = item[colon_idx + 1 :].strip()
        result.append(
            DafnyField(name=name, dafny_type=parse_dafny_type(ty_str), has_default=has_default)
        )
    return tuple(result)


def _find_top_level_char(text: str, target: str) -> int:
    depth_angle = 0
    depth_paren = 0
    in_str = False
    escaped = False
    for idx, ch in enumerate(text):
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "<":
            depth_angle += 1
        elif ch == ">" and depth_angle > 0:
            depth_angle -= 1
        elif ch == "(":
            depth_paren += 1
        elif ch == ")" and depth_paren > 0:
            depth_paren -= 1
        elif ch == target and depth_angle == 0 and depth_paren == 0:
            return idx
    return -1


def _find_top_level_token(text: str, token: str) -> int:
    depth_angle = 0
    depth_paren = 0
    depth_brace = 0
    in_str = False
    escaped = False
    tlen = len(token)
    for idx, ch in enumerate(text):
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "<":
            depth_angle += 1
        elif ch == ">" and depth_angle > 0:
            depth_angle -= 1
        elif ch == "(":
            depth_paren += 1
        elif ch == ")" and depth_paren > 0:
            depth_paren -= 1
        elif ch == "{":
            depth_brace += 1
        elif ch == "}" and depth_brace > 0:
            depth_brace -= 1
        elif (
            depth_angle == 0
            and depth_paren == 0
            and depth_brace == 0
            and text[idx : idx + tlen] == token
        ):
            return idx
    return -1


def _parse_return_type(
    after_params: str, kind: Literal["function", "predicate", "method"]
) -> DafnyType:
    tail = after_params.strip()
    if kind == "predicate":
        return DafnyType("bool")
    if kind == "method":
        ret_match = re.search(r"returns\s*\(", tail)
        if ret_match is not None:
            start = ret_match.end() - 1
            end = _find_matching_delim(tail, start, "(", ")")
            if end != -1:
                inner = tail[start + 1 : end].strip()
                colon_idx = _find_top_level_char(inner, ":")
                if colon_idx != -1:
                    return parse_dafny_type(inner[colon_idx + 1 :].strip())
        return DafnyType("Unit")
    if tail.startswith(":"):
        ret_part = tail[1:].strip()
        if ret_part.startswith("("):
            close_idx = _find_matching_delim(ret_part, 0, "(", ")")
            if close_idx != -1:
                inner = ret_part[1:close_idx].strip()
                colon_idx = _find_top_level_char(inner, ":")
                if colon_idx != -1:
                    return parse_dafny_type(inner[colon_idx + 1 :].strip())
                return parse_dafny_type(ret_part[: close_idx + 1])
        # Strip trailing '{' if on same line
        brace_idx = _find_top_level_char(ret_part, "{")
        if brace_idx != -1:
            ret_part = ret_part[:brace_idx].strip()
        return parse_dafny_type(ret_part)
    return DafnyType("Unit")


def _parse_variants(body: str) -> tuple[DafnyVariant, ...]:
    variants: list[DafnyVariant] = []
    for raw_variant in _split_top_level(body, "|"):
        item = raw_variant.strip()
        if not item:
            continue
        paren_idx = item.find("(")
        if paren_idx == -1:
            variants.append(DafnyVariant(name=item))
        else:
            vname = item[:paren_idx].strip()
            close_idx = _find_matching_delim(item, paren_idx, "(", ")")
            inner = item[paren_idx + 1 : close_idx] if close_idx != -1 else item[paren_idx + 1 :]
            vfields = _parse_field_or_param_list(inner)
            variants.append(DafnyVariant(name=vname, fields=vfields))
    return tuple(variants)


def _skip_braced_block(lines: Sequence[str], start_idx: int) -> int:
    depth = 0
    seen_open = False
    idx = start_idx
    while idx < len(lines):
        cleaned = _strip_dafny_line_comment(lines[idx])
        in_str = False
        escaped = False
        for ch in cleaned:
            if in_str:
                if escaped:
                    escaped = False
                elif ch == "\\":
                    escaped = True
                elif ch == '"':
                    in_str = False
                continue
            if ch == '"':
                in_str = True
            elif ch == "{":
                depth += 1
                seen_open = True
            elif ch == "}":
                depth -= 1
                if seen_open and depth <= 0:
                    return idx + 1
        idx += 1
    return idx


def _parse_function_at(lines: Sequence[str], start_idx: int) -> tuple[DafnyFunctionSig | None, int]:
    first = _strip_dafny_line_comment(lines[start_idx])
    match = _FN_HEADER_RE.match(first)
    if match is None:
        return None, start_idx + 1
    is_ghost = match.group(1) is not None
    kind_raw = match.group(3)
    kind: Literal["function", "predicate", "method"] = (
        "method"
        if kind_raw == "method"
        else ("predicate" if kind_raw == "predicate" else "function")
    )
    is_axiom = match.group(4) is not None
    name = match.group(5)

    # Accumulate header until matching ')' for parameter list
    buf = first
    idx = start_idx
    open_paren = buf.find("(", match.start(5))
    close_paren = _find_matching_delim(buf, open_paren, "(", ")")
    while close_paren == -1 and idx + 1 < len(lines):
        idx += 1
        buf += "\n" + _strip_dafny_line_comment(lines[idx])
        close_paren = _find_matching_delim(buf, open_paren, "(", ")")

    params_str = buf[open_paren + 1 : close_paren] if close_paren != -1 else ""
    after_params = buf[close_paren + 1 :] if close_paren != -1 else ""
    ret_type = _parse_return_type(after_params, kind)
    parsed_fields = _parse_field_or_param_list(params_str)
    params = tuple(
        DafnyParam(name=f.name, dafny_type=f.dafny_type, has_default=f.has_default)
        for f in parsed_fields
    )

    requires_list: list[str] = []
    ensures_list: list[str] = []
    has_body = "{" in after_params
    if has_body:
        next_idx = _skip_braced_block(lines, idx)
    else:
        idx += 1
        while idx < len(lines):
            stripped = _strip_dafny_line_comment(lines[idx]).strip()
            if not stripped:
                idx += 1
                continue
            if stripped.startswith("requires "):
                requires_list.append(stripped[len("requires ") :].strip())
                idx += 1
            elif stripped.startswith("ensures "):
                ensures_list.append(stripped[len("ensures ") :].strip())
                idx += 1
            elif stripped.startswith("decreases "):
                idx += 1
            elif stripped.startswith("{"):
                idx = _skip_braced_block(lines, idx)
                break
            elif stripped.startswith(("||", "&&", "==>", "<==>", "case ", "Some(", ")")):
                # Continuation of multi-line requires/ensures clause
                if ensures_list:
                    ensures_list[-1] = ensures_list[-1] + " " + stripped
                elif requires_list:
                    requires_list[-1] = requires_list[-1] + " " + stripped
                idx += 1
            else:
                break
        next_idx = idx

    if is_ghost:
        return None, next_idx
    return (
        DafnyFunctionSig(
            name=name,
            kind=kind,
            is_axiom=is_axiom,
            params=params,
            return_type=ret_type,
            requires=tuple(requires_list),
            ensures=tuple(ensures_list),
        ),
        next_idx,
    )


def _parse_datatype_at(lines: Sequence[str], start_idx: int) -> tuple[DafnyDatatype, int]:
    first = _strip_dafny_line_comment(lines[start_idx])
    match = _DATATYPE_HEADER_RE.match(first)
    if match is None:
        raise ValueError(f"Expected datatype declaration at line {start_idx + 1}")
    name = match.group(1)
    tp_raw = match.group(2) or ""
    type_params = tuple(p.strip() for p in tp_raw.split(",") if p.strip())
    rhs_parts: list[str] = [match.group(3)]
    paren_depth = match.group(3).count("(") - match.group(3).count(")")
    has_methods = False
    idx = start_idx + 1

    # Check if method block starts on first line
    if "{" in match.group(3) and paren_depth <= 0:
        brace_pos = match.group(3).find("{")
        rhs_parts = [match.group(3)[:brace_pos]]
        has_methods = True
        idx = start_idx
    else:
        while idx < len(lines):
            cleaned = _strip_dafny_line_comment(lines[idx])
            stripped = cleaned.strip()
            if paren_depth > 0:
                if (
                    stripped.endswith("{")
                    and (paren_depth + cleaned.count("(") - cleaned.count(")")) <= 0
                ):
                    brace_pos = cleaned.rfind("{")
                    rhs_parts.append(cleaned[:brace_pos])
                    paren_depth += cleaned[:brace_pos].count("(") - cleaned[:brace_pos].count(")")
                    has_methods = True
                    break
                rhs_parts.append(cleaned)
                paren_depth += cleaned.count("(") - cleaned.count(")")
                idx += 1
                continue
            if stripped.startswith("|"):
                if stripped.endswith("{") and (cleaned.count("(") - cleaned.count(")")) == 0:
                    brace_pos = cleaned.rfind("{")
                    rhs_parts.append(cleaned[:brace_pos])
                    has_methods = True
                    break
                rhs_parts.append(cleaned)
                paren_depth += cleaned.count("(") - cleaned.count(")")
                idx += 1
                continue
            if stripped == "{":
                has_methods = True
                break
            break

    variants = _parse_variants("\n".join(rhs_parts))
    methods: list[DafnyFunctionSig] = []
    if has_methods:
        end_idx = _skip_braced_block(lines, idx)
        inner_idx = idx + 1
        while inner_idx < end_idx - 1:
            inner_line = _strip_dafny_line_comment(lines[inner_idx])
            if _FN_HEADER_RE.match(inner_line):
                fn_sig, inner_idx = _parse_function_at(lines, inner_idx)
                if fn_sig is not None:
                    methods.append(fn_sig)
            else:
                inner_idx += 1
        idx = end_idx

    return (
        DafnyDatatype(
            name=name,
            type_params=type_params,
            variants=variants,
            methods=tuple(methods),
        ),
        idx,
    )


def _mine_string_literals(dfy_text: str) -> tuple[str, ...]:
    seen: dict[str, None] = {}
    for line in dfy_text.splitlines():
        cleaned = _strip_dafny_line_comment(line)
        for match in _STR_LITERAL_RE.finditer(cleaned):
            raw = match.group(1)
            if len(raw) <= 64 and "\\" not in raw:
                seen[raw] = None
                if len(seen) >= 40:
                    return tuple(seen.keys())
    return tuple(seen.keys())


def parse_dafny_module(dfy_text: str) -> DafnyModuleSchema:
    """Parse a `leesh verify gen` `.dfy.gen` file into a structured module schema."""
    lines = dfy_text.splitlines()
    module_name = "VerifiedModule"
    module_start = 0
    for idx, line in enumerate(lines):
        m = _MODULE_DECL_RE.match(line)
        if m is not None:
            module_name = m.group(1)
            module_start = idx + 1
            break

    time_unit_us = "86400000000" in dfy_text or "/ 1000000.0" in dfy_text or "* 1000000" in dfy_text

    datatypes: dict[str, DafnyDatatype] = {}
    functions: dict[str, DafnyFunctionSig] = {}
    abstract_types: list[str] = []
    prelude_axioms: list[str] = []
    user_axioms: list[str] = []

    idx = module_start
    while idx < len(lines):
        cleaned = _strip_dafny_line_comment(lines[idx])
        stripped = cleaned.strip()
        if not stripped or stripped == "}":
            idx += 1
            continue
        abs_m = _ABSTRACT_TYPE_RE.match(cleaned)
        if abs_m is not None:
            abstract_types.append(abs_m.group(2))
            idx += 1
            continue
        if stripped.startswith("lemma "):
            # Skip lemma declaration & body
            if "{" in stripped:
                idx = _skip_braced_block(lines, idx)
            else:
                idx += 1
                while idx < len(lines):
                    ls = _strip_dafny_line_comment(lines[idx]).strip()
                    if ls.startswith("{"):
                        idx = _skip_braced_block(lines, idx)
                        break
                    if ls.startswith(
                        ("requires ", "ensures ", "decreases ", "||", "&&", "==>", "<==>")
                    ):
                        idx += 1
                    else:
                        break
            continue
        if _DATATYPE_HEADER_RE.match(cleaned):
            dt, idx = _parse_datatype_at(lines, idx)
            datatypes[dt.name] = dt
            continue
        if _FN_HEADER_RE.match(cleaned):
            fn_sig, idx = _parse_function_at(lines, idx)
            if fn_sig is not None:
                functions[fn_sig.name] = fn_sig
                if fn_sig.is_axiom:
                    if fn_sig.name in _PRELUDE_AXIOMS:
                        prelude_axioms.append(fn_sig.name)
                    else:
                        user_axioms.append(fn_sig.name)
            continue
        idx += 1

    return DafnyModuleSchema(
        module_name=module_name,
        time_unit_us=time_unit_us,
        datatypes=types.MappingProxyType(datatypes),
        functions=types.MappingProxyType(functions),
        abstract_types=tuple(abstract_types),
        prelude_axioms=tuple(prelude_axioms),
        user_axioms=tuple(user_axioms),
        mined_strings=_mine_string_literals(dfy_text),
    )


def preprocess_dafny_for_py(dfy_text: str) -> str:
    """Rewrite abstract types and `{:axiom}` stubs so `dafny translate py` compiles cleanly."""
    out_lines: list[str] = []
    for line in dfy_text.splitlines():
        abs_m = _ABSTRACT_TYPE_RE.match(line)
        if abs_m is not None:
            indent, tname = abs_m.group(1), abs_m.group(2)
            if tname == "Bytes":
                out_lines.append(f"{indent}type Bytes = seq<int>")
            else:
                out_lines.append(f"{indent}type {tname} = string")
            continue
        const_m = _BODYLESS_CONST_RE.match(line)
        if const_m is not None:
            indent, cname = const_m.group(1), const_m.group(2)
            val = _UUID_NAMESPACES[cname]
            out_lines.append(f'{indent}const {cname}: UUID := "{val}"')
            continue
        ax_m = _AXIOM_DECL_RE.match(line)
        if ax_m is not None:
            indent = ax_m.group(1)
            static_kw = ax_m.group(2) or ""
            decl_kw = ax_m.group(3)
            fname = ax_m.group(4)
            rest = ax_m.group(5)
            ns = "leesh_prelude" if fname in _PRELUDE_AXIOMS else "leesh_user_axiom"
            extern_attr = f'{{:extern "{ns}", "{fname}"}}'
            out_lines.append(f"{indent}{static_kw}{decl_kw} {{:axiom}} {extern_attr} {fname}{rest}")
            continue
        out_lines.append(line)
    return "\n".join(out_lines) + "\n"


# ---------------------------------------------------------------------------
# Dafny Python identifier mangling & runtime bridge
# ---------------------------------------------------------------------------


def _dafny_py_mangle(ident: str) -> str:
    doubled = ident.replace("_", "__")
    if keyword.iskeyword(doubled):
        return doubled + "_"
    return doubled


def _dafny_name_to_python_candidates(dafny_name: str) -> tuple[str, ...]:
    candidates: list[str] = [dafny_name]
    if dafny_name.startswith("py_"):
        candidates.append(dafny_name[2:])
    if dafny_name.endswith("_") and dafny_name[:-1] in _DAFNY_RESERVED:
        candidates.append(dafny_name[:-1])
    return tuple(candidates)


def _dafny_str_to_py(seq_val: Any) -> str:
    if isinstance(seq_val, str):
        return seq_val
    return "".join(str(ch) for ch in seq_val)


def _py_str_to_dafny(dafny_rt: Any, text: str) -> Any:
    return dafny_rt.SeqWithoutIsStrInference(map(dafny_rt.CodePoint, text))


def _py_datetime_to_dafny_int(dt: datetime, time_unit_us: bool) -> int:
    normalized = dt.astimezone(UTC) if dt.tzinfo is not None else dt
    day_units = 86_400_000_000 if time_unit_us else 86_400
    sod = normalized.hour * 3600 + normalized.minute * 60 + normalized.second
    units = sod * 1_000_000 + normalized.microsecond if time_unit_us else sod
    return normalized.date().toordinal() * day_units + units


def _py_time_to_dafny_int(val: time, time_unit_us: bool) -> int:
    sod = val.hour * 3600 + val.minute * 60 + val.second
    return sod * 1_000_000 + val.microsecond if time_unit_us else sod


def _py_timedelta_to_dafny_int(td: timedelta, time_unit_us: bool) -> int:
    total_sec = td.days * 86_400 + td.seconds
    if time_unit_us:
        return total_sec * 1_000_000 + td.microseconds
    return total_sec


def _get_attr_optional(obj: Any, attr: str) -> tuple[bool, Any]:
    try:
        return True, getattr(obj, attr)
    except AttributeError:
        return False, None


def _bind_prelude_externs(dafny_mod: types.ModuleType, dafny_rt: Any) -> None:
    def _strip_casefold(s: Any) -> Any:
        return _py_str_to_dafny(dafny_rt, _dafny_str_to_py(s).strip().casefold())

    def _strip(s: Any) -> Any:
        return _py_str_to_dafny(dafny_rt, _dafny_str_to_py(s).strip())

    def _rstrip(s: Any, chars: Any) -> Any:
        cs = _dafny_str_to_py(chars)
        return _py_str_to_dafny(dafny_rt, _dafny_str_to_py(s).rstrip(cs if cs else None))

    def _lstrip(s: Any, chars: Any) -> Any:
        cs = _dafny_str_to_py(chars)
        return _py_str_to_dafny(dafny_rt, _dafny_str_to_py(s).lstrip(cs if cs else None))

    def _replace_str(s: Any, old_s: Any, new_s: Any) -> Any:
        return _py_str_to_dafny(
            dafny_rt,
            _dafny_str_to_py(s).replace(_dafny_str_to_py(old_s), _dafny_str_to_py(new_s)),
        )

    def _collapse_whitespace(s: Any) -> Any:
        return _py_str_to_dafny(dafny_rt, " ".join(_dafny_str_to_py(s).split()))

    def _format_date_iso(d: Any) -> Any:
        return _py_str_to_dafny(dafny_rt, date.fromordinal(int(d)).isoformat())

    def _int_to_string(n: Any) -> Any:
        return _py_str_to_dafny(dafny_rt, str(int(n)))

    def _real_to_string(r: Any) -> Any:
        if isinstance(r, Fraction):
            if r.denominator == 1:
                return _py_str_to_dafny(dafny_rt, str(r.numerator))
            return _py_str_to_dafny(dafny_rt, str(float(r)))
        return _py_str_to_dafny(dafny_rt, str(r))

    def _uuid_hex(u: Any) -> Any:
        return _py_str_to_dafny(dafny_rt, UUID(_dafny_str_to_py(u)).hex)

    def _uuid_to_string(u: Any) -> Any:
        return _py_str_to_dafny(dafny_rt, str(UUID(_dafny_str_to_py(u))))

    def _parse_uuid(s: Any) -> Any:
        opt_some = dafny_mod.__dict__["Option_Some"]
        opt_none = dafny_mod.__dict__["Option_None"]
        try:
            parsed = UUID(_dafny_str_to_py(s))
        except ValueError:
            return opt_none()
        return opt_some(_py_str_to_dafny(dafny_rt, str(parsed)))

    def _uuid5(ns: Any, name: Any) -> Any:
        return _py_str_to_dafny(
            dafny_rt, str(uuid5(UUID(_dafny_str_to_py(ns)), _dafny_str_to_py(name)))
        )

    def _uuid_ord(u: Any) -> int:
        return UUID(_dafny_str_to_py(u)).int

    def _uuid_lt(a: Any, b: Any) -> bool:
        return UUID(_dafny_str_to_py(a)) < UUID(_dafny_str_to_py(b))

    def _py_truthy(x: Any) -> bool:
        has_is_none, is_none = _get_attr_optional(x, "is_None")
        if has_is_none and is_none:
            return False
        has_is_some, is_some = _get_attr_optional(x, "is_Some")
        if has_is_some and is_some:
            return _py_truthy(x.value)
        has_is_unit, is_unit = _get_attr_optional(x, "is_Unit")
        if has_is_unit and is_unit:
            return False
        if isinstance(x, (bool, int, Fraction)):
            return bool(x)
        try:
            return len(x) > 0
        except TypeError:
            return True

    def _map_keys_seq(m: Any) -> Any:
        return dafny_rt.SeqWithoutIsStrInference(list(dict.keys(m)))

    def _set_to_seq(s: Any) -> Any:
        return dafny_rt.SeqWithoutIsStrInference(list(s))

    prelude_map: dict[str, Callable[..., Any]] = {
        "leesh_prelude_StripCasefold": _strip_casefold,
        "leesh_prelude_Strip": _strip,
        "leesh_prelude_Rstrip": _rstrip,
        "leesh_prelude_Lstrip": _lstrip,
        "leesh_prelude_ReplaceStr": _replace_str,
        "leesh_prelude_CollapseWhitespace": _collapse_whitespace,
        "leesh_prelude_FormatDateIso": _format_date_iso,
        "leesh_prelude_IntToString": _int_to_string,
        "leesh_prelude_RealToString": _real_to_string,
        "leesh_prelude_UuidHex": _uuid_hex,
        "leesh_prelude_UuidToString": _uuid_to_string,
        "leesh_prelude_ParseUuid": _parse_uuid,
        "leesh_prelude_Uuid5": _uuid5,
        "leesh_prelude_UuidOrd": _uuid_ord,
        "leesh_prelude_UuidLt": _uuid_lt,
        "leesh_prelude_PyTruthy": _py_truthy,
        "leesh_prelude_MapKeysSeq": _map_keys_seq,
        "leesh_prelude_SetToSeq": _set_to_seq,
    }
    for attr_name, fn in prelude_map.items():
        setattr(dafny_mod, attr_name, fn)


def _bind_user_axiom_externs(
    dafny_mod: types.ModuleType,
    dafny_rt: Any,
    schema: DafnyModuleSchema,
    py_mod: types.ModuleType,
) -> None:
    for axiom_name in schema.user_axioms:
        sig = schema.functions.get(axiom_name)
        py_fn = _find_python_callable(py_mod, axiom_name)
        if sig is not None and py_fn is not None:
            setattr(
                dafny_mod,
                f"leesh_user_axiom_{axiom_name}",
                _make_user_axiom_bridge(sig, py_fn, dafny_mod, dafny_rt, schema),
            )
        else:
            setattr(
                dafny_mod,
                f"leesh_user_axiom_{axiom_name}",
                _make_unimplemented_axiom_stub(axiom_name),
            )


def _make_unimplemented_axiom_stub(axiom_name: str) -> Callable[..., Any]:
    def _stub(*_args: Any) -> Any:
        raise _UnimplementedAxiomError(f"Unimplemented {{:axiom}} function: {axiom_name}")

    return _stub


def _make_user_axiom_bridge(
    sig: DafnyFunctionSig,
    py_fn: Callable[..., Any],
    dafny_mod: types.ModuleType,
    dafny_rt: Any,
    schema: DafnyModuleSchema,
) -> Callable[..., Any]:
    def _bridge(*dfy_args: Any) -> Any:
        py_args = [
            _dafny_to_py_best_effort(arg, param.dafny_type, schema)
            for arg, param in zip(dfy_args, sig.params, strict=True)
        ]
        result = py_fn(*py_args)
        return _py_to_dafny(result, sig.return_type, dafny_mod, dafny_rt, schema)

    return _bridge


def _dafny_to_py_best_effort(val: Any, dafny_ty: DafnyType, schema: DafnyModuleSchema) -> Any:
    k = dafny_ty.kind
    if k == "int":
        return int(val)
    if k == "bool":
        return bool(val)
    if k == "real":
        if isinstance(val, Fraction):
            if val.denominator == 1:
                return Decimal(val.numerator)
            return Decimal(val.numerator) / Decimal(val.denominator)
        return Decimal(str(val))
    if k == "string":
        return _dafny_str_to_py(val)
    if k == "UUID":
        return UUID(_dafny_str_to_py(val))
    if k == "Bytes":
        return bytes(int(b) for b in val)
    if k == "Date":
        return date.fromordinal(int(val))
    if k == "TimeDelta":
        if schema.time_unit_us:
            return timedelta(microseconds=int(val))
        return timedelta(seconds=int(val))
    if k == "Option" and dafny_ty.args:
        if val.is_None:
            return None
        return _dafny_to_py_best_effort(val.value, dafny_ty.args[0], schema)
    if k == "seq" and dafny_ty.args:
        return [_dafny_to_py_best_effort(x, dafny_ty.args[0], schema) for x in val]
    if k == "set" and dafny_ty.args:
        return {_dafny_to_py_best_effort(x, dafny_ty.args[0], schema) for x in val}
    if k == "map" and len(dafny_ty.args) == 2:
        return {
            _dafny_to_py_best_effort(key, dafny_ty.args[0], schema): _dafny_to_py_best_effort(
                v, dafny_ty.args[1], schema
            )
            for key, v in dict.items(val)
        }
    if k == "tuple":
        return tuple(
            _dafny_to_py_best_effort(item, sub_ty, schema)
            for item, sub_ty in zip(val, dafny_ty.args, strict=True)
        )
    return val


# ---------------------------------------------------------------------------
# Python -> Dafny value conversion
# ---------------------------------------------------------------------------


def _extract_py_field(obj: Any, field_name: str) -> Any:
    for candidate in _dafny_name_to_python_candidates(field_name):
        found, value = _get_attr_optional(obj, candidate)
        if found:
            return value
    raise _ConversionError(f"Object {type(obj).__name__} has no field matching `{field_name}`")


def _match_union_variant(
    val: Any, dt: DafnyDatatype
) -> tuple[DafnyVariant, tuple[Any, ...]] | None:
    cls_name = type(val).__name__
    for variant in dt.variants:
        if variant.name == cls_name:
            if not variant.fields:
                return variant, ()
            return variant, tuple(_extract_py_field(val, f.name) for f in variant.fields)
    # Primitive / compound union wrappers (e.g., ChannelJsonValue)
    for variant in dt.variants:
        vname = variant.name
        if len(variant.fields) != 1:
            continue
        if vname == "Bool" and isinstance(val, bool):
            return variant, (val,)
        if vname == "Int" and isinstance(val, int) and not isinstance(val, bool):
            return variant, (val,)
        if vname == "Real" and isinstance(val, (float, Decimal)):
            return variant, (val,)
        if vname == "Str" and isinstance(val, str):
            return variant, (val,)
        if vname == "Bytes" and isinstance(val, bytes):
            return variant, (val,)
        if vname == "UUID" and isinstance(val, UUID):
            return variant, (val,)
        if vname == "Date" and isinstance(val, date) and not isinstance(val, datetime):
            return variant, (val,)
        if vname == "DateTime" and isinstance(val, datetime):
            return variant, (val,)
        if vname == "TimeDelta" and isinstance(val, timedelta):
            return variant, (val,)
        if vname.startswith("Seq_") and isinstance(val, (list, tuple)):
            return variant, (val,)
        if vname.startswith("Set_") and isinstance(val, (set, frozenset)):
            return variant, (val,)
        if vname.startswith("Map_") and isinstance(val, Mapping):
            return variant, (val,)
    return None


def _py_to_dafny(
    val: Any,
    dafny_ty: DafnyType,
    dafny_mod: types.ModuleType,
    dafny_rt: Any,
    schema: DafnyModuleSchema,
) -> Any:
    k = dafny_ty.kind
    if k == "Unit":
        ctor = dafny_mod.__dict__["Unit_Unit"]
        return ctor()
    if k == "bool":
        return bool(val)
    if k == "int":
        if isinstance(val, bool) or not isinstance(val, int):
            raise _ConversionError(f"Expected int, got {type(val).__name__}")
        return val
    if k == "real":
        if isinstance(val, bool):
            raise _ConversionError("Expected real, got bool")
        if isinstance(val, float):
            if not math.isfinite(val):
                raise _NonFiniteValueError(f"Non-finite float: {val!r}")
            frac = Fraction(val)
            return dafny_rt.BigRational(frac.numerator, frac.denominator)
        if isinstance(val, Decimal):
            if not val.is_finite():
                raise _NonFiniteValueError(f"Non-finite Decimal: {val!r}")
            frac = Fraction(val)
            return dafny_rt.BigRational(frac.numerator, frac.denominator)
        if isinstance(val, int):
            return dafny_rt.BigRational(val, 1)
        raise _ConversionError(f"Expected real-compatible value, got {type(val).__name__}")
    if k == "string":
        if not isinstance(val, str):
            raise _ConversionError(f"Expected str, got {type(val).__name__}")
        return _py_str_to_dafny(dafny_rt, val)
    if k == "UUID":
        if isinstance(val, UUID):
            return _py_str_to_dafny(dafny_rt, str(val))
        if isinstance(val, str):
            return _py_str_to_dafny(dafny_rt, val)
        raise _ConversionError(f"Expected UUID, got {type(val).__name__}")
    if k == "Bytes":
        if not isinstance(val, (bytes, bytearray)):
            raise _ConversionError(f"Expected bytes, got {type(val).__name__}")
        return dafny_rt.SeqWithoutIsStrInference(list(val))
    if k == "Date":
        if isinstance(val, datetime) or not isinstance(val, date):
            raise _ConversionError(f"Expected date, got {type(val).__name__}")
        return val.toordinal()
    if k == "DateTime":
        if not isinstance(val, datetime):
            raise _ConversionError(f"Expected datetime, got {type(val).__name__}")
        return _py_datetime_to_dafny_int(val, schema.time_unit_us)
    if k == "Time":
        if not isinstance(val, time):
            raise _ConversionError(f"Expected time, got {type(val).__name__}")
        return _py_time_to_dafny_int(val, schema.time_unit_us)
    if k == "TimeDelta":
        if not isinstance(val, timedelta):
            raise _ConversionError(f"Expected timedelta, got {type(val).__name__}")
        return _py_timedelta_to_dafny_int(val, schema.time_unit_us)
    if k == "Option" and dafny_ty.args:
        if val is None:
            return dafny_mod.__dict__["Option_None"]()
        inner = _py_to_dafny(val, dafny_ty.args[0], dafny_mod, dafny_rt, schema)
        return dafny_mod.__dict__["Option_Some"](inner)
    if k == "seq" and dafny_ty.args:
        if not isinstance(val, Iterable) or isinstance(val, (str, bytes)):
            raise _ConversionError(f"Expected iterable for seq, got {type(val).__name__}")
        elem_ty = dafny_ty.args[0]
        converted = [_py_to_dafny(item, elem_ty, dafny_mod, dafny_rt, schema) for item in val]
        return dafny_rt.SeqWithoutIsStrInference(converted)
    if k == "set" and dafny_ty.args:
        if not isinstance(val, Iterable) or isinstance(val, (str, bytes)):
            raise _ConversionError(f"Expected iterable for set, got {type(val).__name__}")
        elem_ty = dafny_ty.args[0]
        converted = [_py_to_dafny(item, elem_ty, dafny_mod, dafny_rt, schema) for item in val]
        return dafny_rt.Set(converted)
    if k == "map" and len(dafny_ty.args) == 2:
        if not isinstance(val, Mapping):
            raise _ConversionError(f"Expected mapping for map, got {type(val).__name__}")
        k_ty, v_ty = dafny_ty.args
        converted_map = {
            _py_to_dafny(mk, k_ty, dafny_mod, dafny_rt, schema): _py_to_dafny(
                mv, v_ty, dafny_mod, dafny_rt, schema
            )
            for mk, mv in val.items()
        }
        return dafny_rt.Map(converted_map)
    if k == "tuple":
        if not isinstance(val, tuple) or len(val) != len(dafny_ty.args):
            raise _ConversionError(f"Expected {len(dafny_ty.args)}-tuple, got {type(val).__name__}")
        return tuple(
            _py_to_dafny(item, sub_ty, dafny_mod, dafny_rt, schema)
            for item, sub_ty in zip(val, dafny_ty.args, strict=True)
        )

    dt = schema.datatypes.get(k)
    if dt is not None:
        dt_mangled = _dafny_py_mangle(dt.name)
        if isinstance(val, Enum):
            ctor_name = f"{dt_mangled}_{_dafny_py_mangle(val.name)}"
            found, ctor = _get_attr_optional(dafny_mod, ctor_name)
            if not found:
                raise _ConversionError(f"Missing Dafny enum constructor {ctor_name}")
            return ctor()
        if dt.is_single_record:
            variant = dt.variants[0]
            ctor_name = f"{dt_mangled}_{_dafny_py_mangle(variant.name)}"
            ctor = getattr(dafny_mod, ctor_name)
            field_vals = [
                _py_to_dafny(
                    _extract_py_field(val, f.name), f.dafny_type, dafny_mod, dafny_rt, schema
                )
                for f in variant.fields
            ]
            return ctor(*field_vals)
        matched = _match_union_variant(val, dt)
        if matched is not None:
            variant, raw_fields = matched
            ctor_name = f"{dt_mangled}_{_dafny_py_mangle(variant.name)}"
            ctor = getattr(dafny_mod, ctor_name)
            field_vals = [
                _py_to_dafny(raw_val, f.dafny_type, dafny_mod, dafny_rt, schema)
                for raw_val, f in zip(raw_fields, variant.fields, strict=True)
            ]
            return ctor(*field_vals)
        raise _ConversionError(f"Cannot match {type(val).__name__} to Dafny datatype {dt.name}")

    if k in schema.abstract_types:
        return _py_str_to_dafny(dafny_rt, str(val))
    raise _ConversionError(f"Unsupported Dafny type `{dafny_ty.format()}`")


# ---------------------------------------------------------------------------
# Outcome comparison (Python value/exception vs Dafny value/Result/exception)
# ---------------------------------------------------------------------------


def _values_equal(
    py_val: Any,
    dfy_val: Any,
    dafny_ty: DafnyType,
    schema: DafnyModuleSchema,
) -> bool:
    k = dafny_ty.kind
    if k == "Unit":
        has_flag, flag = _get_attr_optional(dfy_val, "is_Unit")
        return py_val is None and has_flag and bool(flag)
    if k == "bool":
        return isinstance(py_val, bool) and py_val == bool(dfy_val)
    if k == "int":
        return isinstance(py_val, int) and not isinstance(py_val, bool) and py_val == dfy_val
    if k == "real":
        if isinstance(py_val, bool):
            return False
        if isinstance(py_val, float):
            if not math.isfinite(py_val):
                return False
            try:
                dfy_float = float(dfy_val)
            except OverflowError:
                return False
            return py_val == dfy_float
        if isinstance(py_val, Decimal):
            if not py_val.is_finite():
                return False
            return Fraction(py_val) == dfy_val
        if isinstance(py_val, int):
            return Fraction(py_val, 1) == dfy_val
        return False
    if k == "string":
        return isinstance(py_val, str) and py_val == _dafny_str_to_py(dfy_val)
    if k == "UUID":
        return isinstance(py_val, UUID) and str(py_val) == _dafny_str_to_py(dfy_val)
    if k == "Bytes":
        return isinstance(py_val, (bytes, bytearray)) and list(py_val) == [int(b) for b in dfy_val]
    if k == "Date":
        return (
            isinstance(py_val, date)
            and not isinstance(py_val, datetime)
            and py_val.toordinal() == dfy_val
        )
    if k == "DateTime":
        return (
            isinstance(py_val, datetime)
            and _py_datetime_to_dafny_int(py_val, schema.time_unit_us) == dfy_val
        )
    if k == "Time":
        return (
            isinstance(py_val, time)
            and _py_time_to_dafny_int(py_val, schema.time_unit_us) == dfy_val
        )
    if k == "TimeDelta":
        return (
            isinstance(py_val, timedelta)
            and _py_timedelta_to_dafny_int(py_val, schema.time_unit_us) == dfy_val
        )
    if k == "Option" and dafny_ty.args:
        if py_val is None:
            return bool(dfy_val.is_None)
        if not bool(dfy_val.is_Some):
            return False
        return _values_equal(py_val, dfy_val.value, dafny_ty.args[0], schema)
    if k == "seq" and dafny_ty.args:
        if not isinstance(py_val, (list, tuple)):
            return False
        dfy_items = list(dfy_val)
        if len(py_val) != len(dfy_items):
            return False
        return all(
            _values_equal(a, b, dafny_ty.args[0], schema)
            for a, b in zip(py_val, dfy_items, strict=True)
        )
    if k == "set" and dafny_ty.args:
        if not isinstance(py_val, (set, frozenset)):
            return False
        dfy_items = list(dfy_val)
        if len(py_val) != len(dfy_items):
            return False
        remaining = list(dfy_items)
        for p_item in py_val:
            matched_idx: int | None = None
            for idx, d_item in enumerate(remaining):
                if _values_equal(p_item, d_item, dafny_ty.args[0], schema):
                    matched_idx = idx
                    break
            if matched_idx is None:
                return False
            remaining.pop(matched_idx)
        return True
    if k == "map" and len(dafny_ty.args) == 2:
        if not isinstance(py_val, Mapping):
            return False
        dfy_pairs = list(dict.items(dfy_val))
        if len(py_val) != len(dfy_pairs):
            return False
        k_ty, v_ty = dafny_ty.args
        remaining_pairs = list(dfy_pairs)
        for pk, pv in py_val.items():
            matched_idx = None
            for idx, (dk, dv) in enumerate(remaining_pairs):
                if _values_equal(pk, dk, k_ty, schema) and _values_equal(pv, dv, v_ty, schema):
                    matched_idx = idx
                    break
            if matched_idx is None:
                return False
            remaining_pairs.pop(matched_idx)
        return True
    if k == "tuple":
        if not isinstance(py_val, tuple) or len(py_val) != len(dafny_ty.args):
            return False
        return all(
            _values_equal(a, b, sub_ty, schema)
            for a, b, sub_ty in zip(py_val, dfy_val, dafny_ty.args, strict=True)
        )

    dt = schema.datatypes.get(k)
    if dt is not None:
        if isinstance(py_val, Enum):
            found, flag = _get_attr_optional(dfy_val, f"is_{_dafny_py_mangle(py_val.name)}")
            return found and bool(flag)
        if dt.is_single_record:
            if type(py_val).__name__ != dt.name:
                return False
            variant = dt.variants[0]
            for f in variant.fields:
                try:
                    py_field_val = _extract_py_field(py_val, f.name)
                except _ConversionError:
                    return False
                dfy_field_val = getattr(dfy_val, _dafny_py_mangle(f.name))
                if not _values_equal(py_field_val, dfy_field_val, f.dafny_type, schema):
                    return False
            return True
        # Multi-variant union
        for variant in dt.variants:
            found, is_var = _get_attr_optional(dfy_val, f"is_{_dafny_py_mangle(variant.name)}")
            if not (found and bool(is_var)):
                continue
            if type(py_val).__name__ == variant.name:
                for f in variant.fields:
                    try:
                        py_field_val = _extract_py_field(py_val, f.name)
                    except _ConversionError:
                        return False
                    dfy_field_val = getattr(dfy_val, _dafny_py_mangle(f.name))
                    if not _values_equal(py_field_val, dfy_field_val, f.dafny_type, schema):
                        return False
                return True
            if len(variant.fields) == 1:
                only_field = variant.fields[0]
                dfy_inner = getattr(dfy_val, _dafny_py_mangle(only_field.name))
                return _values_equal(py_val, dfy_inner, only_field.dafny_type, schema)
            return False
    return False


def _exception_matches_dafny_error(
    py_exc: Exception,
    dfy_err: Any,
    err_ty: DafnyType,
    schema: DafnyModuleSchema,
) -> bool:
    exc_cls_name = type(py_exc).__name__
    dt = schema.datatypes.get(err_ty.kind)
    if dt is None:
        if err_ty.kind == "string":
            return str(py_exc) == _dafny_str_to_py(dfy_err)
        return False
    active_variant: DafnyVariant | None = None
    for variant in dt.variants:
        found, is_var = _get_attr_optional(dfy_err, f"is_{_dafny_py_mangle(variant.name)}")
        if found and bool(is_var):
            active_variant = variant
            break
    if active_variant is None:
        return False
    if active_variant.name != exc_cls_name:
        return False
    for f in active_variant.fields:
        dfy_fval = getattr(dfy_err, _dafny_py_mangle(f.name))
        if f.name == "message" and f.dafny_type.kind == "string":
            if str(py_exc) != _dafny_str_to_py(dfy_fval):
                return False
        else:
            found_attr, py_attr = _get_attr_optional(py_exc, f.name)
            if found_attr and not _values_equal(py_attr, dfy_fval, f.dafny_type, schema):
                return False
    return True


def _is_modeled_exception_type(
    py_exc: Exception, ret_ty: DafnyType, schema: DafnyModuleSchema
) -> bool:
    if ret_ty.kind != "Result" or len(ret_ty.args) != 2:
        return False
    err_ty = ret_ty.args[1]
    dt = schema.datatypes.get(err_ty.kind)
    if dt is None:
        return False
    exc_name = type(py_exc).__name__
    return any(v.name == exc_name for v in dt.variants)


def _format_dafny_value(val: Any) -> str:
    found, fn = _get_attr_optional(val, "__dafnystr__")
    if found and callable(fn):
        try:
            return str(fn())
        except (TypeError, ValueError, AttributeError):
            pass
    return repr(val)


def _format_py_value(val: Any) -> str:
    text = repr(val)
    if len(text) > 160:
        return text[:157] + "..."
    return text


def _compare_outcomes(
    *,
    function_name: str,
    inputs: Mapping[str, Any],
    py_val: Any,
    py_exc: Exception | None,
    dfy_val: Any,
    dfy_exc: Exception | None,
    ret_ty: DafnyType,
    schema: DafnyModuleSchema,
) -> Divergence | None:
    inputs_repr = {k: _format_py_value(v) for k, v in inputs.items()}
    py_desc = (
        f"raise {type(py_exc).__name__}({str(py_exc)!r})"
        if py_exc is not None
        else f"return {_format_py_value(py_val)}"
    )

    if dfy_exc is not None:
        dfy_desc = f"raise {type(dfy_exc).__name__}({str(dfy_exc)!r})"
        if py_exc is None:
            return Divergence(
                function_name=function_name,
                kind="MODEL_EXCEPTION",
                inputs_repr=inputs_repr,
                python_outcome=py_desc,
                dafny_outcome=dfy_desc,
                details="Dafny model raised an exception where Python returned normally",
            )
        if type(py_exc).__name__ == type(dfy_exc).__name__:
            return None
        return Divergence(
            function_name=function_name,
            kind="MODEL_EXCEPTION",
            inputs_repr=inputs_repr,
            python_outcome=py_desc,
            dafny_outcome=dfy_desc,
            details="Python and Dafny model raised different exception types",
        )

    dfy_desc = f"return {_format_dafny_value(dfy_val)}"
    if ret_ty.kind == "Result" and len(ret_ty.args) == 2:
        ok_ty, err_ty = ret_ty.args
        if bool(dfy_val.is_Ok):
            if py_exc is not None:
                return Divergence(
                    function_name=function_name,
                    kind="UNMODELED_EXCEPTION",
                    inputs_repr=inputs_repr,
                    python_outcome=py_desc,
                    dafny_outcome=dfy_desc,
                    details="Python raised an exception where the Dafny model returned Ok(...)",
                )
            if not _values_equal(py_val, dfy_val.value, ok_ty, schema):
                return Divergence(
                    function_name=function_name,
                    kind="VALUE_MISMATCH",
                    inputs_repr=inputs_repr,
                    python_outcome=py_desc,
                    dafny_outcome=dfy_desc,
                    details="Python return value differs from Dafny Ok(...) value",
                )
            return None
        # Dafny returned Err(...)
        if py_exc is None:
            return Divergence(
                function_name=function_name,
                kind="VALUE_MISMATCH",
                inputs_repr=inputs_repr,
                python_outcome=py_desc,
                dafny_outcome=dfy_desc,
                details="Python returned normally where the Dafny model returned Err(...)",
            )
        if not _exception_matches_dafny_error(py_exc, dfy_val.error, err_ty, schema):
            return Divergence(
                function_name=function_name,
                kind="VALUE_MISMATCH",
                inputs_repr=inputs_repr,
                python_outcome=py_desc,
                dafny_outcome=dfy_desc,
                details="Python exception does not match Dafny Err(...) value",
            )
        return None

    # Non-Result Dafny return type
    if py_exc is not None:
        return Divergence(
            function_name=function_name,
            kind="UNMODELED_EXCEPTION",
            inputs_repr=inputs_repr,
            python_outcome=py_desc,
            dafny_outcome=dfy_desc,
            details="Python raised an exception where the Dafny model returned normally",
        )
    if not _values_equal(py_val, dfy_val, ret_ty, schema):
        return Divergence(
            function_name=function_name,
            kind="VALUE_MISMATCH",
            inputs_repr=inputs_repr,
            python_outcome=py_desc,
            dafny_outcome=dfy_desc,
            details="Python return value differs from Dafny model value",
        )
    return None


# ---------------------------------------------------------------------------
# Type-directed input generation (adversarial seeds + seeded random + optional Hypothesis)
# ---------------------------------------------------------------------------


def _unwrap_type_hint(hint: Any) -> Any:
    while True:
        if isinstance(hint, TypeAliasType):
            hint = hint.__value__
            continue
        origin = get_origin(hint)
        if origin is Annotated:
            args = get_args(hint)
            if args:
                hint = args[0]
                continue
        return hint


def _is_pydantic_model_type(tp: Any) -> bool:
    if not isinstance(tp, type):
        return False
    found, mf = _get_attr_optional(tp, "model_fields")
    return found and isinstance(mf, Mapping)


def _get_record_field_hints(cls: type[Any]) -> list[tuple[str, Any, bool, Any]]:
    """Return `(name, type_hint, has_default, default_value)` for a dataclass or Pydantic model."""
    resolved_hints: dict[str, Any] = {}
    try:
        resolved_hints = get_type_hints(cls)
    except (NameError, TypeError, AttributeError, ValueError):
        resolved_hints = {}

    out: list[tuple[str, Any, bool, Any]] = []
    if is_dataclass(cls):
        for f in fields(cls):
            if not f.init:
                continue
            hint = resolved_hints.get(f.name, f.type)
            has_def = (
                f.default is not dataclasses.MISSING or f.default_factory is not dataclasses.MISSING
            )
            def_val = (
                f.default
                if f.default is not dataclasses.MISSING
                else (f.default_factory() if f.default_factory is not dataclasses.MISSING else None)
            )
            out.append((f.name, hint, has_def, def_val))
        return out

    if _is_pydantic_model_type(cls):
        found_mf, model_fields = _get_attr_optional(cls, "model_fields")
        if found_mf and isinstance(model_fields, Mapping):
            for fname, finfo in model_fields.items():
                found_ann, finfo_ann = _get_attr_optional(finfo, "annotation")
                hint = resolved_hints.get(fname, finfo_ann if found_ann else Any)
                is_req_found, is_req_fn = _get_attr_optional(finfo, "is_required")
                has_def = bool(is_req_found and callable(is_req_fn) and not is_req_fn())
                def_found, def_val = _get_attr_optional(finfo, "default")
                out.append((fname, hint, has_def, def_val if def_found else None))
        return out
    return out


def _construct_record_safe(
    cls: type[Any],
    field_specs: Sequence[tuple[str, Any, bool, Any]],
    kwargs: dict[str, Any],
    rng: random.Random,
    mined_strings: tuple[str, ...],
    depth: int,
) -> Any:
    capture = _OutcomeCapture()
    with capture:
        return cls(**kwargs)
    if capture.error is not None and not isinstance(capture.error, (ValueError, TypeError)):
        raise capture.error
    # Retry with safe finite non-negative / default values for __post_init__ / Pydantic invariants
    fallback: dict[str, Any] = {}
    for fname, hint, has_def, def_val in field_specs:
        if has_def:
            fallback[fname] = def_val
        else:
            fallback[fname] = _generate_safe_value(hint, rng, mined_strings, depth + 1)
    capture2 = _OutcomeCapture()
    with capture2:
        return cls(**fallback)
    if capture2.error is not None:
        raise _GenerationError(
            f"Could not construct {cls.__name__}: {capture2.error}"
        ) from capture2.error
    raise _GenerationError(f"Could not construct {cls.__name__}")


def _generate_safe_value(
    raw_hint: Any,
    rng: random.Random,
    mined_strings: tuple[str, ...],
    depth: int,
) -> Any:
    hint = _unwrap_type_hint(raw_hint)
    if hint is type(None):
        return None
    if hint is bool:
        return False
    if hint is int:
        return 1
    if hint is float:
        return 1.0
    if hint is Decimal:
        return Decimal("1")
    if hint is str:
        return mined_strings[0] if mined_strings else "a"
    if hint is bytes:
        return b""
    if hint is UUID:
        return _UUID_BOUNDARY_SEEDS[0]
    if hint is datetime:
        return _DATETIME_BOUNDARY_SEEDS[0]
    if hint is date:
        return _DATE_BOUNDARY_SEEDS[1]
    if hint is time:
        return _TIME_BOUNDARY_SEEDS[0]
    if hint is timedelta:
        return timedelta(0)
    if isinstance(hint, type) and issubclass(hint, Enum):
        members = list(hint)
        if members:
            return members[0]
    origin = get_origin(hint)
    args = get_args(hint)
    if origin is Literal and args:
        return args[0]
    if origin in (Union, types.UnionType):
        if type(None) in args:
            return None
        for arm in args:
            try:
                return _generate_safe_value(arm, rng, mined_strings, depth + 1)
            except _GenerationError:
                continue
    if origin in (list, Sequence, Collection, Iterable):
        return []
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            return ()
        return tuple(_generate_safe_value(a, rng, mined_strings, depth + 1) for a in args)
    if origin in (set, AbstractSet):
        return set()
    if origin is frozenset:
        return frozenset()
    if origin in (dict, Mapping):
        return {}
    if isinstance(hint, type) and (is_dataclass(hint) or _is_pydantic_model_type(hint)):
        if depth > 4:
            raise _GenerationError(f"Recursion limit reached constructing {hint.__name__}")
        fspecs = _get_record_field_hints(hint)
        kw = {
            fname: (
                def_val if has_def else _generate_safe_value(fhint, rng, mined_strings, depth + 1)
            )
            for fname, fhint, has_def, def_val in fspecs
        }
        return hint(**kw)
    return 0


def generate_boundary_values(
    raw_hint: Any,
    *,
    mined_strings: tuple[str, ...] = (),
    depth: int = 0,
    seed: int = 42,
) -> list[Any]:
    """Return adversarial boundary seeds for a Python type annotation."""
    hint = _unwrap_type_hint(raw_hint)
    if hint is type(None):
        return [None]
    if hint is bool:
        return [True, False]
    if hint is int:
        return list(_INT_BOUNDARY_SEEDS)
    if hint is float:
        return list(_FLOAT_BOUNDARY_SEEDS)
    if hint is Decimal:
        return list(_DECIMAL_BOUNDARY_SEEDS)
    if hint is str:
        combined: list[str] = list(_STR_BOUNDARY_SEEDS)
        for s in mined_strings[:12]:
            if s not in combined:
                combined.append(s)
        return combined
    if hint is bytes:
        return list(_BYTES_BOUNDARY_SEEDS)
    if hint is UUID:
        return list(_UUID_BOUNDARY_SEEDS)
    if hint is datetime:
        return list(_DATETIME_BOUNDARY_SEEDS)
    if hint is date:
        return list(_DATE_BOUNDARY_SEEDS)
    if hint is time:
        return list(_TIME_BOUNDARY_SEEDS)
    if hint is timedelta:
        return list(_TIMEDELTA_BOUNDARY_SEEDS)
    if isinstance(hint, type) and issubclass(hint, Enum):
        return list(hint)

    origin = get_origin(hint)
    args = get_args(hint)
    if origin is Literal:
        return list(args)
    if origin in (Union, types.UnionType):
        out: list[Any] = []
        if type(None) in args:
            out.append(None)
        if depth >= 3:
            non_none = [a for a in args if a is not type(None)]
            for arm in non_none:
                arm_u = _unwrap_type_hint(arm)
                if arm_u in (
                    bool,
                    int,
                    float,
                    Decimal,
                    str,
                    bytes,
                    UUID,
                    date,
                    datetime,
                    timedelta,
                ):
                    out.extend(
                        generate_boundary_values(
                            arm_u, mined_strings=mined_strings, depth=depth + 1, seed=seed
                        )[:2]
                    )
            return out if out else [None]
        for arm in args:
            if arm is type(None):
                continue
            arm_vals = generate_boundary_values(
                arm, mined_strings=mined_strings, depth=depth + 1, seed=seed
            )
            limit = 6 if len(args) <= 2 else 3
            out.extend(arm_vals[:limit])
        return out

    if origin in (list, Sequence, Collection, Iterable):
        if depth >= 3:
            return [[]]
        elem_hint = args[0] if args else int
        elems = generate_boundary_values(
            elem_hint, mined_strings=mined_strings, depth=depth + 1, seed=seed
        )
        samples: list[list[Any]] = [[]]
        if elems:
            samples.append([elems[0]])
            samples.append([elems[0], elems[0]])
            if len(elems) >= 2:
                samples.append([elems[0], elems[1]])
                samples.append([elems[1], elems[0]])
            if len(elems) >= 3:
                samples.append([elems[0], elems[1], elems[2]])
        return samples

    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            if depth >= 3:
                return [()]
            elems = generate_boundary_values(
                args[0], mined_strings=mined_strings, depth=depth + 1, seed=seed
            )
            tsamples: list[tuple[Any, ...]] = [()]
            if elems:
                tsamples.append((elems[0],))
                tsamples.append((elems[0], elems[0]))
                if len(elems) >= 2:
                    tsamples.append((elems[0], elems[1]))
                    tsamples.append((elems[1], elems[0]))
            return tsamples
        if args:
            per_slot = [
                generate_boundary_values(a, mined_strings=mined_strings, depth=depth + 1, seed=seed)
                for a in args
            ]
            if all(per_slot):
                base = tuple(slot[0] for slot in per_slot)
                result_tuples: list[tuple[Any, ...]] = [base]
                for slot_idx, slot in enumerate(per_slot):
                    for alt in slot[1:3]:
                        mut = list(base)
                        mut[slot_idx] = alt
                        result_tuples.append(tuple(mut))
                return result_tuples
        return [()]

    if origin in (set, frozenset, AbstractSet):
        ctor_fn: Callable[[Iterable[Any]], Any] = frozenset if origin is frozenset else set
        if depth >= 3:
            return [ctor_fn(())]
        elem_hint = args[0] if args else int
        elems = generate_boundary_values(
            elem_hint, mined_strings=mined_strings, depth=depth + 1, seed=seed
        )
        hashable = [e for e in elems if _is_hashable(e)]
        set_samples: list[Any] = [ctor_fn(())]
        if hashable:
            set_samples.append(ctor_fn((hashable[0],)))
            if len(hashable) >= 2:
                set_samples.append(ctor_fn((hashable[0], hashable[1])))
        return set_samples

    if origin in (dict, Mapping):
        if depth >= 3:
            return [{}]
        k_hint = args[0] if len(args) >= 1 else str
        v_hint = args[1] if len(args) >= 2 else int
        keys = [
            k
            for k in generate_boundary_values(
                k_hint, mined_strings=mined_strings, depth=depth + 1, seed=seed
            )
            if _is_hashable(k)
        ]
        vals = generate_boundary_values(
            v_hint, mined_strings=mined_strings, depth=depth + 1, seed=seed
        )
        dict_samples: list[dict[Any, Any]] = [{}]
        if keys and vals:
            dict_samples.append({keys[0]: vals[0]})
            if len(keys) >= 2 and len(vals) >= 2:
                dict_samples.append({keys[0]: vals[0], keys[1]: vals[1]})
        return dict_samples

    if isinstance(hint, type) and (is_dataclass(hint) or _is_pydantic_model_type(hint)):
        rng = random.Random(seed)
        fspecs = _get_record_field_hints(hint)
        if depth >= 3:
            return [_construct_record_safe(hint, fspecs, {}, rng, mined_strings, depth)]
        base_kw: dict[str, Any] = {}
        per_field_seeds: list[tuple[str, list[Any]]] = []
        for fname, fhint, has_def, def_val in fspecs:
            fseeds = generate_boundary_values(
                fhint,
                mined_strings=mined_strings,
                depth=depth + 1,
                seed=seed + len(per_field_seeds),
            )
            base_kw[fname] = (
                def_val
                if has_def
                else (
                    fseeds[0]
                    if fseeds
                    else _generate_safe_value(fhint, rng, mined_strings, depth + 1)
                )
            )
            per_field_seeds.append((fname, fseeds))
        records: list[Any] = [
            _construct_record_safe(hint, fspecs, base_kw, rng, mined_strings, depth)
        ]
        for fname, fseeds in per_field_seeds:
            for alt in fseeds[:2]:
                kw = dict(base_kw)
                kw[fname] = alt
                try:
                    records.append(
                        _construct_record_safe(hint, fspecs, kw, rng, mined_strings, depth)
                    )
                except _GenerationError:
                    continue
                if len(records) >= 12:
                    return records
        return records

    return []


def _is_hashable(val: Any) -> bool:
    try:
        hash(val)
        return True
    except TypeError:
        return False


def _generate_random_value(
    raw_hint: Any,
    rng: random.Random,
    mined_strings: tuple[str, ...],
    value_pool: dict[str, list[Any]],
    depth: int = 0,
) -> Any:
    hint = _unwrap_type_hint(raw_hint)
    if hint is type(None):
        return None
    if hint is bool:
        return rng.choice((True, False))
    if hint is int:
        pool = value_pool.get("int", [])
        if pool and rng.random() < 0.2:
            return rng.choice(pool)
        choice = rng.randrange(5)
        if choice == 0:
            val = rng.choice(_INT_BOUNDARY_SEEDS)
        elif choice == 1:
            val = rng.randint(-10, 10)
        elif choice == 2:
            val = rng.randint(-1000, 1000)
        elif choice == 3:
            val = rng.randint(-(10**6), 10**6)
        else:
            val = rng.randint(0, 50)
        pool_list = value_pool.setdefault("int", [])
        if len(pool_list) < 24:
            pool_list.append(val)
        return val
    if hint is float:
        choice = rng.randrange(5)
        if choice == 0:
            return rng.choice(_FLOAT_BOUNDARY_SEEDS)
        if choice == 1:
            return rng.choice((0.1, 0.2, 0.3, -0.5, 1.5, 1e-9, 1e9))
        return round(rng.uniform(-1000.0, 1000.0), rng.randint(0, 6))
    if hint is Decimal:
        choice = rng.randrange(5)
        if choice == 0:
            return rng.choice(_DECIMAL_BOUNDARY_SEEDS)
        if choice == 1:
            return Decimal(rng.randint(0, 5000)) / Decimal(100)
        if choice == 2:
            return Decimal(rng.randint(-5000, 5000)) / Decimal(100)
        return Decimal(rng.randint(-10, 20))
    if hint is str:
        pool = value_pool.get("str", [])
        if pool and rng.random() < 0.3:
            return rng.choice(pool)
        choice = rng.randrange(5)
        if choice == 0 and mined_strings:
            val_s = rng.choice(mined_strings)
            if rng.random() < 0.3:
                val_s = "  " + val_s.upper() + " "
        elif choice == 1:
            val_s = rng.choice(_STR_BOUNDARY_SEEDS)
        elif choice == 2 and mined_strings:
            val_s = rng.choice(mined_strings) + rng.choice(("abc", "123", "", " "))
        else:
            alphabet = "abcXYZ012 @._-/:ßÉ"
            length = rng.randint(0, 14)
            val_s = "".join(rng.choice(alphabet) for _ in range(length))
        pool_list = value_pool.setdefault("str", [])
        if len(pool_list) < 24:
            pool_list.append(val_s)
        return val_s
    if hint is bytes:
        if rng.random() < 0.4:
            return rng.choice(_BYTES_BOUNDARY_SEEDS)
        length = rng.randint(0, 8)
        return bytes(rng.randint(0, 255) for _ in range(length))
    if hint is UUID:
        pool = value_pool.get("UUID", [])
        if pool and rng.random() < 0.3:
            return rng.choice(pool)
        val_u = (
            rng.choice(_UUID_BOUNDARY_SEEDS)
            if rng.random() < 0.3
            else UUID(int=rng.getrandbits(128))
        )
        pool_list = value_pool.setdefault("UUID", [])
        if len(pool_list) < 16:
            pool_list.append(val_u)
        return val_u
    if hint is datetime:
        pool = value_pool.get("datetime", [])
        if pool and rng.random() < 0.25:
            return rng.choice(pool)
        if rng.random() < 0.35:
            val_dt = rng.choice(_DATETIME_BOUNDARY_SEEDS)
        else:
            base = date(2025, 1, 1) + timedelta(days=rng.randint(-400, 400))
            tz = UTC if rng.random() < 0.7 else None
            val_dt = datetime(
                base.year,
                base.month,
                base.day,
                rng.randint(0, 23),
                rng.randint(0, 59),
                rng.randint(0, 59),
                tzinfo=tz,
            )
        pool_list = value_pool.setdefault("datetime", [])
        if len(pool_list) < 16:
            pool_list.append(val_dt)
        return val_dt
    if hint is date:
        pool = value_pool.get("date", [])
        if pool and rng.random() < 0.3:
            return rng.choice(pool)
        if rng.random() < 0.3:
            val_d = rng.choice(_DATE_BOUNDARY_SEEDS)
        else:
            val_d = date(2025, 1, 1) + timedelta(days=rng.randint(-400, 400))
        pool_list = value_pool.setdefault("date", [])
        if len(pool_list) < 16:
            pool_list.append(val_d)
        return val_d
    if hint is time:
        if rng.random() < 0.4:
            return rng.choice(_TIME_BOUNDARY_SEEDS)
        return time(rng.randint(0, 23), rng.randint(0, 59), rng.randint(0, 59))
    if hint is timedelta:
        if rng.random() < 0.4:
            return rng.choice(_TIMEDELTA_BOUNDARY_SEEDS)
        return timedelta(days=rng.randint(-30, 30), seconds=rng.randint(0, 86399))
    if isinstance(hint, type) and issubclass(hint, Enum):
        members = list(hint)
        return rng.choice(members)

    origin = get_origin(hint)
    args = get_args(hint)
    if origin is Literal:
        return rng.choice(args)
    if origin in (Union, types.UnionType):
        if depth >= 3:
            if type(None) in args:
                return None
            simple_arms = [
                a
                for a in args
                if _unwrap_type_hint(a)
                in (bool, int, float, Decimal, str, bytes, UUID, date, datetime, timedelta)
            ]
            chosen = rng.choice(simple_arms if simple_arms else args)
            return _generate_random_value(chosen, rng, mined_strings, value_pool, depth + 1)
        if type(None) in args and rng.random() < 0.3:
            return None
        non_none = [a for a in args if a is not type(None)]
        chosen = rng.choice(non_none if non_none else args)
        return _generate_random_value(chosen, rng, mined_strings, value_pool, depth + 1)

    if origin in (list, Sequence, Collection, Iterable):
        if depth >= 3:
            return []
        elem_hint = args[0] if args else int
        size = rng.choices((0, 1, 2, 3, 4), weights=(2, 3, 3, 2, 1))[0]
        return [
            _generate_random_value(elem_hint, rng, mined_strings, value_pool, depth + 1)
            for _ in range(size)
        ]
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            if depth >= 3:
                return ()
            size = rng.choices((0, 1, 2, 3), weights=(2, 3, 3, 2))[0]
            return tuple(
                _generate_random_value(args[0], rng, mined_strings, value_pool, depth + 1)
                for _ in range(size)
            )
        return tuple(
            _generate_random_value(a, rng, mined_strings, value_pool, depth + 1) for a in args
        )
    if origin in (set, frozenset, AbstractSet):
        ctor_fn: Callable[[Iterable[Any]], Any] = frozenset if origin is frozenset else set
        if depth >= 3:
            return ctor_fn(())
        elem_hint = args[0] if args else int
        size = rng.choices((0, 1, 2, 3), weights=(2, 3, 3, 2))[0]
        elems = [
            _generate_random_value(elem_hint, rng, mined_strings, value_pool, depth + 1)
            for _ in range(size)
        ]
        return ctor_fn(e for e in elems if _is_hashable(e))
    if origin in (dict, Mapping):
        if depth >= 3:
            return {}
        k_hint = args[0] if len(args) >= 1 else str
        v_hint = args[1] if len(args) >= 2 else int
        size = rng.choices((0, 1, 2, 3), weights=(3, 3, 2, 1))[0]
        out_d: dict[Any, Any] = {}
        for _ in range(size):
            key = _generate_random_value(k_hint, rng, mined_strings, value_pool, depth + 1)
            if _is_hashable(key):
                out_d[key] = _generate_random_value(
                    v_hint, rng, mined_strings, value_pool, depth + 1
                )
        return out_d

    if isinstance(hint, type) and (is_dataclass(hint) or _is_pydantic_model_type(hint)):
        fspecs = _get_record_field_hints(hint)
        if depth >= 3:
            return _construct_record_safe(hint, fspecs, {}, rng, mined_strings, depth)
        kw = {
            fname: _generate_random_value(fhint, rng, mined_strings, value_pool, depth + 1)
            for fname, fhint, _has_def, _def_val in fspecs
        }
        return _construct_record_safe(hint, fspecs, kw, rng, mined_strings, depth)

    if _HYPOTHESIS_STRATEGIES is not None:
        return _generate_via_hypothesis_fallback(hint)
    raise _GenerationError(f"Unsupported type annotation for fuzzing: {raw_hint!r}")


def _generate_via_hypothesis_fallback(hint: Any) -> Any:
    if _HYPOTHESIS_STRATEGIES is None:
        raise _GenerationError(f"Unsupported type annotation: {hint!r}")
    capture = _OutcomeCapture()
    with capture:
        strat = _HYPOTHESIS_STRATEGIES.from_type(hint)
        return strat.example()
    raise _GenerationError(f"Hypothesis could not synthesize {hint!r}: {capture.error}")


def _build_candidate_inputs(
    param_hints: Sequence[tuple[str, Any]],
    *,
    samples: int,
    seed: int,
    mined_strings: tuple[str, ...],
) -> list[dict[str, Any]]:
    """Build deterministic boundary sweeps followed by seeded random candidates."""
    rng = random.Random(seed)
    value_pool: dict[str, list[Any]] = {}
    if not param_hints:
        return [{}]

    per_param_seeds: list[tuple[str, list[Any]]] = []
    for idx, (pname, phint) in enumerate(param_hints):
        seeds = generate_boundary_values(phint, mined_strings=mined_strings, seed=seed + idx)
        if not seeds:
            seeds = [_generate_random_value(phint, rng, mined_strings, value_pool)]
        per_param_seeds.append((pname, seeds))

    candidates: list[dict[str, Any]] = []
    base = {pname: seeds[0] for pname, seeds in per_param_seeds}
    candidates.append(base)

    # 1. One-at-a-time adversarial boundary sweep across every parameter
    for pname, seeds in per_param_seeds:
        for alt in seeds[1:]:
            row = dict(base)
            row[pname] = alt
            candidates.append(row)

    # 2. Pairwise boundary combinations (bounded so multi-param functions stay fast)
    if len(per_param_seeds) >= 2:
        pair_budget = min(max(samples // 2, 16), 48)
        added = 0
        for i in range(len(per_param_seeds)):
            for j in range(i + 1, len(per_param_seeds)):
                name_i, seeds_i = per_param_seeds[i]
                name_j, seeds_j = per_param_seeds[j]
                for vi in seeds_i[:3]:
                    for vj in seeds_j[:3]:
                        row = dict(base)
                        row[name_i] = vi
                        row[name_j] = vj
                        candidates.append(row)
                        added += 1
                        if added >= pair_budget:
                            break
                    if added >= pair_budget:
                        break
                if added >= pair_budget:
                    break
            if added >= pair_budget:
                break

    # 3. Seeded random candidates (oversampled to accommodate precondition filtering)
    target_total = max(samples * 4, len(candidates) + samples)
    while len(candidates) < target_total:
        row = {
            pname: _generate_random_value(phint, rng, mined_strings, value_pool)
            for pname, phint in param_hints
        }
        candidates.append(row)
    return candidates


# ---------------------------------------------------------------------------
# Precondition (#@ requires) filtering
# ---------------------------------------------------------------------------


def _leesh_iff(lhs: Any, rhs: Any) -> bool:
    return bool(lhs) == bool(rhs)


def _leesh_some(value: Any) -> Any:
    return value


def _compile_requires_clauses(
    contracts: CallableContracts | None,
) -> tuple[types.CodeType, ...]:
    if contracts is None or not contracts.requires:
        return ()
    compiled: list[types.CodeType] = []
    for clause in contracts.requires:
        if clause.python_expr is None:
            continue
        try:
            compiled.append(compile(clause.python_expr, "<requires>", "eval"))
        except SyntaxError:
            continue
    return tuple(compiled)


def _check_requires(
    compiled_requires: tuple[types.CodeType, ...],
    module_globals: Mapping[str, Any],
    arguments: Mapping[str, Any],
) -> bool:
    if not compiled_requires:
        return True
    env: dict[str, Any] = dict(module_globals)
    env.update(
        {
            "_leesh_iff": _leesh_iff,
            "Some": _leesh_some,
            "StripCasefold": lambda s: s.strip().casefold(),
            "Strip": lambda s: s.strip(),
            "Lower": lambda s: s.lower(),
            "Upper": lambda s: s.upper(),
            "Casefold": lambda s: s.casefold(),
            "StartsWith": lambda s, p: s.startswith(p),
            "EndsWith": lambda s, p: s.endswith(p),
        }
    )
    env.update(arguments)
    for code in compiled_requires:
        capture = _OutcomeCapture()
        result: Any = True
        with capture:
            result = eval(code, env)
        if capture.error is not None:
            # Skip un-evaluable ghost predicates gracefully instead of rejecting valid inputs
            continue
        if not bool(result):
            return False
    return True


# ---------------------------------------------------------------------------
# Witness minimization (shrinking)
# ---------------------------------------------------------------------------


def _shrink_candidates_for_value(val: Any) -> list[Any]:
    out: list[Any] = []
    if val is None or isinstance(val, bool):
        if val is True:
            out.append(False)
        return out
    if isinstance(val, int):
        if val != 0:
            out.append(0)
        if abs(val) > 1:
            out.append(1 if val > 0 else -1)
            out.append(val // 2)
            out.append(val - 1 if val > 0 else val + 1)
        return out
    if isinstance(val, float):
        if math.isfinite(val):
            if val != 0.0:
                out.append(0.0)
            if abs(val) > 1.0:
                out.append(1.0 if val > 0 else -1.0)
            out.append(val / 2.0)
        return out
    if isinstance(val, Decimal):
        if val.is_finite():
            if val != Decimal("0"):
                out.append(Decimal("0"))
            if abs(val) > Decimal("1"):
                out.append(Decimal("1") if val > 0 else Decimal("-1"))
        return out
    if isinstance(val, str):
        if val:
            out.append("")
            if len(val) > 1:
                out.append(val[: len(val) // 2])
                out.append(val[1:])
                out.append(val[:-1])
        return out
    if isinstance(val, list):
        if val:
            out.append([])
            if len(val) > 1:
                out.append(val[: len(val) // 2])
                for i in range(min(len(val), 4)):
                    out.append(val[:i] + val[i + 1 :])
        return out
    if isinstance(val, tuple):
        if val:
            out.append(())
            if len(val) > 1:
                out.append(val[: len(val) // 2])
                for i in range(min(len(val), 4)):
                    out.append(val[:i] + val[i + 1 :])
        return out
    if isinstance(val, (set, frozenset)):
        ctor = frozenset if isinstance(val, frozenset) else set
        if val:
            out.append(ctor())
            items_list = list(val)
            if len(items_list) > 1:
                for i in range(min(len(items_list), 4)):
                    out.append(ctor(items_list[:i] + items_list[i + 1 :]))
        return out
    if isinstance(val, dict):
        if val:
            out.append({})
            keys_list = list(val.keys())
            if len(keys_list) > 1:
                for k in keys_list[:4]:
                    smaller = dict(val)
                    smaller.pop(k, None)
                    out.append(smaller)
        return out
    return out


def _minimize_witness(
    initial_inputs: dict[str, Any],
    initial_div: Divergence,
    eval_fn: Callable[[dict[str, Any]], Divergence | None],
    *,
    budget: int = 48,
) -> Divergence:
    best_inputs = dict(initial_inputs)
    best_div = initial_div
    improved = False
    attempts = 0

    changed = True
    while changed and attempts < budget:
        changed = False
        for pname, pval in list(best_inputs.items()):
            for smaller in _shrink_candidates_for_value(pval):
                if attempts >= budget:
                    break
                attempts += 1
                trial = dict(best_inputs)
                trial[pname] = smaller
                trial_div = eval_fn(trial)
                if trial_div is not None and trial_div.kind == initial_div.kind:
                    best_inputs = trial
                    best_div = trial_div
                    improved = True
                    changed = True
                    break
            if attempts >= budget:
                break

    if improved:
        return dataclasses.replace(best_div, minimized=True)
    return best_div


# ---------------------------------------------------------------------------
# Module loading & callable resolution
# ---------------------------------------------------------------------------


def _compute_import_target(module_path: Path, root: Path) -> tuple[Path, str | None]:
    resolved = module_path.resolve()
    candidates: list[Path] = []
    src_dir = (root / "src").resolve()
    if src_dir.is_dir():
        candidates.append(src_dir)
    candidates.append(root.resolve())

    for base in candidates:
        try:
            rel = resolved.relative_to(base)
        except ValueError:
            continue
        parts = list(rel.with_suffix("").parts)
        if not parts:
            continue
        # Verify package chain has __init__.py (or is top-level module)
        is_pkg = True
        cur = base
        for seg in parts[:-1]:
            cur = cur / seg
            if not (cur / "__init__.py").is_file():
                is_pkg = False
                break
        if is_pkg:
            if len(parts) > 1 and parts[-1] == "__init__":
                parts.pop()
            return base, ".".join(parts)
    return resolved.parent, None


@contextmanager
def _isolated_imports(base: Path, names: set[str]) -> Generator[None, None, None]:
    """Shadow local module trees for the duration of a run, including lazy imports."""
    original_path = sys.path
    saved = {
        key: module for key, module in sys.modules.copy().items() if key.partition(".")[0] in names
    }
    try:
        for key in saved:
            del sys.modules[key]
        sys.path = [str(base), *original_path]
        yield
    finally:
        sys.path = original_path
        for key in list(sys.modules):
            if key.partition(".")[0] in names:
                del sys.modules[key]
        sys.modules.update(saved)


@contextmanager
def _load_python_module(module_path: Path, root: Path) -> Generator[types.ModuleType, None, None]:
    base, dotted = _compute_import_target(module_path, root)
    # Sibling modules and parent packages can also be cached from another project.
    names = {
        entry.stem if entry.is_file() else entry.name
        for entry in base.iterdir()
        if entry.suffix == ".py" or entry.is_dir()
    }
    name = dotted or f"_leesh_diff_target_{abs(hash(str(module_path.resolve())))}"
    names.add(name.partition(".")[0])
    with _isolated_imports(base, names):
        if dotted is not None:
            module = importlib.import_module(dotted)
            if not module.__file__ or Path(module.__file__).resolve() != module_path.resolve():
                raise ImportError(f"{dotted} did not resolve to {module_path}")
        else:
            spec = importlib.util.spec_from_file_location(name, str(module_path.resolve()))
            if spec is None or spec.loader is None:
                raise ImportError(f"Could not create module spec for {module_path}")
            module = importlib.util.module_from_spec(spec)
            sys.modules[name] = module
            spec.loader.exec_module(module)
        yield module


def _find_python_callable(py_mod: types.ModuleType, dafny_name: str) -> Callable[..., Any] | None:
    for candidate in _dafny_name_to_python_candidates(dafny_name):
        found, obj = _get_attr_optional(py_mod, candidate)
        if found and callable(obj) and not isinstance(obj, type):
            return obj
    return None


def _call_python_callable(
    py_fn: Callable[..., Any],
    sig: inspect.Signature,
    arguments: Mapping[str, Any],
) -> Any:
    pos_args: list[Any] = []
    kw_args: dict[str, Any] = {}
    for pname, param in sig.parameters.items():
        val = arguments[pname]
        if param.kind in (
            inspect.Parameter.POSITIONAL_ONLY,
            inspect.Parameter.POSITIONAL_OR_KEYWORD,
        ):
            pos_args.append(val)
        elif param.kind is inspect.Parameter.KEYWORD_ONLY:
            kw_args[pname] = val
    return py_fn(*pos_args, **kw_args)


def _resolve_param_hints(
    py_fn: Callable[..., Any],
    py_sig: inspect.Signature,
    dfy_sig: DafnyFunctionSig,
    py_mod: types.ModuleType,
) -> list[tuple[str, Any]] | None:
    resolved_hints: dict[str, Any] = {}
    try:
        resolved_hints = get_type_hints(py_fn, globalns=py_mod.__dict__)
    except (NameError, TypeError, AttributeError, ValueError):
        resolved_hints = {}

    param_names = list(py_sig.parameters.keys())
    if len(param_names) != len(dfy_sig.params):
        return None
    out: list[tuple[str, Any]] = []
    for pname, dfy_param in zip(param_names, dfy_sig.params, strict=True):
        hint = resolved_hints.get(pname)
        if hint is None or hint is inspect.Parameter.empty:
            hint = _fallback_hint_from_dafny(dfy_param.dafny_type)
        if hint is None:
            return None
        out.append((pname, hint))
    return out


def _fallback_hint_from_dafny(dafny_ty: DafnyType) -> Any:
    k = dafny_ty.kind
    if k == "int":
        return int
    if k == "real":
        return float
    if k == "bool":
        return bool
    if k == "string":
        return str
    if k == "Bytes":
        return bytes
    if k == "UUID":
        return UUID
    if k == "Date":
        return date
    if k == "DateTime":
        return datetime
    if k == "Time":
        return time
    if k == "TimeDelta":
        return timedelta
    if k == "Option" and dafny_ty.args:
        inner = _fallback_hint_from_dafny(dafny_ty.args[0])
        return inner | None if inner is not None else None
    if k == "seq" and dafny_ty.args:
        inner = _fallback_hint_from_dafny(dafny_ty.args[0])
        return list[inner] if inner is not None else None
    if k == "set" and dafny_ty.args:
        inner = _fallback_hint_from_dafny(dafny_ty.args[0])
        return set[inner] if inner is not None else None
    if k == "map" and len(dafny_ty.args) == 2:
        kt = _fallback_hint_from_dafny(dafny_ty.args[0])
        vt = _fallback_hint_from_dafny(dafny_ty.args[1])
        return dict[kt, vt] if kt is not None and vt is not None else None
    return None


def _is_fuzzer_target_function(
    fn_sig: DafnyFunctionSig,
    py_mod: types.ModuleType,
    only_functions: frozenset[str] | None,
) -> bool:
    if fn_sig.name in _PRELUDE_AXIOMS or fn_sig.name in _PRELUDE_HELPERS:
        return False
    if _ENUM_VALUE_HELPER_RE.match(fn_sig.name) or _ENUM_PARSE_HELPER_RE.match(fn_sig.name):
        return False
    if only_functions is not None:
        py_candidates = set(_dafny_name_to_python_candidates(fn_sig.name))
        if not (py_candidates & only_functions):
            return False
    return True


def _extract_source_string_literals(py_source: str) -> tuple[str, ...]:
    seen: dict[str, None] = {}
    try:
        tree = ast.parse(py_source)
    except SyntaxError:
        return ()
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            val = node.value
            if len(val) <= 64 and "\n" not in val:
                seen[val] = None
                if len(seen) >= 40:
                    break
    return tuple(seen.keys())


# ---------------------------------------------------------------------------
# Per-function differential execution
# ---------------------------------------------------------------------------


def _fuzz_single_function(
    *,
    dfy_sig: DafnyFunctionSig,
    py_mod: types.ModuleType,
    dafny_mod: types.ModuleType,
    dafny_rt: Any,
    schema: DafnyModuleSchema,
    contracts: CallableContracts | None,
    mined_strings: tuple[str, ...],
    samples: int,
    seed: int,
) -> FunctionDiffReport:
    if dfy_sig.is_axiom:
        return FunctionDiffReport(
            name=dfy_sig.name,
            status="skipped_axiom",
            tested_inputs=0,
            skip_reason="declared with {:axiom} (no compiled Dafny body)",
        )

    py_fn = _find_python_callable(py_mod, dfy_sig.name)
    if py_fn is None:
        return FunctionDiffReport(
            name=dfy_sig.name,
            status="skipped_missing",
            tested_inputs=0,
            skip_reason="callable not found on imported Python module",
        )

    default_cls = dafny_mod.__dict__["default__"]
    found_dfy, dfy_fn = _get_attr_optional(default_cls, _dafny_py_mangle(dfy_sig.name))
    if not found_dfy or not callable(dfy_fn):
        return FunctionDiffReport(
            name=dfy_sig.name,
            status="skipped_missing",
            tested_inputs=0,
            skip_reason="compiled function not found on Dafny default__ class",
        )

    py_sig = inspect.signature(py_fn)
    param_hints = _resolve_param_hints(py_fn, py_sig, dfy_sig, py_mod)
    if param_hints is None:
        return FunctionDiffReport(
            name=dfy_sig.name,
            status="skipped_unfuzzable",
            tested_inputs=0,
            skip_reason="unable to match parameter signature or type annotations",
        )

    has_name, fn_name_val = _get_attr_optional(py_fn, "__name__")
    display_name = str(fn_name_val) if has_name else dfy_sig.name
    compiled_requires = _compile_requires_clauses(contracts)

    try:
        candidates = _build_candidate_inputs(
            param_hints, samples=samples, seed=seed, mined_strings=mined_strings
        )
    except _GenerationError as exc:
        return FunctionDiffReport(
            name=display_name,
            status="skipped_unfuzzable",
            tested_inputs=0,
            skip_reason=str(exc),
        )

    tested = 0
    filtered = 0
    non_finite_checked = 0
    hit_unimplemented_axiom = False
    divergences_by_kind: dict[DivergenceKind, tuple[dict[str, Any], Divergence]] = {}

    def _evaluate_one(
        candidate: dict[str, Any],
    ) -> tuple[
        Literal["filtered", "non_finite_ok", "axiom_skip", "ok", "diverged"], Divergence | None
    ]:
        if not _check_requires(compiled_requires, py_mod.__dict__, candidate):
            return "filtered", None

        py_capture = _OutcomeCapture()
        py_val: Any = None
        with py_capture:
            py_val = _call_python_callable(py_fn, py_sig, candidate)

        try:
            dfy_args = [
                _py_to_dafny(candidate[pname], dfy_p.dafny_type, dafny_mod, dafny_rt, schema)
                for (pname, _hint), dfy_p in zip(param_hints, dfy_sig.params, strict=True)
            ]
        except _NonFiniteValueError:
            if py_capture.error is not None and not _is_modeled_exception_type(
                py_capture.error, dfy_sig.return_type, schema
            ):
                exc_name = type(py_capture.error).__name__
                exc_msg = str(py_capture.error)
                div = Divergence(
                    function_name=display_name,
                    kind="UNMODELED_EXCEPTION",
                    inputs_repr={k: _format_py_value(v) for k, v in candidate.items()},
                    python_outcome=f"raise {exc_name}({exc_msg!r})",
                    dafny_outcome=(
                        "<unrepresentable non-finite real; Dafny models reals as finite>"
                    ),
                    details=(
                        "Python raised an unmodeled exception on a non-finite float/Decimal input"
                    ),
                )
                return "diverged", div
            return "non_finite_ok", None
        except _ConversionError:
            return "filtered", None

        dfy_capture = _OutcomeCapture()
        dfy_val: Any = None
        with dfy_capture:
            dfy_val = dfy_fn(*dfy_args)

        if isinstance(dfy_capture.error, _UnimplementedAxiomError):
            return "axiom_skip", None

        div = _compare_outcomes(
            function_name=display_name,
            inputs=candidate,
            py_val=py_val,
            py_exc=py_capture.error,
            dfy_val=dfy_val,
            dfy_exc=dfy_capture.error,
            ret_ty=dfy_sig.return_type,
            schema=schema,
        )
        if div is not None:
            return "diverged", div
        return "ok", None

    for candidate in candidates:
        if tested >= samples and len(divergences_by_kind) >= 3:
            break
        if tested >= samples:
            break
        status, div = _evaluate_one(candidate)
        if status == "filtered":
            filtered += 1
            continue
        if status == "axiom_skip":
            hit_unimplemented_axiom = True
            continue
        if status == "non_finite_ok":
            non_finite_checked += 1
            continue
        tested += 1
        if status == "diverged" and div is not None and div.kind not in divergences_by_kind:
            divergences_by_kind[div.kind] = (candidate, div)

    if tested == 0 and hit_unimplemented_axiom:
        return FunctionDiffReport(
            name=display_name,
            status="skipped_axiom",
            tested_inputs=0,
            precondition_filtered=filtered,
            non_finite_checked=non_finite_checked,
            skip_reason="execution depends on an unbound {:axiom} helper",
        )

    minimized_divs: list[Divergence] = []

    def _eval_for_shrink(trial: dict[str, Any]) -> Divergence | None:
        st, d = _evaluate_one(trial)
        return d if st == "diverged" else None

    for raw_inputs, raw_div in divergences_by_kind.values():
        minimized_divs.append(_minimize_witness(raw_inputs, raw_div, _eval_for_shrink))

    fn_status: FunctionStatus = "diverged" if minimized_divs else "passed"
    return FunctionDiffReport(
        name=display_name,
        status=fn_status,
        tested_inputs=tested,
        precondition_filtered=filtered,
        non_finite_checked=non_finite_checked,
        divergences=tuple(minimized_divs),
    )


# ---------------------------------------------------------------------------
# Compiled Dafny module isolation & end-to-end orchestration
# ---------------------------------------------------------------------------


@contextmanager
def _import_compiled_dafny(
    py_out_dir: Path, dafny_module_name: str
) -> Generator[tuple[types.ModuleType, types.ModuleType], None, None]:
    mangled_mod = _dafny_py_mangle(dafny_module_name)
    names = {
        "_dafny",
        "System_",
        "module_",
        mangled_mod,
        _dafny_py_mangle(dafny_module_name + "Unicode16"),
    }
    with _isolated_imports(py_out_dir, names):
        dafny_rt = importlib.import_module("_dafny")
        yield importlib.import_module(mangled_mod), dafny_rt


def diff_module(
    module_path: str | Path,
    *,
    root: str | Path | None = None,
    dafny_bin: str | Path | None = None,
    dfy_gen_path: str | Path | None = None,
    samples: int = 100,
    seed: int = 42,
    functions: Sequence[str] | None = None,
) -> ModuleDiffReport:
    """Run differential fuzzing between a Python module and its Dafny-compiled model."""
    mod_file = Path(module_path).resolve()
    if not mod_file.is_file():
        return ModuleDiffReport(
            module_path=str(mod_file),
            dfy_gen_path="",
            dafny_module_name="",
            seed=seed,
            samples_per_function=samples,
            axiom_functions=(),
            functions=(),
            errors=(f"Python module not found: {mod_file}",),
        )

    project_root = _detect_project_root(mod_file, Path(root) if root is not None else None)
    dafny_exe = _find_dafny_binary(dafny_bin)
    if dafny_exe is None:
        return ModuleDiffReport(
            module_path=str(mod_file),
            dfy_gen_path="",
            dafny_module_name="",
            seed=seed,
            samples_per_function=samples,
            axiom_functions=(),
            functions=(),
            errors=("Dafny binary not found; pass --dafny or install Dafny 4.11",),
        )

    with tempfile.TemporaryDirectory(prefix="leesh_verify_diff_") as tmp_str, ExitStack() as stack:
        tmp_dir = Path(tmp_str)

        # Step 1: Resolve or generate `.dfy.gen`
        if dfy_gen_path is not None:
            resolved_dfy_gen = Path(dfy_gen_path).resolve()
            if not resolved_dfy_gen.is_file():
                return ModuleDiffReport(
                    module_path=str(mod_file),
                    dfy_gen_path=str(resolved_dfy_gen),
                    dafny_module_name="",
                    seed=seed,
                    samples_per_function=samples,
                    axiom_functions=(),
                    functions=(),
                    errors=(f"Pre-generated .dfy.gen file not found: {resolved_dfy_gen}",),
                )
        else:
            leesh_exe = _find_leesh_binary()
            if leesh_exe is None:
                return ModuleDiffReport(
                    module_path=str(mod_file),
                    dfy_gen_path="",
                    dafny_module_name="",
                    seed=seed,
                    samples_per_function=samples,
                    axiom_functions=(),
                    functions=(),
                    errors=("leesh binary not found to run `leesh verify gen`",),
                )
            gen_out = tmp_dir / "gen"
            gen_res = _run_command(
                [
                    str(leesh_exe),
                    "verify",
                    "gen",
                    "--root",
                    str(project_root),
                    "--out",
                    str(gen_out),
                    str(mod_file),
                ],
                cwd=project_root,
            )
            if gen_res.returncode != 0:
                detail = (gen_res.stderr or gen_res.stdout).strip()
                return ModuleDiffReport(
                    module_path=str(mod_file),
                    dfy_gen_path="",
                    dafny_module_name="",
                    seed=seed,
                    samples_per_function=samples,
                    axiom_functions=(),
                    functions=(),
                    errors=(f"`leesh verify gen` failed (exit {gen_res.returncode}): {detail}",),
                )
            generated_files = sorted(gen_out.rglob("*.dfy.gen"))
            if not generated_files:
                return ModuleDiffReport(
                    module_path=str(mod_file),
                    dfy_gen_path="",
                    dafny_module_name="",
                    seed=seed,
                    samples_per_function=samples,
                    axiom_functions=(),
                    functions=(),
                    errors=("`leesh verify gen` produced no .dfy.gen output for target module",),
                )
            resolved_dfy_gen = generated_files[0]

        dfy_raw = resolved_dfy_gen.read_text(encoding="utf-8")
        # _py_to_dafny converts datetimes to numeric timestamps. The presence
        # model intentionally has no timestamp or executable token encoding.
        if "datatype DateTime = PyDatetime'" in dfy_raw:
            return ModuleDiffReport(
                module_path=str(mod_file),
                dfy_gen_path=str(resolved_dfy_gen),
                dafny_module_name="",
                seed=seed,
                samples_per_function=samples,
                axiom_functions=(),
                functions=(),
                errors=("Differential execution cannot encode datetime tzinfo presence",),
            )
        schema = parse_dafny_module(dfy_raw)

        # Step 2: Preprocess & translate `.dfy` -> Python via `dafny translate py`
        compilable_dfy = tmp_dir / "model_input.dfy"
        compilable_dfy.write_text(preprocess_dafny_for_py(dfy_raw), encoding="utf-8")
        out_prefix = tmp_dir / "translated" / "model"
        out_prefix.parent.mkdir(parents=True, exist_ok=True)
        translate_res = _run_command(
            [
                str(dafny_exe),
                "translate",
                "py",
                "--no-verify",
                "--include-runtime",
                "--optimize-erasable-datatype-wrapper:false",
                "--allow-warnings",
                f"--output:{out_prefix}",
                str(compilable_dfy),
            ],
            extra_env_pairs=(("DOTNET_SYSTEM_GLOBALIZATION_INVARIANT", "1"),),
        )
        py_out_dir = out_prefix.parent / f"{out_prefix.name}-py"
        if translate_res.returncode != 0 or not py_out_dir.is_dir():
            detail = (translate_res.stderr or translate_res.stdout).strip()
            return ModuleDiffReport(
                module_path=str(mod_file),
                dfy_gen_path=str(resolved_dfy_gen),
                dafny_module_name=schema.module_name,
                seed=seed,
                samples_per_function=samples,
                axiom_functions=schema.user_axioms,
                functions=(),
                errors=(
                    f"`dafny translate py` failed (exit {translate_res.returncode}): {detail}",
                ),
            )

        # Step 3: Load target Python module and extract contracts
        py_source = mod_file.read_text(encoding="utf-8")
        contracts_map = extract_module_contracts(py_source, str(mod_file))
        py_mined = _extract_source_string_literals(py_source)
        all_mined = tuple(dict.fromkeys((*schema.mined_strings, *py_mined)))

        load_capture = _OutcomeCapture()
        py_mod: types.ModuleType | None = None
        with load_capture:
            py_mod = stack.enter_context(_load_python_module(mod_file, project_root))
        if load_capture.error is not None or py_mod is None:
            return ModuleDiffReport(
                module_path=str(mod_file),
                dfy_gen_path=str(resolved_dfy_gen),
                dafny_module_name=schema.module_name,
                seed=seed,
                samples_per_function=samples,
                axiom_functions=schema.user_axioms,
                functions=(),
                errors=(f"Failed to import Python module {mod_file}: {load_capture.error}",),
            )

        # Step 4: Load compiled Dafny module, bind externs, and fuzz each function
        with _import_compiled_dafny(py_out_dir, schema.module_name) as (dafny_mod, dafny_rt):
            _bind_prelude_externs(dafny_mod, dafny_rt)
            _bind_user_axiom_externs(dafny_mod, dafny_rt, schema, py_mod)

            only_set = frozenset(functions) if functions is not None else None
            fn_reports: list[FunctionDiffReport] = []
            for idx, fn_sig in enumerate(schema.functions.values()):
                if not _is_fuzzer_target_function(fn_sig, py_mod, only_set):
                    continue
                matched_contracts: CallableContracts | None = None
                for cand in _dafny_name_to_python_candidates(fn_sig.name):
                    if cand in contracts_map:
                        matched_contracts = contracts_map[cand]
                        break
                fn_reports.append(
                    _fuzz_single_function(
                        dfy_sig=fn_sig,
                        py_mod=py_mod,
                        dafny_mod=dafny_mod,
                        dafny_rt=dafny_rt,
                        schema=schema,
                        contracts=matched_contracts,
                        mined_strings=all_mined,
                        samples=samples,
                        seed=seed + idx * 997,
                    )
                )

        return ModuleDiffReport(
            module_path=str(mod_file),
            dfy_gen_path=str(resolved_dfy_gen),
            dafny_module_name=schema.module_name,
            seed=seed,
            samples_per_function=samples,
            axiom_functions=schema.user_axioms,
            functions=tuple(fn_reports),
        )


# ---------------------------------------------------------------------------
# CLI entrypoint (`python -m leesh.verify_diff`)
# ---------------------------------------------------------------------------


def checked_main(argv: Sequence[str], binary: Path) -> int:
    """Compare every selected Python function to its own independently checked model."""
    parser = argparse.ArgumentParser(
        prog="leesh verify diff",
        description="Check unmarked Python functions and compare with executable Dafny models.",
    )
    parser.add_argument("module", type=Path)
    parser.add_argument(
        "--allow-exec",
        required=True,
        action="store_true",
        help="Allow importing and executing this trusted Python module",
    )
    parser.add_argument("--root", type=Path)
    parser.add_argument("--function", action="append", default=[])
    parser.add_argument("--dafny", type=Path)
    parser.add_argument("--samples", type=int, default=100)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    if args.samples < 1:
        parser.error("--samples must be positive")
    source = args.module.resolve()
    root = _detect_project_root(source, args.root.resolve() if args.root else None)
    dafny = _find_dafny_binary(args.dafny)
    if dafny is None:
        parser.error("Dafny not found, run leesh verify setup")
    results = []
    failed = False
    with tempfile.TemporaryDirectory(prefix="leesh_diff_") as tmp:
        report = Path(tmp) / "check.json"
        command = [
            str(binary),
            "verify",
            "check",
            "--auto",
            "--root",
            str(root),
            "--dafny",
            str(dafny.resolve()),
            "--out",
            tmp,
            "--report",
            str(report),
            str(source),
        ]
        for name in args.function:
            command.extend(["--function", name])
        check = _run_command(command, cwd=root)
        if not report.exists() or check.returncode not in (0, 1):
            print(check.stderr or check.stdout, file=sys.stderr)
            return 2
        audit = json.loads(report.read_text(encoding="utf-8"))
        for target in audit["targets"]:
            name = target["target"].rsplit("::", 1)[1]
            if target["status"] not in ("passed", "empty"):
                failed = True
                if not args.json:
                    print(f"{target['status'].upper()} {name} {target['diagnostic']}")
                continue
            comparison = diff_module(
                source,
                root=root,
                dfy_gen_path=target["generated"],
                dafny_bin=dafny,
                samples=args.samples,
                seed=args.seed,
                functions=[name],
            )
            results.append(comparison.to_dict())
            if not args.json:
                print(comparison.format_human())
            if (
                comparison.has_divergences
                or len(comparison.functions) != 1
                or any(f.status != "passed" or f.tested_inputs == 0 for f in comparison.functions)
            ):
                failed = True
                if not args.json:
                    print(f"FAIL {name} did not establish differential agreement", file=sys.stderr)
    if args.json:
        print(json.dumps({"verification": audit, "comparisons": results}, indent=2))
    return int(failed or not results or check.returncode != 0)


def _build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python -m leesh.verify_diff",
        description=(
            "Differential execution fuzzer comparing Dafny-translated Python "
            "(`dafny translate py`) against real Python."
        ),
    )
    parser.add_argument("module", help="Path to the verified Python module (.py)")
    parser.add_argument(
        "--root",
        default=None,
        help="Workspace root directory (auto-detected from leesh.toml/pyproject.toml if omitted)",
    )
    parser.add_argument(
        "--dafny",
        default=None,
        help="Path to the Dafny executable (defaults to PATH or managed ~/.cache/leesh/dafny)",
    )
    parser.add_argument(
        "--dfy-gen",
        default=None,
        help="Optional path to a pre-generated .dfy.gen file (skips `leesh verify gen`)",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=100,
        help="Target number of valid fuzzed inputs per function (default: 100)",
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=42,
        help="Deterministic PRNG seed (default: 42)",
    )
    parser.add_argument(
        "--function",
        action="append",
        dest="functions",
        default=None,
        help="Limit fuzzing to specific function name(s) (repeatable)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="json_output",
        help="Emit machine-readable JSON report to stdout",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint returning 0 on clean agreement, 1 on divergence, 2 on error."""
    parser = _build_arg_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    report = diff_module(
        args.module,
        root=args.root,
        dafny_bin=args.dafny,
        dfy_gen_path=args.dfy_gen,
        samples=args.samples,
        seed=args.seed,
        functions=args.functions,
    )
    if args.json_output:
        print(json.dumps(report.to_dict(), indent=2))
    else:
        print(report.format_human())
    if report.errors:
        return 2
    if report.total_divergences > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
