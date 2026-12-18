from __future__ import annotations

import pytest
from conftest import ManifestError, Project

CONFIG = """\
[shape_boundaries]
persisted = ["src/example/db/**"]
api = ["src/example/entrypoints/**"]
"""

PARTS = "src/example/shared/parts.py"
DOCUMENT = "src/example/db/documents.py"
SCHEMA = "src/example/entrypoints/schemas.py"


def coupled(project: Project) -> list[tuple[str, int, str | None]]:
    return [(f.filename, f.line, f.target) for f in project.findings() if f.code == "LIT108"]


def write_parts(project: Project, extra: str = "") -> Project:
    return project.write(
        {
            "src/example/shared/__init__.py": "from example.shared.parts import Part\n",
            PARTS: f"""\
            from enum import StrEnum

            from pydantic import BaseModel


            class Kind(StrEnum):
                A = "a"


            class Part(BaseModel):
                name: str
                kind: Kind
            {extra}
            """,
        }
    )


def test_lit108_reports_a_class_reachable_from_both_sides(project: Project) -> None:
    write_parts(project).manifest(CONFIG).write(
        {
            DOCUMENT: """\
            from pydantic import BaseModel

            from example.shared.parts import Part


            class Document(BaseModel):
                parts: list[Part]
            """,
            SCHEMA: """\
            from typing import Annotated

            from pydantic import BaseModel, Field

            from example.shared import Part


            class Response(BaseModel):
                part: Annotated["Part | None", Field(description="x")]
            """,
        }
    )
    [finding] = [f for f in project.findings() if f.code == "LIT108"]
    assert (finding.filename, finding.line, finding.target) == (
        PARTS,
        10,
        "example.shared.parts.Part",
    )
    assert finding.message == (
        "`Part` is both a persisted shape (src/example/db/documents.py: Document -> Part) "
        "and an API shape (src/example/entrypoints/schemas.py: Response -> Part); keep a "
        "stored class and an API class that translate through a domain value"
    )


def test_lit108_enums_are_opt_in(project: Project) -> None:
    write_parts(project).manifest(CONFIG + "include_enums = true\n").write(
        {
            DOCUMENT: "from example.shared.parts import Part\nfrom pydantic import BaseModel\n"
            "class Document(BaseModel):\n    part: Part\n",
            SCHEMA: "from example.shared.parts import Part\nfrom pydantic import BaseModel\n"
            "class Response(BaseModel):\n    part: Part\n",
        }
    )
    assert [t for _, _, t in coupled(project)] == [
        "example.shared.parts.Kind",
        "example.shared.parts.Part",
    ]


def test_lit108_fieldless_bases_aliases_and_dataclasses(project: Project) -> None:
    project.manifest(CONFIG).write(
        {
            "src/example/shared/base.py": """\
            from dataclasses import dataclass

            from pydantic import BaseModel, ConfigDict


            class Strict(BaseModel):
                model_config = ConfigDict(extra="forbid")


            @dataclass(frozen=True)
            class Money:
                amount: int


            type Amount = Money | None
            """,
            DOCUMENT: """\
            from example.shared.base import Amount, Strict


            class Document(Strict):
                total: Amount
            """,
            SCHEMA: """\
            from example.shared.base import Money, Strict


            class Response(Strict):
                total: dict[str, Money]
            """,
        }
    )
    assert [t for _, _, t in coupled(project)] == ["example.shared.base.Money"]


def test_lit108_roots_come_from_routes_not_helpers_or_dependencies(project: Project) -> None:
    write_parts(project).manifest(CONFIG).write(
        {
            DOCUMENT: "from example.shared.parts import Part\nfrom pydantic import BaseModel\n"
            "class Document(BaseModel):\n    part: Part\n",
            "src/example/shared/views.py": """\
            from pydantic import BaseModel

            from example.shared.parts import Part


            class Holder(BaseModel):
                part: Part
            """,
            "src/example/entrypoints/routes.py": """\
            from fastapi import APIRouter, Depends

            from example.shared.parts import Part
            from example.shared.views import Holder

            router = APIRouter()


            def helper(part: Part) -> Part:
                return part


            class _Internal:
                part: Part


            @router.get("/x")
            def route(holder: Holder = Depends(lambda: None)) -> int:
                return 1
            """,
        }
    )
    assert coupled(project) == []
    project.write(
        {
            "src/example/entrypoints/routes.py": """\
            from fastapi import APIRouter

            from example.shared.views import Holder

            router = APIRouter()


            @router.get("/x", response_model=Holder)
            def route():
                return None
            """
        }
    )
    assert [t for _, _, t in coupled(project)] == [
        "example.shared.parts.Part",
    ]


def test_lit108_imports_signatures_specs_and_exempt(project: Project) -> None:
    write_parts(project).manifest(
        """\
        [shape_boundaries]
        persisted = ["src/example/db/**", "src/example/flows/**", "example.shared.parts:Part"]
        api = ["src/example/entrypoints/**"]
        imports = ["src/example/db/**"]
        signatures = ["src/example/flows/**"]
        seed_exclude = ["src/example/models/**"]
        exempt = ["example.models.value:Value"]
        """
    ).write(
        {
            "src/example/models/value.py": "from dataclasses import dataclass\n"
            "@dataclass\nclass Value:\n    x: int\n",
            "src/example/shared/step.py": "from dataclasses import dataclass\n"
            "@dataclass\nclass StepResult:\n    x: int\n",
            "src/example/shared/imported.py": "from dataclasses import dataclass\n"
            "@dataclass\nclass Imported:\n    x: int\n",
            "src/example/db/repo.py": "from example.models.value import Value\n"
            "from example.shared.imported import Imported\n",
            "src/example/flows/job.py": "from example.shared.step import StepResult\n"
            "def step(value: int) -> StepResult: ...\n",
            SCHEMA: """\
            from pydantic import BaseModel

            from example.models.value import Value
            from example.shared.imported import Imported
            from example.shared.parts import Part
            from example.shared.step import StepResult


            class Response(BaseModel):
                part: Part
                value: Value
                imported: Imported
                step: StepResult
            """,
        }
    )
    assert [t for _, _, t in coupled(project)] == [
        "example.shared.imported.Imported",
        "example.shared.parts.Part",
        "example.shared.step.StepResult",
    ]


def test_lit108_needs_both_root_lists(project: Project) -> None:
    project.manifest('[shape_boundaries]\npersisted = ["src/example/db/**"]\n')
    with pytest.raises(ManifestError, match="needs both persisted and api roots"):
        project.findings()
    project.manifest('[shape_boundaries]\npersisted = ["x"]\napi = ["y"]\nexempt = ["NoColon"]\n')
    with pytest.raises(ManifestError, match="must be module:Class"):
        project.findings()


def test_lit108_is_off_without_configuration(project: Project) -> None:
    write_parts(project).write(
        {
            DOCUMENT: "from example.shared.parts import Part\nfrom pydantic import BaseModel\n"
            "class Document(BaseModel):\n    part: Part\n",
            SCHEMA: "from example.shared.parts import Part\nfrom pydantic import BaseModel\n"
            "class Response(BaseModel):\n    part: Part\n",
        }
    )
    assert coupled(project) == []
