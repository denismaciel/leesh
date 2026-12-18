from __future__ import annotations

import pytest
from conftest import Project

API = "src/example/app/api.py"
HELPERS = "src/example/app/helpers.py"
PACKAGE = "src/example/app/tools/__init__.py"


def unresolved(project: Project, path: str = API) -> list[tuple[int, str | None]]:
    return [(f.line, f.target) for f in project.findings(path) if f.code == "LIT107"]


def test_lit107_reports_a_name_the_module_does_not_bind(project: Project) -> None:
    project.write(
        {
            HELPERS: "def renamed(): ...\n",
            API: "from example.app.helpers import original, renamed\n",
        }
    )
    [finding] = [f for f in project.findings(API) if f.code == "LIT107"]
    assert finding.line == 1
    assert finding.target == "example.app.helpers.original"
    assert finding.message == (
        "cannot import name original from example.app.helpers: "
        "it neither binds original nor has a submodule original"
    )


@pytest.mark.parametrize(
    "definition",
    [
        "class Name: ...\n",
        "async def Name(): ...\n",
        "Name = 1\n",
        "Name: int = 1\n",
        "Name, *rest = [1, 2]\n",
        "for Name in range(2): ...\n",
        "import contextlib\nwith contextlib.nullcontext() as Name: ...\n",
        "if (Name := 1): ...\n",
        "VALUES = [Name := 1]\n",
        "def setup():\n    global Name\n    Name = 1\n",
        "type Name = int\n",
        "import os as Name\n",
        "import os.path as Name\n",
        "from os import path as Name\n",
        "lazy from os import path as Name\n",
        "import sys\nif sys.platform == 'win32':\n    Name = 1\n",
        "try:\n    from tomllib import loads as Name\nexcept ImportError:\n    Name = None\n",
        "from typing import TYPE_CHECKING\nif TYPE_CHECKING:\n    Name: int\n",
        "match 1:\n    case int(Name): ...\n",
        "def __getattr__(name: str) -> int:\n    return 1\n",
        "globals()['Name'] = 1\n",
        "import sys\nsetattr(sys.modules[__name__], 'Name', 1)\n",
        "from os.path import *\n",
    ],
)
def test_lit107_accepts_every_module_level_binding(project: Project, definition: str) -> None:
    project.write({HELPERS: definition, API: "from example.app.helpers import Name\n"})
    assert unresolved(project) == []


def test_lit107_ignores_bare_annotations_outside_type_checking(project: Project) -> None:
    project.write({HELPERS: "Name: int\n", API: "from example.app.helpers import Name\n"})
    assert unresolved(project) == [(1, "example.app.helpers.Name")]


def test_lit107_follows_re_exports_and_star_imports(project: Project) -> None:
    project.write(
        {
            "src/example/app/base.py": "def shared(): ...\ndef _private(): ...\n",
            HELPERS: "from example.app.base import *\n",
            API: (
                "from example.app.helpers import shared\n"
                "from example.app.helpers import _private\n"
                "from example.app.helpers import missing\n"
            ),
        }
    )
    assert unresolved(project) == [
        (2, "example.app.helpers._private"),
        (3, "example.app.helpers.missing"),
    ]


def test_lit107_star_imports_respect_dunder_all(project: Project) -> None:
    project.write(
        {
            "src/example/app/base.py": (
                "__all__ = ['_listed']\ndef _listed(): ...\ndef hidden(): ...\n"
            ),
            HELPERS: "from example.app.base import *\n",
            API: (
                "from example.app.helpers import _listed\nfrom example.app.helpers import hidden\n"
            ),
        }
    )
    assert unresolved(project) == [(2, "example.app.helpers.hidden")]


def test_lit107_accepts_submodules_and_namespace_subpackages(project: Project) -> None:
    project.write(
        {
            PACKAGE: "",
            "src/example/app/tools/files.py": "",
            "src/example/app/tools/native/data.txt": "",
            API: (
                "from example.app.tools import files, native\n"
                "from example.app import tools\n"
                "from example.app.tools import absent\n"
            ),
        }
    )
    assert unresolved(project) == [(3, "example.app.tools.absent")]


def test_lit107_resolves_relative_imports(project: Project) -> None:
    project.write(
        {
            PACKAGE: "from .files import read\n",
            "src/example/app/tools/files.py": "def read(): ...\n",
            "src/example/app/tools/use.py": "from . import read, write\nfrom .files import read\n",
        }
    )
    assert unresolved(project, "src/example/app/tools/use.py") == [(1, "example.app.tools.write")]


def test_lit107_skips_guarded_imports_and_modules_outside_the_workspace(
    project: Project,
) -> None:
    project.write(
        {
            HELPERS: "",
            API: (
                "try:\n"
                "    from example.app.helpers import optional\n"
                "except ImportError:\n"
                "    optional = None\n"
                "import contextlib\n"
                "with contextlib.suppress(ModuleNotFoundError, ImportError):\n"
                "    from example.app.helpers import other\n"
                "from os import not_in_os\n"
                "from example.app.unknown import name\n"
            ),
        }
    )
    assert unresolved(project) == []


def test_lit107_reports_deferred_and_type_checking_imports(project: Project) -> None:
    project.write(
        {
            HELPERS: "",
            API: (
                "from typing import TYPE_CHECKING\n"
                "if TYPE_CHECKING:\n"
                "    from example.app.helpers import Typed\n"
                "def run():\n"
                "    from example.app.helpers import deferred\n"
                "lazy from example.app.helpers import later\n"
            ),
        }
    )
    assert unresolved(project) == [
        (3, "example.app.helpers.Typed"),
        (5, "example.app.helpers.deferred"),
        (6, "example.app.helpers.later"),
    ]
