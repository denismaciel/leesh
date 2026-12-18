from __future__ import annotations

from conftest import Project

SERVICE = "src/example/domains/orders/service.py"
OTHER = "src/example/domains/orders/other.py"
UNIT_TEST = "tests/test_orders.py"


def unread(project: Project, path: str = SERVICE) -> list[str | None]:
    return [f.target for f in project.findings(path) if f.code == "LIT515"]


def enable(project: Project) -> None:
    project.manifest("[workspace]\ndead_code = true\n")


REPOSITORY = """class Repository:
    def __init__(self, session: object, *, clock: object, limit: int) -> None:
        self._session = session
        self._clock = clock
        self._limit = limit
        self.public = limit

    def load(self) -> object:
        return (self._session, getattr(self, "_limit"))
"""


def test_lit515_reports_stored_parameters_no_method_reads(project: Project) -> None:
    enable(project)
    project.write({SERVICE: REPOSITORY})
    [finding] = [f for f in project.findings(SERVICE) if f.code == "LIT515"]
    assert (finding.line, finding.target) == (4, "Repository._clock")
    assert finding.message == (
        "Repository.__init__ stores parameter clock as self._clock but no method reads it; "
        "drop the parameter or use it"
    )


def test_lit515_is_opt_in(project: Project) -> None:
    project.write({SERVICE: REPOSITORY})
    assert unread(project) == []


def test_lit515_follows_subclasses_and_bases(project: Project) -> None:
    enable(project)
    project.write(
        {
            SERVICE: REPOSITORY,
            OTHER: (
                "from example.domains.orders.service import Repository\n"
                "class Timed(Repository):\n"
                "    def now(self) -> object:\n"
                "        return self._clock\n"
            ),
        }
    )
    assert unread(project) == []


def test_lit515_keeps_attributes_read_elsewhere_or_dynamically(project: Project) -> None:
    enable(project)
    project.write(
        {SERVICE: REPOSITORY, OTHER: "def peek(r: object) -> object:\n    return r._clock\n"}
    )
    assert unread(project) == []
    project.write(
        {
            SERVICE: REPOSITORY
            + "    def dump(self) -> dict[str, object]:\n        return vars(self)\n",
            OTHER: "",
        }
    )
    assert unread(project) == []


def test_lit515_marks_attributes_only_tests_read(project: Project) -> None:
    enable(project)
    project.write(
        {
            SERVICE: REPOSITORY,
            UNIT_TEST: (
                "from example.domains.orders.service import Repository\n"
                "def test_clock() -> None:\n"
                "    repo = Repository(1, clock=2, limit=3)\n"
                "    assert repo._clock == 2\n"
            ),
        }
    )
    [finding] = [f for f in project.findings(SERVICE) if f.code == "LIT515"]
    assert finding.target == "Repository._clock"
