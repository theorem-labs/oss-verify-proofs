"""The pytest plugin of every tool test action: a test skipped for a reason that its test file does not declare
fails, since a skip is a check that did not happen. It takes the skip logic of pr.yml's no_skip plugin.

It decides in the process that runs each test, so that it holds under pytest-xdist, whose controller collects no test
and does not take a worker's exit status: a skipped report or an expected failure (a test, a subtest, a class or
module setup, or a collection, such as importorskip or a module-level skip) becomes a failed report that names the
node and the reason, unless that reason, the text after `Skipped: `, is a declared one, character for character.
pytest 9.1 reports a skipped subtest as SUBSKIPPED and counts it as a pass, so it is judged here too.

A test file declares its reasons in a module-level tuple of strings, SKIP_REASONS, the reasons that hold only over a
cut tree in CUT_SKIP_REASONS, and those that hold only outside an action, where a program, a service or a clone that
an action always has can be missing, in NO_ACTION_SKIP_REASONS; all are read from its source with ast, since a skip at
collection comes from a module that never finished its import. A test file with none may not skip. The lines of
--ossv-skip-reasons FILE are declared for every test file. A reason of NO_ACTION_SKIP_REASONS fails whatever else
lists it, so an action that lost what its test needs cannot pass by skipping. With --ossv-whole-tree, given in an
action of the internal tree, a cut-only reason fails, so a declaration that drops an internal input cannot pass as
that skip. A skip for one of CONTAINER_REASONS fails too, unless the file's TEST_CONTAINER_CASES names the case: the
container job runs the cases that a file names, so a case that skips here and that it does not name would run nowhere.
A skip for a reason that ends in CONTAINER_ENDING, as those do, and is none of them fails, whatever lists it: the check
of the names knows those reasons alone, so it asks for no name of a case that skips for the same cause in other words.
A session that collects no test fails, and one whose only collection skipped for a declared reason passes, where pytest
would exit 5. Beside script_case.py, the action's test file is judged by itself: the script's case is none of its cases,
so a session that ran that case alone is one of no test.
"""

import ast

import pytest

NAMES = ("SKIP_REASONS", "CUT_SKIP_REASONS", "NO_ACTION_SKIP_REASONS")
CONTAINER_CASES = "TEST_CONTAINER_CASES"
# The reasons for which a case skips here and runs in the container job, a copy of container_cases.py's REASONS, since a
# release holds this file and not that one.
CONTAINER_REASONS = (
    "needs a container runtime, `ptrace` or a namespace, which no action has",
    "needs root and cgroup v2, which no action has",
    "needs a git checkout of the whole tree and same-filesystem hard links, which no action has",
)
CONTAINER_ENDING = "which no action has"
SCRIPT_CASE = "script_case.py"


def _strings(node, name, path):
    """The value of the syntax node, which the test file at path gives name: a tuple of literal strings, or an error."""
    try:
        value = ast.literal_eval(node)
    except ValueError:
        value = None
    if not (isinstance(value, tuple) and all(isinstance(r, str) for r in value)):
        raise ValueError("%s of %s is not a tuple of literal strings" % (name, path))
    return value


def declarations(path):
    """Each tuple of NAMES and CONTAINER_CASES of the test file at path, read from its source. CONTAINER_CASES is read
    as the container job reads it, from the first plain assignment to that name alone: a case that another form names is
    one that the job does not run."""
    found = dict.fromkeys(NAMES + (CONTAINER_CASES,), ())
    if path.suffix != ".py" or not path.is_file():
        return found
    body = ast.parse(path.read_bytes(), str(path)).body
    for node in body:
        if isinstance(node, ast.Assign) and [getattr(t, "id", None) for t in node.targets] == [CONTAINER_CASES]:
            found[CONTAINER_CASES] = _strings(node.value, CONTAINER_CASES, path)
            break
    for node in body:
        if isinstance(node, ast.Assign):
            targets = node.targets
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            targets = [node.target]
        else:
            continue
        for target in targets:
            if isinstance(target, ast.Name) and target.id in NAMES:
                found[target.id] = _strings(node.value, target.id, path)
    return found


def reason(report):
    """The reason of a skipped report or of an expected failure: the text after `Skipped: `, or after
    `unittest.case.SkipTest: `, which pytest writes for a module that raises unittest.SkipTest as it is imported."""
    if hasattr(report, "wasxfail"):
        return report.wasxfail
    longrepr = report.longrepr
    message = longrepr[2] if isinstance(longrepr, (tuple, list)) else str(longrepr)
    for kind in ("Skipped", "unittest.case.SkipTest"):
        if message == kind:
            return ""
        if message.startswith(kind + ": "):
            return message[len(kind) + 2:]
    return message


def case_of(node):
    """The id of a pytest node within its test file, as TEST_CONTAINER_CASES writes one: the names of the node and of
    the classes above it, without the `@<group>` that pytest-xdist adds to the node's own id; empty for the file."""
    names = []
    while not isinstance(node, (pytest.File, pytest.Directory, pytest.Session)):
        names.append(node.name)
        node = node.parent
    return "::".join(reversed(names))


def names_case(names, case):
    """Whether one of names, a file's TEST_CONTAINER_CASES, takes case: by itself, by a class that holds it, or by its
    function for each of its parameters, as pytest selects the cases of an id."""
    return any(case == n or case.startswith((n + "::", n + "[")) for n in names)


def refusal(reason, reasons, cut, no_action, whole_tree, named):
    """Why a skip for reason fails, given the declared reasons, the cut-only ones, those that hold only outside an
    action, and whether TEST_CONTAINER_CASES names the case; None where it passes."""
    if reason in no_action:
        return "the reason %r, which NO_ACTION_SKIP_REASONS keeps for runs outside an action" % reason
    if reason in CONTAINER_REASONS and not named:
        return ("the reason %r of the container job, and its test file's TEST_CONTAINER_CASES does not name the case, "
                "so that no job runs it" % reason)
    if reason.endswith(CONTAINER_ENDING) and reason not in CONTAINER_REASONS:
        return ("the reason %r, which is none of CONTAINER_REASONS, the only words for what no action has that the "
                "container job's check of the names knows" % reason)
    if reason in reasons:
        return None
    if reason in cut:
        return "the cut-only reason %r, in an action of the whole tree" % reason if whole_tree else None
    return "the reason %r, which its test file does not declare" % reason


def script_runs(nodeid):
    """Whether nodeid, or an argument of pytest, names script_case.py's case, which runs a script and not a test file."""
    return nodeid.split("::")[0].rsplit("/", 1)[-1] == SCRIPT_CASE


class Declared:
    """The plugin in one pytest process: the reasons of each test file that it has read."""

    def __init__(self, config):
        self.listed = ()
        if config.getoption("ossv_skip_reasons"):
            with open(config.getoption("ossv_skip_reasons"), encoding="utf-8") as f:
                self.listed = tuple(line for line in f.read().splitlines() if line)
        self.whole_tree = config.getoption("ossv_whole_tree")
        self.files = {}
        self.collection_skipped = False
        self.beside_script = len({script_runs(str(arg)) for arg in config.args}) == 2
        self.file_ran = False

    def judge(self, report, node):
        if not (report.skipped or hasattr(report, "wasxfail")):
            return
        why = reason(report)
        try:
            if node.path not in self.files:
                self.files[node.path] = declarations(node.path)
        except (SyntaxError, ValueError) as e:
            problem = "the reason %r, since %s" % (why, e)
        else:
            declared = self.files[node.path]
            problem = refusal(why, declared["SKIP_REASONS"] + self.listed, declared["CUT_SKIP_REASONS"],
                              declared["NO_ACTION_SKIP_REASONS"], self.whole_tree,
                              names_case(declared[CONTAINER_CASES], case_of(node)))
        if problem is None:
            return
        kind = "skipped"
        if hasattr(report, "wasxfail"):
            kind = "an expected failure"
            del report.wasxfail
        report.outcome = "failed"
        report.longrepr = "%s: %s for %s" % (report.nodeid, kind, problem)

    @pytest.hookimpl(wrapper=True, tryfirst=True)
    def pytest_runtest_makereport(self, item, call):
        report = yield
        self.judge(report, item)
        return report

    @pytest.hookimpl(wrapper=True, tryfirst=True)
    def pytest_make_collect_report(self, collector):
        report = yield
        self.judge(report, collector)
        return report

    def pytest_collectreport(self, report):
        if report.skipped:
            self.collection_skipped = True

    def pytest_runtest_logreport(self, report):
        if not script_runs(report.nodeid):
            self.file_ran = True

    def pytest_sessionfinish(self, session, exitstatus):
        script_alone = (exitstatus == pytest.ExitCode.OK and self.beside_script and not self.file_ran
                        and not hasattr(session.config, "workerinput"))
        if exitstatus == pytest.ExitCode.NO_TESTS_COLLECTED or script_alone:
            if self.collection_skipped:
                session.exitstatus = pytest.ExitCode.OK
            else:
                print("\ndeclared_skips: the session collected no test%s" % (
                    " of its file, and ran the case of script_case.py alone" if script_alone else ""), flush=True)
                session.exitstatus = pytest.ExitCode.TESTS_FAILED


def pytest_addoption(parser):
    group = parser.getgroup("ossv", "OSS Verify's tool test actions")
    group.addoption("--ossv-skip-reasons", metavar="FILE",
                    help="a file whose lines are skip reasons declared for every test file")
    group.addoption("--ossv-whole-tree", action="store_true",
                    help="the tree is the internal one, where a cut-only skip reason fails")


def pytest_configure(config):
    config.pluginmanager.register(Declared(config), "declared_skips_state")
