"""tools/oft/tests/parallel.py, the runner pr.yml's test jobs use: it never reports green while it ran less than
`unittest discover` would have, in each of the folders it takes, and it reports EnrollTools's test where the run of
tools/enroll/tests stands in for that class.  With --weights it runs the heaviest classes in parts and the other
classes of a module in groups, and with --leg one leg's share of those, and the legs together run each test exactly
once.  And the record its classes give, as the inner runs of the callers of recorded_run_passes give
it: each case's id, outcome and seconds, or "not run" for a case a skip decorator skips."""
import contextlib
import io
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import textwrap
import types
import unittest
from unittest import mock

from oft import yamlio
from oft.tests import helpers, outcome_record, parallel

PASSING = '''
import unittest

class Passes(unittest.TestCase):
    def test_one(self):
        pass

    def test_two(self):
        pass
'''

#: a case a skip decorator skips, which unittest never times, and a case it runs
SKIPS = '''
import unittest

class Skips(unittest.TestCase):
    @unittest.skip("not here")
    def test_skipped(self):
        pass

    def test_run(self):
        pass
'''

#: a case that fails with a message its own line does not hold, so that the message stands once in the run's output
FAILING = '''
import unittest

class Fails(unittest.TestCase):
    def test_it(self):
        self.fail("the probe's own " + "diagnostic")
'''

DIAGNOSTIC = "the probe's own diagnostic"

#: a case's line in unittest's list of durations (`--durations 0`) starts with its seconds
SECONDS = r"[0-9]+\.[0-9]{3}s"

PR_YML = os.path.join(helpers.REPO, ".github", "workflows", "pr.yml")


def assert_recorded(test, output, ident, outcome="ok", seconds=SECONDS):
    """Fail `test` unless `output`, a unittest run's at `-v --durations 0`, holds the case `ident` (module.Class.test)
    with its outcome, on its `<test> (<ident>) ... <outcome>` line, and with `seconds` (a pattern), on its line of the
    list of durations."""
    shown = re.escape("%s (%s)" % (ident.rsplit(".", 1)[1], ident))
    test.assertRegex(output, r"(?m)^%s \.\.\. %s$" % (shown, re.escape(outcome)))
    test.assertRegex(output, r"(?m)^%s +%s$" % (seconds, shown))


@contextlib.contextmanager
def probe(source):
    """A directory of its own whose one file, test_probe.py, holds `source`."""
    with tempfile.TemporaryDirectory() as start:
        with open(os.path.join(start, "test_probe.py"), "w", encoding="utf-8") as f:
            f.write(source)
        yield start


def log_of(call):
    """(the result, the log) of a test that calls `call` with itself, run by unittest: what it prints and unittest's
    report of it, in one text, as a CI log holds them."""
    class Probe(unittest.TestCase):
        def test_it(self):
            call(self)

    log = io.StringIO()
    with contextlib.redirect_stdout(log):
        result = unittest.TextTestRunner(stream=log).run(Probe("test_it"))
    return result, log.getvalue()


def script_passes(test, script, *args, stderr=""):
    """Run the Python script `script` from the repository root in a process of its own.  Fail `test` unless it exits 0
    and its standard error holds `stderr`, with its whole output in the failure message; print the output where it
    passes, so that the log holds it once either way."""
    run = subprocess.run([sys.executable, "-B", script, *args], cwd=helpers.REPO, capture_output=True,
                         encoding="utf-8", errors="replace")
    output = run.stdout + run.stderr
    test.assertEqual(run.returncode, 0, output)
    # not assertIn, whose message repeats the whole stderr: a failing run's output is to stand once in the log
    test.assertTrue(stderr in run.stderr, output)
    print("\n" + output, end="", flush=True)


def recorded_run_passes(test, *args):
    """Run `python -m unittest <args>` from the repository root in a process of its own, as outcome_record.py records
    it: each of its tests' id, outcome and seconds, or "not run".  Fail `test` unless it passes (script_passes)."""
    script_passes(test, outcome_record.__file__, *args, stderr="\nOK")


FAILS = '''
import unittest

class Fails(unittest.TestCase):
    def test_it(self):
        self.fail("no")
'''

# the helper module beside the test modules of a --start directory, as tools/publish/tests holds support.py
SUPPORT = '''
GREETING = "hello"
'''

# a test module of a --start directory that imports the helper module beside it
USES_SUPPORT = '''
import unittest

from support import GREETING


class Greets(unittest.TestCase):
    def test_one(self):
        self.assertEqual(GREETING, "hello")

    def test_two(self):
        self.assertEqual(GREETING.upper(), "HELLO")


class GreetsAgain(unittest.TestCase):
    def test_three(self):
        self.assertEqual(len(GREETING), 5)
'''

DATA = "the data in the caller's directory"


def passing(cls, n):
    """The source of a module with one test class, cls, of n passing tests."""
    return "import unittest\n\n\nclass %s(unittest.TestCase):\n%s" % (
        cls, "".join("    def test_%d(self):\n        pass\n\n" % i for i in range(n)))


# a module whose one class skips itself in setUpClass, as tools/enroll/tests/test_go.py's GoEndToEnd does on a tree
# with no Go build: unittest records one skip, in setUpClass's name, and runs neither of the class's tests
SKIPS_IN_SET_UP_CLASS = '''
import unittest

class GoLike(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raise unittest.SkipTest("no Go build")

    def test_one(self):
        pass

    def test_two(self):
        pass
'''

# a module that skips itself in setUpModule: unittest records one skip, in setUpModule's name, and runs none of the
# tests of its two classes
SKIPS_IN_SET_UP_MODULE = '''
import unittest

def setUpModule():
    raise unittest.SkipTest("no Go build")

class NoGo(unittest.TestCase):
    def test_one(self):
        pass

    def test_two(self):
        pass

class AlsoNoGo(unittest.TestCase):
    def test_it(self):
        pass
'''

# a module whose class has a second test in discovery's process and not in the class's own process (`--one` is on that
# process's command line alone), which loads the class by its name: that process runs fewer tests than discovery
# found, none of them failed or skipped
SHRINKS = '''
import sys
import unittest

class Shrinks(unittest.TestCase):
    def test_one(self):
        pass

if "--one" not in sys.argv:
    Shrinks.test_two = lambda self: None
'''

# The three kinds of folder the runner takes (parallel.SUITES), each laid out under a scratch root that stands for the
# repository: a package, discovered from the folder above it, as tools/oft/tests is from tools/; and two folders that
# are no package, each its own top and run from the root, as tools/enroll/tests and tools/publish/tests are.
PACKAGE = "parallel_probe"
FOLDERS = (PACKAGE, "tools/enroll/tests", "tools/publish/tests")

# the line unittest's verbose output prints for EnrollTools's one test, with its outcome
ENROLL_TOOLS_LINE = ("test_tools_enroll_tests_pass "
                     "(oft.tests.test_enroll_tools.EnrollTools.test_tools_enroll_tests_pass) ... %s\n")


def lay_out(root, folder, modules):
    """folder under root, holding modules ({file name: source}), as the parallel.Suite that runs it as parallel.SUITES
    runs its kind: PACKAGE discovered from root in this process's working directory, any other folder its own top, in
    root."""
    start = os.path.join(root, *folder.split("/"))
    os.makedirs(start)
    if folder == PACKAGE:
        open(os.path.join(start, "__init__.py"), "w").close()
    for name, source in modules.items():
        with open(os.path.join(start, name), "w", encoding="utf-8") as f:
            f.write(textwrap.dedent(source))
    return parallel.Suite(start, root, None) if folder == PACKAGE else parallel.Suite(start, start, root)


def ident(folder, name):
    """The id unittest gives name, a module, class or test of folder: under the package's name in PACKAGE."""
    return "%s.%s" % (PACKAGE, name) if folder == PACKAGE else name


def failed(out):
    """The lines of the runner's FAILED list in out, `FAILED (n):` and the ids after it (a worker's own output says
    `FAILED (failures=1)`)."""
    parts = re.split(r"\nFAILED \(\d+\):\n", out)
    return parts[-1].splitlines() if len(parts) > 1 else []


class Probe(unittest.TestCase):
    def run_suites(self, root, suites, jobs=2, progress=None, **leg):
        """parallel.run over suites, with root as the repository it names files from, and leg's keywords (leg,
        weights, cap): (its exit, its output).  The line it writes as each class ends goes to progress, when it is
        given."""
        out = io.StringIO()
        with mock.patch.object(parallel, "REPO", root):
            status = parallel.run(jobs=jobs, out=out, progress=io.StringIO() if progress is None else progress,
                                  suites=suites, **leg)
        return status, out.getvalue()

    def run_over(self, modules, folder=PACKAGE, jobs=2, progress=None):
        """parallel.run over folder holding modules, under a root of its own: (its exit, its output).  The line it
        writes as each class ends goes to progress, when it is given."""
        with tempfile.TemporaryDirectory() as root:
            return self.run_suites(root, [lay_out(root, folder, modules)], jobs=jobs, progress=progress)


class Runner(Probe):
    def test_no_test_class_fails(self):
        """`unittest discover` exits 5 when no test ran; the runner fails too."""
        status, out = self.run_over({})
        self.assertEqual(status, 1, out)
        self.assertIn("no test class found", out)

    def test_a_folder_that_is_not_in_the_tree_fails(self):
        with tempfile.TemporaryDirectory() as root:
            start = os.path.join(root, "tools", "publish", "tests")
            status, out = self.run_suites(root, [parallel.Suite(start, start, root)])
        self.assertEqual(status, 1, out)
        self.assertEqual(out, "tools/publish/tests: no such folder in this tree\n")

    def test_publish_tests_on_the_command_line_of_a_tree_without_it_is_a_usage_error(self):
        """A release's tree has no tools/publish/tests, since its cut removes tools/publish/: there the FOLDER
        publish/tests is a usage error, exit 2 with argparse's error line, before any run starts, where the test above's
        folder that is not in the tree fails its run, exit 1 (parallel._folder says why)."""
        with tempfile.TemporaryDirectory() as root:
            gone = os.path.join(root, "tools", "publish", "tests")
            with mock.patch.object(parallel, "REPO", root), mock.patch.object(parallel, "PUBLISH_TESTS", gone):
                self.assertUsageError(["publish/tests"], "argument FOLDER: tools/publish/tests is not in this tree: "
                                                         "the internal repository's alone")

    def assertUsageError(self, argv, refusal):
        """parallel.main(argv) is refused as a usage error: exit 2, refusal as argparse's error line (the last it
        writes to stderr), and no run started."""
        with mock.patch.object(parallel, "run") as run, contextlib.redirect_stderr(io.StringIO()) as err:
            with self.assertRaises(SystemExit) as e:
                parallel.main(argv)
        self.assertEqual(e.exception.code, 2)
        self.assertEqual(err.getvalue().splitlines()[-1:], ["oft.tests.parallel: error: " + refusal])
        run.assert_not_called()

    def test_fewer_than_one_process_on_the_command_line_is_a_usage_error(self):
        """--jobs is the size of the pool: none or a negative number of processes runs nothing, so the command line
        is refused before any run starts, exit 2 (parallel._processes)."""
        for jobs in ("0", "-1"):
            with self.subTest(jobs=jobs):
                self.assertUsageError(["--jobs=" + jobs], "argument --jobs: at least one process")

    def test_a_cap_that_is_no_number_of_seconds_over_0_on_the_command_line_is_a_usage_error(self):
        """--cap is the seconds over which a run with weights runs a class in parts and to which it fills a group: 0, a
        negative number, text that is no number, and a number that is not finite are refused before any run starts,
        exit 2, as --jobs refuses fewer than one process (parallel._cap)."""
        for cap in ("0", "-1", "x", "", "nan", "inf"):
            with self.subTest(cap=cap):
                self.assertUsageError(["--cap=" + cap], "argument --cap: not a number of seconds over 0")
        self.assertEqual((parallel._cap("60"), parallel._cap("0.5")), (60.0, 0.5))

    def test_a_folder_that_the_runner_does_not_take_on_the_command_line_is_a_usage_error(self):
        """A FOLDER is one of parallel.SUITES' names; any other (a folder with no suite, or a suite's path in the tree
        in place of its name) is refused before any run starts, exit 2, whatever else the command line names
        (parallel._folder)."""
        refusal = "argument FOLDER: not one of %s" % ", ".join(parallel.SUITES)
        for folders in (["nope/tests"], ["tools/oft/tests"], ["oft/tests", "nope/tests"]):
            with self.subTest(folders=folders):
                self.assertUsageError(folders, refusal)

    def test_a_leg_that_is_not_k_of_n_legs_on_the_command_line_is_a_usage_error(self):
        """--leg is K/N with K from 0 to N - 1, or `hosted`; any other text (a K as large as N, no legs, no slash, a K
        or an N that is no integer, a K below 0, `hosted` in another case or with more) is refused before any run
        starts, exit 2 (parallel._leg)."""
        for leg in ("3/2", "2/2", "0/0", "-1/2", "1", "x", "0/x", "/2", "Hosted", "hosted/2", " hosted"):
            with self.subTest(leg=leg):
                self.assertUsageError(["--leg=" + leg], "argument --leg: not K/N, a leg K from 0 to N - 1 of N legs, "
                                                        "nor hosted")
        self.assertEqual(parallel._leg("hosted"), parallel.HOSTED)

    def test_the_classes_with_the_most_tests_start_first_and_print_in_name_order(self):
        def starts(name, tests):
            return ("import unittest\n\nclass %s(unittest.TestCase):\n    @classmethod\n    def setUpClass(cls):\n"
                    "        with open(%r, 'a') as f:\n            f.write('%s\\n')\n" % (name, log, name)
                    + "".join("\n    def test_%d(self):\n        pass\n" % i for i in range(tests)))
        with tempfile.TemporaryDirectory() as root:
            log = os.path.join(root, "started")
            suite = lay_out(root, PACKAGE, {"test_a.py": starts("A", 1), "test_b.py": starts("B", 3),
                                            "test_c.py": starts("C", 2)})
            status, out = self.run_suites(root, [suite], jobs=1)
            with open(log, encoding="utf-8") as f:
                started = f.read().split()
        self.assertEqual(status, 0, out)
        self.assertEqual(started, ["B", "C", "A"])
        self.assertEqual([line.split(" (")[0] for line in out.splitlines() if line.startswith(PACKAGE + ".")],
                         [PACKAGE + ".test_a.A", PACKAGE + ".test_b.B", PACKAGE + ".test_c.C"])

    def test_a_worker_does_not_import_lint(self):
        """Every worker imports this runner; lint takes about a second to import, and only the pool's default size
        reads it."""
        r = subprocess.run([sys.executable, "-B", "-c",
                            "import sys, oft.tests.parallel; print('oft.lint' in sys.modules)"],
                           cwd=parallel.TOOLS, capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout), (0, "False\n"), r.stderr)

    def test_the_classes_with_most_tests_start_first_and_print_in_name_order(self):
        """With one process at a time, the line each class writes as it ends gives the order the classes started in:
        the most tests first, a tie by name.  The output keeps the order of the names."""
        progress = io.StringIO()
        status, out = self.run_over({"test_a.py": passing("A", 1), "test_b.py": passing("B", 3),
                                     "test_c.py": passing("C", 3)}, jobs=1, progress=progress)
        self.assertEqual(status, 0, out)
        self.assertEqual([line.split()[-1] for line in progress.getvalue().splitlines()],
                         ["parallel_probe.test_b.B", "parallel_probe.test_c.C", "parallel_probe.test_a.A"])
        self.assertEqual(re.findall(r"^(\S+) \(\d+ test\(s\), ", out, re.M),
                         ["parallel_probe.test_a.A", "parallel_probe.test_b.B", "parallel_probe.test_c.C"])

    def test_a_skipped_case_is_listed_with_not_run_and_an_executed_one_with_its_seconds(self):
        """unittest times only a case it runs, so a case a skip decorator skips has no seconds: it is listed with its
        outcome and "not run"."""
        status, out = self.run_over({"test_a.py": SKIPS})
        self.assertEqual(status, 0, out)
        assert_recorded(self, out, "parallel_probe.test_a.Skips.test_skipped", "skipped 'not here'", "not run")
        assert_recorded(self, out, "parallel_probe.test_a.Skips.test_run")
        self.assertNotRegex(out, r"(?m)^%s +test_skipped " % SECONDS)


class Bytecode(Probe):
    """A process the runner starts writes Python's bytecode as the runner does: none under -B, which the process does
    not inherit with the environment, and under PYTHONPYCACHEPREFIX alone, there and none beside a test (pr.yml's
    test jobs run it that way)."""

    def compiled(self, dont_write_bytecode, **env):
        """parallel.run over a package whose test imports a module beside it, with this process's -B as given and
        only env's of PYTHONDONTWRITEBYTECODE and PYTHONPYCACHEPREFIX: (its exit, its output, the .pyc files under
        the package's root, the .pyc files under the folder PYTHONPYCACHEPREFIX names, by name)."""
        flags = {k: getattr(sys.flags, k) for k in dir(sys.flags)
                 if not k.startswith("_") and not callable(getattr(sys.flags, k))}
        flags["dont_write_bytecode"] = dont_write_bytecode
        with tempfile.TemporaryDirectory() as root, tempfile.TemporaryDirectory() as cache:
            suite = lay_out(root, PACKAGE, {"test_a.py": "from parallel_probe import helper\n" + PASSING,
                                            "helper.py": "X = 1\n"})
            env = {k: v.replace("CACHE", cache) for k, v in env.items()}
            with mock.patch.dict(os.environ, env), mock.patch.object(sys, "flags", types.SimpleNamespace(**flags)):
                for name in {"PYTHONDONTWRITEBYTECODE", "PYTHONPYCACHEPREFIX"} - set(env):
                    os.environ.pop(name, None)
                status, out = self.run_suites(root, [suite])
            beside = sorted(os.path.relpath(os.path.join(d, f), root)
                            for d, _, fs in os.walk(root) for f in fs if f.endswith(".pyc"))
            cached = sorted(f for _, _, fs in os.walk(cache) for f in fs if f.endswith(".pyc"))
        return status, out, beside, cached

    def test_under_minus_b_no_process_writes_bytecode(self):
        status, out, beside, cached = self.compiled(True)
        self.assertEqual(status, 0, out)
        self.assertEqual(beside, [])

    def test_under_pycache_prefix_alone_the_processes_write_it_there_and_none_beside_a_test(self):
        status, out, beside, cached = self.compiled(False, PYTHONPYCACHEPREFIX="CACHE")
        self.assertEqual(status, 0, out)
        self.assertEqual(beside, [])
        tag = sys.implementation.cache_tag
        for module in ("helper", "test_a"):
            self.assertIn("%s.%s.pyc" % (module, tag), cached)


class Folders(Probe):
    """Each kind of folder, run as its own `unittest discover` runs it."""

    def test_every_class_passing_passes_with_discovery_s_count(self):
        """The count `unittest discover` would report, and each case of the class with its id, its outcome and its
        seconds, not its class's time alone: what a comparison of two runs reads case by case."""
        for folder in FOLDERS:
            with self.subTest(folder=folder):
                status, out = self.run_over({"test_a.py": PASSING}, folder)
                self.assertEqual(status, 0, out)
                self.assertIn("ran 2 test(s) in 1 class(es)", out)
                for name in ("test_one", "test_two"):
                    assert_recorded(self, out, ident(folder, "test_a.Passes." + name))

    def test_each_folder_s_tests_run_with_its_top_first_on_sys_path_and_in_its_working_directory(self):
        for folder in FOLDERS:
            with self.subTest(folder=folder), tempfile.TemporaryDirectory() as root:
                suite = lay_out(root, folder, {})
                with open(os.path.join(suite.start, "test_where.py"), "w", encoding="utf-8") as f:
                    f.write("import os\nimport sys\nimport unittest\n\nclass Where(unittest.TestCase):\n"
                            "    def test_it(self):\n        self.assertEqual(sys.path[0], %r)\n"
                            "        self.assertEqual(os.path.realpath(os.getcwd()), os.path.realpath(%r))\n"
                            % (suite.top, suite.cwd or os.getcwd()))
                status, out = self.run_suites(root, [suite])
                self.assertEqual(status, 0, out)

    def test_a_failing_test_fails_and_is_named(self):
        for folder in FOLDERS:
            with self.subTest(folder=folder):
                status, out = self.run_over({"test_a.py": PASSING, "test_b.py": FAILING}, folder)
                self.assertEqual(status, 1, out)
                self.assertEqual(failed(out), ["    " + ident(folder, "test_b.Fails.test_it")])

    def test_a_module_that_cannot_be_imported_fails_and_is_named_with_its_file(self):
        """unittest's loader turns an ImportError into a failing test; any other error at import ends the worker
        without a report.  Either way the summary names the module and its file, from the repository root."""
        for folder in FOLDERS:
            with self.subTest(folder=folder):
                status, out = self.run_over({"test_a.py": PASSING, "test_b.py": "import no_such_module_anywhere\n",
                                             "test_c.py": "raise RuntimeError('at import')\n"}, folder)
                self.assertEqual(status, 1, out)
                self.assertEqual(failed(out), ["    %s (%s/test_b.py)" % (ident(folder, "test_b"), folder),
                                               "    %s (%s/test_c.py)" % (ident(folder, "test_c"), folder)])

    def test_a_process_that_ends_with_status_0_and_no_report_fails(self):
        """A test that calls os._exit(0) ends its process with status 0 and no report: a failure, not a pass."""
        for folder in FOLDERS:
            with self.subTest(folder=folder):
                status, out = self.run_over({"test_a.py": PASSING, "test_b.py": '''
                    import os
                    import unittest

                    class Leaves(unittest.TestCase):
                        def test_it(self):
                            os._exit(0)
                    '''}, folder)
                self.assertEqual(status, 1, out)
                self.assertEqual(failed(out), ["    %s (its process exited 0 and wrote no report; see its output above)"
                                               % ident(folder, "test_b.Leaves")])

    def test_a_class_that_skips_itself_in_set_up_class_passes_with_its_tests_skipped(self):
        """GoLike's setUpClass raises SkipTest, as tools/enroll/tests/test_go.py's GoEndToEnd does on a tree with no Go
        build: unittest runs neither of its tests and records one skip, in setUpClass's name, and `unittest discover`
        passes (OK (skipped=1)).  The runner passes too: its output says the skip, and its closing line counts the
        class's 2 tests as run and skipped, beside Passes's 2."""
        for folder in FOLDERS:
            with self.subTest(folder=folder):
                status, out = self.run_over({"test_a.py": PASSING, "test_golike.py": SKIPS_IN_SET_UP_CLASS}, folder)
                self.assertEqual(status, 0, out)
                self.assertIn("\nsetUpClass (%s) ... skipped 'no Go build'\n" % ident(folder, "test_golike.GoLike"),
                              out)
                self.assertIn("\nran 4 test(s) in 2 class(es) over ", out)
                self.assertIn(" (2 skipped)\nOK\n", out)
                self.assertEqual(failed(out), [])

    def test_a_module_that_skips_itself_in_set_up_module_passes_with_its_tests_skipped(self):
        """test_nogo's setUpModule raises SkipTest: in the process of each of its two classes unittest runs none of the
        class's tests and records one skip, in setUpModule's name.  The runner passes, says each skip, and counts the
        module's 3 tests as run and skipped, beside Passes's 2."""
        for folder in FOLDERS:
            with self.subTest(folder=folder):
                status, out = self.run_over({"test_a.py": PASSING, "test_nogo.py": SKIPS_IN_SET_UP_MODULE}, folder)
                self.assertEqual(status, 0, out)
                self.assertEqual(out.count("\nsetUpModule (%s) ... skipped 'no Go build'\n" % ident(folder, "test_nogo")),
                                 2, out)
                self.assertIn("\nran 5 test(s) in 3 class(es) over ", out)
                self.assertIn(" (3 skipped)\nOK\n", out)
                self.assertEqual(failed(out), [])

    def test_a_process_that_runs_fewer_tests_than_discovery_found_fails_beside_a_class_that_skipped_itself(self):
        """Shrinks's process runs 1 of the 2 tests discovery found, none failed or skipped: the runner fails, naming the
        class, while GoLike's skip beside it counts its 2 tests as skipped and names nothing."""
        for folder in FOLDERS:
            with self.subTest(folder=folder):
                status, out = self.run_over({"test_golike.py": SKIPS_IN_SET_UP_CLASS, "test_b.py": SHRINKS}, folder)
                self.assertEqual(status, 1, out)
                self.assertEqual(failed(out), ["    %s (ran 1 of the 2 test(s) discovery found)"
                                               % ident(folder, "test_b.Shrinks")])
                self.assertIn("\nran 3 test(s) in 2 class(es) over ", out)
                self.assertIn(" (2 skipped)\nFAILED (1):\n", out)


class EnrollToolsReport(Probe):
    """Where tools/enroll/tests is in the tree, its run reports EnrollTools's one test, and a run of tools/oft/tests
    leaves the class to it; each case stands a folder of its own in for tools/enroll/tests."""

    # a stand-in for EnrollTools in a run of the tools' tests, which skips where the folder is not, as that class does
    STAND_IN = '''
        import unittest

        class EnrollTools(unittest.TestCase):
            def test_tools_enroll_tests_pass(self):
                self.skipTest("this tree has no tools/enroll/tests")
        '''

    def run_enroll(self, modules):
        """parallel.run over a stand-in tools/enroll/tests holding modules: (its exit, its output)."""
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, "tools/enroll/tests", modules)
            with mock.patch.object(parallel, "ENROLL_TESTS", suite.start):
                return self.run_suites(root, [suite])

    def run_tools_tests(self, enroll_tests):
        """parallel.run over a stand-in tools/oft/tests holding a passing class and the stand-in EnrollTools, in a
        tree with a stand-in tools/enroll/tests or not: (its exit, its output)."""
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, PACKAGE, {"test_a.py": PASSING, "test_enroll_tools.py": self.STAND_IN})
            enroll = os.path.join(root, "tools", "enroll", "tests")
            if enroll_tests:
                os.makedirs(enroll)
            with mock.patch.object(parallel, "ENROLL_TESTS", enroll), \
                    mock.patch.object(parallel, "ENROLL_TOOLS", PACKAGE + ".test_enroll_tools.EnrollTools"):
                return self.run_suites(root, [suite])

    def test_the_runner_reports_the_one_test_of_enroll_tools(self):
        loaded = unittest.TestLoader().loadTestsFromName(parallel.ENROLL_TOOLS)
        self.assertEqual([t.id() for t in loaded],
                         ["oft.tests.test_enroll_tools.EnrollTools." + parallel.ENROLL_TOOLS_TEST])

    def test_the_enroll_folder_s_run_reports_enroll_tools_passed_when_every_class_passed(self):
        status, out = self.run_enroll({"test_a.py": PASSING, "test_b.py": PASSING})
        self.assertEqual(status, 0, out)
        self.assertIn("\n" + ENROLL_TOOLS_LINE % "ok", out)
        self.assertIn("ran 5 test(s) in 3 class(es)", out)

    def test_the_enroll_folder_s_run_reports_enroll_tools_failed_when_a_class_failed(self):
        status, out = self.run_enroll({"test_a.py": PASSING, "test_b.py": FAILING})
        self.assertEqual(status, 1, out)
        self.assertIn("\n" + ENROLL_TOOLS_LINE % "FAIL", out)
        self.assertEqual(failed(out), ["    test_b.Fails.test_it",
                                       "    oft.tests.test_enroll_tools.EnrollTools.test_tools_enroll_tests_pass "
                                       "(1 class(es) of tools/enroll/tests failed)"])

    def test_the_tools_tests_leave_enroll_tools_to_the_enroll_folder_s_run_where_that_folder_is(self):
        status, out = self.run_tools_tests(enroll_tests=True)
        self.assertEqual(status, 0, out)
        self.assertNotIn("test_tools_enroll_tests_pass", out)
        self.assertIn("ran 2 test(s) in 1 class(es)", out)
        self.assertIn("\n%s.test_enroll_tools.EnrollTools is left to the run of tools/enroll/tests, which reports its "
                      "test in its place\n" % PACKAGE, out)

    def test_the_tools_tests_run_enroll_tools_and_it_skips_where_the_enroll_folder_is_not(self):
        status, out = self.run_tools_tests(enroll_tests=False)
        self.assertEqual(status, 0, out)
        self.assertIn("\ntest_tools_enroll_tests_pass (%s.test_enroll_tools.EnrollTools.test_tools_enroll_tests_pass) "
                      "... skipped 'this tree has no tools/enroll/tests'\n" % PACKAGE, out)
        self.assertIn("ran 3 test(s) in 2 class(es)", out)
        self.assertIn("(1 skipped)", out)
        self.assertNotIn("is left to the run of", out)

    def test_a_leg_reports_enroll_tools_in_place_of_its_own_classes_of_the_enroll_folder_and_only_then(self):
        """Each leg reports the class's test for the classes of tools/enroll/tests it ran; a leg that ran none of
        them does not.  Here, with no weights, the tools' tests' class goes to leg 0 and the enroll folder's to leg
        1, by name."""
        with tempfile.TemporaryDirectory() as root:
            tools = lay_out(root, PACKAGE, {"test_b.py": PASSING})
            enroll = lay_out(root, "tools/enroll/tests", {"test_a.py": FAILING})
            with mock.patch.object(parallel, "ENROLL_TESTS", enroll.start):
                (status0, out0), (status1, out1) = (self.run_suites(root, [tools, enroll], leg=(k, 2))
                                                    for k in range(2))
        self.assertEqual(status0, 0, out0)
        self.assertIn("ran 2 test(s) in 1 class(es)", out0)
        self.assertNotIn("test_tools_enroll_tests_pass", out0)
        self.assertEqual(status1, 1, out1)
        self.assertIn("\n" + ENROLL_TOOLS_LINE % "FAIL", out1)
        self.assertEqual(failed(out1), ["    test_a.Fails.test_it",
                                        "    oft.tests.test_enroll_tools.EnrollTools.test_tools_enroll_tests_pass "
                                        "(1 class(es) of tools/enroll/tests failed)"])


def unit(name, suite=0):
    """A class of the suite of index suite, as parallel.discovered gives it, with one test."""
    return parallel.Unit(suite, name, 1, None)


def module_of(name):
    """The source of a module holding one passing test class, name."""
    return "import unittest\n\n\nclass %s(unittest.TestCase):\n    def test_it(self):\n        pass\n" % name


class DealtOnce:
    """assertDealtOnce, assertRanOnce and assertGroups, for a TestCase of parallel.deal's legs."""

    def assertDealtOnce(self, legs, units):
        """Each of units on exactly one of legs, each leg's units in their order in units."""
        self.assertEqual(sorted(u for leg in legs for u in leg), sorted(units))
        for leg in legs:
            self.assertEqual(leg, [u for u in units if u in leg])

    def assertRanOnce(self, found, legs):
        """Each test of found, the tests discovery found (each once), in exactly one of legs (each leg's list of the
        tests it ran) and exactly once there, and no other test in any."""
        self.assertEqual(len(set(found)), len(found), "discovery found a test twice")
        self.assertEqual(sorted(t for leg in legs for t in leg), sorted(found))

    def assertGroups(self, units, pool, weights, cap=parallel.CAP):
        """pool, units (split) as parallel.grouped gives them by weights (Weights) at cap (seconds), holds a group.
        Each group holds two classes or more of one module of one folder, none a module unittest could not import, a
        part or a class whose row says `whole`, and weighs cap or less.  The classes of a module that can be in a group,
        in the order of their names, run in its groups and alone, one run after the other, and a run ends only where the
        next class would take it over cap."""
        weight = {(u.suite, u.name): w for u, w in zip(units, parallel.weighed(units, weights.seconds)) if not u.part}
        free = {}   # (folder, module): the names of its classes that can be in a group, sorted
        for u in sorted(units, key=lambda u: (u.suite, u.name)):
            if not (u.part or u.file or u.name in weights.whole):
                free.setdefault((u.suite, u.name.rsplit(".", 1)[0]), []).append(u.name)
        runs = {}   # (folder, module): the classes of each of its groups and of each of its classes alone
        for u in pool:
            module = (u.suite, u.name if u.classes else u.name.rsplit(".", 1)[0])
            if u.classes:
                self.assertGreater(len(u.classes), 1, u)
                self.assertLessEqual(set(u.classes), set(free.get(module, ())), u)
                self.assertLessEqual(sum(weight[u.suite, c] for c in u.classes), cap, u)
            if u.classes or u.name in free.get(module, ()):
                runs.setdefault(module, []).append(u.classes or (u.name,))
        self.assertTrue(any(u.classes for u in pool))
        for (suite, module), names in free.items():
            cut = sorted(runs.get((suite, module), []))
            self.assertEqual([c for run in cut for c in run], names, module)
            for run, after in zip(cut, cut[1:]):
                self.assertGreater(sum(weight[suite, c] for c in run) + weight[suite, after[0]], cap,
                                   (module, run, after[0]))


class Legs(DealtOnce, Probe):
    """--leg K/N: each leg deals the classes it discovers to the N legs by weight, the same deal in every leg, and
    runs its own share, so that the legs together run each class exactly once; but the classes whose rows say hosted,
    which --leg hosted alone runs (HostedLeg runs both)."""

    # A, then B, C and E (no row: the median of the rows, 3) by name, then D: A to leg 0 (a tie), B and C to leg 1,
    # E to leg 0, D to leg 1.  Were E to weigh 1, as with no weights, or a tie to go to the higher leg, the legs would
    # differ.
    WEIGHTS = {"test_a.A": 5.0, "test_b.B": 3.0, "test_c.C": 3.0, "test_d.D": 2.0}
    UNITS = [unit(n) for n in ("test_a.A", "test_b.B", "test_c.C", "test_d.D", "test_e.E")]

    def test_the_heaviest_class_first_each_to_the_lightest_leg(self):
        legs, loads = parallel.deal(self.UNITS, 2, self.WEIGHTS)
        self.assertDealtOnce(legs, self.UNITS)
        self.assertEqual([[u.name for u in leg] for leg in legs],
                         [["test_a.A", "test_e.E"], ["test_b.B", "test_c.C", "test_d.D"]])
        self.assertEqual(loads, [8.0, 8.0])

    def test_every_class_is_on_one_leg_the_two_heaviest_on_two_and_one_with_no_row_on_one(self):
        """Over planted classes and weights of pr.yml's heaviest, a class named alike in two folders and one with no
        row, for 1 to 4 legs."""
        weights = {"test_verify.Project": 531.7, "test_verify.Platform": 485.0, "test_verify.Cut": 164.1,
                   "test_dry_run.DryRun": 139.8, "test_facts.EndToEnd": 125.9, "test_copy_release.Copy": 39.0,
                   "test_record.Write": 4.5, "test_plan.Plan": 0.2}
        units = ([unit(name) for name in sorted(weights)]
                 + [unit("test_copy_release.Copy", suite=1), unit("test_new.NoRow", suite=1)])
        for n in range(1, 5):
            with self.subTest(legs=n):
                legs, _ = parallel.deal(units, n, weights)
                self.assertEqual(len(legs), n)
                self.assertDealtOnce(legs, units)
                if n > 1:
                    where = {u: k for k, leg in enumerate(legs) for u in leg}
                    self.assertNotEqual(where[unit("test_verify.Project")], where[unit("test_verify.Platform")])

    def test_with_no_weights_every_class_weighs_the_same(self):
        """No weights, or a weights file with no row: the classes go to the legs by name, in turn."""
        for weights in (None, {}):
            with self.subTest(weights=weights):
                legs, loads = parallel.deal(self.UNITS, 2, weights)
                self.assertDealtOnce(legs, self.UNITS)
                self.assertEqual([[u.name for u in leg] for leg in legs],
                                 [["test_a.A", "test_c.C", "test_e.E"], ["test_b.B", "test_d.D"]])
                self.assertEqual(loads, [3.0, 2.0])

    def run_legs(self, n, weights):
        """parallel.run of each of n legs over a planted package of the classes of UNITS, with a weights file of the
        rows weights ({class: seconds}; None: no --weights): [(its exit, the classes it ran, its output)]."""
        got = []
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, PACKAGE, {u.name.split(".")[0] + ".py": module_of(u.name.split(".")[1])
                                            for u in self.UNITS})
            path = None
            if weights is not None:
                path = os.path.join(root, "weights.tsv")
                with open(path, "w", encoding="utf-8") as f:
                    f.write("# a comment\n\n" + "".join("%s.%s\t-\t%s\n" % (PACKAGE, c, s) for c, s in weights.items()))
            for k in range(n):
                status, out = self.run_suites(root, [suite], leg=(k, n), weights=path)
                ran = re.findall(r"^%s\.(\S+) \(\d+ test\(s\), " % PACKAGE, out, re.M)
                got.append((status, ran, out))
        return got

    def test_the_legs_of_a_run_run_every_class_once(self):
        """Each leg's run, as pr.yml's job runs it: it says its share first, runs it and passes, and the legs' classes
        are the deal's; with no --weights too."""
        for n, weights, want in ((2, self.WEIGHTS, [["test_a.A", "test_e.E"], ["test_b.B", "test_c.C", "test_d.D"]]),
                                 (3, self.WEIGHTS, [["test_a.A"], ["test_b.B", "test_e.E"], ["test_c.C", "test_d.D"]]),
                                 (2, None, [["test_a.A", "test_c.C", "test_e.E"], ["test_b.B", "test_d.D"]])):
            with self.subTest(legs=n, weights=weights is not None):
                got = self.run_legs(n, weights)
                for k, (status, ran, out) in enumerate(got):
                    self.assertEqual(status, 0, out)
                    self.assertTrue(out.startswith("leg %d of %d (from 0): %d of 5 class(es), weighing "
                                                   % (k, n, len(want[k]))), out)
                    self.assertIn("ran %d test(s) in %d class(es)" % (len(want[k]), len(want[k])), out)
                self.assertEqual([ran for _, ran, _ in got], want)

    def test_a_leg_with_no_class_fails(self):
        """As a folder with none does: a leg of nothing is no pass."""
        with tempfile.TemporaryDirectory() as root:
            status, out = self.run_suites(root, [lay_out(root, PACKAGE, {"test_a.py": PASSING})], leg=(1, 2))
        self.assertEqual(status, 1, out)
        self.assertTrue(out.endswith("leg 1 of 2 holds no test class\n"), out)
        self.assertNotIn("ran ", out)

    def test_a_weights_file_is_rows_of_a_class_and_its_seconds_alone_and_pooled_or_no_weights_at_all(self):
        """Comment and blank lines are skipped; a line that is not `<class><TAB><seconds alone><TAB><seconds pooled>`
        (the seconds alone `-` or a finite number 0 or more, the seconds pooled such a number), with no fourth field but
        `whole` or `hosted` (an empty one too) and no fifth, or that names a class twice is an error, naming its file
        and its line; a missing file is no weights."""
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "weights.tsv")
            self.assertIsNone(parallel.read_weights(path))
            with open(path, "w", encoding="utf-8") as f:
                f.write("# class\tseconds alone\tseconds pooled\n\n  \ntest_a.A\t2\t5\ntest_b.B\t-\t0.5\n")
            self.assertEqual(parallel.read_weights(path),
                             parallel.Weights({"test_a.A": 5.0, "test_b.B": 0.5}, frozenset(),
                                              {"test_a.A": 2.0, "test_b.B": None}))
            for bad in ("test_c.C\t-\tfast", "test_c.C\t-\t-1", "test_c.C\t-\tnan", "test_c.C\t-\tinf",
                        "test_c.C\t-\t-", "test_c.C\tfast\t1", "test_c.C\t-1\t1", "test_c.C\tnan\t1", "test_c.C\t\t1",
                        "test_c.C\t1\t6\t7", "test_c.C", "test_c.C\t-", "\t-\t1", "test_a.A\t-\t1",
                        "test_c.C\t-\t1\tWhole", "test_c.C\t-\t1\tparts", "test_c.C\t-\t1\t",
                        "test_c.C\t-\t1\twhole\t6", "test_c.C\t-\t1\twhole\twhole", "test_c.C\t-\twhole",
                        "test_c.C\twhole\t1", "test_c.C\t-\t1\tHosted", "test_c.C\t-\t1\thosted\twhole",
                        "test_c.C\t-\t1\twhole\thosted", "test_c.C\t-\thosted", "test_c.C\thosted\t1"):
                with self.subTest(row=bad):
                    with open(path, "w", encoding="utf-8") as f:
                        f.write("# a comment\ntest_a.A\t-\t5\n%s\n" % bad)
                    with self.assertRaisesRegex(ValueError, "^%s, line 3: %s is no %s row "
                                                % (re.escape(path), re.escape(repr(bad)), re.escape(parallel.ROW))):
                        parallel.read_weights(path)

    def test_a_row_of_one_column_of_seconds_is_refused_naming_its_file_and_its_line(self):
        """The form before the seconds alone, `<class><TAB><seconds>` with or without `whole` or `hosted` after it, is
        refused, naming the file and the line, and a leg by a file that holds such a row runs no test and fails, naming
        them."""
        with tempfile.TemporaryDirectory() as root:
            path = os.path.join(root, "weights.tsv")
            for old in ("test_c.C\t5", "test_c.C\t0.5\twhole", "test_c.C\t0.5\thosted"):
                with self.subTest(row=old):
                    with open(path, "w", encoding="utf-8") as f:
                        f.write("# a comment\ntest_a.A\t-\t5\n%s\n" % old)
                    with self.assertRaisesRegex(ValueError, "^%s, line 3: %s has one column of seconds: a row is %s,"
                                                % (re.escape(path), re.escape(repr(old)), re.escape(parallel.ROW))):
                        parallel.read_weights(path)
            status, out = self.run_suites(root, [lay_out(root, PACKAGE, {"test_a.py": PASSING})], leg=(0, 1),
                                          weights=path)
        self.assertEqual(status, 1, out)
        self.assertTrue(out.startswith("no weights to deal the classes to the legs by: %s, line 3: " % path), out)
        self.assertNotIn("\nran ", out)

    def test_a_row_whose_seconds_alone_are_not_measured_is_dealt_by_its_seconds_pooled(self):
        """A leg deals by the seconds pooled alone, whatever the seconds alone say or whether they are measured: A (`-`,
        10 s pooled) to leg 0, then C (100 s alone, 5 s pooled) and B (1 s alone, 4 s pooled) to leg 1, where the
        seconds alone would deal C first, to leg 0."""
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "weights.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.write("test_a.A\t-\t10\ntest_b.B\t1\t4\ntest_c.C\t100\t5\n")
            units = [unit(name) for name in ("test_a.A", "test_b.B", "test_c.C")]
            for k, names, weight in ((0, ["test_a.A"], [10.0]), (1, ["test_b.B", "test_c.C"], [4.0, 5.0])):
                with self.subTest(leg=k):
                    out = io.StringIO()
                    share, got = parallel._share(units, (k, 2), path, out)
                    self.assertEqual(([u.name for u in share], got), (names, weight))
                    self.assertTrue(out.getvalue().startswith("leg %d of 2 (from 0): %d of 3 class(es), weighing %.1f "
                                                              "of their 19.0 s, by " % (k, len(names), sum(weight))),
                                    out.getvalue())

    def test_a_row_s_fourth_field_whole_keeps_its_class_whole_and_hosted_leaves_it_to_the_hosted_leg(self):
        """`<class><TAB><seconds alone><TAB><seconds pooled><TAB>whole` is a row whose class is never split, and the
        same row with `hosted` in place of `whole` one whose class the hosted leg alone runs (any other fourth field is
        no row: the test above)."""
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "weights.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.write("test_a.A\t-\t500\twhole\ntest_b.B\t-\t400\ntest_c.C\t3\t2\thosted\n")
            self.assertEqual(parallel.read_weights(path),
                             parallel.Weights({"test_a.A": 500.0, "test_b.B": 400.0, "test_c.C": 2.0},
                                              frozenset({"test_a.A"}), {"test_a.A": None, "test_b.B": None,
                                                                        "test_c.C": 3.0}, frozenset({"test_c.C"})))

    # the classes of HostedLeg's planted package and their rows: H and H2 say hosted, H3 of their module does not
    HOSTED_ROWS = {"test_a.A": "50", "test_a.A2": "40", "test_b.B": "30", "test_h.H": "60\thosted",
                   "test_h.H2": "20\thosted", "test_h.H3": "10"}

    def test_the_hosted_leg_holds_the_hosted_rows_classes_and_no_leg_k_n_holds_one(self):
        """By a file whose rows of H and H2 say hosted (HOSTED_ROWS): the hosted leg's share is H and H2 alone, one
        group of their module (80 s), split and grouped as any leg's; over N legs K/N, N from 1 to 3, each leg's share
        is the share it has by the same file without those two rows over the classes but H and H2, H3 of their module
        among them, and its second line names H and H2 as left to the hosted leg; and the legs K/N and the hosted leg
        together hold each class once."""
        units = [unit(name) for name in self.HOSTED_ROWS]
        others = [u for u in units if u.name not in ("test_h.H", "test_h.H2")]
        with tempfile.TemporaryDirectory() as d:
            path, plain = os.path.join(d, "weights.tsv"), os.path.join(d, "plain.tsv")
            for p, rows in ((path, self.HOSTED_ROWS),
                            (plain, {c: r for c, r in self.HOSTED_ROWS.items() if not r.endswith("hosted")})):
                with open(p, "w", encoding="utf-8") as f:
                    f.write("".join("%s\t-\t%s\n" % (c, r) for c, r in rows.items()))
            out = io.StringIO()
            hosted, weight = parallel._share(units, parallel.HOSTED, path, out)
            self.assertEqual(([(u.name, u.classes) for u in hosted], weight),
                             ([("test_h", ("test_h.H", "test_h.H2"))], [80.0]))
            self.assertTrue(out.getvalue().startswith("leg hosted: 1 class(es) and group(s) of classes, the classes of "
                                                      "the hosted rows, weighing 80.0 s, by "), out.getvalue())
            for n in (1, 2, 3):
                with self.subTest(legs=n):
                    legs = []
                    for k in range(n):
                        out = io.StringIO()
                        share, _ = parallel._share(units, (k, n), path, out)
                        self.assertEqual(share, parallel._share(others, (k, n), plain, io.StringIO())[0])
                        self.assertEqual(out.getvalue().splitlines()[1], "left to the hosted leg (--leg hosted), as "
                                                                         "their rows say hosted: test_h.H, test_h.H2")
                        legs.append(share)
                    self.assertRanOnce([u.name for u in units],
                                       [[c for u in leg for c in (u.classes or (u.name,))] for leg in legs + [hosted]])

    def test_a_hosted_row_of_a_class_discovery_does_not_find_fails_every_leg_and_a_failed_module_stands_for_it(self):
        """A hosted row whose class no unit is, nor a module that could not be imported: every leg, K/N and hosted,
        holds nothing, after a line that names the file and the class (parallel.of_leg's ValueError), as --holds fails
        for a class discovery does not find.  Where the class's module could not be imported, that module's unit, which
        stands for its classes, is the hosted leg's and no leg K/N's."""
        units = [unit("test_a.A"), parallel.Unit(0, "test_h", 1, "/r/test_h.py", ("test_h",))]
        self.assertEqual(parallel.of_leg(units, parallel.HOSTED, {"test_h.H"}), units[1:])
        self.assertEqual(parallel.of_leg(units, (0, 1), {"test_h.H"}), units[:1])
        self.assertEqual(parallel.of_leg(units, (0, 1), set()), units)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "weights.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.write("test_a.A\t-\t1\ntest_g.Gone\t-\t1\thosted\ntest_h.H\t-\t1\thosted\n")
            for leg in ((0, 2), (1, 2), parallel.HOSTED):
                with self.subTest(leg=leg), mock.patch.object(parallel, "REPO", d):
                    out = io.StringIO()
                    self.assertEqual(parallel._share(units, leg, path, out), (None, None))
                    self.assertEqual(out.getvalue(), "weights.tsv: no leg runs test_g.Gone: discovery found no such "
                                                     "class, and a hosted row names it\n")

    def test_holds_is_true_in_the_one_leg_that_runs_a_class_and_runs_no_test(self):
        """--holds CLASS... with --leg K/N deals as leg K does, runs no test and is true in the one leg that runs the
        class, alone or in a group (Heavy, 10 s, to leg 0; test_g's group of A and B, 2 s, to leg 1), false in the
        other; with several classes, true in each leg that runs one of them; a class that discovery does not find is
        None, after a line that says so, also beside a class that it finds.  The command line prints true or false,
        or exits 1 for None, and --holds without --leg is a usage error."""
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, PACKAGE, {"test_g.py": recording_classes([("A", 1), ("B", 1)]),
                                            "test_h.py": recording("Heavy", 1)})
            path = os.path.join(root, "weights.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.write("".join("%s.%s\t-\t%d\n" % (PACKAGE, c, s)
                                for c, s in (("test_g.A", 1), ("test_g.B", 1), ("test_h.Heavy", 10))))
            folder = os.path.join(root, "records")
            os.mkdir(folder)
            with mock.patch.dict(os.environ, PARALLEL_PROBE_LOG=folder), mock.patch.object(parallel, "REPO", root):
                got = {(names, k): parallel.holds(["%s.%s" % (PACKAGE, n) for n in names], (k, 2), [suite], path,
                                                  out=io.StringIO())
                       for names in (("test_h.Heavy",), ("test_g.A",), ("test_g.B",), ("test_g.B", "test_g.A"),
                                     ("test_h.Heavy", "test_g.A"))
                       for k in (0, 1)}
                out = io.StringIO()
                gone = parallel.holds([PACKAGE + ".test_g.A", PACKAGE + ".test_g.Gone"], (0, 2), [suite], path, out=out)
            self.assertEqual(records(folder), [])
        self.assertEqual(got, {(("test_h.Heavy",), 0): True, (("test_h.Heavy",), 1): False,
                               (("test_g.A",), 0): False, (("test_g.A",), 1): True,
                               (("test_g.B",), 0): False, (("test_g.B",), 1): True,
                               (("test_g.B", "test_g.A"), 0): False, (("test_g.B", "test_g.A"), 1): True,
                               (("test_h.Heavy", "test_g.A"), 0): True, (("test_h.Heavy", "test_g.A"), 1): True})
        self.assertIsNone(gone)
        self.assertEqual(out.getvalue(), "no leg runs %s.test_g.Gone: discovery found no such class\n" % PACKAGE)
        for held, status, said in ((True, 0, "true\n"), (False, 0, "false\n"), (None, 1, "")):
            with self.subTest(held=held), mock.patch.object(parallel, "holds", return_value=held) as asked:
                stdout = io.StringIO()
                with contextlib.redirect_stdout(stdout):
                    self.assertEqual(parallel.main(["--leg", "1/3", "--holds", "a.B", "c.D", "--weights", "w.tsv"]),
                                     status)
                self.assertEqual(stdout.getvalue(), said)
                asked.assert_called_once_with(["a.B", "c.D"], (1, 3), [parallel.SUITES["oft/tests"]], "w.tsv",
                                              cap=parallel.CAP)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as usage:
            parallel.main(["--holds", "a.B"])
        self.assertEqual(usage.exception.code, 2)

    def test_holds_prints_the_import_error_of_a_class_s_module(self):
        """--holds CLASS where CLASS's module did not import: None, after a line that names the module and its file,
        from the repository root, and then unittest's error of that import, its traceback with it; a class that a
        module which imported does not hold is still None after the line that discovery found no such class."""
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, PACKAGE, {"test_broken.py": "import no_such_module_ossv1029\n" + module_of("A"),
                                            "test_good.py": module_of("G")})
            broken, gone = io.StringIO(), io.StringIO()
            with mock.patch.object(parallel, "REPO", root):
                held = parallel.holds([PACKAGE + ".test_broken.A"], (0, 2), [suite], None, out=broken)
                missing = parallel.holds([PACKAGE + ".test_good.Gone"], (0, 2), [suite], None, out=gone)
        self.assertIsNone(held)
        said = broken.getvalue()
        self.assertTrue(said.startswith("no leg runs %s.test_broken.A: its module %s.test_broken (%s/test_broken.py) "
                                        "did not import:\n" % (PACKAGE, PACKAGE, PACKAGE)), said)
        self.assertIn("Traceback (most recent call last)", said)
        self.assertIn("No module named 'no_such_module_ossv1029'", said)
        self.assertNotIn("discovery found no such class", said)
        self.assertIsNone(missing)
        self.assertEqual(gone.getvalue(), "no leg runs %s.test_good.Gone: discovery found no such class\n" % PACKAGE)


# the head of a planted module whose tests record where they ran: record(what) appends `<process> <what>` to the file
# log in the folder $PARALLEL_PROBE_LOG, <process> a token of the process that wrote it
RECORDS = '''
import os
import unittest

PROCESS = os.urandom(8).hex()
SET = None


def record(what):
    with open(os.path.join(os.environ["PARALLEL_PROBE_LOG"], "log"), "a", encoding="utf-8") as f:
        f.write(PROCESS + " " + what + "\\n")
'''
# the module fixtures of such a module (recording), each recording itself; setUpModule sets the global its tests
# assert
MODULE_FIXTURES = '''

def setUpModule():
    global SET
    SET = "module"
    record("setUpModule")


def tearDownModule():
    record("tearDownModule")
'''
# and its class's fixtures; setUpClass sets the attribute its tests assert
CLASS_FIXTURES = '''
    @classmethod
    def setUpClass(cls):
        cls.set = "class"
        record("setUpClass")

    @classmethod
    def tearDownClass(cls):
        record("tearDownClass")
'''


def recording(name, tests, fixtures=False):
    """The source of a module holding one test class, name, of `tests` passing tests, test_0 on, each of which records
    its id (RECORDS); with fixtures, that module's and class's fixtures (MODULE_FIXTURES, CLASS_FIXTURES), whose
    module global and class attribute each test asserts."""
    return recording_classes([(name, tests)], fixtures)


def recording_classes(classes, fixtures=False):
    """The source of a module holding a test class of each (name, number of tests) of classes, each as recording()
    writes its one class; with fixtures, the module's fixtures once and each class's own."""
    check = "        self.assertEqual((SET, self.set), ('module', 'class'))\n" if fixtures else ""
    return (RECORDS + (MODULE_FIXTURES if fixtures else "")
            + "".join("\n\nclass %s(unittest.TestCase):\n" % name + (CLASS_FIXTURES if fixtures else "")
                      + "".join("\n    def test_%d(self):\n%s        record(self.id())\n" % (i, check)
                                for i in range(tests))
                      for name, tests in classes))


def records(folder):
    """[(process, what)] of each line the planted tests recorded (RECORDS) in folder, in order, and the log removed, so
    that the next run's records are its own."""
    path = os.path.join(folder, "log")
    try:
        with open(path, encoding="utf-8") as f:
            lines = f.read().splitlines()
    except FileNotFoundError:
        return []
    os.remove(path)
    return [tuple(line.split(" ", 1)) for line in lines]


def by_process(log):
    """{process: [what it recorded, in order]} of a log of records()."""
    processes = {}
    for process, what in log:
        processes.setdefault(process, []).append(what)
    return processes


def ran(log):
    """The ids of the tests a log of records() names, in order: each test records its id, under PACKAGE."""
    return [what for _, what in log if what.startswith(PACKAGE + ".")]


def headers(out):
    """The units a run's output prints, each header's name under PACKAGE, in order."""
    return re.findall(r"^%s\.(\S+(?: \((?:part \d+ of \d+|a group of \d+ classes: [^)]*)\))?) \(\d+ test\(s\), "
                      % PACKAGE, out, re.M)


# The cap of the planted runs (run_planted) and of the cases of split and grouped below: their own, so that each case
# holds whatever parallel.CAP is
CASE_CAP = 100.0


class Planted(DealtOnce, Probe):
    """run_planted, for a TestCase of the runs of a planted package."""

    def run_planted(self, modules, rows, legs, jobs=2, cap=CASE_CAP):
        """parallel.run of each of `legs` legs (None: one whole pool; a list: each leg of it, (K, N) or parallel.HOSTED)
        over a planted package of modules ({file name: source}), as pr.yml's jobs run it, with a weights file of rows
        ({class, under the package: the rest of its row}; None: no --weights) and the cap cap (--cap's seconds): [(its
        exit, its output, what its tests recorded there, as records() reads it)].  records() removes the log it reads,
        so each run's records are its own."""
        got = []
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, PACKAGE, modules)
            path = None
            if rows is not None:
                path = os.path.join(root, "weights.tsv")
                with open(path, "w", encoding="utf-8") as f:
                    f.write("".join("%s.%s\t-\t%s\n" % (PACKAGE, c, rest) for c, rest in rows.items()))
            folder = os.path.join(root, "records")
            os.mkdir(folder)
            runs = [None] if legs is None else legs if isinstance(legs, list) else [(k, legs) for k in range(legs)]
            with mock.patch.dict(os.environ, PARALLEL_PROBE_LOG=folder):
                for leg in runs:
                    status, out = self.run_suites(root, [suite], jobs=jobs, leg=leg, weights=path, cap=cap)
                    got.append((status, out, records(folder)))
        return got


class Parts(Planted):
    """In a run with weights, a leg or a whole pool, a class that weighs more than its cap (CASE_CAP) runs in parts,
    each a process of its own that loads only its tests, so that its module's and its class's fixtures run in each, and
    the run (or the legs together) runs each test that discovery found exactly once; a row's `whole` keeps a class in
    one process."""

    BIG = PACKAGE + ".test_big.Big"

    def test_a_class_over_the_cap_runs_in_parts_over_the_legs_and_each_test_once(self):
        """Big, 7 tests that weigh 3.5 times the cap: 4 parts of 87.5 s, 2 on each of 2 legs (parts 1 and 3 and the
        heavier of two light classes on leg 0).  Each leg passes; its line after the first names Big and its parts; it
        prints each part under a header of its own; each part's tests ran in a process of their own and no other test
        there; its closing line counts Big once; and over the two legs each test discovery found ran once.  The check
        of that last fails for the legs' ids doctored: a test run on both legs, twice on one, or on neither."""
        got = self.run_planted({"test_big.py": recording("Big", 7), "test_a.py": recording("A", 2),
                                "test_b.py": recording("B", 1)},
                               {"test_big.Big": 3.5 * CASE_CAP, "test_a.A": 80, "test_b.B": 50}, 2)
        big = ["%s.test_%d" % (self.BIG, i) for i in range(7)]
        a, b = (["%s.test_%s.%s.test_%d" % (PACKAGE, c.lower(), c, i) for i in range(n)]
                for c, n in (("A", 2), ("B", 1)))
        want = (([(1, (big[0], big[4])), (3, (big[2], big[6]))], a), ([(2, (big[1], big[5])), (4, (big[3],))], b))
        for k, ((status, out, log), (parts, light)) in enumerate(zip(got, want)):
            with self.subTest(leg=k):
                self.assertEqual(status, 0, out)
                lines = out.splitlines()
                self.assertTrue(lines[0].startswith("leg %d of 2 (from 0): 3 of 6 class(es) and part(s) of a class, "
                                                    "weighing " % k), out)
                self.assertEqual(lines[1], "in parts, each a process of its own, as each weighs more than 100 s: "
                                           "%s (350.0 s) in 4 parts" % self.BIG)
                self.assertEqual(headers(out), [light[0].split(".", 1)[1].rsplit(".", 1)[0]]
                                 + ["test_big.Big (part %d of 4)" % i for i, _ in parts])
                tests = len(light) + sum(len(t) for _, t in parts)
                self.assertIn("\nran %d test(s) in 2 class(es) over " % tests, out)
                self.assertEqual(sorted(by_process(log).values()), sorted([light] + [list(t) for _, t in parts]))
        legs = [ran(log) for _, _, log in got]
        found = big + a + b
        self.assertRanOnce(found, legs)
        for case, doctored in (("on both legs", [legs[0], legs[1] + legs[0][:1]]),
                               ("twice on one leg", [legs[0] + legs[0][-1:], legs[1]]),
                               ("on neither leg", [legs[0][1:], legs[1]])):
            with self.subTest(doctored=case), self.assertRaises(AssertionError):
                self.assertRanOnce(found, doctored)

    def test_each_part_runs_its_module_s_and_its_class_s_fixtures_in_its_own_process(self):
        """Big, 6 tests that weigh 2.5 times the cap, in 3 parts on one leg: in each part's process, setUpModule and
        setUpClass, which set what each test asserts, then that part's tests and no other, then tearDownClass and
        tearDownModule, each once."""
        (status, out, log), = self.run_planted({"test_big.py": recording("Big", 6, fixtures=True)},
                                               {"test_big.Big": 2.5 * CASE_CAP}, 1, jobs=3)
        self.assertEqual(status, 0, out)
        self.assertEqual(headers(out), ["test_big.Big (part %d of 3)" % i for i in (1, 2, 3)])
        self.assertIn("\nran 6 test(s) in 1 class(es) over ", out)
        self.assertEqual(sorted(by_process(log).values()),
                         [["setUpModule", "setUpClass", "%s.test_%d" % (self.BIG, i), "%s.test_%d" % (self.BIG, i + 3),
                           "tearDownClass", "tearDownModule"] for i in range(3)])

    def test_a_whole_row_keeps_a_class_over_the_cap_in_one_process_and_the_leg_says_so(self):
        """Big as in the first case, its row `whole`: one process runs it, whole, on leg 0, and the light class's on
        leg 1; each leg's line after the first names Big kept whole, and why."""
        got = self.run_planted({"test_big.py": recording("Big", 7), "test_a.py": recording("A", 2)},
                               {"test_big.Big": "%s\twhole" % (3.5 * CASE_CAP), "test_a.A": 100}, 2)
        for k, ((status, out, log), units) in enumerate(zip(got, (["test_big.Big"], ["test_a.A"]))):
            with self.subTest(leg=k):
                self.assertEqual(status, 0, out)
                lines = out.splitlines()
                self.assertTrue(lines[0].startswith("leg %d of 2 (from 0): 1 of 2 class(es), weighing " % k), out)
                self.assertEqual(lines[1], "kept whole, though each weighs more than 100 s: %s (350.0 s: its row "
                                           "says whole)" % self.BIG)
                self.assertEqual(headers(out), units)
                self.assertEqual(len(by_process(log)), 1, log)
        self.assertRanOnce(["%s.test_%d" % (self.BIG, i) for i in range(7)]
                           + ["%s.test_a.A.test_%d" % (PACKAGE, i) for i in range(2)], [ran(log) for _, _, log in got])

    def test_a_whole_pool_with_weights_runs_a_class_over_the_cap_in_parts_and_each_test_once(self):
        """The first case's classes and weights in one whole pool, as pr.yml's tests job runs its pool: it passes; its
        first line names Big and its parts, and no line names a leg; it prints each part under a header of its own,
        after the light classes, in name order; each part's tests ran in a process of their own and no other test
        there; its closing line counts Big once; and each test discovery found ran once."""
        (status, out, log), = self.run_planted({"test_big.py": recording("Big", 7), "test_a.py": recording("A", 2),
                                                "test_b.py": recording("B", 1)},
                                               {"test_big.Big": 3.5 * CASE_CAP, "test_a.A": 80, "test_b.B": 50},
                                               None)
        self.assertEqual(status, 0, out)
        self.assertEqual(out.splitlines()[0], "in parts, each a process of its own, as each weighs more than 100 s: "
                                              "%s (350.0 s) in 4 parts" % self.BIG)
        self.assertFalse([line for line in out.splitlines() if line.startswith("leg ")], out)
        self.assertEqual(headers(out),
                         ["test_a.A", "test_b.B"] + ["test_big.Big (part %d of 4)" % i for i in range(1, 5)])
        self.assertIn("\nran 10 test(s) in 3 class(es) over ", out)
        big = ["%s.test_%d" % (self.BIG, i) for i in range(7)]
        a, b = (["%s.test_%s.%s.test_%d" % (PACKAGE, c.lower(), c, i) for i in range(n)]
                for c, n in (("A", 2), ("B", 1)))
        self.assertEqual(sorted(by_process(log).values()), sorted([a, b] + [big[i::4] for i in range(4)]))
        self.assertRanOnce(big + a + b, [ran(log)])

    def test_a_whole_pool_without_its_weights_file_runs_each_class_whole_and_one_with_a_bad_row_fails(self):
        """--weights naming no file: the pool runs as with no --weights, each class whole, and its first line says so.
        A file with a line that is no row: the pool runs nothing and fails, naming the line, as a leg does."""
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, PACKAGE, {"test_big.py": recording("Big", 3), "test_a.py": PASSING})
            path = os.path.join(root, "weights.tsv")
            with mock.patch.dict(os.environ, PARALLEL_PROBE_LOG=root):
                status, out = self.run_suites(root, [suite], weights=path)
                self.assertEqual(status, 0, out)
                self.assertEqual(out.splitlines()[0], "no weights in weights.tsv: each class runs whole, the classes "
                                                      "with the most tests first")
                self.assertEqual(headers(out), ["test_a.Passes", "test_big.Big"])
                with open(path, "w", encoding="utf-8") as f:
                    f.write("%s\t-\t%s\tparts\n" % (self.BIG, 3.5 * CASE_CAP))
                status, out = self.run_suites(root, [suite], weights=path)
        self.assertEqual(status, 1, out)
        self.assertTrue(out.startswith("no weights to run the classes by: %s, line 1: " % path), out)
        self.assertEqual(headers(out), [])
        self.assertNotIn("\nran ", out)

    def test_a_run_with_weights_starts_the_heaviest_first_in_a_leg_and_in_a_whole_pool(self):
        """With one process, the start order: by weight (of one weight, the most tests first), not by the number of
        tests as a whole pool with no weights starts them, which a leg with no weights keeps; and a whole pool whose
        weights split nothing prints no line of its own."""
        modules = {"test_%s.py" % c.lower(): recording(c, n) for c, n in (("A", 1), ("B", 3), ("C", 2), ("D", 1))}
        for legs in (1, None):
            for rows, want in (({"test_a.A": 10, "test_b.B": 2, "test_c.C": 5, "test_d.D": 2}, ["A", "C", "B", "D"]),
                               (None, ["B", "C", "A", "D"])):
                with self.subTest(legs=legs, weights=rows is not None):
                    (status, out, log), = self.run_planted(modules, rows, legs, jobs=1)
                    self.assertEqual(status, 0, out)
                    started = [what.split(".")[2] for what in ran(log)]
                    self.assertEqual(list(dict.fromkeys(started)), want)
                    if legs is None:
                        self.assertTrue(out.startswith("=" * 70 + "\n"), out)

    def test_weights_with_no_leg_are_no_usage_error(self):
        """The command line of pr.yml's tests job: --weights alone runs the whole pool of oft/tests by that file."""
        with mock.patch.object(parallel, "run", return_value=0) as run:
            self.assertEqual(parallel.main(["--weights", "oft/tests/class-times.tsv"]), 0)
        run.assert_called_once_with(None, suites=[parallel.SUITES["oft/tests"]], leg=None,
                                    weights="oft/tests/class-times.tsv", cap=parallel.CAP)

    def test_a_split_class_s_parts_go_to_different_legs_where_they_can(self):
        """3 parts of 100 s, of 6 tests round the parts, and three lighter classes: over 2 legs, parts on both; over
        3, one part on each; every unit on exactly one leg."""
        big = parallel.Unit(0, "test_big.Big", 6, None, tuple("test_%d" % i for i in range(6)))
        light = [unit(name) for name in ("test_a.A", "test_b.B", "test_c.C")]
        weights = {"test_big.Big": 3 * CASE_CAP, "test_a.A": 80.0, "test_b.B": 40.0, "test_c.C": 20.0}
        units, parted, kept = parallel.split([big] + light, weights, cap=CASE_CAP)
        self.assertEqual((parted, kept), ([("test_big.Big", 300.0, 3)], []))
        parts = units[:3]
        self.assertEqual([(u.name, u.tests, u.names, u.part) for u in parts],
                         [("test_big.Big", 2, ("test_%d" % i, "test_%d" % (i + 3)), (i, 3)) for i in range(3)])
        self.assertEqual(units[3:], light)
        for n in (2, 3):
            with self.subTest(legs=n):
                legs, loads = parallel.deal(units, n, weights)
                self.assertDealtOnce(legs, units)
                self.assertEqual([sum(u in parts for u in leg) for leg in legs], [2, 1] if n == 2 else [1, 1, 1])
                self.assertEqual(sum(loads), 440.0)


def with_tests(name, tests=1, suite=0, **fields):
    """A class of the suite of index suite, as parallel.discovered gives it, with `tests` tests, test_0 on, and the
    fields of a Unit that fields names (a part's names and part, a module's file)."""
    return parallel.Unit(suite, name, tests, None, tuple("test_%d" % i for i in range(tests)))._replace(**fields)


# a module of two classes, a test of one of which fails
GROUP_FAILS = '''
import unittest

class Fails(unittest.TestCase):
    def test_it(self):
        self.fail("no")

class Passes(unittest.TestCase):
    def test_it(self):
        pass
'''
# a module of two classes, a test of one of which ends the process with status 0 and no report
GROUP_LEAVES = '''
import os
import unittest

class Leaves(unittest.TestCase):
    def test_it(self):
        os._exit(0)

class Passes(unittest.TestCase):
    def test_it(self):
        pass
'''
# a module of two classes, the setUpClass of one of which fails
GROUP_SET_UP_FAILS = '''
import unittest

class Broken(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raise RuntimeError("no")

    def test_it(self):
        pass

class Fine(unittest.TestCase):
    def test_it(self):
        pass
'''


class Groups(Planted):
    """In a run with weights, a leg or a whole pool, the classes of one module of one folder run in groups of
    CASE_CAP or less, a process each, which loads their tests by their ids: their module's fixtures run once
    there and each class's once, each test runs once and prints its own line, a failed test is named by its id and a
    group whose process dies by the group's name; and never a module unittest could not import, a part, a class whose
    row says `whole`, a class alone, or classes of two folders."""

    # p.test_a's A (1 s), B (2 s), C (no row: the median of the rows, 1 s) and Mid (50 s) form a group of 54 s, and
    # Whole's row says `whole`; p.test_b's Alone (1 s) and Over, a class of one test that weighs more than CASE_CAP
    # and so runs whole, cannot share a group; each part of p.test_e.Split weighs 200 s, beside p.test_e's E (1 s);
    # p.test_x and p.test_y, modules of the package p that unittest could not import, weigh the median; and test_m's M
    # and N are of two folders
    WEIGHTS = {"p.test_a.A": 1.0, "p.test_a.B": 2.0, "p.test_a.Mid": 50.0, "p.test_a.Whole": 1.0,
               "p.test_b.Alone": 1.0, "p.test_b.Over": 400.0, "p.test_e.E": 1.0, "p.test_e.Split": 400.0,
               "test_m.M": 1.0, "test_m.N": 1.0}
    UNITS = [with_tests("p.test_a.A", 2), with_tests("p.test_a.B"), with_tests("p.test_a.C"),
             with_tests("p.test_a.Mid"), with_tests("p.test_a.Whole"), with_tests("p.test_b.Alone"),
             with_tests("p.test_b.Over"), with_tests("p.test_e.E"),
             with_tests("p.test_e.Split", names=("test_0",), part=(0, 2)),
             with_tests("p.test_e.Split", names=("test_1",), part=(1, 2)), with_tests("p.test_x", file="p/test_x.py"),
             with_tests("p.test_y", file="p/test_y.py"), with_tests("test_m.M"), with_tests("test_m.N", suite=1)]
    # a planted package: test_group's A, B and C of 53 s together, with the module's and the classes' fixtures;
    # test_heavy's Heavy, of 100 s; and test_alone's Alone, its module's one class
    PLANTED = {"test_group.py": recording_classes([("A", 2), ("B", 1), ("C", 1)], fixtures=True),
               "test_heavy.py": recording("Heavy", 2), "test_alone.py": recording("Alone", 1)}
    ROWS = {"test_group.A": 1, "test_group.B": 2, "test_group.C": 50, "test_heavy.Heavy": 100, "test_alone.Alone": 4}
    GROUP = "test_group (a group of 3 classes: A, B, C)"

    def test_a_module_s_classes_form_a_group_but_parts_whole_rows_failed_imports_and_other_folders(self):
        """p.test_a's A, B, C and Mid form one group, in A's place, of their tests, weighing the sum of their weights;
        no other unit changes; the group passes assertGroups, which fails for a pool grouped as if Mid's row said
        `whole` (Mid alone, as the groups of only the classes under 10 s left it) or as if Whole's did not (Whole in
        the group); and with no weights there is no group."""
        rows = parallel.Weights(self.WEIGHTS, frozenset({"p.test_a.Whole"}), {})
        units, groups = parallel.grouped(self.UNITS, rows.seconds, rows.whole, CASE_CAP)
        group = parallel.Unit(0, "p.test_a", 5, None, ("A.test_0", "A.test_1", "B.test_0", "C.test_0", "Mid.test_0"),
                              classes=("p.test_a.A", "p.test_a.B", "p.test_a.C", "p.test_a.Mid"))
        self.assertEqual(units, [group] + self.UNITS[4:])
        self.assertEqual(groups, [("p.test_a", 4, 54.0)])
        self.assertEqual(parallel.weighed(units, self.WEIGHTS)[0], 54.0)
        self.assertRanOnce(ids_of(self.UNITS), [ids_of(units)])
        self.assertGroups(self.UNITS, units, rows, CASE_CAP)
        for case, whole in (("Mid alone", {"p.test_a.Whole", "p.test_a.Mid"}), ("Whole in the group", set())):
            with self.subTest(doctored=case), self.assertRaises(AssertionError):
                self.assertGroups(self.UNITS, parallel.grouped(self.UNITS, self.WEIGHTS, frozenset(whole), CASE_CAP)[0],
                                  rows, CASE_CAP)
        for weights in (None, {}):
            with self.subTest(weights=weights):
                self.assertEqual(parallel.grouped(self.UNITS, weights, cap=CASE_CAP), (self.UNITS, []))

    def test_a_module_s_classes_over_the_cap_together_form_groups_of_the_cap_or_less_in_name_order(self):
        """Classes of 20 s: of 13, the first 5 by name (100 s, the cap itself) form a group, the next 5 another and the
        last 3 a third; of 11, the last is left alone, as no group."""
        for n, sizes in ((13, [5, 5, 3]), (11, [5, 5])):
            with self.subTest(classes=n):
                units = [with_tests("p.test_many.K%02d" % i) for i in range(n)]
                weights = {u.name: 20.0 for u in units}
                pool, groups = parallel.grouped(units, weights, cap=CASE_CAP)
                self.assertEqual([(module, k) for module, k, _ in groups], [("p.test_many", k) for k in sizes])
                ends = [sum(sizes[:k]) for k in range(len(sizes) + 1)]
                self.assertEqual([u.classes for u in pool if u.classes],
                                 [tuple(u.name for u in units[a:b]) for a, b in zip(ends, ends[1:])])
                self.assertEqual(pool[len(sizes):], units[ends[-1]:])
                self.assertLessEqual(max(parallel.weighed(pool, weights)), CASE_CAP)
                self.assertGroups(units, pool, parallel.Weights(weights, frozenset(), {}), CASE_CAP)

    def test_a_group_runs_its_module_s_fixtures_once_and_each_of_its_tests_once(self):
        """Over 2 legs (Heavy on leg 0; Alone and the group of test_group's A, B and C, whose C weighs 50 s, on leg 1)
        and in one whole pool, each run passes; its line after the leg's names the group, its classes and their weight;
        it prints the group under a header that names its classes, and each of the group's tests on its own line; in
        the group's one process setUpModule ran once, then each class's setUpClass, tests and tearDownClass, then
        tearDownModule; the closing line counts each class of the group; and each test discovery found ran once."""
        members = ["%s.test_group.%s.test_%d" % (PACKAGE, c, i) for c, i in (("A", 0), ("A", 1), ("B", 0), ("C", 0))]
        alone, heavy = (["%s.test_%s.%s.test_%d" % (PACKAGE, c.lower(), c, i) for i in range(n)]
                        for c, n in (("Alone", 1), ("Heavy", 2)))
        group = (["setUpModule"]
                 + [what for c in "ABC" for what in ["setUpClass"] + [t for t in members if ".%s." % c in t]
                    + ["tearDownClass"]]
                 + ["tearDownModule"])
        said = ("in groups of 100 s or less, each a process of its own, of the classes of one module: "
                "%s.test_group (3 classes, 53.0 s)" % PACKAGE)
        for legs, want in ((2, [(["test_heavy.Heavy"], [heavy], 2, 1),
                                (["test_alone.Alone", self.GROUP], [alone, group], 5, 4)]),
                           (None, [(["test_alone.Alone", self.GROUP, "test_heavy.Heavy"], [alone, heavy, group], 7,
                                    5)])):
            with self.subTest(legs=legs):
                got = self.run_planted(self.PLANTED, self.ROWS, legs)
                for k, ((status, out, log), (units, processes, tests, classes)) in enumerate(zip(got, want)):
                    self.assertEqual(status, 0, out)
                    lines = out.splitlines()
                    if legs:
                        self.assertTrue(lines[0].startswith("leg %d of 2 (from 0): %d of 3 class(es) and group(s) of "
                                                            "classes, weighing " % (k, len(units))), out)
                    self.assertEqual(lines[1 if legs else 0], said)
                    self.assertEqual(headers(out), units)
                    self.assertEqual(sorted(by_process(log).values()), sorted(processes))
                    self.assertIn("\nran %d test(s) in %d class(es) over " % (tests, classes), out)
                    if self.GROUP in units:
                        for t in members:
                            self.assertIn("%s (%s) ... ok\n" % (t.rsplit(".", 1)[1], t), out)
                self.assertRanOnce(members + alone + heavy, [ran(log) for _, _, log in got])

    def test_a_failed_test_of_a_group_is_named_by_its_id_and_a_group_whose_process_died_by_the_group(self):
        """A whole pool of two groups: test_g's, where Fails fails and Passes passes, each test on its own line; and
        test_h's, whose process Leaves ends with status 0 and no report.  The closing line counts their 4 classes."""
        (status, out, _), = self.run_planted({"test_g.py": GROUP_FAILS, "test_h.py": GROUP_LEAVES},
                                             dict.fromkeys(("test_g.Fails", "test_g.Passes", "test_h.Leaves",
                                                            "test_h.Passes"), 1), None)
        self.assertEqual(status, 1, out)
        self.assertEqual(headers(out), ["test_g (a group of 2 classes: Fails, Passes)",
                                        "test_h (a group of 2 classes: Leaves, Passes)"])
        self.assertIn("\ntest_it (%s.test_g.Fails.test_it) ... FAIL\n" % PACKAGE, out)
        self.assertIn("\ntest_it (%s.test_g.Passes.test_it) ... ok\n" % PACKAGE, out)
        self.assertIn("\nran 2 test(s) in 4 class(es) over ", out)
        self.assertEqual(failed(out), ["    %s.test_g.Fails.test_it" % PACKAGE,
                                       "    %s.test_h (a group of 2 classes: Leaves, Passes) (its process exited 0 and "
                                       "wrote no report; see its output above)" % PACKAGE])

    def test_enroll_tools_counts_each_class_of_a_group_that_failed(self):
        """A run of a stand-in tools/enroll/tests with weights, of three groups: test_a's, where Fails failed; test_b's,
        whose process died, so both its classes; and test_c's, where Broken's setUpClass failed: 4 of its 6 classes
        failed, and EnrollTools's test with them."""
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, "tools/enroll/tests",
                            {"test_a.py": GROUP_FAILS, "test_b.py": GROUP_LEAVES, "test_c.py": GROUP_SET_UP_FAILS})
            path = os.path.join(root, "weights.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.write("".join("%s\t-\t1\n" % c for c in ("test_a.Fails", "test_a.Passes", "test_b.Leaves",
                                                            "test_b.Passes", "test_c.Broken", "test_c.Fine")))
            with mock.patch.object(parallel, "ENROLL_TESTS", suite.start):
                status, out = self.run_suites(root, [suite], weights=path)
        self.assertEqual(status, 1, out)
        self.assertEqual(len(re.findall(r"^test_. \(a group of 2 classes: ", out, re.M)), 3, out)
        self.assertIn("\n" + ENROLL_TOOLS_LINE % "FAIL", out)
        self.assertIn("\nran 4 test(s) in 7 class(es) over ", out)
        self.assertEqual(failed(out), ["    test_a.Fails.test_it",
                                       "    test_b (a group of 2 classes: Leaves, Passes) (its process exited 0 and "
                                       "wrote no report; see its output above)",
                                       "    setUpClass (test_c.Broken)",
                                       "    oft.tests.test_enroll_tools.EnrollTools.test_tools_enroll_tests_pass "
                                       "(4 class(es) of tools/enroll/tests failed)"])

    def test_a_group_counts_the_tests_of_a_class_or_a_module_that_skipped_itself_as_skipped(self):
        """A whole pool of two groups that pass: test_g's, where GoLike's setUpClass raises SkipTest and Passes passes,
        and test_m's, whose setUpModule raises SkipTest, so that none of its 3 tests runs.  Each test that did not run
        for its fixture's skip counts as run and skipped, as `unittest discover` passes it, and the output says each
        skip, once in each group's one process."""
        rows = dict.fromkeys(("test_g.GoLike", "test_g.Passes", "test_m.AlsoNoGo", "test_m.NoGo"), 1)
        (status, out, _), = self.run_planted({"test_g.py": SKIPS_IN_SET_UP_CLASS + PASSING,
                                              "test_m.py": SKIPS_IN_SET_UP_MODULE}, rows, None)
        self.assertEqual(status, 0, out)
        self.assertEqual(headers(out), ["test_g (a group of 2 classes: GoLike, Passes)",
                                        "test_m (a group of 2 classes: AlsoNoGo, NoGo)"])
        self.assertIn("\nsetUpClass (%s.test_g.GoLike) ... skipped 'no Go build'\n" % PACKAGE, out)
        self.assertIn("\ntest_one (%s.test_g.Passes.test_one) ... ok\n" % PACKAGE, out)
        self.assertEqual(out.count("\nsetUpModule (%s.test_m) ... skipped 'no Go build'\n" % PACKAGE), 1, out)
        self.assertIn("\nran 7 test(s) in 4 class(es) over ", out)
        self.assertIn(" (5 skipped)\nOK\n", out)


class HostedLeg(Planted):
    """A row that says `hosted` (parallel.of_leg): `--leg hosted` runs the classes of the hosted rows, split, grouped
    and started as any leg's, and no other class, and each --leg K/N runs every other class and none of those, so that
    the legs K/N and the hosted leg together run each test once; a hosted leg that holds no class fails, as any leg
    does, and a hosted row of a class discovery does not find fails every leg before it runs a test.  The planted
    package's classes and rows are Legs.HOSTED_ROWS'."""

    MODULES = {"test_a.py": recording_classes([("A", 1), ("A2", 2)]), "test_b.py": recording("B", 1),
               "test_h.py": recording_classes([("H", 2), ("H2", 1), ("H3", 1)])}
    LEGS = [(0, 2), (1, 2), parallel.HOSTED]

    def test_the_hosted_leg_runs_the_hosted_rows_classes_alone_and_the_legs_k_n_every_other_class_once(self):
        """Legs 0/2 and 1/2 and the hosted leg, each a run of its own, pass.  Leg 0/2 runs test_a's group of A and A2
        (90 s), leg 1/2 B and H3 (40 s), each naming H and H2 on its second line as left to the hosted leg, and the
        hosted leg runs test_h's group of H and H2 (80 s) alone, H3 of the same module being no hosted class: over the
        three runs each test discovery found ran once.  The command line passes --leg hosted to the run as HOSTED."""
        got = self.run_planted(self.MODULES, Legs.HOSTED_ROWS, self.LEGS)
        firsts = ["leg 0 of 2 (from 0): 1 of 3 class(es) and group(s) of classes, weighing 90.0 of their 130.0 s, by "
                  "weights.tsv",
                  "leg 1 of 2 (from 0): 2 of 3 class(es) and group(s) of classes, weighing 40.0 of their 130.0 s, by "
                  "weights.tsv",
                  "leg hosted: 1 class(es) and group(s) of classes, the classes of the hosted rows, weighing 80.0 s, "
                  "by weights.tsv"]
        left = "left to the hosted leg (--leg hosted), as their rows say hosted: {0}.test_h.H, {0}.test_h.H2".format(
            PACKAGE)
        units = [["test_a (a group of 2 classes: A, A2)"], ["test_b.B", "test_h.H3"],
                 ["test_h (a group of 2 classes: H, H2)"]]
        for leg, (status, out, _), first, want in zip(self.LEGS, got, firsts, units):
            with self.subTest(leg=leg):
                self.assertEqual(status, 0, out)
                lines = out.splitlines()
                self.assertEqual(lines[0], first)
                self.assertEqual(left in lines, leg != parallel.HOSTED, out)
                self.assertEqual(headers(out), want)
        tests = {"test_a.A": 1, "test_a.A2": 2, "test_b.B": 1, "test_h.H": 2, "test_h.H2": 1, "test_h.H3": 1}
        self.assertRanOnce(["%s.%s.test_%d" % (PACKAGE, c, i) for c, n in tests.items() for i in range(n)],
                           [ran(log) for _, _, log in got])
        self.assertEqual(sorted(ran(got[2][2])), ["%s.test_h.H.test_0" % PACKAGE, "%s.test_h.H.test_1" % PACKAGE,
                                                  "%s.test_h.H2.test_0" % PACKAGE])
        with mock.patch.object(parallel, "run", return_value=0) as run:
            self.assertEqual(parallel.main(["--leg", "hosted", "--weights", "w.tsv"]), 0)
        run.assert_called_once_with(None, suites=[parallel.SUITES["oft/tests"]], leg=parallel.HOSTED, weights="w.tsv",
                                    cap=parallel.CAP)

    def test_a_hosted_leg_that_holds_no_class_fails_and_runs_nothing(self):
        """By a file with no hosted row, and with no --weights at all, the hosted leg holds no class: it runs nothing
        and fails, as a leg K/N that holds none does."""
        rows = {c: r.split("\t")[0] for c, r in Legs.HOSTED_ROWS.items()}
        for weights in (rows, None):
            with self.subTest(weights=weights is not None):
                (status, out, log), = self.run_planted(self.MODULES, weights, [parallel.HOSTED])
                self.assertEqual(status, 1, out)
                self.assertTrue(out.endswith("\nleg hosted holds no test class\n"), out)
                self.assertEqual(ran(log), [])

    def test_a_hosted_row_of_a_class_discovery_does_not_find_fails_every_leg_before_it_runs_a_test(self):
        """A hosted row of test_g.Gone, a class the package does not have, beside HOSTED_ROWS: each of the three legs
        runs no test and fails, naming the file and the class."""
        got = self.run_planted(self.MODULES, dict(Legs.HOSTED_ROWS, **{"test_g.Gone": "1\thosted"}), self.LEGS)
        for leg, (status, out, log) in zip(self.LEGS, got):
            with self.subTest(leg=leg):
                self.assertEqual((status, out), (1, "weights.tsv: no leg runs %s.test_g.Gone: discovery found no such "
                                                    "class, and a hosted row names it\n" % PACKAGE))
                self.assertEqual(log, [])

    def test_a_module_that_cannot_be_imported_stands_for_its_hosted_classes_in_the_hosted_leg(self):
        """test_h could not be imported: the hosted leg runs it, where its hosted rows' classes would run, and fails
        naming its file, as a whole pool does; the leg K/N, which runs the other classes, passes."""
        modules = dict(self.MODULES, **{"test_h.py": "import no_such_module_anywhere\n"})
        (status, out, _), (hosted, said, _) = self.run_planted(modules, Legs.HOSTED_ROWS, [(0, 1), parallel.HOSTED])
        self.assertEqual(status, 0, out)
        self.assertEqual(headers(out), ["test_a (a group of 2 classes: A, A2)", "test_b.B"])
        self.assertEqual(hosted, 1, said)
        self.assertEqual(failed(said), ["    %s.test_h (%s/test_h.py)" % (PACKAGE, PACKAGE)])

    def test_holds_answers_for_the_hosted_leg_as_for_a_leg_k_n(self):
        """--holds with --leg hosted is true for a class of a hosted row, and false for any other class, which a leg
        K/N holds; no leg K/N holds a class of a hosted row."""
        with tempfile.TemporaryDirectory() as root:
            suite = lay_out(root, PACKAGE, self.MODULES)
            path = os.path.join(root, "weights.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.write("".join("%s.%s\t-\t%s\n" % (PACKAGE, c, r) for c, r in Legs.HOSTED_ROWS.items()))
            with mock.patch.object(parallel, "REPO", root):
                got = {(c, leg): parallel.holds(["%s.%s" % (PACKAGE, c)], leg, [suite], path, out=io.StringIO())
                       for c in ("test_h.H", "test_h.H3") for leg in self.LEGS}
        self.assertEqual(got, {("test_h.H", (0, 2)): False, ("test_h.H", (1, 2)): False,
                               ("test_h.H", parallel.HOSTED): True, ("test_h.H3", (0, 2)): False,
                               ("test_h.H3", (1, 2)): True, ("test_h.H3", parallel.HOSTED): False})


class Cap(Planted):
    """--cap S: a leg K/N, and a whole pool, run each class that weighs more than S seconds in parts and the classes of
    a module in groups of S or less, in place of parallel.CAP; the hosted leg deals at parallel.HOSTED_CAP, 231.1 s,
    whatever --cap says (parallel.leg_cap; parallel.py's docstring says why)."""

    # test_big's Big, 4 tests of 90 s, over 60 s and under 100 s; test_g's A, B and C, of 30, 25 and 20 s, 75 s
    # together, over 60 s and under 100 s
    MODULES = {"test_big.py": recording("Big", 4), "test_g.py": recording_classes([("A", 1), ("B", 1), ("C", 1)])}
    ROWS = {"test_big.Big": 90, "test_g.A": 30, "test_g.B": 25, "test_g.C": 20}
    GROUPS = ("in groups of %s s or less, each a process of its own, of the classes of one module: %s.%s (%d classes, "
              "%s)")

    def test_a_leg_k_n_at_cap_60_runs_a_class_over_60_s_in_parts_and_groups_at_60_s(self):
        """At --cap 60 a leg 0/1, and a whole pool, run Big in 2 parts of 45 s, and test_g's A and B in a group of 55 s
        and C alone, as C would take that group over 60 s; the lines after the leg's first say so, each naming 60 s.  At
        CASE_CAP the same leg runs Big whole and A, B and C in one group of 75 s.  Each run passes and runs each
        test once.  The command line passes --cap's seconds to the run."""
        big = ["%s.test_big.Big.test_%d" % (PACKAGE, i) for i in range(4)]
        a, b, c = (["%s.test_g.%s.test_0" % (PACKAGE, name)] for name in "ABC")
        at_60 = ["in parts, each a process of its own, as each weighs more than 60 s: %s.test_big.Big (90.0 s) in 2 "
                 "parts" % PACKAGE, self.GROUPS % ("60", PACKAGE, "test_g", 2, "55.0 s")]
        units_60 = ["test_big.Big (part 1 of 2)", "test_big.Big (part 2 of 2)", "test_g (a group of 2 classes: A, B)",
                    "test_g.C"]
        for legs, cap, said, units, processes in (
                ([(0, 1)], 60.0, ["leg 0 of 1 (from 0): 4 of 4 class(es), part(s) of a class and group(s) of classes, "
                                  "weighing 165.0 of their 165.0 s, by weights.tsv"] + at_60,
                 units_60, [big[0::2], big[1::2], a + b, c]),
                (None, 60.0, at_60, units_60, [big[0::2], big[1::2], a + b, c]),
                ([(0, 1)], CASE_CAP, ["leg 0 of 1 (from 0): 2 of 2 class(es) and group(s) of classes, weighing "
                                      "165.0 of their 165.0 s, by weights.tsv",
                                      self.GROUPS % ("100", PACKAGE, "test_g", 3, "75.0 s")],
                 ["test_big.Big", "test_g (a group of 3 classes: A, B, C)"], [big, a + b + c])):
            with self.subTest(legs=legs, cap=cap):
                (status, out, log), = self.run_planted(self.MODULES, self.ROWS, legs, cap=cap)
                self.assertEqual(status, 0, out)
                self.assertEqual(out.splitlines()[:len(said)], said)
                self.assertEqual(headers(out), units)
                self.assertEqual(sorted(by_process(log).values()), sorted(processes))
                self.assertRanOnce(big + a + b + c, [ran(log)])
        with mock.patch.object(parallel, "run", return_value=0) as run:
            self.assertEqual(parallel.main(["--leg", "0/4", "--weights", "w.tsv", "--cap", "60"]), 0)
        run.assert_called_once_with(None, suites=[parallel.SUITES["oft/tests"]], leg=(0, 4), weights="w.tsv", cap=60.0)

    def test_the_hosted_leg_deals_at_hosted_cap_whatever_the_cap(self):
        """Under --cap 60, by rows whose test_h's H (2 tests, 90 s) and H2 (20 s) say hosted, beside test_a's A (2
        tests, 90 s): the leg 0/1 runs A in 2 parts of 45 s, and the hosted leg runs H whole, though it weighs more than
        60 s, in one group with H2 of 110 s, its line after the first naming parallel.HOSTED_CAP, as the hosted leg's
        container classes need (parallel.py's docstring says why).  Both pass, and between them run each test once."""
        modules = {"test_a.py": recording("A", 2), "test_h.py": recording_classes([("H", 2), ("H2", 1)])}
        rows = {"test_a.A": "90", "test_h.H": "90\thosted", "test_h.H2": "20\thosted"}
        (status, out, log), (hosted, said, hosted_log) = self.run_planted(modules, rows, [(0, 1), parallel.HOSTED],
                                                                          cap=60.0)
        a = ["%s.test_a.A.test_%d" % (PACKAGE, i) for i in range(2)]
        h = ["%s.test_h.H.test_0" % PACKAGE, "%s.test_h.H.test_1" % PACKAGE, "%s.test_h.H2.test_0" % PACKAGE]
        self.assertEqual(status, 0, out)
        self.assertEqual(out.splitlines()[:3], [
            "leg 0 of 1 (from 0): 2 of 2 class(es) and part(s) of a class, weighing 90.0 of their 90.0 s, by "
            "weights.tsv",
            "left to the hosted leg (--leg hosted), as their rows say hosted: {0}.test_h.H, {0}.test_h.H2".format(
                PACKAGE),
            "in parts, each a process of its own, as each weighs more than 60 s: %s.test_a.A (90.0 s) in 2 parts"
            % PACKAGE])
        self.assertEqual(headers(out), ["test_a.A (part 1 of 2)", "test_a.A (part 2 of 2)"])
        self.assertEqual(hosted, 0, said)
        self.assertEqual(said.splitlines()[:2], [
            "leg hosted: 1 class(es) and group(s) of classes, the classes of the hosted rows, weighing 110.0 s, by "
            "weights.tsv", self.GROUPS % ("%g" % parallel.HOSTED_CAP, PACKAGE, "test_h", 2, "110.0 s")])
        self.assertNotIn("in parts, each a process of its own", said)
        self.assertEqual(headers(said), ["test_h (a group of 2 classes: H, H2)"])
        self.assertEqual(list(by_process(hosted_log).values()), [h])
        self.assertRanOnce(a + h, [ran(log), ran(hosted_log)])
        self.assertEqual((parallel.leg_cap(parallel.HOSTED, 60.0), parallel.leg_cap((0, 4), 60.0)),
                         (parallel.HOSTED_CAP, 60.0))


def ids_of(units):
    """(the index of its folder, its id) of each test of units, Units as parallel.discovered, parallel.split or
    parallel.grouped give them."""
    return [(u.suite, "%s.%s" % (u.name, t)) for u in units for t in u.names]


# the weights pr.yml's enroll_publish_tests job deals its legs by (that job's pool step passes it)
WEIGHTS = os.path.join(parallel.PUBLISH_TESTS, "class-times.tsv")
# the weights pr.yml's tests job deals its legs by (that job's pool step passes it)
TOOLS_WEIGHTS = os.path.join(parallel.HERE, "class-times.tsv")


class TreePool(DealtOnce):
    """For a TestCase of one of pr.yml's pools over this tree, with no test run: setUpClass, once for all the tests of
    the class, discovers the classes of SUITES and reads the weights file WEIGHTS_FILE.  It keeps units (as discovered)
    and weights (Weights); job_legs() gives each leg of JOB, the job that runs it, as that leg's run deals the units, at
    the cap JOB's pool step passes (step_cap(), of JOB as pr_job() loads it)."""

    @classmethod
    def setUpClass(cls):
        out = io.StringIO()
        cls.units, _ = parallel.discovered(cls.SUITES, out)
        if cls.units is None:
            raise AssertionError(out.getvalue())
        cls.weights = parallel.read_weights(cls.WEIGHTS_FILE)
        if cls.weights is None:
            raise AssertionError("no weights file %s" % cls.WEIGHTS_FILE)

    def pr_job(self):
        """pr.yml's job JOB, loaded; the test skips where there is no pr.yml."""
        if not os.path.exists(PR_YML):
            self.skipTest("no .github/workflows/pr.yml beside tools/oft")
        return yamlio.load_file(PR_YML)["jobs"][self.JOB]

    def step_cap(self, job):
        """The cap of the legs K/N of job, JOB as pr_job() loads it: the seconds --cap names in its pool step, whose
        run: has a line that starts with `python -m oft.tests.parallel` (parallel.named_cap), as parallel.py's
        command line reads them (parallel._cap), else parallel.CAP."""
        [run] = [s["run"] for s in job["steps"] if re.search(r"(?m)^python -m oft\.tests\.parallel ", s.get("run", ""))]
        named = parallel.named_cap(run)
        return parallel._cap(named) if named else parallel.CAP

    def job_legs(self):
        """Each leg of pr.yml's job JOB, by the `leg` list of its matrix, as that leg's run deals the units by
        WEIGHTS_FILE at the cap of JOB's pool step (parallel._share, its lines to no output; step_cap): a value K/N is
        leg K/N, N the number of the list's values but `hosted`; an integer K, which the job passes as K/N with N the
        list's length, too; and `hosted` the hosted leg.  [(the matrix's value, the leg's units, or None where it holds
        none, their weight)]."""
        job = self.pr_job()
        legs = job["strategy"]["matrix"]["leg"]
        n = sum(leg != parallel.HOSTED for leg in legs)
        got, cap = [], self.step_cap(job)
        for leg in legs:
            key = parallel._leg(leg if isinstance(leg, str) else "%d/%d" % (leg, n))
            if key != parallel.HOSTED:
                self.assertEqual(key[1], n, legs)
            share, weight = parallel._share(self.units, key, self.WEIGHTS_FILE, io.StringIO(), cap)
            got.append((leg, share, sum(weight or ())))
        return got

    def assertEveryTestOnOneLeg(self):
        """Each leg of the job (job_legs) holds a unit, which a leg that holds none would fail (parallel.py says why);
        every test the pool discovers is on exactly one leg, once; and the classes of the hosted rows are on the leg
        `hosted` and on no other.  Returns job_legs()."""
        legs = self.job_legs()
        self.assertEqual([leg for leg, share, _ in legs if not share], [])
        self.assertRanOnce(ids_of(self.units), [ids_of(share) for _, share, _ in legs])
        hosted = [c for leg, share, _ in legs if leg == parallel.HOSTED
                  for u in share for c in (u.classes or (u.name,))]
        self.assertEqual(sorted(set(hosted)), sorted(self.weights.hosted))
        return legs


@unittest.skipUnless(os.path.isfile(WEIGHTS), "no tools/publish/tests/class-times.tsv: the internal repository alone "
                                              "has it")
class EnrollPublishLegs(TreePool, unittest.TestCase):
    """pr.yml's enroll_publish_tests legs over this tree's folders and its weights file, split, grouped and dealt as
    each leg splits, groups and deals them, and no test run."""

    SUITES = [s for s in (parallel.SUITES["enroll/tests"], parallel.SUITES["publish/tests"]) if os.path.isdir(s.start)]
    WEIGHTS_FILE = WEIGHTS
    JOB = "enroll_publish_tests"
    # the classes whose rows say hosted: their tests start real containers with sudo docker, which a pod of the
    # self-hosted pool, where the legs K/N run, cannot (Dispatch issue OSSV-1029, R7), or hard-link the checkout into
    # their temporary folder, which a pool pod keeps on another filesystem
    HOSTED = ("test_gate_job_publicci_mounts.ChainsInRealContainers",
              "test_gate_job_publicci_mounts.PoolKeepsOutcomes",
              "test_gate_job_publicci_mounts.SharedMountsReadOnly",
              "test_job_setup_staging.Staging")

    def test_every_test_runs_on_one_leg_once_and_the_legs_k_n_evenly(self):
        """Dealt to the job's legs as each leg deals them by the file's rows: every test the job's pool discovers on
        exactly one leg, once, the classes of the hosted rows, HOSTED, on the hosted leg alone
        (assertEveryTestOnOneLeg); and no leg K/N over 1.2 times an even share of their weight (60% of it for two
        legs)."""
        self.assertEqual(sorted(self.weights.hosted), sorted(self.HOSTED))
        loads = [weight for leg, _, weight in self.assertEveryTestOnOneLeg() if leg != parallel.HOSTED]
        self.assertLessEqual(max(loads), 1.2 * sum(loads) / len(loads), loads)

    def test_each_leg_k_n_runs_its_classes_over_its_cap_in_parts_and_the_hosted_leg_none(self):
        """The job's pool step passes --cap 60 (step_cap), and the hosted leg's cap is parallel.HOSTED_CAP, 231.1 s,
        whatever --cap says (parallel.leg_cap).  By the file's rows each leg K/N runs every class over its cap in parts
        and keeps whole only a class of one test, which no part can share out, so that each of its other units weighs
        its cap or less (test_ci_budget's OWN_BOUNDS bounds such a class alone), and runs the classes of each module in
        groups of 60 s or less (assertGroups at that cap).  The hosted leg runs no class in parts, and
        ChainsInRealContainers as one unit, as the hosted leg needs (parallel.py's docstring says why)."""
        cap = self.step_cap(self.pr_job())
        self.assertEqual(cap, 60.0)
        seconds, whole = self.weights.seconds, self.weights.whole
        chains = self.HOSTED[0]
        for leg, want in (((0, 1), cap), (parallel.HOSTED, parallel.HOSTED_CAP)):
            with self.subTest(leg=leg):
                self.assertEqual(parallel.leg_cap(leg, cap), want)
                split, parted, kept = parallel.split(parallel.of_leg(self.units, leg, self.weights.hosted), seconds,
                                                     whole, want)
                pool, _ = parallel.grouped(split, seconds, whole, want)
                self.assertEqual([k for k in kept if k[2] != "1 test(s)"], [])
                alone = {name for name, _, _ in kept}
                self.assertLessEqual(max(w for u, w in zip(pool, parallel.weighed(pool, seconds))
                                         if u.name not in alone), want)
                if leg == parallel.HOSTED:
                    self.assertEqual(parted, [], parted)
                    self.assertEqual([u.part for u in pool if chains in (u.classes or (u.name,))], [None], pool)
                else:
                    self.assertGroups(split, pool, self.weights, want)


class ToolsTestsPool(TreePool, unittest.TestCase):
    """pr.yml's tests job's pool over this tree's tools/oft/tests and tools/oft/tests/class-times.tsv, split, grouped
    and dealt as each of that job's legs splits, groups and deals it, and no test run.  setUpClass, after TreePool's,
    splits, then groups, the classes by the weights at parallel.CAP, as a run with no --cap does before it deals them
    (parallel._pool), and keeps parted and kept (as split gives them), split (the units split) and pool (those units
    grouped)."""

    SUITES = [parallel.SUITES["oft/tests"]]
    WEIGHTS_FILE = TOOLS_WEIGHTS
    JOB = "tests"
    PR_STEPS = "oft.tests.test_workflow_verdicts.PrStepsTest"

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.split, cls.parted, cls.kept = parallel.split(cls.units, cls.weights.seconds, cls.weights.whole)
        cls.pool, _ = parallel.grouped(cls.split, cls.weights.seconds, cls.weights.whole)

    def test_no_class_over_the_cap_is_kept_whole_and_pr_steps_test_runs_in_a_group(self):
        """The weights file is in the tree (setUpClass), the pool keeps no class whole over parallel.CAP (each of more
        than one test runs in parts), and since #4256 moved the rehearsals out of PrStepsTest that class runs in a group
        of its module's classes."""
        self.assertEqual(self.kept, [])
        self.assertTrue(any(self.PR_STEPS in (u.classes or ()) for u in self.pool), self.pool)

    def test_each_module_s_classes_run_in_groups_and_every_test_once(self):
        """By the file's rows the classes of each module run in groups of the cap or less (assertGroups), no unit of
        the pool weighs more than the cap, and every test the pool discovers is in exactly one of its units, once."""
        self.assertGroups(self.split, self.pool, self.weights)
        self.assertLessEqual(max(parallel.weighed(self.pool, self.weights.seconds)), parallel.CAP)
        self.assertRanOnce(ids_of(self.units), [ids_of(self.pool)])

    def test_every_test_is_on_one_of_the_job_s_legs_once_and_each_leg_holds_a_unit(self):
        """Dealt to the job's legs as each leg deals them, every test the pool discovers is on exactly one leg, once,
        and no leg is empty, which would fail that leg (assertEveryTestOnOneLeg); the job has no hosted leg, so a row
        of the file that said hosted would leave its class on no leg and fail here."""
        self.assertEveryTestOnOneLeg()


class Start(unittest.TestCase):
    """--start DIR: the tests under any directory, as `python3 -m unittest discover -s DIR` runs them.  Each test has a
    directory of its own, the current directory of the runs: it holds data.txt and suite/, and suite/ holds
    support.py, which the test modules import."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.here = tmp.name
        self.write({"support.py": SUPPORT})
        with open(os.path.join(self.here, "data.txt"), "w", encoding="utf-8") as f:
            f.write(DATA + "\n")

    def write(self, modules):
        """Write modules ({path under suite/: source}) into suite/."""
        for name, source in modules.items():
            path = os.path.join(self.here, "suite", name)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(textwrap.dedent(source))

    def python(self, *args):
        """`python3 -B ARGS` in the test's directory, with tools/ on PYTHONPATH: (its exit, its stdout, its stderr)."""
        path = os.pathsep.join(p for p in (parallel.TOOLS, os.environ.get("PYTHONPATH")) if p)
        r = subprocess.run([sys.executable, "-B", *args], cwd=self.here, env=dict(os.environ, PYTHONPATH=path),
                           capture_output=True, text=True)
        return r.returncode, r.stdout, r.stderr

    def runner(self, modules, *options):
        """The runner, as a program, over modules written into suite/: (its exit, its output, then its progress)."""
        self.write(modules)
        status, out, err = self.python("-m", "oft.tests.parallel", "--jobs", "2", *options)
        return status, out + err

    def test_start_runs_the_tests_serial_discovery_runs_and_passes(self):
        """A relative DIR, read from the current directory; the modules import the helper module beside them."""
        status, out = self.runner({"test_a.py": USES_SUPPORT, "test_b.py": USES_SUPPORT}, "--start", "suite")
        self.assertEqual(status, 0, out)
        self.assertIn("\nOK\n", out)
        ran = re.search(r"^ran (\d+) test\(s\) in 4 class\(es\) ", out, re.M)
        self.assertIsNotNone(ran, out)
        serial, _, err = self.python("-m", "unittest", "discover", "-s", "suite")
        self.assertEqual(serial, 0, err)
        self.assertEqual(int(ran.group(1)), int(re.search(r"^Ran (\d+) tests? in ", err, re.M).group(1)), err)
        self.assertEqual(int(ran.group(1)), 6)

    def test_start_a_failing_test_fails_and_is_named(self):
        status, out = self.runner({"test_a.py": USES_SUPPORT, "test_b.py": FAILS}, "--start", "suite")
        self.assertEqual(status, 1, out)
        self.assertIn("FAILED (1):\n    test_b.Fails.test_it\n", out)

    def test_start_a_module_that_cannot_be_imported_fails_and_is_named(self):
        """Named with its file, as parallel.py names a module unittest could not import in every run."""
        status, out = self.runner({"test_a.py": USES_SUPPORT, "test_b.py": "import no_such_module_anywhere\n"},
                                  "--start", "suite")
        self.assertEqual(status, 1, out)
        named = os.path.join(os.path.realpath(self.here), "suite", "test_b.py")
        self.assertIn("FAILED (1):\n    test_b (%s)\n" % named, out)

    def test_start_counts_a_skipped_test(self):
        status, out = self.runner({"test_a.py": USES_SUPPORT, "test_b.py": '''
            import unittest

            class Skips(unittest.TestCase):
                @unittest.skip("a skipped test")
                def test_it(self):
                    self.fail("the skipped test ran")
            '''}, "--start", "suite")
        self.assertEqual(status, 0, out)
        self.assertRegex(out, r"\nran 4 test\(s\) in 3 class\(es\) over .* \(1 skipped\)\nOK\n")

    def test_start_tests_run_in_the_caller_s_directory(self):
        """A test that reads a relative path reads it from the directory the runner started in."""
        status, out = self.runner({"test_a.py": '''
            import unittest

            class Reads(unittest.TestCase):
                def test_a_relative_path(self):
                    with open("data.txt", encoding="utf-8") as f:
                        self.assertEqual(f.read().strip(), %r)
            ''' % DATA}, "--start", "suite")
        self.assertEqual(status, 0, out)
        self.assertIn("ran 1 test(s) in 1 class(es)", out)

    def test_top_names_the_modules_from_the_top_directory(self):
        status, out = self.runner({"pkg/__init__.py": "", "pkg/test_a.py": PASSING},
                                  "--start", "suite/pkg", "--top", "suite")
        self.assertEqual(status, 0, out)
        self.assertIn("\npkg.test_a.Passes (2 test(s), ", out)

    def test_start_with_a_folder_on_the_command_line_is_a_usage_error(self):
        """--start DIR runs the tests under DIR in place of the FOLDERs: a command line with both is refused before any
        run starts, exit 2, with argparse's error line (parallel.main)."""
        status, out = self.runner({"test_a.py": PASSING}, "--start", "suite", "oft/tests")
        self.assertEqual(status, 2, out)
        self.assertEqual(out.splitlines()[-1:], ["oft.tests.parallel: error: --start DIR runs the tests under DIR in "
                                                 "place of the FOLDERs: name one or the other"])


class RecordedRun(unittest.TestCase):
    """recorded_run_passes, which runs a suite inside a test (test_enroll_tools.py is one caller):
    what outcome_record.py records of a suite run in a process of its own, and where that record stands in the log."""

    def test_a_skipped_inner_case_is_listed_with_not_run(self):
        """The inner run records as parallel.py's classes do: a case a skip decorator skips, which unittest never
        times, with its outcome and "not run", and a case it runs with its seconds.  A passing run's output is
        printed, so that the log holds it."""
        with probe(SKIPS) as start:
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                recorded_run_passes(self, "discover", "-s", start)
        assert_recorded(self, out.getvalue(), "test_probe.Skips.test_skipped", "skipped 'not here'", "not run")
        assert_recorded(self, out.getvalue(), "test_probe.Skips.test_run")

    def test_a_failing_inner_run_s_output_stands_once_in_the_log(self):
        """A failing run's output is in the failure message alone, not printed as well."""
        with probe(FAILING) as start:
            result, log = log_of(lambda test: recorded_run_passes(test, "discover", "-s", start))
        self.assertEqual(len(result.failures), 1, log)
        self.assertEqual(log.count(DIAGNOSTIC), 1, log)


#: three cases, each to its outcome: one passes, one fails, and one a skip decorator skips
MIXED = '''
import unittest

class Mixed(unittest.TestCase):
    def test_passes(self):
        pass

    def test_fails(self):
        self.fail("no")

    @unittest.skip("not here")
    def test_skipped(self):
        pass
'''

#: a case that prints sys.path as its run gives it
PATH = '''
import json
import sys
import unittest

class Path(unittest.TestCase):
    def test_it(self):
        print(json.dumps(sys.path))
'''


class OutcomeRecordOptions(unittest.TestCase):
    """outcome_record.py's two options before the arguments of python -m unittest, with which parallel.py's --start
    runs one class: --top DIR puts DIR first on sys.path where it is not there yet, as `unittest discover -t DIR`
    puts its top-level directory, and --report FILE writes the run's counts, the JSON parallel.py reads."""

    def record(self, cwd, *args):
        """outcome_record.py, by its path, run with `args` in `cwd`: its completed process."""
        return subprocess.run([sys.executable, "-B", outcome_record.__file__, *args], cwd=cwd, capture_output=True,
                              text=True)

    def test_top_goes_first_on_sys_path_and_only_where_it_is_not_there(self):
        """Before the current directory, as under `python -m unittest discover -s DIR -t DIR`, which runs the same
        class with the same sys.path; a --top that is already on sys.path (here the current directory) is not put
        there twice."""
        with probe(PATH) as start, tempfile.TemporaryDirectory() as cwd:
            r = self.record(cwd, "--top", start, "test_probe.Path")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            path = json.loads(r.stdout)
            self.assertEqual([os.path.realpath(p) for p in path[:2]], [os.path.realpath(start), os.path.realpath(cwd)])
            stock = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", start, "-t", start,
                                    "-p", "test_probe.py"], cwd=cwd, capture_output=True, text=True)
            self.assertEqual(stock.returncode, 0, stock.stdout + stock.stderr)
            self.assertEqual(path, json.loads(stock.stdout))
            with open(os.path.join(cwd, "test_here.py"), "w", encoding="utf-8") as f:
                f.write(PATH)
            r = self.record(cwd, "--top", cwd, "test_here.Path")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            path = [os.path.realpath(p) for p in json.loads(r.stdout)]
            self.assertEqual(path.count(os.path.realpath(cwd)), 1, path)
            self.assertEqual(path[0], os.path.realpath(cwd))

    def test_report_holds_the_counts_parallel_reads_and_the_record_stays_on_stderr(self):
        """The report's three fields, as parallel.py's reader takes them (its --start class, through _spawn); the run's
        exit is unittest's, and its record of each case is on standard error, as without --report."""
        with probe(MIXED) as start, tempfile.TemporaryDirectory() as d:
            report = os.path.join(d, "report.json")
            r = self.record(d, "--top", start, "--report", report, "test_probe.Mixed")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            with open(report, encoding="utf-8") as f:
                got = json.load(f)
            self.assertEqual(got, {"tests": 3, "skipped": 1, "failed": ["test_probe.Mixed.test_fails"]})
            self.assertEqual(r.stdout, "")
            assert_recorded(self, r.stderr, "test_probe.Mixed.test_passes")
            assert_recorded(self, r.stderr, "test_probe.Mixed.test_fails", "FAIL")
            assert_recorded(self, r.stderr, "test_probe.Mixed.test_skipped", "skipped 'not here'", "not run")
            progress = io.StringIO()
            _seconds, output, errors, spawned = parallel._spawn(parallel.Unit(0, "test_probe.Mixed", 3, None),
                                                                parallel.Suite(start, start, None),
                                                                os.path.join(d, "test_probe.Mixed"), progress,
                                                                as_unittest=True)
            self.assertEqual((output, spawned), ("", got))
            assert_recorded(self, errors, "test_probe.Mixed.test_fails", "FAIL")
            self.assertRegex(progress.getvalue(), r"\AFAIL +[0-9.]+s  test_probe\.Mixed\n\Z")


@unittest.skipUnless(os.path.exists(PR_YML), "no .github/workflows/pr.yml beside tools/oft")
class PublishingStep(unittest.TestCase):
    """pr.yml's step for the publishing tools' tests, which run in the enroll_publish_tests job's legs with the
    enrolment tools' tests (Dispatch issue OSSV-737), run by bash as that job runs a step, leg by leg, from a head/ of
    its own whose tools/publish/tests holds probes and a weights file and whose tools/oft is this one."""
    NAME = "the enrolment and the publishing tools' tests, at this change, in one pool of processes"

    def run_in_head(self, run, legs):
        """`run`, run as the step's `run:` from that head/ once for each of `legs` (its LEG, as the matrix names the
        leg), `python` being this interpreter and PYTHONPATH head/tools, as the step's env has it: [its completed
        process, a leg each].  The weights file, at the path the step names, has one row, Skips', which says hosted."""
        with tempfile.TemporaryDirectory() as d:
            head = os.path.join(d, "head")
            tests = os.path.join(head, "tools", "publish", "tests")
            os.makedirs(tests)
            os.symlink(os.path.dirname(parallel.HERE), os.path.join(head, "tools", "oft"))
            for name, source in (("test_probe.py", SKIPS), ("test_passes.py", PASSING),
                                 ("class-times.tsv", "test_probe.Skips\t-\t1\thosted\n")):
                with open(os.path.join(tests, name), "w", encoding="utf-8") as f:
                    f.write(source)
            # `python` is setup-python's on the runner; here the interpreter running these tests
            os.mkdir(os.path.join(d, "bin"))
            with open(os.path.join(d, "bin", "python"), "w") as f:
                f.write('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
            os.chmod(os.path.join(d, "bin", "python"), 0o755)
            env = dict(os.environ, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"],
                       PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=os.path.join(head, "tools"))
            return [subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", run], cwd=head,
                                   env=dict(env, LEG=str(leg)), capture_output=True, text=True)
                    for leg in legs]

    def test_each_leg_records_a_skipped_case_as_not_run_and_each_other_case_with_its_seconds(self):
        """The step's command, in the matrix's first leg K/N and in its hosted leg, over a module with a case a skip
        decorator skips and one it runs, whose class's row says hosted, and a module of another class: the hosted leg
        runs the first class and the leg K/N the other, and parallel.py runs each class with outcome_record.Runner, so
        the skipped case is listed with its outcome and "not run", and each other case with its seconds, which
        unittest alone does not give, whichever leg runs it."""
        job = helpers.with_scripts(yamlio.load_file(PR_YML))["jobs"]["enroll_publish_tests"]
        [step] = [s for s in job["steps"] if s.get("name") == self.NAME]
        self.assertEqual(step["working-directory"], "head")
        matrix = job["strategy"]["matrix"]["leg"]
        self.assertIn(parallel.HOSTED, matrix)
        dealt, hosted = self.run_in_head(step["run"], (matrix[0], parallel.HOSTED))
        for leg in (dealt, hosted):
            self.assertEqual(leg.returncode, 0, leg.stdout + leg.stderr)
        assert_recorded(self, hosted.stdout, "test_probe.Skips.test_skipped", "skipped 'not here'", "not run")
        assert_recorded(self, hosted.stdout, "test_probe.Skips.test_run")
        for name in ("test_one", "test_two"):
            assert_recorded(self, dealt.stdout, "test_passes.Passes." + name)
        self.assertNotIn("test_passes.Passes.test_", hosted.stdout)
        self.assertNotIn("test_probe.Skips.test_", dealt.stdout)


if __name__ == "__main__":
    unittest.main()
