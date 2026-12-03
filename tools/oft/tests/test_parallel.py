"""tools/oft/tests/parallel.py, the runner pr.yml's tests job uses: it never reports green while it ran less than
`unittest discover` would have.  And the record its classes give, as the publishing tools' tests in that job and the
inner runs of test_enroll_tools.py and test_budgetwit_tools.py give it: each case's id, outcome and seconds, or "not
run" for a case a skip decorator skips."""
import contextlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest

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

#: a case that prints where its run imports from (sys.path), and each module of an oft package the run imported
IMPORTS = '''
import json
import sys
import unittest

class Imports(unittest.TestCase):
    def test_it(self):
        print(json.dumps([sys.path, sorted(m for m in sys.modules if m.split(".")[0] == "oft")]))
'''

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


def recorded_run_passes(test, *args):
    """Run `python -m unittest <args>` from the repository root in a process of its own, as outcome_record.py records
    it: each of its tests' id, outcome and seconds, or "not run".  Fail `test` unless it passes, with that whole
    output in the failure message; print it where it passes, so that the log holds it once either way."""
    run = subprocess.run([sys.executable, "-B", outcome_record.__file__, *args], cwd=helpers.REPO,
                         capture_output=True, text=True)
    output = run.stdout + run.stderr
    test.assertEqual(run.returncode, 0, output)
    # not assertIn, whose message repeats the whole stderr: a failing run's output is to stand once in the log
    test.assertTrue("\nOK" in run.stderr, output)
    print("\n" + output, end="", flush=True)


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


class Runner(unittest.TestCase):
    def run_over(self, modules, jobs=2, progress=None):
        """parallel.run over a package of its own holding modules ({file name: source}): (its exit, its output).  The
        line it writes as each class ends goes to progress, when it is given."""
        with tempfile.TemporaryDirectory() as top:
            pkg = os.path.join(top, "parallel_probe")
            os.mkdir(pkg)
            open(os.path.join(pkg, "__init__.py"), "w").close()
            for name, source in modules.items():
                with open(os.path.join(pkg, name), "w", encoding="utf-8") as f:
                    f.write(textwrap.dedent(source))
            out = io.StringIO()
            try:
                status = parallel.run(jobs=jobs, out=out, progress=io.StringIO() if progress is None else progress,
                                      start=pkg, top=top)
            finally:
                # discovery imports the probe package into this process; the next test's package has the same name
                # in another directory, which unittest refuses as "incorrectly imported"
                for m in [m for m in sys.modules if m == "parallel_probe" or m.startswith("parallel_probe.")]:
                    del sys.modules[m]
            return status, out.getvalue()

    def test_every_class_passing_passes_with_discovery_s_count(self):
        """The count `unittest discover` would report, and each case of the class with its id, its outcome and its
        seconds, not its class's time alone: what a comparison of two runs reads case by case."""
        status, out = self.run_over({"test_a.py": PASSING})
        self.assertEqual(status, 0, out)
        self.assertIn("ran 2 test(s) in 1 class(es)", out)
        for name in ("test_one", "test_two"):
            assert_recorded(self, out, "parallel_probe.test_a.Passes." + name)

    def test_no_test_class_fails(self):
        """`unittest discover` exits 5 when no test ran; the runner fails too."""
        status, out = self.run_over({})
        self.assertEqual(status, 1, out)
        self.assertIn("no test class found", out)

    def test_a_failing_test_fails_and_is_named(self):
        status, out = self.run_over({"test_a.py": PASSING, "test_b.py": FAILS})
        self.assertEqual(status, 1, out)
        self.assertIn("parallel_probe.test_b.Fails.test_it", out)

    def test_a_module_that_cannot_be_imported_fails(self):
        status, out = self.run_over({"test_a.py": PASSING, "test_b.py": "import no_such_module_anywhere\n"})
        self.assertEqual(status, 1, out)
        self.assertIn("parallel_probe.test_b", out)

    def test_a_process_that_ends_with_status_0_and_no_report_fails(self):
        """A test that calls os._exit(0) ends its process with status 0 and no report: a failure, not a pass."""
        status, out = self.run_over({"test_a.py": PASSING, "test_b.py": '''
            import os
            import unittest

            class Leaves(unittest.TestCase):
                def test_it(self):
                    os._exit(0)
            '''})
        self.assertEqual(status, 1, out)
        self.assertIn("parallel_probe.test_b.Leaves (its process exited 0 and wrote no report", out)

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
        status, out = self.runner({"test_a.py": USES_SUPPORT, "test_b.py": "import no_such_module_anywhere\n"},
                                  "--start", "suite")
        self.assertEqual(status, 1, out)
        self.assertIn("FAILED (1):\n    unittest.loader._FailedTest.test_b\n", out)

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


class RecordedRun(unittest.TestCase):
    """recorded_run_passes, the inner run of test_enroll_tools.py and test_budgetwit_tools.py: what
    outcome_record.py records of a suite run in a process of its own, and where that record stands in the log."""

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
            name, _seconds, output, errors, spawned = parallel._spawn("test_probe.Mixed", 3, d, progress, start,
                                                                       as_unittest=True)
            self.assertEqual((name, output, spawned), ("test_probe.Mixed", "", got))
            assert_recorded(self, errors, "test_probe.Mixed.test_fails", "FAIL")
            self.assertRegex(progress.getvalue(), r"\AFAIL +[0-9.]+s  test_probe\.Mixed\n\Z")


@unittest.skipUnless(os.path.exists(PR_YML), "no .github/workflows/pr.yml beside tools/oft")
class PublishingStep(unittest.TestCase):
    """pr.yml's tests job's step for the publishing tools' tests, run by bash as the job runs a step, from a head/ of
    its own whose tools/publish/tests holds probes and whose tools/oft is this one."""
    NAME = "the publishing tools' own tests, at this change, one process per test class"

    def run_in_head(self, *runs, pythonpath=None):
        """Each of `runs`, in turn, run as a step's `run:` from that head/, `python` being this interpreter, with
        PYTHONPATH `pythonpath` where it is given, each ${{ github.workspace }} in it the directory that holds head/:
        [its completed process]."""
        with tempfile.TemporaryDirectory() as d:
            head = os.path.join(d, "head")
            tests = os.path.join(head, "tools", "publish", "tests")
            os.makedirs(tests)
            os.symlink(os.path.dirname(parallel.HERE), os.path.join(head, "tools", "oft"))
            for name, source in (("test_probe.py", SKIPS), ("test_imports.py", IMPORTS)):
                with open(os.path.join(tests, name), "w", encoding="utf-8") as f:
                    f.write(source)
            # `python` is setup-python's on the runner; here the interpreter running these tests
            os.mkdir(os.path.join(d, "bin"))
            with open(os.path.join(d, "bin", "python"), "w") as f:
                f.write('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
            os.chmod(os.path.join(d, "bin", "python"), 0o755)
            env = dict(os.environ, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"],
                       PYTHONDONTWRITEBYTECODE="1")
            if pythonpath is not None:
                env["PYTHONPATH"] = pythonpath.replace("${{ github.workspace }}", d)
            return [subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", run], cwd=head, env=env,
                                   capture_output=True, text=True) for run in runs]

    def test_it_records_a_skipped_case_as_not_run_and_imports_as_python_m_unittest(self):
        """The step's command over a case a skip decorator skips and one it runs: the skipped one with its outcome and
        "not run", the other with its seconds, which unittest alone does not give.  Its tests import as under
        `python -m unittest`, the step's command before: the same sys.path, and no oft imported before them, for they
        choose their oft themselves (OSSV_REVIEWED_OFTS, the base's tools)."""
        [step] = [s for s in helpers.with_scripts(yamlio.load_file(PR_YML))["jobs"]["publish_tests"]["steps"]
                  if s.get("name") == self.NAME]
        self.assertEqual(step["working-directory"], "head")
        # the step's own PYTHONPATH, which holds the runner's module oft, for both commands
        stepped, stock = self.run_in_head(step["run"], "python -m unittest discover -s tools/publish/tests",
                                          pythonpath=step["env"]["PYTHONPATH"])
        self.assertEqual(stepped.returncode, 0, stepped.stdout + stepped.stderr)
        assert_recorded(self, stepped.stderr, "test_probe.Skips.test_skipped", "skipped 'not here'", "not run")
        assert_recorded(self, stepped.stderr, "test_probe.Skips.test_run")
        self.assertEqual(stock.returncode, 0, stock.stdout + stock.stderr)
        path, oft = json.loads(stepped.stdout)
        self.assertEqual([path, oft], json.loads(stock.stdout))
        self.assertEqual(oft, [])


if __name__ == "__main__":
    unittest.main()
