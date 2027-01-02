"""tools/oft/tests/parallel.py, the runner pr.yml's test jobs use: it never reports green while it ran less than
`unittest discover` would have, in each of the folders it takes.  With --weights it runs the heaviest classes in parts
and the other classes of a module in groups, and with --leg one leg's share of those, and the legs together run each
test exactly once.  And the record its classes give, as the inner runs of the callers of recorded_run_passes give it:
each case's id, outcome and seconds, or "not run" for a case a skip decorator skips."""
import io
import os
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest import mock

from oft.tests import helpers, outcome_record, parallel

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
# A pool over this tree discovers the classes of tools/oft/tests, importing each module there
TEST_DATA = (
    "/buck2/python/git_objects.py",
)
TEST_FOLDERS = (
    ".",
    "/tools/oft/ci",
    "/tools/oft/schemas",
    "/tools/oft/templates",
)
TEST_PATTERNS = ("/tools/oft/*", "test_*.py")
TEST_EXISTS = ("/tools/budgetwit",)
TEST_NAMED = (
    "/.github",
    "/buck2",
    "/dev",
    "/tests",
    "/tools",
)

PASSING = '''
import unittest

class Passes(unittest.TestCase):
    def test_one(self):
        pass

    def test_two(self):
        pass
'''

#: a case that fails with a message its own line does not hold, so that the message stands once in the run's output
FAILING = '''
import unittest

class Fails(unittest.TestCase):
    def test_it(self):
        self.fail("the probe's own " + "diagnostic")
'''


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


class Folders(Probe):
    """Each kind of folder, run as its own `unittest discover` runs it."""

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


class Legs(DealtOnce, Probe):
    """--leg K/N: each leg deals the classes it discovers to the N legs by weight, the same deal in every leg, and
    runs its own share, so that the legs together run each class exactly once; but the classes whose rows say hosted,
    which --leg hosted alone runs."""

    # A, then B, C and E (no row: the median of the rows, 3) by name, then D: A to leg 0 (a tie), B and C to leg 1,
    # E to leg 0, D to leg 1.  Were E to weigh 1, as with no weights, or a tie to go to the higher leg, the legs would
    # differ.
    WEIGHTS = {"test_a.A": 5.0, "test_b.B": 3.0, "test_c.C": 3.0, "test_d.D": 2.0}
    UNITS = [unit(n) for n in ("test_a.A", "test_b.B", "test_c.C", "test_d.D", "test_e.E")]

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


if __name__ == "__main__":
    unittest.main()
