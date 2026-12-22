"""tools/budgetwit's tests, run by the tools' own test runner, so that pr.yml's tests job runs them.

tools/budgetwit is a package of the repository root (its tests import it as tools.budgetwit and run
`python -m tools.budgetwit`), so each of its test modules runs as its own unittest in a process of its own, from the
repository root; one class here per module, so that oft.tests.parallel runs them at once.  A class fails, with the
module's whole output, when any of its tests fails.  Layer 2 of its group census, and the tests that read a released
unit, are in dev/stream/budgetwit-layer2/ (its LAYER2.md), which only the internal repository has.  The
stream_outside_tests job runs that directory's layer-2 tests (dev/stream/tests/outside_tests.tsv, which its
test_outside_tests_listed.py holds to that) in every merge queue group, and a change under tools/budgetwit/ starts the
stream tools' jobs, slow and fast, on a pull request (BudgetwitStreamTools), and this job runs its released-unit tests,
test_released.py: BudgetwitReleased runs them where that file is, and skips, saying so, where it is not.  They read
released.RELEASED_UNITS at released.RELEASED_PIN, the census commit, and not at the change: in the leg of pr.yml's tests
job that runs them (parallel.py --holds says which), the job reads the pin from released.py and checks them out there
into a path of its own, which BudgetwitReleasedUnits holds to those two, and stream_outside_tests has no such checkout.

Each module runs under outcome_record.py, which records each test's id, outcome and seconds, or "not run"; a class
prints that output where the module passes, as its failure message holds it where the module fails.
"""
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest

from oft import yamlio
from oft.tests import test_fetch_check, test_keys, test_parallel
from oft.tests.helpers import REPO

BUDGETWIT = os.path.join(REPO, "tools", "budgetwit")
#: Layer 2 of the group census and the released-unit tests (internal: a release has no dev/stream/).
LAYER2 = os.path.join(REPO, "dev", "stream", "budgetwit-layer2")
RELEASED = os.path.join(LAYER2, "released.py")


def unittest_passes(test, *args):
    """Run `python -m unittest <args>` as test_parallel.recorded_run_passes does: in a process of its own, from the
    repository root, with each of its tests' id, outcome and seconds, or "not run", in the log either way.  Skip
    `test` where this tree has no tools/budgetwit."""
    if not os.path.isdir(BUDGETWIT):
        test.skipTest("this tree has no tools/budgetwit")
    test_parallel.recorded_run_passes(test, *args)


class _Module(object):
    """Run tools.budgetwit.<MODULE>'s tests."""
    MODULE = None

    def test_its_tests_pass(self):
        unittest_passes(self, "tools.budgetwit." + self.MODULE)


class BudgetwitGroups(_Module, unittest.TestCase):
    MODULE = "test_groups"


class BudgetwitCarriers(_Module, unittest.TestCase):
    MODULE = "test_carriers"


class BudgetwitRetarget(_Module, unittest.TestCase):
    MODULE = "test_retarget"


class BudgetwitImage(_Module, unittest.TestCase):
    MODULE = "test_image"


class BudgetwitLean(_Module, unittest.TestCase):
    MODULE = "lean.test_lean"


class BudgetwitUnits(_Module, unittest.TestCase):
    MODULE = "test_units"


class BudgetwitReleased(unittest.TestCase):
    """dev/stream/budgetwit-layer2/test_released.py, the generator's tests that read a released unit: they read it at
    released.RELEASED_PIN, from the checkout of the released units that only this job has (BudgetwitReleasedUnits), so
    they run here, and the stream_outside_tests job, which runs that directory's other tests, excludes them.  unittest
    discovers the file from the repository root, its directory first on the path, as it imports released.py beside it
    and puts the root on its path for tools.budgetwit itself."""
    MODULE = "test_released"

    def test_its_tests_pass(self):
        if not (os.path.isdir(LAYER2) and os.path.isfile(os.path.join(LAYER2, self.MODULE + ".py"))):
            self.skipTest("this tree has no dev/stream/budgetwit-layer2/test_released.py: the tests that read a "
                          "released unit run only in the internal repository, and a release carries no dev/stream/")
        unittest_passes(self, "discover", "-s", LAYER2, "-p", self.MODULE + ".py")


def module_names(directory):
    """The test modules under `directory`, as dotted names from it."""
    return {os.path.relpath(os.path.join(root, name), directory)[:-3].replace(os.sep, ".")
            for root, dirs, names in os.walk(directory) for name in names
            if name.startswith("test_") and name.endswith(".py")}


class BudgetwitModules(unittest.TestCase):
    @unittest.skipUnless(os.path.isdir(BUDGETWIT), "this tree has no tools/budgetwit")
    def test_each_test_module_of_tools_budgetwit_has_its_class_here(self):
        """A test module added under tools/budgetwit runs in pr.yml's tests job only through a class here."""
        here = {c.MODULE for c in globals().values() if isinstance(c, type) and issubclass(c, _Module) and c.MODULE}
        self.assertEqual(module_names(BUDGETWIT), here)


@unittest.skipUnless(test_fetch_check.HAVE_PR_YML and os.path.isdir(BUDGETWIT),
                     "no .github/workflows/pr.yml or no tools/budgetwit beside tools/oft")
# A skip of the class, not one raised in setUpClass: each test is then run as skipped, so a runner that counts the
# tests it ran against the tests it found (tools/oft/tests/parallel.py) sees all of them in a release's tree.
@unittest.skipUnless(os.path.isfile(RELEASED), "this tree has no dev/stream/budgetwit-layer2/released.py, which only "
                     "the internal repository has: no test here reads a released unit")
class BudgetwitReleasedUnits(unittest.TestCase):
    #: The condition of the step holds, which asks parallel.py whether this leg runs BudgetwitReleased (CLASS): only
    #: where released.py is.
    IF = "hashFiles('head/dev/stream/budgetwit-layer2/released.py') != ''"
    #: The condition of the two steps after it, which read the pin and check the released units out: only in that leg.
    HELD = "steps.holds.outputs.released == 'true'"
    CLASS = "oft.tests.test_budgetwit_tools." + BudgetwitReleased.__qualname__

    @classmethod
    def setUpClass(cls):
        """released.RELEASED_PIN and RELEASED_UNITS, read by released.py's path in a process of their own, so that this
        one never imports tools.budgetwit; and pr.yml's tests job's steps."""
        found = subprocess.run([sys.executable, "-B", "-c", "import importlib.util, sys\n"
                                "spec = importlib.util.spec_from_file_location('released', sys.argv[1])\n"
                                "released = importlib.util.module_from_spec(spec)\n"
                                "spec.loader.exec_module(released)\n"
                                "print(released.RELEASED_PIN, *released.RELEASED_UNITS)\n", RELEASED],
                               cwd=REPO, capture_output=True, text=True)
        if found.returncode != 0 or len(found.stdout.split()) < 2:
            raise AssertionError(found.stdout + found.stderr)
        cls.pin, *cls.released = found.stdout.split()
        with open(test_fetch_check.PR_YML, encoding="utf-8") as f:
            cls.text = f.read()
        cls.steps = yamlio.load(cls.text, where=test_fetch_check.PR_YML)["jobs"]["tests"]["steps"]

    def read_step(self):
        [step] = [step for step in self.steps if step.get("id") == "released_pin"]
        return step

    def holds_step(self):
        [step] = [step for step in self.steps if step.get("id") == "holds"]
        return step

    def test_the_tests_job_checks_the_released_units_out_at_the_pin_before_the_tests_run(self):
        """pr.yml's tests job asks in each leg whether the leg runs BudgetwitReleased (the step holds), then, in that
        leg alone, reads RELEASED_PIN from released.py (the step released_pin) and has one checkout into the path that
        the tools' tests read as BUDGETWIT_RELEASED_ROOT: at that pin, sparse to RELEASED_UNITS, with no credential
        left behind, before the tools' tests run, and all three only where released.py is.  The read step gives the
        steps after it BUDGETWIT_RELEASED_ROOT through GITHUB_ENV, so that no step's env: names it, and needs no env: of
        its own.  pr.yml names no commit: the pin is a commit of this repository's own, and pr.yml ships."""
        runs = [i for i, step in enumerate(self.steps)
                if step.get("run", "").startswith("python -m oft.tests.parallel ")]
        self.assertEqual(len(runs), 1, "one step runs the tools' tests")
        self.assertNotIn("BUDGETWIT_RELEASED_ROOT", self.steps[runs[0]].get("env") or {})
        released = [i for i, step in enumerate(self.steps) if (step.get("with") or {}).get("path") == "released"]
        self.assertEqual(len(released), 1, "one checkout into released")
        step = self.steps[released[0]]
        holds = self.steps.index(self.holds_step())
        read = self.steps.index(self.read_step())
        self.assertLess(holds, read)
        self.assertLess(read, released[0])
        self.assertLess(released[0], runs[0])
        self.assertEqual((self.steps[holds]["if"], self.steps[read]["if"], step["if"]), (self.IF, self.HELD, self.HELD))
        self.assertNotIn("env", self.steps[read])
        self.assertTrue(step["uses"].startswith("actions/checkout@"), step["uses"])
        self.assertEqual({key: value for key, value in step["with"].items() if key != "sparse-checkout"},
                         {"ref": "${{ steps.released_pin.outputs.pin }}", "path": "released",
                          "persist-credentials": False, "filter": "blob:none", "sparse-checkout-cone-mode": False})
        self.assertEqual(step["with"]["sparse-checkout"].split(), ["/projects/%s/" % unit for unit in self.released])
        self.assertNotIn(self.pin[:7], self.text)

    @staticmethod
    def run_with_python(run, said="true", status=0):
        """(the exit status, what it wrote to GITHUB_OUTPUT, the arguments python was given) of a step's `run`, run by
        bash as the job runs it (bash --noprofile --norc -eo pipefail) with LEG 1 of LEGS 3 and a stand-in python that
        prints `said` and exits with `status`."""
        with tempfile.TemporaryDirectory() as d:
            bin_dir, args, out = os.path.join(d, "bin"), os.path.join(d, "args"), os.path.join(d, "output")
            os.mkdir(bin_dir)
            with open(os.path.join(bin_dir, "python"), "w") as f:
                f.write('#!/bin/sh\necho "$*" > %s\necho %s\nexit %d\n' % (shlex.quote(args), said, status))
            os.chmod(os.path.join(bin_dir, "python"), 0o755)
            open(out, "w").close()
            done = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", run], cwd=d,
                                  env=dict(os.environ, PATH=bin_dir + os.pathsep + os.environ["PATH"], LEG="1",
                                           LEGS="3", GITHUB_OUTPUT=out), capture_output=True, text=True)
            with open(out, encoding="utf-8") as f, open(args, encoding="utf-8") as g:
                return done.returncode, f.read(), g.read()

    def test_the_holds_step_asks_parallel_py_whether_the_leg_of_the_pool_runs_the_released_unit_tests(self):
        """The step holds runs, from the pool step's working directory and with its LEG and LEGS, the pool step's own
        command with `--holds <BudgetwitReleased>` after it, and writes the answer, `released=true` or
        `released=false`, to GITHUB_OUTPUT for the two steps after it; a failed ask fails the step, and so the leg, and
        writes nothing."""
        holds = self.holds_step()
        pool = next(step for step in self.steps if step.get("run", "").startswith("python -m oft.tests.parallel "))
        self.assertEqual((holds["working-directory"], holds["env"]["LEG"], holds["env"]["LEGS"]),
                         (pool["working-directory"], pool["env"]["LEG"], pool["env"]["LEGS"]))
        _, _, asked = self.run_with_python(pool["run"])
        for said in ("true", "false"):
            with self.subTest(said=said):
                self.assertEqual(self.run_with_python(holds["run"], said),
                                 (0, "released=%s\n" % said, asked.rstrip("\n") + " --holds %s\n" % self.CLASS))
        status, output, _ = self.run_with_python(holds["run"], "true", status=1)
        self.assertNotEqual(status, 0)
        self.assertEqual(output, "")

    def run_read_step(self, text):
        """(the exit status, stderr, what it wrote to GITHUB_OUTPUT, what it wrote to GITHUB_ENV, the workspace) of the
        step released_pin, run by bash as the job runs it, in a workspace whose head/dev/stream/budgetwit-layer2/
        released.py holds `text` (bytes)."""
        with tempfile.TemporaryDirectory() as d:
            workspace = os.path.join(d, "workspace")
            os.makedirs(os.path.join(workspace, "head", "dev", "stream", "budgetwit-layer2"))
            with open(os.path.join(workspace, "head", "dev", "stream", "budgetwit-layer2", "released.py"), "wb") as f:
                f.write(text)
            out, env = os.path.join(d, "output"), os.path.join(d, "env")
            for path in (out, env):
                open(path, "w").close()
            done = subprocess.run([shutil.which("bash"), "-e", "-c", self.read_step()["run"]], cwd=workspace,
                                  env=dict(os.environ, GITHUB_OUTPUT=out, GITHUB_ENV=env, GITHUB_WORKSPACE=workspace),
                                  capture_output=True, text=True)
            with open(out, encoding="utf-8") as f, open(env, encoding="utf-8") as g:
                return done.returncode, done.stderr, f.read(), g.read(), workspace

    def test_the_read_step_writes_released_py_s_pin_and_the_released_root(self):
        """The step released_pin, run over released.py as it is, writes `pin=<RELEASED_PIN>` to GITHUB_OUTPUT and
        `BUDGETWIT_RELEASED_ROOT=<workspace>/released` (the checkout's path) to GITHUB_ENV; over a file that holds no one
        line `RELEASED_PIN = "<40 hex digits>"`, as ruff format writes the assignment (none, another form, a second
        assignment), it fails, naming the file, and writes nothing to either."""
        with open(RELEASED, "rb") as f:
            text = f.read()
        status, stderr, output, env, workspace = self.run_read_step(text)
        self.assertEqual((status, stderr, output, env),
                         (0, "", "pin=%s\n" % self.pin, "BUDGETWIT_RELEASED_ROOT=%s/released\n" % workspace))
        line = ('RELEASED_PIN = "%s"\n' % self.pin).encode()
        self.assertIn(line, text)
        for what, bad in (("no pin", text.replace(line, b"")),
                          ("single quotes", text.replace(line, line.replace(b'"', b"'"))),
                          ("a short commit", text.replace(line, line.replace(self.pin.encode(), self.pin[:12].encode()))),
                          ("an upper-case digit", text.replace(line, line.replace(self.pin.encode(),
                                                                                  self.pin.upper().encode()))),
                          ("a second assignment", text + b"RELEASED_PIN = RELEASED_PIN.lower()\n"),
                          ("the line twice", text + line)):
            with self.subTest(what):
                status, stderr, output, env, _ = self.run_read_step(bad)
                self.assertNotEqual(status, 0, stderr)
                self.assertIn("head/dev/stream/budgetwit-layer2/released.py holds no one line RELEASED_PIN", stderr)
                self.assertEqual((output, env), ("", ""))

    def test_that_checkout_holds_every_file_of_each_released_unit_and_nothing_else(self):
        """The released checkout's patterns, applied by git as actions/checkout applies them (non-cone), check out every
        file of each released unit, subdirectories included, and no other unit's file nor any other file."""
        step = next(step for step in self.steps if (step.get("with") or {}).get("path") == "released")
        patterns = step["with"]["sparse-checkout"].split()
        want = sorted("projects/%s/%s" % (unit, name) for unit in self.released
                      for name in ("Images.v", "harness.yaml", "proofs/lib/A.v", "proofs/lib/Sub/B.v"))
        files = want + ["projects/zlib/other_harness/proofs/lib/A.v", "tools/t.py"]
        with tempfile.TemporaryDirectory() as d:
            source = os.path.join(d, "source")
            for path in files:
                os.makedirs(os.path.dirname(os.path.join(source, path)), exist_ok=True)
                with open(os.path.join(source, path), "w") as f:
                    f.write("x\n")
            git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "init.defaultBranch=main"]
            for argv in (["init", "-q"], ["add", "-A"], ["commit", "-qm", "t"]):
                subprocess.run(git + argv, cwd=source, check=True, capture_output=True)
            out = os.path.join(d, "out")
            subprocess.run(git + ["clone", "-q", "--no-checkout", "file://" + source, out], check=True,
                           capture_output=True)
            subprocess.run(git + ["sparse-checkout", "set", "--no-cone"] + patterns, cwd=out, check=True,
                           capture_output=True)
            subprocess.run(git + ["checkout", "-q"], cwd=out, check=True, capture_output=True)
            got = sorted(os.path.relpath(os.path.join(root, name), out).replace(os.sep, "/")
                         for root, dirs, names in os.walk(out) if ".git" not in root.split(os.sep) for name in names)
            self.assertEqual(got, want)

    def test_a_change_to_released_py_or_to_test_released_py_alone_runs_the_tests_job(self):
        """pr.yml's reach step, run as test_fetch_check.ReachStep runs it, runs this job for a change to released.py
        alone, whose pin its checkout reads, and for one to test_released.py alone, which only this job runs
        (BudgetwitReleased), on a pull request of this repository and in a merge queue group: no path rule decides the
        tools' tests, which start in every run but a draft's (Dispatch issue OSSV-1029).  So does a change to
        layer2.py, whose tests the stream_outside_tests job runs."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            release = f.read()
        reach = test_fetch_check.ReachStep().pr_reach_step
        for name in ("released.py", "test_released.py", "layer2.py"):
            for event in ("merge_group", "pull_request"):
                with self.subTest(name, event=event):
                    rc, output, got = reach(release, release, ["dev/stream/budgetwit-layer2/" + name], event=event)
                    self.assertEqual(rc, 0, output)
                    self.assertEqual(got.get("tests"), "true", output)


@unittest.skipUnless(shutil.which("jq"), "jq is not installed")
class BudgetwitStreamTools(unittest.TestCase):
    def test_a_change_under_tools_budgetwit_alone_runs_the_stream_tools_job(self):
        """pr.yml's plan job, run for a push as test_keys.Plan runs it (`cluster_answer`), runs the stream_tools job for a
        change to a file of tools/budgetwit/ alone: dev/stream/budgetwit-layer2/layer2.py imports tools/budgetwit, and
        the stream tools' jobs run layer 2's tests (dev/stream/tests/outside_tests.tsv).  The list of changed rows it
        hands that job then holds none, as for a change to a file of tools/publish/ that the stream tools' tests read.
        Such a push starts every slow job (the reach step's fast filter); on a pull request of this repository the
        change starts the stream tools' jobs, slow and fast, by stream_tools' rule (Dispatch issue OSSV-1029, R3;
        test_workflow_verdicts.FastFilterRouteTest)."""
        plan = test_keys.Plan()
        _, _, got, output = plan.cluster_answer("push", {"tools/budgetwit/groups.py": "# changed\n"})
        self.assertEqual(got, "true", output)
        self.assertEqual(plan.stream_changed, "", output)


if __name__ == "__main__":
    unittest.main()
