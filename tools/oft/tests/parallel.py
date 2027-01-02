"""The tools' tests across processes: one process per test class (with --weights, one per part of a heavy class and
one per group of a module's classes).

    cd tools && python3 -B -m oft.tests.parallel [--jobs N] [--leg K/N|hosted [--holds CLASS...]] [--weights FILE]
        [--cap S] [FOLDER ...]
    PYTHONPATH=tools python3 -m oft.tests.parallel --start DIR [--top DIR] [--jobs N]

Each FOLDER is a folder of tests, run as its own `unittest discover` runs it.
oft/tests holds the tools' own tests: a package, discovered from tools/ and run
there (`python3 -B -m unittest discover -s oft/tests -t .` from tools/).
enroll/tests and publish/tests, under tools/ too, hold the tests of the
enrollment scripts and of the publishing tools, and buck2/internal/ci/tests,
buck2/internal/proxy/tests, buck2/rules/rocq/tests and buck2/gen/tests, named
from the repository root, those of the Buck2 CI, of its token route to the
build service, of the Buck2 Rocq rules and of the generator of the Buck2 build
files: no packages, so each folder is its own top, run from the repository root
(`python3 -B -m unittest discover -s tools/enroll/tests` from there).  A FOLDER
that this tree does not have is an error, not a pass: the public repository has
neither enroll/tests nor publish/tests nor a folder of buck2/internal/, so
nothing should ask to run them there.  The command line refuses enroll/tests
and publish/tests in a tree without them: a usage error, exit 2.  With no
FOLDER the run takes oft/tests, each of buck2/internal/ci/tests, buck2/internal/proxy/tests and
buck2/rules/rocq/tests where this tree holds it, and buck2/gen/tests only where
this tree holds it and buck2/internal/ci/tests too: pr.yml's tests job names no
FOLDER, so that its pool runs all five here, and the public repository's tests
job, whose tree has no buck2/internal/, runs without the two folders there,
where an error would fail its required check, and without buck2/gen/tests,
whose test_projects reads the marked blocks of this tree's build files, which a
release's cut takes out.  A missing oft/tests still fails such a run, as a
missing FOLDER named on the command line fails its run.

`python3 -B -m unittest ...` runs the same tests in one process and is what to
use for one class or one test.  This runner is for CI, where the serial run
sits on the critical path of every push: it runs each test class discovery
finds in a process of its own (with weights, below, a heavy one in parts and
the other classes of a module together), the classes with the most tests first,
prints every class's output whole in one order (folder by folder as named, the
class names sorted in each) whatever order the processes finish in, and exits
1 naming every test that failed.  A class whose process writes no report -- it
was killed, or `unittest` could not import its module -- is itself named as a
failure, so nothing is lost without the step failing; a module that `unittest`
could not import is named with its file, from the repository root.  A class
whose setUpClass raises SkipTest, or a module whose setUpModule does, passes as
it does under `unittest discover`: each of its tests counts as skipped.  A
process that runs fewer tests than discovery found for any other reason fails.

A test file that LEFT_OUT_FILES names, from the repository root, is collected by
no run: discovery leaves its classes out, and a line names the file.  A test
class that LEFT_OUT_CLASSES names, by its file from the repository root and its
name, is collected by no run either: a line names the class with the list's
reason.  test_rocq_dep's RealRocqDep is one: it runs the checker image's own
rocq dep, which pr.yml's tests job has not.

With --weights FILE each class weighs its seconds pooled in that file: a
`<class><TAB><seconds alone><TAB><seconds pooled>` line each, or that and
`<TAB>whole` or `<TAB>hosted` (below); a line that starts with `#` is a
comment.  The seconds pooled are the class's in the pool of its job, measured
at that job's number of processes on its runner, and a run deals, splits,
groups and starts the
classes by them alone.  The seconds alone are its run alone in one process,
or `-` where no such run has measured them; no run
reads them.  A class the file does not name weighs the median of its
rows' seconds pooled, as tools/oft/proof-times.tsv counts a unit it does not
list; with no such file, or no row in it, every class weighs the same.  A run
with weights starts its classes the heaviest first (of one weight, the most
tests first, then by name), so that its longest process does not start last;
with none it starts them as above.  A file that has a line that is no row
fails the run, naming the line; so does a row of one column of seconds, the
form before the seconds alone.

With --leg K/N the run is leg K (from 0) of N: it discovers the classes of its
folders as above, deals them to the N legs by weight, and runs leg K's as it
runs a whole pool.  The heaviest goes first, each to the leg whose share weighs
least so far (the lower leg on a tie), and those of one weight go by name, so
that every leg deals the same and the legs together run each class exactly
once.  A leg says what it holds on its first line.  A leg that holds no class
fails, as a folder with none does.  pr.yml's tests and enroll_publish_tests
jobs run their pools in legs (tools/oft/README.md, "tests" and
"enroll_publish_tests").

A row's fourth field `hosted` leaves its class to a leg of its own, `--leg
hosted`, which runs the classes of the hosted rows and no other; every --leg
K/N deals every other class, says on its second line which classes it leaves
to the hosted leg, and holds none of them, so that the N legs and the hosted
leg together run each class exactly once.  The hosted leg splits, groups and
starts its classes as any leg does, by the same rules, but only among
themselves (a group holds hosted classes alone, and a leg K/N's groups none),
and a leg that holds none fails there too.  A module that unittest could not
import, where a hosted row names a class of it, stands for its classes in the
hosted leg.  A hosted row that names a class discovery does not find fails
every leg, the hosted one and each K/N, before it runs a test, naming the
class, as --holds fails for a CLASS it does not find: else a hosted class that
was renamed would run in a leg K/N, which cannot run it, and the hosted leg
would not.  A run without --leg runs the hosted classes with the rest.
pr.yml's enroll_publish_tests job runs its K/N legs on the self-hosted runner
pool, whose pods have no docker and no sudo and keep /tmp on another
filesystem than the checkout, and its hosted leg on a GitHub-hosted runner,
for the classes that need one of those (tools/oft/README.md,
"enroll_publish_tests", THE HOSTED LEG).

With --holds CLASS as well, the run runs no test: it deals as leg K does, says
on stderr what the leg holds, and prints `true` where the leg runs the test
class CLASS (whole, in parts or in a group), else `false`; with several
classes, `true` where it runs one of them.  A CLASS that
discovery does not find is an error, exit 1; where CLASS's module could not be
imported, its line names that module and its file, and unittest's error of the
import follows, its traceback with it.  pr.yml's tests job asks so, so
that only the leg that runs tools/budgetwit's released-unit tests checks out
the released units they read.

A run cannot end before its longest process, so a run with weights, a leg or a
whole pool, runs a class that weighs more than its cap in parts:
ceil(weight / cap) of them, and never more than the class has tests.  The cap
is CAP, 100 s, or S with --cap S, a number of seconds over 0; but the hosted
leg's is HOSTED_CAP, whatever --cap says, so that the leg runs each of its
classes whole: its classes start real containers, and a container class
failed where a class of the leg ran in parts beside it.  In scratch run
48469133571 (Dispatch issue OSSV-1029) the hosted leg, then on the standard
runner's 2 CPUs, at a cap of 60 s ran
test_gate_job_publicci_mounts.ChainsInRealContainers in 2 parts side by side,
and one of its timing-bound tests failed, where at 120 s its module's two
container classes ran in one group and passed; in job 156290727946, on the
hosted 4-core runner at a cap of 120 s, ChainsInRealContainers failed its test
of a 5 s step limit while SharedMountsReadOnly ran in 2 parts beside it.  A
split class's test names, sorted, go round the parts: part i (from 0) holds
each name whose index
is i modulo the number of parts.  Each part weighs the class's weight over the
number of parts and is dealt and started as a class of its own, the parts of
one class by their index.  Each runs in a process of its own that loads only
its tests, by their ids, so the module's setUpModule and tearDownModule and the
class's setUpClass and tearDownClass run in each part's process, and each test
gets from them what it got in the class's one process.  What it does not see is
what the tests of the other parts wrote: a class whose tests read what another
of its tests writes must not be split, and the fourth field `whole` of its row
keeps it in one process, whatever it weighs.  A module unittest could not
import is never split.  A line before the classes (in a leg, after its first)
names every class split, with its number of parts, and every class over the
cap kept whole, with why, each line naming the cap.  A part's header and
progress line name it `<class> (part p of n)`, p counted from 1; its count of
the tests discovery found is its own; and the closing line counts a class
once, however many of its parts the run ran.  With no weights file or no row
over the cap, no class is split.  pr.yml's tests job deals its legs by
tools/oft/tests/class-times.tsv at 100 s, and its enroll_publish_tests job
its legs K/N by tools/publish/tests/class-times.tsv at --cap 60
(tools/oft/README.md, "tests" and "enroll_publish_tests").

Each process pays Python's start, the imports and its module's setUpModule.
So a run with weights, a leg or a whole pool, puts the classes of a module of
one folder in groups, each group the cap or less by the weights.  One process
runs a group, so the module's import and setUpModule run once a group, not
once a class.  OSSV-276's architect chose this layout (tools/oft/README.md,
"tests", GROUPS).  A module unittest could not import, a class whose row says
`whole`, a part of a class and a class that weighs more than the cap and is
kept whole are never in a group.
A module with only one class that can be in a group has no group: that class
runs alone.  Where a module's such classes weigh more than the cap together,
they form more than one group, filled in the order of the classes' names (and one
class left alone is no group).  A group weighs the sum of its classes' weights
and is dealt and started as a class of its own.  Its process loads its tests
by their ids, as a part's does, so its module's setUpModule and
tearDownModule run once in it, and each class's setUpClass and
tearDownClass once.  A class whose tests need a process of their own -- they
read what another class of the module left in the process, or must not share
one -- has the `whole` row, which keeps it out of a group too.  A line before
the classes (after those of the parts) names each group's module, with its
number of classes and their weight.  A group's header and progress line name
it `<module> (a group of n classes: <class>, ...)`; each of its tests still
prints its own line with its outcome, a failed one is named by its id, and a
group whose process writes no report, or runs fewer tests than discovery
found, is named as a failure, as a class is.  The closing line counts each
class of a group.
With no weights file or no row, no class is in a group.

Each process it starts writes Python's bytecode as this one does.  Under -B
or PYTHONDONTWRITEBYTECODE it writes none (the processes get -B, and inherit
the variable), so that no .pyc lands beside a test: oft lint reports a
derived file in a tree that is no git checkout.  pr.yml's test jobs run it
without either, with PYTHONPYCACHEPREFIX naming a folder under the runner's
temp folder, which the processes inherit: each then reuses the modules
another one compiled there, out of the tree, where under -B every process
compiled oft again (tools/oft/README.md, "Python's bytecode").

`--start DIR` runs the tests under DIR in place of the FOLDERs' tests,
as `python3 -m unittest discover -s DIR` does: the top-level directory is DIR,
or the `--top` directory.  A relative DIR is read from the current directory.
Each process starts in the current directory and runs its class as
outcome_record.py, run by its path, runs it, so that its tests import as under
that command: sys.path the top-level directory, the current directory, then
the caller's PYTHONPATH, and no module of oft imported before them (the
publishing tools' tests choose their oft themselves).  The tests' own output
goes to standard output, and unittest's and this runner's to standard error,
as under that command.  The classes with the most tests start first, so that a
long class does not start last and make the run longer.

A class's output is outcome_record.py's record: each of its tests' id, outcome
and seconds (unittest's `-v --durations 0`, Python 3.12 or later), and "not
run" in place of the seconds of a case a skip decorator skipped, which unittest
never times.

Where GITHUB_STEP_SUMMARY names a file, a run of FOLDERs with a failure
appends each failed test's id to it, with the command that runs that test
alone from the top of a checkout; a failure that has no id is named by its
class or its module's file, with the command that runs only that, and a
folder that could not be discovered by the folder.  The pool writes there as
each process starts and ends, and names as if it had failed each class whose
process runs, so that a run which is killed leaves those names; a run that
reaches its end takes them out.  This process takes the variable out of its
environment first: a test that starts a planted failing run hands it its own
environment, and the job's summary would name a test that did not fail.

The standard library only: the jobs of pr.yml that run it (tests and
enroll_publish_tests) install tools/oft/requirements.txt
and nothing else.
"""
import argparse
import collections
import concurrent.futures
import json
import math
import os
import re
import shlex
import subprocess
import sys
import tempfile
import threading
import time
import unittest

from oft.tests import outcome_record

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(os.path.dirname(HERE))          # tools/oft/tests -> tools
REPO = os.path.dirname(TOOLS)
# the id unittest gives a module it could not import: the module stands for itself, as its own "class"
FAILED_IMPORT = "unittest.loader._FailedTest."

# A folder of tests as `unittest discover` runs it, over its default pattern: from start, with top first on sys.path,
# in the working directory cwd (None: this process's).
Suite = collections.namedtuple("Suite", "start top cwd")
ENROLL_TESTS = os.path.join(TOOLS, "enroll", "tests")
PUBLISH_TESTS = os.path.join(TOOLS, "publish", "tests")
BUCK2_CI_TESTS = os.path.join(REPO, "buck2", "internal", "ci", "tests")
BUCK2_PROXY_TESTS = os.path.join(REPO, "buck2", "internal", "proxy", "tests")
BUCK2_ROCQ_TESTS = os.path.join(REPO, "buck2", "rules", "rocq", "tests")
BUCK2_GEN_TESTS = os.path.join(REPO, "buck2", "gen", "tests")
# Test files, from the repository root, of which no run collects a class (discovered).
LEFT_OUT_FILES = frozenset()
# Test classes, each by its file from the repository root and its name there, of which no run collects a test
# (discovered), each with why.
LEFT_OUT_CLASSES = {
    ("buck2/rules/rocq/tests/test_rocq_dep.py", "RealRocqDep"):
        "it runs the checker image's own rocq dep (Rocq 9.2), which pr.yml's tests job has not, and fails where it is "
        "missing; the whole build of ci.yml runs it in the checker image",
}
# the FOLDERs of the command line
SUITES = {
    "oft/tests": Suite(HERE, TOOLS, TOOLS),
    "enroll/tests": Suite(ENROLL_TESTS, ENROLL_TESTS, REPO),
    "publish/tests": Suite(PUBLISH_TESTS, PUBLISH_TESTS, REPO),
    "buck2/internal/ci/tests": Suite(BUCK2_CI_TESTS, BUCK2_CI_TESTS, REPO),
    "buck2/internal/proxy/tests": Suite(BUCK2_PROXY_TESTS, BUCK2_PROXY_TESTS, REPO),
    "buck2/rules/rocq/tests": Suite(BUCK2_ROCQ_TESTS, BUCK2_ROCQ_TESTS, REPO),
    "buck2/gen/tests": Suite(BUCK2_GEN_TESTS, BUCK2_GEN_TESTS, REPO),
}
# One test class of a run, a part of one, or a group of classes of one module: the index of its Suite among the run's,
# its name (a group's, its module's), the number of its tests discovery found, and for a module unittest could not
# import, which stands for itself as a class, that module's file (else None); the names of those tests, sorted (a
# group's each `<class>.<test>`, its class by its name in the module); for a part, (its index from 0, its class's
# number of parts), else None; for a group, the names of its classes, sorted, else (); and for a module unittest could
# not import, the error unittest gave that import, its traceback with it (else None).
Unit = collections.namedtuple("Unit", "suite name tests file names part classes error",
                              defaults=((), None, (), None))
# A weights file: {class: seconds pooled} of its rows, by which a run deals, splits, groups and starts the classes; the
# classes whose row says `whole`; {class: seconds alone, None where its row says UNMEASURED}, which no run reads; and
# the classes whose row says `hosted`, which the hosted leg alone runs.
Weights = collections.namedtuple("Weights", "seconds whole alone hosted", defaults=(frozenset(),))
# the two words a row's fourth field may say (this module's docstring says what each does); the second is also the leg
# of `--leg hosted`, which runs the classes of the rows that say it
WHOLE, HOSTED = "whole", "hosted"
# a row of a weights file, and the seconds alone of a class that no run alone has measured
ROW = "<class><TAB><seconds alone><TAB><seconds pooled>[<TAB>whole|<TAB>hosted]"
UNMEASURED = "-"
# the seconds of weight over which a run with weights runs a class in parts, and the most a group of classes weighs
# (this module's docstring says how), where --cap names no other cap: a run cannot end before its longest process, so
# a part or a group must fit in one leg's work, 127.7 s at the speed its seconds were measured at (180 s on a runner
# 1.41 times slower).  At 120 s the tests job's legs on the
# pool's 16-CPU set ended their test steps at up to 129 s (attempt 2 of scratch run 51635912656), 181.9 s on such a
# runner, so OSSV-1395's architect set 100 s (tools/oft/README.md, "tests", THE CAP).
# A group's classes weigh the cap or less in all.  OSSV-276's architect chose groups of every class that can be in one
# on 2026-11-22, in place of groups of only the classes under 10 s (tools/oft/README.md, "tests", GROUPS, says what
# that changed; Dispatch issue OSSV-737).
CAP = 100.0
# The cap of the hosted leg, whatever --cap says (this module's docstring says why): the seconds pooled of
# SharedMountsReadOnly, the heaviest hosted row of tools/publish/tests/class-times.tsv, so that the leg runs every
# class whole.  pr.yml's enroll_publish_tests job passes --cap 60
# to its legs K/N, the architect's choice of comment b6c92888 on Dispatch issue OSSV-1029 (tools/oft/README.md,
# "enroll_publish_tests", THE LEGS).
HOSTED_CAP = 231.1
# the tests a job's summary names: GitHub drops a step's summary of more than 1 MiB
SUMMARY_TESTS = 100


def _flatten(suite):
    for x in suite:
        if isinstance(x, unittest.TestSuite):
            yield from _flatten(x)
        else:
            yield x


def _shown(path):
    """path from the repository root, as a log reader opens it; whole when it is outside the repository."""
    rel = os.path.relpath(path, REPO)
    return path if rel.split(os.sep)[0] == os.pardir else rel


def _module_file(name, top):
    """The file of the module `unittest discover` named name under top: its .py, or a package's __init__.py."""
    path = os.path.join(top, *name.split("."))
    return path + ".py" if os.path.isfile(path + ".py") else os.path.join(path, "__init__.py")


def _discover(start, top, report):
    """Every test class `unittest discover` finds under start, in this process, to `report`: for each, sorted by
    name, [its name, the names of the tests found in it, sorted, and for a module unittest could not import, its file
    and the error unittest gave that import (`Failed to import test module: <module>` and its traceback), else null and
    null]."""
    names, files, errors = {}, {}, {}
    for t in _flatten(unittest.TestLoader().discover(start_dir=start, top_level_dir=top)):
        ident = t.id()
        if ident.startswith(FAILED_IMPORT):
            name = ident[len(FAILED_IMPORT):]
            files[name] = _module_file(name, top)
            # the error the module's stand-in test raises when run, the text the loader's errors list holds for it
            errors[name] = str(t._exception)
        else:
            name = ident.rsplit(".", 1)[0]
        names.setdefault(name, []).append(ident.rsplit(".", 1)[1])
    with open(report, "w", encoding="utf-8") as f:
        json.dump([[name, sorted(names[name]), files.get(name), errors.get(name)] for name in sorted(names)], f)
    return 0


def _worker(name, top, report, tests=None):
    """The test class name, in this process, or with tests only the tests `<name>.<test>`, one for each of tests: a
    part of the class name, or a group of classes of the module name (each of tests then `<class>.<test>`).  Its output
    to stdout, its counts and every failing test's id to `report`.  A setUpClass or setUpModule that raised SkipTest
    has unittest record one skip in the fixture's name and run none of the tests of its class or module: each of those
    tests is counted as run and skipped, as a test that skips itself is, and the fixture's skip is not counted again,
    so that the count of tests run meets discovery's (_spawn) as `unittest discover` passes such a class."""
    if top not in sys.path:     # as `unittest discover` puts its top folder first
        sys.path.insert(0, top)
    loader = unittest.TestLoader()
    suite = loader.loadTestsFromNames(["%s.%s" % (name, t) for t in tests]) if tests else loader.loadTestsFromName(name)
    # each test's (module, class), and not the test itself, which TestSuite.run lets go of once it has run
    loaded = [(type(t).__module__, type(t).__qualname__) for t in _flatten(suite) if isinstance(t, unittest.TestCase)]
    result = outcome_record.Runner(sys.stdout).run(suite)
    failed = [t.id() for t, _ in result.errors + result.failures] + [t.id() for t in result.unexpectedSuccesses]
    # each fixture skipped, by its name as unittest gives it: ("setUpClass", "<module>.<class>"), ("setUpModule",
    # "<module>")
    fixtures = [m.groups() for t, _ in result.skipped if not isinstance(t, unittest.TestCase)
                for m in [re.fullmatch(r"(setUpClass|setUpModule) \((.+)\)", str(t))] if m]
    held = sum(("setUpClass", "%s.%s" % (module, qualname)) in fixtures or ("setUpModule", module) in fixtures
               for module, qualname in loaded)
    with open(report, "w", encoding="utf-8") as f:
        json.dump({"tests": result.testsRun + held, "skipped": len(result.skipped) - len(fixtures) + held,
                   "failed": failed}, f)
    return 0 if result.wasSuccessful() else 1


def _python(args, suite):
    """`python3 -m oft.tests.parallel ARGS --top TOP` for suite, in its working directory, with -B when this process has
    it: (its exit status, its whole output)."""
    # tools/ on PYTHONPATH, so that -m finds this module from the repository root too; the process puts top first on
    # sys.path itself, as `unittest discover` does
    path = os.pathsep.join(p for p in (TOOLS, os.environ.get("PYTHONPATH")) if p)
    # Bytecode as this process writes it (the module's docstring says why), and stderr into stdout: one stream, so
    # the class's output is printed in the order it was written.  The process inherits PYTHONDONTWRITEBYTECODE and
    # PYTHONPYCACHEPREFIX with the environment, but not -B.
    flags = ["-B"] if sys.flags.dont_write_bytecode else []
    r = subprocess.run([sys.executable, *flags, "-m", "oft.tests.parallel", *args, "--top", suite.top],
                       cwd=suite.cwd, env=dict(os.environ, PYTHONPATH=path),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return r.returncode, r.stdout


def _list(suite, report):
    """suite's test classes as _discover reports them, discovered in a process of their own, and that process's
    output; None in place of the classes when it failed."""
    code, output = _python(["--list", suite.start, "--report", report], suite)
    if code == 0:
        try:
            with open(report, encoding="utf-8") as f:
                return json.load(f), output
        except (OSError, ValueError):
            pass
    return None, output


def _label(u):
    """How the output names a Unit: its class; a part `<class> (part p of n)`, p from 1; and a group `<module> (a group
    of n classes: <class>, ...)`, each class by its name in the module."""
    if u.classes:
        return "%s (a group of %d classes: %s)" % (u.name, len(u.classes),
                                                   ", ".join(c[len(u.name) + 1:] for c in u.classes))
    return "%s (part %d of %d)" % (u.name, u.part[0] + 1, u.part[1]) if u.part else u.name


def _spawn(u, suite, report, out, as_unittest=False):
    """Run one Unit, a class, a part of one or a group of classes, in a process of its own; return (seconds, its
    output, its standard error, its report).  Its standard error is in its output, in the order it was written, but
    AS_UNITTEST's (--start)."""
    name = _label(u)
    started = time.monotonic()
    if as_unittest:
        # by its path, with this process's environment: the class's tests import as under `python -m unittest
        # discover -s DIR -t TOP`; with bytecode as _python's processes write it, and a part's or a group's tests by
        # their ids
        flags = ["-B"] if sys.flags.dont_write_bytecode else []
        ids = ["%s.%s" % (u.name, t) for t in u.names] if u.part or u.classes else [u.name]
        r = subprocess.run([sys.executable, *flags, outcome_record.__file__, "--top", suite.top, "--report", report,
                            *ids], cwd=suite.cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        code, output, errors = r.returncode, r.stdout, r.stderr
    else:
        tests = ["--tests", *u.names] if u.part or u.classes else []
        code, output = _python(["--one", u.name, *tests, "--report", report], suite)
        errors = ""
    seconds = time.monotonic() - started
    try:
        with open(report, encoding="utf-8") as f:
            got = json.load(f)
    except (OSError, ValueError):
        # no report, whatever the exit status: a sys.exit(0) or os._exit(0) on the way ends the process silently
        got = {"tests": 0, "skipped": 0, "failed": ["%s (its process exited %d and wrote no report; see its output above)"
                                                    % (name, code)]}
    if code != 0 and not got["failed"]:
        got["failed"] = ["%s (its process exited %d; see its output above)" % (name, code)]
    if got["tests"] < u.tests and not got["failed"]:
        got["failed"] = ["%s (ran %d of the %d test(s) discovery found)" % (name, got["tests"], u.tests)]
    print("%-4s %6.1fs  %s" % ("FAIL" if got["failed"] else "ok", seconds, name), file=out, flush=True)
    return seconds, output, errors, got


def _header(name, tests, what):
    return "%s\n%s (%d test(s), %s)\n%s" % ("=" * 70, name, tests, what, "=" * 70)


def discovered(suites, out, summary=None, start=None):
    """Every test class of suites, Suites, as Units in the order run() prints them, each folder discovered in a process
    of its own, but the classes of each file of LEFT_OUT_FILES, a line to out naming each such file found, and each
    class of LEFT_OUT_CLASSES, a line to out naming it with its reason.  None, after a line to out that says why, where
    a folder is not in this tree, could not be discovered or holds no class: the job's summary at path summary then
    names that folder.  With start, where this run's part of it begins, it also names each folder while its discovery
    runs."""

    def name(folders, out=None):
        if summary:
            summarise(summary, start, [(_shown(s.start), _discovery(s)) for s in folders], out)

    for s in suites:
        if not os.path.isdir(s.start):
            print("%s: no such folder in this tree" % _shown(s.start), file=out)
            name([s], out)
            return None
    if start is not None:
        name(suites)
    units, not_collected, classes_left = [], set(), []
    with tempfile.TemporaryDirectory(prefix="oft-tests-") as reports:
        # each folder discovered in a process of its own, as its tests run: in its working directory, and with no
        # module of one folder in the way of another's of the same name (enroll/ and publish/ import theirs by name)
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(suites)) as pool:
            listed = list(pool.map(_list, suites, [os.path.join(reports, "folder-%d" % k) for k in range(len(suites))]))
    for k, (s, (found, output)) in enumerate(zip(suites, listed)):
        if found is None:
            out.write(output)
            print("could not discover the tests under %s; its output is above" % _shown(s.start), file=out)
            name([s], out)
            return None
        if not found:
            # `unittest discover`, which this replaces, exits 5 when no test ran
            print("no test class found under %s" % _shown(s.start), file=out)
            name([s], out)
            return None
        for case, names, file, error in found:
            shown = _shown(file or _module_file(case.rsplit(".", 1)[0], s.top))
            reason = LEFT_OUT_CLASSES.get((shown, case.rsplit(".", 1)[-1]))
            if shown in LEFT_OUT_FILES:
                not_collected.add(shown)
            elif reason is not None:
                classes_left.append("%s (%s): left out of the run (parallel.LEFT_OUT_CLASSES): %s"
                                    % (case, shown, reason))
            else:
                units.append(Unit(k, case, len(names), file, tuple(names), error=error))
    for shown in sorted(not_collected):
        print("%s: left out of the run (parallel.LEFT_OUT_FILES)" % shown, file=out)
    for line in classes_left:
        print(line, file=out)
    if start is not None:
        name([])
    return units


def _seconds(text):
    """text as seconds, a finite number 0 or more; or None where it is no such number."""
    try:
        value = float(text)
    except ValueError:
        return None
    return value if math.isfinite(value) and value >= 0 else None


def read_weights(path):
    """The weights file at path (this module's docstring says its lines) as Weights, or None where there is no file;
    ValueError, naming the file and the line, for a line that is no row, a row of one column of seconds (the form
    before the seconds alone) or a row of a class a row before it named."""
    try:
        f = open(path, encoding="utf-8")
    except FileNotFoundError:
        return None
    pooled, alone, fourth = {}, {}, {WHOLE: set(), HOSTED: set()}
    with f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            name, *fields = line.split("\t")
            if fields and fields[1:] in ([], [WHOLE], [HOSTED]) and _seconds(fields[0]) is not None:
                raise ValueError("%s, line %d: %r has one column of seconds: a row is %s, its seconds alone %s where "
                                 "no run alone measured them" % (path, n, line, ROW, UNMEASURED))
            if (not name or name in pooled or len(fields) < 2 or fields[2:] not in ([], [WHOLE], [HOSTED])
                    or _seconds(fields[1]) is None or fields[0] != UNMEASURED and _seconds(fields[0]) is None):
                raise ValueError("%s, line %d: %r is no %s row of a class no row before it names"
                                 % (path, n, line, ROW))
            pooled[name] = _seconds(fields[1])
            alone[name] = None if fields[0] == UNMEASURED else _seconds(fields[0])
            if fields[2:]:
                fourth[fields[2]].add(name)
    return Weights(pooled, frozenset(fourth[WHOLE]), alone, frozenset(fourth[HOSTED]))


def _index(u):
    """A Unit's index among its class's parts; 0 for a whole class or a group."""
    return u.part[0] if u.part else 0


def weighed(units, weights):
    """Each of units' weight by weights ({class: seconds}, or None: each class weighs 1): its class's seconds, or for a
    class with no row the median of the rows (this module's docstring says why); for a part its class's weight over
    the number of parts; and for a group the sum of its classes' weights."""
    if weights:
        import statistics   # here and not at the top: every worker imports this module, and only the pool reads it
        default = statistics.median(weights.values())
    else:
        weights, default = {}, 1.0
    return [sum(weights.get(c, default) for c in u.classes) if u.classes
            else weights.get(u.name, default) / (u.part[1] if u.part else 1) for u in units]


def split(units, weights, whole=frozenset(), cap=CAP):
    """units, each class that weighs more than cap (seconds) by weights ({class: seconds}, or None) in its parts and in
    its place, as this module's docstring says, but a class that whole (class names) names, a module unittest could not
    import and a class of one test: (those units, [(each class split, its weight, its number of parts)], [(each class
    over cap kept whole, its weight, why)])."""
    out, parted, kept = [], [], []
    for u, w in zip(units, weighed(units, weights)):
        if w <= cap:
            out.append(u)
            continue
        n = min(math.ceil(w / cap), len(u.names))
        if u.name in whole:
            why = "its row says whole"
        elif u.file:
            why = "its module could not be imported"
        elif n < 2:
            why = "%d test(s)" % len(u.names)
        else:
            why = None
        if why:
            out.append(u)
            kept.append((u.name, w, why))
            continue
        for i in range(n):
            names = u.names[i::n]
            out.append(u._replace(tests=len(names), names=names, part=(i, n)))
        parted.append((u.name, w, n))
    return out, parted, kept


def grouped(units, weights, whole=frozenset(), cap=CAP):
    """units (split), the classes of one module of one folder in groups of cap (seconds) or less by weights ({class:
    seconds}, or None: no group), each group in its first class's place, as this module's docstring says, but a class
    that whole (class names) names, a module unittest could not import and a part of a class (a class over cap kept
    whole weighs more than a group may, so it runs alone): (those units, [(each group's module, its number of classes,
    its weight)])."""
    if not weights:
        return units, []
    weight = weighed(units, weights)
    modules = {}    # (folder, module): the index in units of each of its classes that can be in a group
    for i, u in enumerate(units):
        if not (u.part or u.file or u.name in whole):
            modules.setdefault((u.suite, u.name.rsplit(".", 1)[0]), []).append(i)
    groups, inside = {}, set()     # each group at the index of its first class; the index of each other class of one
    for (suite, module), members in modules.items():
        # in the order of the classes' names, each group of cap or less
        chunks, load = [[]], 0.0
        for i in sorted(members, key=lambda j: units[j].name):
            # rounded: a sum of rows that is cap in decimals can come out a little over it in binary
            if chunks[-1] and round(load + weight[i], 6) > cap:
                chunks.append([])
                load = 0.0
            chunks[-1].append(i)
            load += weight[i]
        for chunk in (c for c in chunks if len(c) > 1):
            inside.update(chunk[1:])
            groups[chunk[0]] = Unit(suite, module, sum(units[i].tests for i in chunk), None,
                                    tuple(sorted("%s.%s" % (units[i].name[len(module) + 1:], t)
                                                 for i in chunk for t in units[i].names)),
                                    classes=tuple(units[i].name for i in chunk))
    out = [groups.get(i, u) for i, u in enumerate(units) if i not in inside]
    return out, [(u.name, len(u.classes), w) for u, w in zip(out, weighed(out, weights)) if u.classes]


def deal(units, legs, weights):
    """units, classes, parts of classes (split) and groups of classes (grouped), dealt to `legs` legs as this module's
    docstring says, each weighing what weighed() says by weights ({class: seconds}, or None): ([each leg's units, in
    their order in units], [each leg's weight])."""
    weight = weighed(units, weights)
    loads, leg_of = [0.0] * legs, [0] * len(units)
    for i in sorted(range(len(units)), key=lambda j: (-weight[j], units[j].name, units[j].suite, _index(units[j]))):
        leg_of[i] = loads.index(min(loads))     # the first of the lightest: the lower leg on a tie
        loads[leg_of[i]] += weight[i]
    return [[u for u, k in zip(units, leg_of) if k == leg] for leg in range(legs)], loads


def of_leg(units, leg, hosted):
    """Of units (discovered()'s), the ones leg, (K, N) or HOSTED, deals: with HOSTED, each class of hosted (the classes
    of the hosted rows) and each module unittest could not import that is the module of one of them, which stands for
    its classes there; with (K, N), every other one.  ValueError, naming each class of hosted that no unit is or stands
    for: discovery did not find it, which fails every leg (this module's docstring says why)."""
    modules = {name.rsplit(".", 1)[0] for name in hosted}
    mine = [u.name in hosted or bool(u.file) and u.name in modules for u in units]
    found = {u.name for u, m in zip(units, mine) if m}
    failed = {u.name for u, m in zip(units, mine) if m and u.file}
    unknown = [name for name in sorted(hosted) if name not in found and name.rsplit(".", 1)[0] not in failed]
    if unknown:
        raise ValueError("no leg runs %s: discovery found no such class, and a hosted row names it"
                         % ", ".join(unknown))
    return [u for u, m in zip(units, mine) if m == (leg == HOSTED)]


def leg_cap(leg, cap):
    """The cap (seconds) by which leg, (K, N) or HOSTED, splits and groups its classes: cap, --cap's seconds, but
    HOSTED_CAP for the hosted leg, whatever cap is (this module's docstring says why)."""
    return HOSTED_CAP if leg == HOSTED else cap


def start_order(units, weight):
    """The indexes of units in the order run() starts them, so that the longest do not start last and keep the run
    waiting: with weight (each unit's, weighed()) the heaviest first (of one weight, the most tests first, then by
    name), else the units with the most tests first."""
    if weight:
        return sorted(range(len(units)), key=lambda i: (-weight[i], -units[i].tests, units[i].name, units[i].suite,
                                                        _index(units[i])))
    return sorted(range(len(units)), key=lambda i: -units[i].tests)


def _read(path, out, what):
    """The weights file at path as Weights, its seconds None where there is no path, no file or no row; or None, after
    a line to out that says why, where that file cannot be read (what: what the weights are for)."""
    try:
        rows = read_weights(path) if path else None
    except (OSError, ValueError) as e:
        print("no weights %s: %s" % (what, e), file=out)
        return None
    return rows if rows and rows.seconds else Weights(None, frozenset(), {})


def _said(parted, kept, groups, out, cap):
    """The lines to out that name each class split and each class over cap (seconds) kept whole, as split() gives
    them, and each group, as grouped() gives them."""
    if parted:
        print("in parts, each a process of its own, as each weighs more than %g s: %s"
              % (cap, ", ".join("%s (%.1f s) in %d parts" % p for p in parted)), file=out, flush=True)
    if kept:
        print("kept whole, though each weighs more than %g s: %s"
              % (cap, ", ".join("%s (%.1f s: %s)" % p for p in kept)), file=out, flush=True)
    if groups:
        print("in groups of %g s or less, each a process of its own, of the classes of one module: %s"
              % (cap, ", ".join("%s (%d classes, %.1f s)" % g for g in groups)), file=out, flush=True)


def _share(units, leg, path, out, cap=CAP):
    """Leg's share of units, leg (K, N) or HOSTED: of the units of_leg gives it, each class over its cap (leg_cap of
    cap, --cap's seconds) in its parts (split) and the other classes of a module in groups of that cap or less
    (grouped), dealt to the N legs (the hosted leg's to it alone) by the weights file at path (None: no file), after
    lines to out that say what the leg holds; and the weight of each unit of that share, or None where there are no
    weights.  (None, None), after a line that says why, where that file cannot be read, a hosted row names a class
    that discovery did not find, or the leg holds nothing."""
    k, n = (0, 1) if leg == HOSTED else leg
    cap = leg_cap(leg, cap)
    rows = _read(path, out, "to deal the classes to the legs by")
    if rows is None:
        return None, None
    weights, whole = rows.seconds, rows.whole
    try:
        mine = of_leg(units, leg, rows.hosted)
        left = [] if leg == HOSTED else of_leg(units, HOSTED, rows.hosted)
    except ValueError as e:
        print("%s: %s" % (_shown(path), e), file=out)
        return None, None
    units, parted, kept = split(mine, weights, whole, cap)
    units, groups = grouped(units, weights, whole, cap)
    shares, loads = deal(units, n, weights)
    if weights:
        by = "s, by %s" % _shown(path)
    else:
        by = "(each class weighs 1: %s)" % ("no weights in %s" % _shown(path) if path else "no --weights")
    kinds = ["class(es)"] + ["part(s) of a class"] * bool(parted) + ["group(s) of classes"] * bool(groups)
    what = ", ".join(kinds[:-1]) + " and " + kinds[-1] if len(kinds) > 1 else kinds[0]
    if leg == HOSTED:
        name = HOSTED
        print("leg hosted: %d %s, the classes of the hosted rows, weighing %.1f %s"
              % (len(shares[k]), what, loads[k], by), file=out, flush=True)
    else:
        name = "%d of %d" % (k, n)
        print("leg %d of %d (from 0): %d of %d %s, weighing %.1f of their %.1f %s"
              % (k, n, len(shares[k]), len(units), what, loads[k], sum(loads), by), file=out, flush=True)
        if left:
            print("left to the hosted leg (--leg hosted), as their rows say hosted: %s"
                  % ", ".join(u.name for u in left), file=out, flush=True)
    _said(parted, kept, groups, out, cap)
    if not shares[k]:
        print("leg %s holds no test class" % name, file=out)
        return None, None
    return shares[k], weighed(shares[k], weights) if weights else None


def _pool(units, path, out, cap=CAP):
    """units, each class over cap (seconds) in its parts (split) and the other classes of a module in groups of cap or
    less (grouped) by the weights file at path, after the lines to out that say which (_said), or a line that says the
    file holds no weights; and each unit's weight, or None where there are none.  (None, None), after a line that says
    why, where that file cannot be read."""
    rows = _read(path, out, "to run the classes by")
    if rows is None:
        return None, None
    weights, whole = rows.seconds, rows.whole
    if not weights:
        print("no weights in %s: each class runs whole, the classes with the most tests first" % _shown(path),
              file=out, flush=True)
        return units, None
    units, parted, kept = split(units, weights, whole, cap)
    units, groups = grouped(units, weights, whole, cap)
    _said(parted, kept, groups, out, cap)
    return units, weighed(units, weights)


def _command(suite, ids):
    """The command that runs ids, tests, classes or modules of suite, from the top of a checkout."""
    # quoted for bash on one line, as a code span of the summary holds it: a test's name can hold a new line
    words = [shlex.quote(i).replace("\n", "'$'\\n''").replace("\r", "'$'\\r''") for i in ids]
    if suite.start == suite.top:
        return " ".join(["PYTHONPATH=%s:%s python3 -m unittest" % (_shown(suite.top), _shown(TOOLS)), *words])
    return " ".join(["cd %s && python3 -m unittest" % _shown(suite.top), *words])


def _discovery(suite):
    """The command that discovers the tests of suite, from the top of a checkout, and then runs them."""
    top = [] if suite.start == suite.top else ["-t", "."]
    start = os.path.relpath(suite.start, suite.top) if top else _shown(suite.start)
    return _command(suite, ["discover", "-s", start, *top])


def _alone(u, suite, failure):
    """What failure, a line of the report of u, a Unit of suite, is of, and the narrowest command that runs it: a test,
    by its id with no subtest's parameters, which unittest writes after it; else a class, or a module by its file."""
    ids = [i for i in ("%s.%s" % (u.name, t) for t in u.names) if failure == i or failure.startswith(i + " ")]
    fixture = re.fullmatch(r"(?:setUp|tearDown)(Class|Module) \((.+)\)", failure)
    if u.file:
        return _shown(u.file), _command(suite, [u.name])
    if ids:
        test = max(ids, key=len)
        return test, _command(suite, [test])
    if fixture and fixture[1] == "Module":
        return _shown(_module_file(fixture[2], suite.top)), _command(suite, [fixture[2]])
    if fixture:
        return fixture[2], _command(suite, [fixture[2]])
    if u.classes:
        return _shown(_module_file(u.name, suite.top)), _command(suite, u.classes)
    return u.name, _command(suite, [u.name])


def _span(text):
    """text as a Markdown code span of one line, whichever backticks and line ends it holds."""
    text = text.replace("\n", "\\n").replace("\r", "\\r")
    ticks = "`" * (1 + max(map(len, re.findall("`+", text)), default=0))
    pad = " " if len(ticks) > 1 else ""
    return ticks + pad + text + pad + ticks


def _size(path):
    """The length of the file at path, 0 where there is none."""
    return os.path.getsize(path) if os.path.exists(path) else 0


def summarise(path, start, failed, out=None):
    """Make the job's summary at path hold failed, [(a test, the command that runs it alone)], each once, from its byte
    start on, or nothing there where failed is empty; with start None, append it in one write, for a process beside
    which others write there.  A write that fails is a line to out, where one is given, and nothing more: the run's
    verdict does not rest on its summary."""
    text = _text(list(dict.fromkeys(failed))) if failed else ""
    try:
        with open(os.open(path, os.O_WRONLY | os.O_CREAT | (os.O_APPEND if start is None else 0), 0o666), "wb",
                  buffering=0) as f:
            if start is not None:
                f.seek(start)
            f.write(text.encode("utf-8", "replace"))
            if start is not None:
                f.truncate()
    except OSError as e:
        if out:
            print("the job's summary could not be written: %s" % e, file=out)


def _text(failed):
    """The text of a job's summary that names failed, as summarise() takes it."""
    job = _span(os.environ.get("GITHUB_JOB", "?"))
    lines = ["### %d failed test%s in %s" % (len(failed), "" if len(failed) == 1 else "s", job), ""]
    for test, command in failed[:SUMMARY_TESTS]:
        lines += ["- " + _span(test), "  " + _span(command)]
    if len(failed) > SUMMARY_TESTS:
        lines.append("- %d more, each named in the job's log" % (len(failed) - SUMMARY_TESTS))
    if os.path.isdir(os.path.join(REPO, "dev", "stream")):      # not in a released tree
        lines += ["", "What the job sets up first: `dev/stream/docs/ci-jobs.md`, row %s." % job]
    return "\n".join(lines) + "\n"


class _Running:
    """The job's summary at path, from its byte start on, while the pool runs: what has failed, after each unit whose
    process runs, as if it had failed, since a pool that is killed, as a job's time limit kills it, writes nothing
    more."""

    def __init__(self, path, start):
        self.path, self.start = path, start
        self.lock = threading.Lock()    # the pool's threads write
        self.now, self.failed = {}, []

    def began(self, u, suite):
        with self.lock:
            self.now[u] = _alone(u, suite, u.name)
            self._write()

    def ended(self, u, suite, failures):
        with self.lock:
            del self.now[u]
            self.failed += [_alone(u, suite, f) for f in failures]
            self._write()

    def _write(self):
        summarise(self.path, self.start, [*self.now.values(), *self.failed])


def holds(names, leg, suites, weights, out=sys.stderr, cap=CAP, summary=None):
    """Whether leg's share of suites, Suites, leg (K, N) or HOSTED, dealt as run() deals it by the weights file at path
    weights (None: no file) at cap (--cap's seconds), runs one of the test classes names, whole, in parts or in a
    group, after the lines to out that say what the leg holds; None, after a line that says why, where discovery does
    not find one of those classes (of a module unittest could not import, that module's file and the error unittest
    gave the import, its traceback with it) or run() would fail before it ran a test.  The step that asks then ends the
    job, so the job's summary at path summary names that module, or the folder that discovery failed on: it is written
    on a failure alone, since enroll_publish_tests' step asks in several processes at once."""
    units = discovered(suites, out, summary)
    if units is None:
        return None
    found = {u.name for u in units}
    for name in names:
        if name not in found:
            failed = next((u for u in units if u.file and name.startswith(u.name + ".")), None)
            if failed:
                print("no leg runs %s: its module %s (%s) did not import:\n%s"
                      % (name, failed.name, _shown(failed.file), failed.error.rstrip("\n")), file=out)
                if summary:
                    summarise(summary, None, [_alone(failed, suites[failed.suite], failed.name)], out)
            else:
                print("no leg runs %s: discovery found no such class" % name, file=out)
            return None
    share, _ = _share(units, leg, weights, out, cap)
    return None if share is None else any(name in (u.classes or (u.name,)) for u in share for name in names)


def run(jobs=None, out=sys.stdout, progress=sys.stderr, *, suites, leg=None, weights=None, tests_out=None, cap=CAP,
        summary=None):
    """Run every test class of suites, Suites, each in a process of its own, jobs at once (default:
    lint.default_jobs()), and print them as this module's docstring says; with leg, (K, N) or HOSTED, that leg's share
    of them (_share); with the path weights of a weights file (None: no file), the classes over cap (--cap's seconds;
    the hosted leg's is HOSTED_CAP) in parts and the other classes of a module in groups of that or less, the heaviest
    started first.  With tests_out (--start), each class runs as outcome_record.py, run by its path, runs it: its
    tests' own output goes to tests_out, and unittest's to out.  With the path summary of a job's summary, each failed
    test and the command that runs it alone go there (summarise).  0 when every test passed, else 1."""
    start = _size(summary) if summary else None
    units = discovered(suites, out, summary, start)
    weight = None
    if units is not None and leg:
        units, weight = _share(units, leg, weights, out, cap)
    elif units is not None and weights:
        units, weight = _pool(units, weights, out, cap)
    if units is None:
        return 1
    if not jobs:
        from oft import lint    # here and not at the top: every worker imports this module, and lint costs 1 s
        jobs = lint.default_jobs()
    # the pool starts the units in the order they are submitted (start_order)
    order = start_order(units, weight)
    running = _Running(summary, start) if summary else None

    def one(i, report):
        u = units[i]
        if running:
            running.began(u, suites[u.suite])
        done = _spawn(u, suites[u.suite], report, progress, tests_out is not None)
        if running:
            running.ended(u, suites[u.suite], done[3]["failed"])
        return done

    with tempfile.TemporaryDirectory(prefix="oft-tests-") as reports:
        started = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:   # each thread waits on one process
            futures = {i: pool.submit(one, i, os.path.join(reports, str(i))) for i in order}
        done = [futures[i].result() for i in range(len(units))]
    wall = time.monotonic() - started
    tests = skipped = classes = 0
    failed, alone = [], []
    for k, s in enumerate(suites):
        # the classes of s that ran: each once, however many of its parts ran, and each class of a group
        ran = set()
        for u, (seconds, output, errors, got) in zip(units, done):
            if u.suite != k:
                continue
            print(_header(_label(u), got["tests"], "%.1f s" % seconds), file=out)
            if tests_out is None:
                out.write(output)
            else:
                # the two streams in the order the class's output is read: the tests' own, then unittest's record
                # of them
                out.flush()
                tests_out.write(output)
                tests_out.flush()
                out.write(errors)
            tests += got["tests"]
            skipped += got["skipped"]
            ran.update(u.classes or [u.name])
            if got["failed"]:
                # a module unittest could not import: named with its file, for a log reader to open
                failed += ["%s (%s)" % (u.name, _shown(u.file))] if u.file else got["failed"]
                alone += [_alone(u, s, f) for f in got["failed"]]
        classes += len(ran)
    print("\nran %d test(s) in %d class(es) over %d process(es) in %.1f s (%d skipped)"
          % (tests, classes, jobs, wall, skipped), file=out)
    if running:
        summarise(summary, start, alone, out)
    if failed:
        print("FAILED (%d):" % len(failed), file=out)
        for ident in failed:
            print("    %s" % ident, file=out)
        return 1
    print("OK", file=out)
    return 0


def _processes(text):
    n = int(text)
    if n < 1:
        raise argparse.ArgumentTypeError("at least one process")
    return n


def _cap(text):
    """--cap's seconds, a finite number over 0."""
    seconds = _seconds(text)
    if not seconds:
        raise argparse.ArgumentTypeError("not a number of seconds over 0")
    return seconds


def _folder(text):
    if text not in SUITES:
        raise argparse.ArgumentTypeError("not one of %s" % ", ".join(SUITES))
    # discovered() fails a folder that is not in the tree (exit 1); enroll/tests and publish/tests are refused here
    # too, a usage error
    if text == "enroll/tests" and not os.path.isdir(ENROLL_TESTS):
        raise argparse.ArgumentTypeError("%s is not in this tree: the internal repository's alone"
                                         % _shown(ENROLL_TESTS))
    if text == "publish/tests" and not os.path.isdir(PUBLISH_TESTS):
        raise argparse.ArgumentTypeError("%s is not in this tree: the internal repository's alone"
                                         % _shown(PUBLISH_TESTS))
    return text


def default_folders():
    """The FOLDERs of a command line that names none (this module's docstring says why): oft/tests, each of
    buck2/internal/ci/tests, buck2/internal/proxy/tests and buck2/rules/rocq/tests that this tree holds, and
    buck2/gen/tests where this tree holds it and buck2/internal/ci/tests too."""
    there = {"buck2/internal/ci/tests": os.path.isdir(BUCK2_CI_TESTS),
             "buck2/internal/proxy/tests": os.path.isdir(BUCK2_PROXY_TESTS),
             "buck2/rules/rocq/tests": os.path.isdir(BUCK2_ROCQ_TESTS),
             "buck2/gen/tests": os.path.isdir(BUCK2_GEN_TESTS) and os.path.isdir(BUCK2_CI_TESTS)}
    return ["oft/tests"] + [name for name, held in there.items() if held]


def _leg(text):
    """--leg's K/N as (K, N), K from 0 to N - 1; or HOSTED, the leg of the classes of the hosted rows."""
    if text == HOSTED:
        return HOSTED
    k, slash, n = text.partition("/")
    try:
        k, n = int(k), int(n)
    except ValueError:
        slash = None
    if not slash or not 0 <= k < n:
        raise argparse.ArgumentTypeError("not K/N, a leg K from 0 to N - 1 of N legs, nor %s" % HOSTED)
    return k, n


def main(argv=None):
    summary = os.environ.pop("GITHUB_STEP_SUMMARY", None)
    p = argparse.ArgumentParser(prog="oft.tests.parallel", description=__doc__.split("\n\n")[0])
    p.add_argument("folders", nargs="*", type=_folder, metavar="FOLDER",
                   help="the folders of tests to run, in one pool: %s (default: oft/tests, and each buck2/ folder of "
                        "those that this tree holds)" % ", ".join(SUITES))
    p.add_argument("--jobs", type=_processes,
                   help="processes to run at once (default: every CPU nproc counts, as memory allows)")
    p.add_argument("--leg", type=_leg, metavar="K/N|hosted",
                   help="run leg K (from 0) of N: the classes but those of the hosted rows are dealt to the N legs by "
                        "weight, the heaviest in parts and the other classes of a module in groups; or, with hosted, "
                        "the classes of the hosted rows alone, split and grouped the same way")
    p.add_argument("--holds", metavar="CLASS", nargs="+",
                   help="with --leg, run no test: print true where the leg runs the test class CLASS, or one of "
                        "several (whole, in parts or in a group), else false; after the folders")
    p.add_argument("--weights", metavar="FILE",
                   help="each class's seconds, a %s line each (seconds alone %s where not measured; whole: never in "
                        "parts or a group; hosted: in the hosted leg alone), by whose seconds pooled the run starts "
                        "the heaviest first, runs one of more than the cap (--cap) in parts, runs the other classes "
                        "of a module in groups of that or less, a process each, and, with --leg, deals the classes"
                        % (ROW, UNMEASURED))
    p.add_argument("--cap", type=_cap, default=CAP, metavar="S",
                   help="the cap, in seconds over 0, over which a run with --weights runs a class in parts and to "
                        "which it fills a group of a module's classes (default: %g; the hosted leg's is %g, whatever "
                        "this says)" % (CAP, HOSTED_CAP))
    p.add_argument("--start", metavar="DIR",
                   help="the directory discovery starts in, as `unittest discover -s DIR` (default: the FOLDERs)")
    p.add_argument("--top", metavar="DIR",
                   help="the top-level directory of the test modules (default: the --start directory; without "
                        "--start, tools/)")
    p.add_argument("--one", metavar="CLASS", help=argparse.SUPPRESS)      # one worker, started by run()
    # of --one's tests, a part's, or of a module's (--one MODULE) a group's, each <class>.<test>
    p.add_argument("--tests", nargs="+", metavar="TEST", help=argparse.SUPPRESS)
    p.add_argument("--list", metavar="START", help=argparse.SUPPRESS)     # one folder's discovery, started by run()
    p.add_argument("--report", help=argparse.SUPPRESS)
    a = p.parse_args(argv)
    if a.one:
        return _worker(a.one, a.top, a.report, a.tests)
    if a.list:
        return _discover(a.list, a.top, a.report)
    if a.start:
        if a.folders:
            p.error("--start DIR runs the tests under DIR in place of the FOLDERs: name one or the other")
        # the tests under DIR as `unittest discover -s DIR -t TOP` runs them, in this process's working directory
        start = os.path.abspath(a.start)
        top = os.path.abspath(a.top) if a.top else start
        suites = [Suite(start, top, None)]
    else:
        suites = [SUITES[f] for f in dict.fromkeys(a.folders or default_folders())]
        if a.top:
            # without --start, --top is oft/tests' top-level directory, in place of tools/
            suites = [s._replace(top=os.path.abspath(a.top)) if s == SUITES["oft/tests"] else s for s in suites]
    if a.holds:
        if not a.leg:
            p.error("--holds needs --leg")
        held = holds(a.holds, a.leg, suites, a.weights, cap=a.cap, summary=summary)
        if held is None:
            return 1
        print("true" if held else "false")
        return 0
    if a.start:
        return run(a.jobs, out=sys.stderr, suites=suites, leg=a.leg, weights=a.weights, tests_out=sys.stdout,
                   cap=a.cap)
    return run(a.jobs, suites=suites, leg=a.leg, weights=a.weights, cap=a.cap, summary=summary)


if __name__ == "__main__":
    sys.exit(main())
