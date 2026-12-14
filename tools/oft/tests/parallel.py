"""The tools' tests across processes: one process per test class (with --weights, one per part of a heavy class and
one per group of a module's classes).

    cd tools && python3 -B -m oft.tests.parallel [--jobs N] [--leg K/N] [--weights FILE] [FOLDER ...]
    PYTHONPATH=tools python3 -m oft.tests.parallel --start DIR [--top DIR] [--jobs N]

Each FOLDER is a folder of tests under tools/, run as its own `unittest
discover` runs it.  oft/tests, the default, holds the tools' own tests: a
package, discovered from tools/ and run there (`python3 -B -m unittest
discover -s oft/tests -t .` from tools/).  enroll/tests and publish/tests hold
the tests of the enrollment scripts and of the publishing tools: no packages,
so each folder is its own top, run from the repository root (`python3 -B -m
unittest discover -s tools/enroll/tests` from there).  A FOLDER that this tree
does not have is an error, not a pass: the public repository has neither of
the last two, so nothing should ask to run them there.  The command line
refuses publish/tests in a tree without it: a usage error, exit 2.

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

EnrollTools (test_enroll_tools.py) runs all of tools/enroll/tests in one
process of its own.  Where that folder is in the tree, a run of oft/tests
leaves the class out and says so, and a run of enroll/tests reports the
class's one test in its place, on the line `unittest`'s verbose output prints
for it: passed when every class of the folder passed, else failed.  Where the
folder is not, the class runs with the rest, and skips.  In a leg (below), the
run of tools/enroll/tests reports the class's test in place of its own classes
of the folder, and a leg that holds none of them does not report it.

With --weights FILE each class weighs its seconds in that file (a
`<class><TAB><seconds>` line each, or `<class><TAB><seconds><TAB>whole`, below;
a line that starts with `#` is a comment), and a class the file does not name
weighs the median of its rows, as tools/oft/proof-times.tsv counts a unit it
does not list; with no such file, or no row in it, every class weighs the
same.  A run with weights starts its classes the heaviest first (of one weight,
the most tests first, then by name), so that its longest process does not
start last; with none it starts them as above.  A file that has a line that is
no row fails the run, naming the line.

With --leg K/N the run is leg K (from 0) of N: it discovers the classes of its
folders as above, deals them to the N legs by weight, and runs leg K's as it
runs a whole pool.  The heaviest goes first, each to the leg whose share weighs
least so far (the lower leg on a tie), and those of one weight go by name, so
that every leg deals the same and the legs together run each class exactly
once.  A leg says what it holds on its first line.  A leg that holds no class
fails, as a folder with none does.  pr.yml's enroll_publish_tests job runs its
pool in three legs (tools/oft/README.md, "enroll_publish_tests").

A run cannot end before its longest process, so a run with weights, a leg or a
whole pool, runs a class that weighs more than CAP (300 s) in parts:
ceil(weight / CAP) of them, and never more than the class has tests.  Its test
names, sorted, go round the parts: part i (from 0) holds each name whose index
is i modulo the number of parts.  Each part weighs the class's weight over the
number of parts and is dealt and started as a class of its own, the parts of
one class by their index.  Each runs in a process of its own that loads only
its tests, by their ids, so the module's setUpModule and tearDownModule and the
class's setUpClass and tearDownClass run in each part's process, and each test
gets from them what it got in the class's one process.  What it does not see is
what the tests of the other parts wrote: a class whose tests read what another
of its tests writes must not be split, and the third field `whole` of its row
keeps it in one process, whatever it weighs.  A module unittest could not
import is never split.  A line before the classes (in a leg, after its first)
names every class split, with its number of parts, and every class over CAP
kept whole, with why.  A part's header and progress line name it `<class>
(part p of n)`, p counted from 1; its count of the tests discovery found is its
own; and the closing line counts a class once, however many of its parts the
run ran.  With no weights file or no row over CAP, no class is split.  pr.yml's
tests job runs its pool with tools/oft/tests/class-times.tsv (tools/oft/README.md,
"tests").

Each process pays Python's start, the imports and its module's setUpModule.
So a run with weights, a leg or a whole pool, puts the classes of a module of
one folder in groups, each group CAP or less by the weights.  One process runs
a group, so the module's import and setUpModule run once a group, not once a
class.  OSSV-276's architect chose this layout (tools/oft/README.md, "tests",
GROUPS).  A module unittest could not import, a class whose row says
`whole`, a part of a class and a class that weighs more than CAP and is kept
whole are never in a group.
A module with only one class that can be in a group has no group: that class
runs alone.  Where a module's such classes weigh more than CAP together, they
form more than one group, filled in the order of the classes' names (and one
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
class of a group, and EnrollTools's test, in the run of tools/enroll/tests,
counts each class of a group that failed: each class a failure names, or every
class of the group where one names none (its module's fixtures, its process).
With no weights file or no row, no class is in a group.

Each process it starts writes Python's bytecode as this one does.  Under -B
or PYTHONDONTWRITEBYTECODE it writes none (the processes get -B, and inherit
the variable), so that no .pyc lands beside a test: oft lint reports a
derived file in a tree that is no git checkout.  pr.yml's test jobs run it
without either, with PYTHONPYCACHEPREFIX naming a folder under the runner's
temp folder, which the processes inherit: each then reuses the modules
another one compiled there, out of the tree, where under -B every process
compiled oft again (tools/oft/README.md, "Python's bytecode").

`--start DIR` runs the tests under DIR in place of the tests under oft/tests,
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
import subprocess
import sys
import tempfile
import time
import unittest

from oft.tests import outcome_record
from oft.tests.test_enroll_tools import ENROLL_TESTS, EnrollTools

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(os.path.dirname(HERE))          # tools/oft/tests -> tools
REPO = os.path.dirname(TOOLS)
# the id unittest gives a module it could not import: the module stands for itself, as its own "class"
FAILED_IMPORT = "unittest.loader._FailedTest."
# EnrollTools and its one test, which a run of the whole of tools/enroll/tests reports in the class's place
ENROLL_TOOLS = "%s.%s" % (EnrollTools.__module__, EnrollTools.__qualname__)
ENROLL_TOOLS_TEST = EnrollTools.test_tools_enroll_tests_pass.__name__

# A folder of tests as `unittest discover` runs it, over its default pattern: from start, with top first on sys.path,
# in the working directory cwd (None: this process's).
Suite = collections.namedtuple("Suite", "start top cwd")
PUBLISH_TESTS = os.path.join(TOOLS, "publish", "tests")
# the FOLDERs of the command line
SUITES = {
    "oft/tests": Suite(HERE, TOOLS, TOOLS),
    "enroll/tests": Suite(ENROLL_TESTS, ENROLL_TESTS, REPO),
    "publish/tests": Suite(PUBLISH_TESTS, PUBLISH_TESTS, REPO),
}
# One test class of a run, a part of one, or a group of classes of one module: the index of its Suite among the run's,
# its name (a group's, its module's), the number of its tests discovery found, and for a module unittest could not
# import, which stands for itself as a class, that module's file (else None); the names of those tests, sorted (a
# group's each `<class>.<test>`, its class by its name in the module); for a part, (its index from 0, its class's
# number of parts), else None; and for a group, the names of its classes, sorted, else ().
Unit = collections.namedtuple("Unit", "suite name tests file names part classes", defaults=((), None, ()))
# A weights file: {class: seconds} of its rows, and the classes whose row says `whole`.
Weights = collections.namedtuple("Weights", "seconds whole")
# the seconds of weight over which a run with weights runs a class in parts, and the most a group of classes weighs
# (this module's docstring says how): a run cannot end before its longest process, and run whole, test_verify.Platform
# ended the leg of pr.yml's enroll_publish_tests job that ran it, and oft.tests.test_workflow_verdicts.PrStepsTest was
# the longest class of the tests job's pool; a part or a group weighs CAP or less, under what each of the 4 processes
# of a leg or of that pool runs in all by the rows of its weights file (tools/oft/README.md, "enroll_publish_tests"
# and "tests", say what the runs measured; Dispatch issue OSSV-737).
# A group's classes weigh CAP or less in all.  OSSV-276's architect chose groups of every class that can be in one on
# 2026-11-22, in place of groups of only the classes under 10 s (tools/oft/README.md, "tests", GROUPS, says what that
# changed; Dispatch issue OSSV-737).
CAP = 300.0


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
    name, [its name, the names of the tests found in it, sorted, and the file of a module unittest could not import,
    else null]."""
    names, files = {}, {}
    for t in _flatten(unittest.TestLoader().discover(start_dir=start, top_level_dir=top)):
        ident = t.id()
        if ident.startswith(FAILED_IMPORT):
            name = ident[len(FAILED_IMPORT):]
            files[name] = _module_file(name, top)
        else:
            name = ident.rsplit(".", 1)[0]
        names.setdefault(name, []).append(ident.rsplit(".", 1)[1])
    with open(report, "w", encoding="utf-8") as f:
        json.dump([[name, sorted(names[name]), files.get(name)] for name in sorted(names)], f)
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


def discovered(suites, out):
    """Every test class of suites, Suites, as Units in the order run() prints them, each folder discovered in a process
    of its own; and EnrollTools's name where the run of tools/enroll/tests reports its test, else None.  (None, None),
    after a line to out that says why, where a folder is not in this tree, could not be discovered or holds no class."""
    for s in suites:
        if not os.path.isdir(s.start):
            print("%s: no such folder in this tree" % _shown(s.start), file=out)
            return None, None
    left_out = None
    units = []
    with tempfile.TemporaryDirectory(prefix="oft-tests-") as reports:
        # each folder discovered in a process of its own, as its tests run: in its working directory, and with no
        # module of one folder in the way of another's of the same name (enroll/ and publish/ import theirs by name)
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(suites)) as pool:
            listed = list(pool.map(_list, suites, [os.path.join(reports, "folder-%d" % k) for k in range(len(suites))]))
    for k, (s, (found, output)) in enumerate(zip(suites, listed)):
        if found is None:
            out.write(output)
            print("could not discover the tests under %s; its output is above" % _shown(s.start), file=out)
            return None, None
        if not found:
            # `unittest discover`, which this replaces, exits 5 when no test ran
            print("no test class found under %s" % _shown(s.start), file=out)
            return None, None
        for name, names, file in found:
            if name == ENROLL_TOOLS and os.path.isdir(ENROLL_TESTS):
                left_out = name
            else:
                units.append(Unit(k, name, len(names), file, tuple(names)))
    return units, left_out


def read_weights(path):
    """The weights file at path (this module's docstring says its lines) as Weights, or None where there is no file;
    ValueError, naming the line, for a line that is no row or names a class a row before it named."""
    try:
        f = open(path, encoding="utf-8")
    except FileNotFoundError:
        return None
    weights, whole = {}, set()
    with f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            name, *fields = line.split("\t")
            try:
                value = float(fields[0]) if fields[1:] in ([], ["whole"]) else math.nan
            except (IndexError, ValueError):
                value = math.nan
            if not name or not math.isfinite(value) or value < 0 or name in weights:
                raise ValueError("%s, line %d: %r is no <class><TAB><seconds>[<TAB>whole] row of a class no row "
                                 "before it names" % (path, n, line))
            weights[name] = value
            if fields[1:]:
                whole.add(name)
    return Weights(weights, frozenset(whole))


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


def split(units, weights, whole=frozenset()):
    """units, each class that weighs more than CAP by weights ({class: seconds}, or None) in its parts and in its
    place, as this module's docstring says, but a class that whole (class names) names, a module unittest could not
    import and a class of one test: (those units, [(each class split, its weight, its number of parts)], [(each class
    over CAP kept whole, its weight, why)])."""
    out, parted, kept = [], [], []
    for u, w in zip(units, weighed(units, weights)):
        if w <= CAP:
            out.append(u)
            continue
        n = min(math.ceil(w / CAP), len(u.names))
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


def grouped(units, weights, whole=frozenset()):
    """units (split), the classes of one module of one folder in groups of CAP or less by weights ({class: seconds},
    or None: no group), each group in its first class's place, as this module's docstring says, but a class that whole
    (class names) names, a module unittest could not import and a part of a class (a class over CAP kept whole weighs
    more than a group may, so it runs alone): (those units, [(each group's module, its number of classes, its
    weight)])."""
    if not weights:
        return units, []
    weight = weighed(units, weights)
    modules = {}    # (folder, module): the index in units of each of its classes that can be in a group
    for i, u in enumerate(units):
        if not (u.part or u.file or u.name in whole):
            modules.setdefault((u.suite, u.name.rsplit(".", 1)[0]), []).append(i)
    groups, inside = {}, set()     # each group at the index of its first class; the index of each other class of one
    for (suite, module), members in modules.items():
        # in the order of the classes' names, each group of CAP or less
        chunks, load = [[]], 0.0
        for i in sorted(members, key=lambda j: units[j].name):
            if chunks[-1] and load + weight[i] > CAP:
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


def _read(path, out, what):
    """The weights file at path as Weights, its seconds None where there is no path, no file or no row; or None, after
    a line to out that says why, where that file cannot be read (what: what the weights are for)."""
    try:
        rows = read_weights(path) if path else None
    except (OSError, ValueError) as e:
        print("no weights %s: %s" % (what, e), file=out)
        return None
    return rows if rows and rows.seconds else Weights(None, frozenset())


def _said(parted, kept, groups, out):
    """The lines to out that name each class split and each class over CAP kept whole, as split() gives them, and each
    group, as grouped() gives them."""
    if parted:
        print("in parts, each a process of its own, as each weighs more than %g s: %s"
              % (CAP, ", ".join("%s (%.1f s) in %d parts" % p for p in parted)), file=out, flush=True)
    if kept:
        print("kept whole, though each weighs more than %g s: %s"
              % (CAP, ", ".join("%s (%.1f s: %s)" % p for p in kept)), file=out, flush=True)
    if groups:
        print("in groups of %g s or less, each a process of its own, of the classes of one module: %s"
              % (CAP, ", ".join("%s (%d classes, %.1f s)" % g for g in groups)), file=out, flush=True)


def _share(units, leg, path, out):
    """Leg (K, N)'s share of units, each class over CAP in its parts (split) and the other classes of a module in groups
    (grouped), dealt by the weights file at path (None: no file), after lines to out that say what the leg holds; and
    the weight of each unit of that share, or None where there are no weights.  (None, None), after a line that says
    why, where that file cannot be read or the leg holds nothing."""
    k, n = leg
    rows = _read(path, out, "to deal the classes to the legs by")
    if rows is None:
        return None, None
    weights, whole = rows
    units, parted, kept = split(units, weights, whole)
    units, groups = grouped(units, weights, whole)
    shares, loads = deal(units, n, weights)
    if weights:
        by = "s, by %s" % _shown(path)
    else:
        by = "(each class weighs 1: %s)" % ("no weights in %s" % _shown(path) if path else "no --weights")
    kinds = ["class(es)"] + ["part(s) of a class"] * bool(parted) + ["group(s) of classes"] * bool(groups)
    what = ", ".join(kinds[:-1]) + " and " + kinds[-1] if len(kinds) > 1 else kinds[0]
    print("leg %d of %d (from 0): %d of %d %s, weighing %.1f of their %.1f %s"
          % (k, n, len(shares[k]), len(units), what, loads[k], sum(loads), by), file=out, flush=True)
    _said(parted, kept, groups, out)
    if not shares[k]:
        print("leg %d of %d holds no test class" % (k, n), file=out)
        return None, None
    return shares[k], weighed(shares[k], weights) if weights else None


def _pool(units, path, out):
    """units, each class over CAP in its parts (split) and the other classes of a module in groups (grouped) by the
    weights file at path, after the lines to out that say which (_said), or a line that says the file holds no weights;
    and each unit's weight, or None where there are none.  (None, None), after a line that says why, where that file
    cannot be read."""
    rows = _read(path, out, "to run the classes by")
    if rows is None:
        return None, None
    weights, whole = rows
    if not weights:
        print("no weights in %s: each class runs whole, the classes with the most tests first" % _shown(path),
              file=out, flush=True)
        return units, None
    units, parted, kept = split(units, weights, whole)
    units, groups = grouped(units, weights, whole)
    _said(parted, kept, groups, out)
    return units, weighed(units, weights)


def _broken(u, failed):
    """The classes of u, a Unit whose report names the failures failed, that failed: its class; for a group, each of
    its classes a failure names (a test's id, or `setUpClass (<class>)`), or every one of them where a failure names
    none (its module's fixtures, its process)."""
    if not u.classes:
        return [u.name]
    named = [[c for c in u.classes if f.startswith(c + ".") or f.endswith(" (%s)" % c)] for f in failed]
    return [c for cs in named for c in cs] if all(named) else list(u.classes)


def run(jobs=None, out=sys.stdout, progress=sys.stderr, *, suites, leg=None, weights=None, tests_out=None):
    """Run every test class of suites, Suites, each in a process of its own, jobs at once (default:
    lint.default_jobs()), and print them as this module's docstring says; with leg, (K, N), leg K's share of them;
    with the path weights of a weights file (None: no file), the heaviest classes in parts and the other classes of a
    module in groups, the heaviest started first.  With tests_out (--start), each class runs as outcome_record.py, run
    by its path, runs it: its tests' own output goes to tests_out, and unittest's to out.  0 when every test passed,
    else 1."""
    units, left_out = discovered(suites, out)
    weight = None
    if units is not None and leg:
        units, weight = _share(units, leg, weights, out)
    elif units is not None and weights:
        units, weight = _pool(units, weights, out)
    if units is None:
        return 1
    # the run of tools/enroll/tests, which reports EnrollTools's test
    stands = next((k for k, s in enumerate(suites)
                   if os.path.realpath(s.start) == os.path.realpath(ENROLL_TESTS)), None)
    if not jobs:
        from oft import lint    # here and not at the top: every worker imports this module, and lint costs 1 s
        jobs = lint.default_jobs()
    # the pool starts the units in the order they are submitted, so that the longest do not start last and keep the
    # run waiting: in a run with weights the heaviest first (of one weight, the most tests first, then by name), else
    # the classes with the most tests first
    if weight:
        order = sorted(range(len(units)), key=lambda i: (-weight[i], -units[i].tests, units[i].name, units[i].suite,
                                                         _index(units[i])))
    else:
        order = sorted(range(len(units)), key=lambda i: -units[i].tests)
    with tempfile.TemporaryDirectory(prefix="oft-tests-") as reports:
        started = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:   # each thread waits on one process
            futures = {i: pool.submit(_spawn, units[i], suites[units[i].suite], os.path.join(reports, str(i)), progress,
                                      tests_out is not None)
                       for i in order}
        done = [futures[i].result() for i in range(len(units))]
    wall = time.monotonic() - started
    tests = skipped = classes = 0
    failed = []
    for k, s in enumerate(suites):
        # the classes of s that ran, and those of them that failed: each once, however many of its parts ran, and each
        # class of a group
        ran, broken = set(), set()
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
                broken.update(_broken(u, got["failed"]))
                # a module unittest could not import: named with its file, for a log reader to open
                failed += ["%s (%s)" % (u.name, _shown(u.file))] if u.file else got["failed"]
        classes += len(ran)
        if k == stands and ran:
            test = EnrollTools(ENROLL_TOOLS_TEST)
            print(_header(ENROLL_TOOLS, 1, "in place of the classes of %s above" % _shown(s.start)), file=out)
            print("%s ... %s" % (unittest.TextTestResult(None, True, 2).getDescription(test),
                                 "FAIL" if broken else "ok"), file=out)
            tests += 1
            classes += 1
            if broken:
                failed.append("%s (%d class(es) of %s failed)" % (test.id(), len(broken), _shown(s.start)))
    print("\nran %d test(s) in %d class(es) over %d process(es) in %.1f s (%d skipped)"
          % (tests, classes, jobs, wall, skipped), file=out)
    if left_out:
        print("%s is left to the run of %s, which reports its test in its place" % (left_out, _shown(ENROLL_TESTS)),
              file=out)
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


def _folder(text):
    if text not in SUITES:
        raise argparse.ArgumentTypeError("not one of %s" % ", ".join(SUITES))
    # discovered() fails a folder that is not in the tree (exit 1); publish/tests is refused here too, a usage error,
    # since test_release_tree.ReleasedTests fails a released test module that joins a path under a directory the
    # release's cut removes (tools/publish/) and never checks that the path exists: this os.path.isdir(PUBLISH_TESTS)
    # is that check (ENROLL_TESTS's is in discovered())
    if text == "publish/tests" and not os.path.isdir(PUBLISH_TESTS):
        raise argparse.ArgumentTypeError("%s is not in this tree: the internal repository's alone"
                                         % _shown(PUBLISH_TESTS))
    return text


def _leg(text):
    k, slash, n = text.partition("/")
    try:
        k, n = int(k), int(n)
    except ValueError:
        slash = None
    if not slash or not 0 <= k < n:
        raise argparse.ArgumentTypeError("not K/N, a leg K from 0 to N - 1 of N legs")
    return k, n


def main(argv=None):
    p = argparse.ArgumentParser(prog="oft.tests.parallel", description=__doc__.split("\n\n")[0])
    p.add_argument("folders", nargs="*", type=_folder, metavar="FOLDER",
                   help="the folders of tests under tools/ to run, in one pool: %s (default: oft/tests)"
                        % ", ".join(SUITES))
    p.add_argument("--jobs", type=_processes,
                   help="processes to run at once (default: every CPU this process may run on)")
    p.add_argument("--leg", type=_leg, metavar="K/N",
                   help="run leg K (from 0) of N: the classes are dealt to the N legs by weight, the heaviest in parts "
                        "and the other classes of a module in groups")
    p.add_argument("--weights", metavar="FILE",
                   help="each class's seconds, a <class><TAB><seconds> line each (<TAB>whole after: never in parts or "
                        "a group), by which the run starts the heaviest first, runs one of more than %g s in parts, "
                        "runs the other classes of a module in groups of that or less, a process each, and, with "
                        "--leg, deals the classes" % CAP)
    p.add_argument("--start", metavar="DIR",
                   help="the directory discovery starts in, as `unittest discover -s DIR` (default: oft/tests)")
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
        return run(a.jobs, out=sys.stderr, suites=[Suite(start, top, None)], leg=a.leg, weights=a.weights,
                   tests_out=sys.stdout)
    suites = [SUITES[f] for f in dict.fromkeys(a.folders or ["oft/tests"])]
    if a.top:
        # without --start, --top is oft/tests' top-level directory, in place of tools/
        suites = [s._replace(top=os.path.abspath(a.top)) if s == SUITES["oft/tests"] else s for s in suites]
    return run(a.jobs, suites=suites, leg=a.leg, weights=a.weights)


if __name__ == "__main__":
    sys.exit(main())
