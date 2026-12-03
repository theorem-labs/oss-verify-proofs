"""The tools' tests across processes: one process per test class.

    cd tools && python3 -m oft.tests.parallel [--jobs N]
    PYTHONPATH=tools python3 -m oft.tests.parallel --start DIR [--top DIR] [--jobs N]

`python3 -B -m unittest discover -s oft/tests -t .` runs the same tests in one
process and is what to use for one class or one test.  This runner is for CI,
where the serial run sits on the critical path of every push: it runs each test
class discovery finds in a process of its own, prints every class's output
whole in one order (the class names, sorted) whatever order the processes
finish in, and exits 1 naming every test that failed.  A class whose process
writes no report -- it was killed, or `unittest` could not import its module --
is itself named as a failure, so nothing is lost without the step failing.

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

The standard library only: the tests job installs tools/oft/requirements.txt
and nothing else.
"""
import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

from oft import lint
from oft.tests import outcome_record

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(os.path.dirname(HERE))          # tools/oft/tests -> tools
# the id unittest gives a module it could not import: the module stands for itself, as its own "class"
FAILED_IMPORT = "unittest.loader._FailedTest."


def _flatten(suite):
    for x in suite:
        if isinstance(x, unittest.TestSuite):
            yield from _flatten(x)
        else:
            yield x


def class_names(start=HERE, top=TOOLS):
    """Every test class `unittest discover` finds under start, sorted, with the number of tests it found in each."""
    suite = unittest.TestLoader().discover(start_dir=start, top_level_dir=top)
    names = {}
    for t in _flatten(suite):
        ident = t.id()
        name = ident[len(FAILED_IMPORT):] if ident.startswith(FAILED_IMPORT) else ident.rsplit(".", 1)[0]
        names[name] = names.get(name, 0) + 1
    return dict(sorted(names.items()))


def _worker(name, report):
    """One test class, in this process: its output to stdout, its counts and every failing test's id to `report`."""
    result = outcome_record.Runner(sys.stdout, report=report).run(unittest.TestLoader().loadTestsFromName(name))
    return 0 if result.wasSuccessful() else 1


def _spawn(name, expected, reports, out, top=TOOLS, as_unittest=False):
    """Run one class in a process of its own; return (name, seconds, its output, its standard error, its report).
    Its standard error is in its output, in the order it was written, but AS_UNITTEST's (--start)."""
    report = os.path.join(reports, name)
    started = time.monotonic()
    # -B: no .pyc beside the tests (oft lint reports a derived file)
    if as_unittest:
        # by its path, with this process's environment: the class's tests import as under `python -m unittest
        # discover -s DIR -t TOP`
        r = subprocess.run([sys.executable, "-B", outcome_record.__file__, "--top", top, "--report", report, name],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    else:
        path = os.pathsep.join(p for p in (top, TOOLS if top != TOOLS else None, os.environ.get("PYTHONPATH")) if p)
        # stderr into stdout: one stream, so the class's output is printed in the order it was written
        r = subprocess.run([sys.executable, "-B", "-m", "oft.tests.parallel", "--one", name, "--report", report],
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                           env=dict(os.environ, PYTHONPATH=path))
    seconds = time.monotonic() - started
    try:
        with open(report, encoding="utf-8") as f:
            got = json.load(f)
    except (OSError, ValueError):
        # no report, whatever the exit status: a sys.exit(0) or os._exit(0) on the way ends the process silently
        got = {"tests": 0, "skipped": 0, "failed": ["%s (its process exited %d and wrote no report; see its output above)"
                                                    % (name, r.returncode)]}
    if r.returncode != 0 and not got["failed"]:
        got["failed"] = ["%s (its process exited %d; see its output above)" % (name, r.returncode)]
    if got["tests"] < expected and not got["failed"]:
        got["failed"] = ["%s (ran %d of the %d test(s) discovery found)" % (name, got["tests"], expected)]
    print("%-4s %6.1fs  %s" % ("FAIL" if got["failed"] else "ok", seconds, name), file=out, flush=True)
    return name, seconds, r.stdout, r.stderr or "", got


def run(jobs=None, out=sys.stdout, progress=sys.stderr, start=HERE, top=TOOLS, tests_out=None):
    """Every class under start, each in a process of its own; its output, then a summary, to out.  With tests_out
    (--start), each class runs as outcome_record.py, run by its path, runs it: its tests' own output goes to tests_out,
    and unittest's to out."""
    names = class_names(start, top)
    if not names:
        # `unittest discover`, which this replaces, exits 5 when no test ran
        print("no test class found under %s" % start, file=out)
        return 1
    jobs = jobs or lint.default_jobs()
    # the classes with the most tests start first, so that a long class does not start last and make the run longer
    order = sorted(names.items(), key=lambda kv: (-kv[1], kv[0]))
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="oft-tests-") as reports:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:   # each thread waits on one process
            done = {r[0]: r for r in pool.map(lambda kv: _spawn(kv[0], kv[1], reports, progress, top,
                                                                tests_out is not None), order)}
    wall = time.monotonic() - started
    tests = skipped = 0
    failed = []
    for name, seconds, output, errors, got in (done[name] for name in names):    # the names' order, whatever the start
        print("%s\n%s (%d test(s), %.1f s)\n%s" % ("=" * 70, name, got["tests"], seconds, "=" * 70), file=out)
        if tests_out is None:
            out.write(output)
        else:
            # the two streams in the order the class's output is read: the tests' own, then unittest's record of them
            out.flush()
            tests_out.write(output)
            tests_out.flush()
            out.write(errors)
        tests += got["tests"]
        skipped += got["skipped"]
        failed += got["failed"]
    print("\nran %d test(s) in %d class(es) over %d process(es) in %.1f s (%d skipped)"
          % (tests, len(names), jobs, wall, skipped), file=out)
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


def main(argv=None):
    p = argparse.ArgumentParser(prog="oft.tests.parallel", description=__doc__.split("\n\n")[0])
    p.add_argument("--jobs", type=_processes,
                   help="processes to run at once (default: every CPU this process may run on)")
    p.add_argument("--start", metavar="DIR",
                   help="the directory discovery starts in, as `unittest discover -s DIR` (default: oft/tests)")
    p.add_argument("--top", metavar="DIR",
                   help="the top-level directory of the test modules (default: the --start directory; without "
                        "--start, tools/)")
    p.add_argument("--one", metavar="CLASS", help=argparse.SUPPRESS)      # one worker, started by run()
    p.add_argument("--report", help=argparse.SUPPRESS)
    a = p.parse_args(argv)
    if a.one:
        return _worker(a.one, a.report)
    start = os.path.abspath(a.start) if a.start else HERE
    top = os.path.abspath(a.top) if a.top else (start if a.start else TOOLS)
    if a.start:
        return run(a.jobs, out=sys.stderr, start=start, top=top, tests_out=sys.stdout)
    return run(a.jobs, start=start, top=top)


if __name__ == "__main__":
    sys.exit(main())
