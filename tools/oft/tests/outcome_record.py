"""unittest, run so that its output records each test case: its id, its outcome, and its seconds or "not run".

    python <this file> <the arguments of python -m unittest>

is `python -m unittest <the arguments> -v --durations 0` (Python 3.12 or later), whatever verbosity and durations the
arguments ask for, whose list of durations also names, as "not run", each case unittest never timed: it times only a
case it runs, not one a skip decorator skips.  pr.yml's tests job runs the publishing tools' tests so;
test_enroll_tools.py and test_budgetwit_tools.py run their inner suites so; and parallel.py runs each class with its
Runner.  One runner, so that every part of that job's log records its cases alike.

It imports as `python -m unittest` does.  Python puts the directory of the script it runs first on sys.path, where
`-m` puts the working directory, and adds nothing else for either; this file puts the working directory in that
place before it imports anything but sys and os, which no file on sys.path stands in for (the interpreter carries
them, built in and frozen in).  With -P, -I or PYTHONSAFEPATH, Python puts neither directory there, and this file
puts none.  So no module of tools/oft/tests/, and no oft package, comes with it: the publishing tools' tests choose
their oft themselves (OSSV_REVIEWED_OFTS and the base's tools).  It imports the standard library alone.

parallel.py runs each class of a --start directory as

    python <this file> --top DIR --report FILE <module.Class>

whose two options come before the arguments of python -m unittest: --top puts DIR first on sys.path where it is not
there yet, as `python -m unittest discover -t DIR` puts its top-level directory, so that the class's tests import as
under that command, and --report writes the run's counts and the id of each test that failed to FILE, as JSON.

It is under tools/oft/tests/, beside parallel.py, for that file's reason: keys.NOT_THE_CHECKER names oft/tests/, so
this file and a change to it re-key no fuzz target.
"""
import os
import sys

if __name__ == "__main__" and not sys.flags.safe_path:
    sys.path[0] = os.getcwd()

import unittest  # noqa: E402

# the file --report names, where a run as this file's main writes its counts
REPORT = None


class Runner(unittest.TextTestRunner):
    """unittest's runner at -v --durations 0 (each case's id and outcome, and its seconds in the list of durations),
    whatever verbosity and durations it is given, whose list also names, as "not run", each case unittest never
    timed.  With a report file (`report`, else REPORT), a run also writes there, as JSON, the number of tests it ran,
    the number it skipped, and the id of each test that failed, raised or passed where it was to fail."""

    def __init__(self, stream=None, report=None, **options):
        super().__init__(stream, **dict(options, verbosity=2, durations=0))
        self.report = REPORT if report is None else report

    def run(self, test):
        result = super().run(test)
        if self.report is not None:
            import json
            failed = [t.id() for t, _ in result.errors + result.failures] + [t.id() for t in result.unexpectedSuccesses]
            with open(self.report, "w", encoding="utf-8") as f:
                json.dump({"tests": result.testsRun, "skipped": len(result.skipped), "failed": failed}, f)
        return result

    def _printDurations(self, result):
        # Python 3.12's own list, slowest first, with each untimed case after it (its own prints no list at all where
        # no case was timed)
        timed = sorted(result.collectedDurations, key=lambda d: d[1], reverse=True)
        names = {test for test, _ in timed}
        lines = ["%-10s %s" % ("%.3fs" % seconds, test) for test, seconds in timed]
        lines += ["%-10s %s" % ("not run", test) for test in (str(t) for t, _ in result.skipped) if test not in names]
        if lines:
            self.stream.writeln("Slowest test durations")
            self.stream.writeln(result.separator2)
            for line in lines:
                self.stream.writeln(line)
            self.stream.writeln()


if __name__ == "__main__":
    # parallel.py's two options, before the arguments of python -m unittest
    while sys.argv[1:2] in (["--top"], ["--report"]) and len(sys.argv) > 2:
        if sys.argv[1] == "--top":
            top = os.path.abspath(sys.argv[2])
            if top not in sys.path:
                sys.path.insert(0, top)
        else:
            REPORT = sys.argv[2]
        del sys.argv[1:3]
    # the name unittest's own __main__ gives itself, in its usage and its errors
    sys.argv[0] = os.path.basename(sys.executable) + " -m unittest"
    unittest.main(module=None, testRunner=Runner)
