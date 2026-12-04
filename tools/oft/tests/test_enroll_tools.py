"""tools/enroll/tests, run as one test of the tools' own, so that a run of tools/oft/tests runs them too.

tools/enroll/'s tests load their scripts by path (none of them is a package), so this class runs them as their own
unittest discovery, from the repository root, in a process of its own, as outcome_record.py records it: each test's
id, outcome and seconds, or "not run".  It prints that whole output where they pass, fails, with it in the failure
message, when any of them fails, and skips in a tree with no tools/enroll/tests (the public repository).  That is how
`python3 -B -m unittest discover -s oft/tests -t .` runs them.  oft.tests.parallel, the runner of pr.yml's test jobs,
runs neither this class nor that one process where the folder is in the tree: its run of tools/oft/tests leaves the
class out, and its run of tools/enroll/tests runs that folder in its pool of processes (a test class, a part of one or
a group of a module's classes each) and reports this class's one test in its place, passed exactly when every class
of the folder passed (parallel.py says how).
"""
import os
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ENROLL_TESTS = os.path.join(TOOLS, "enroll", "tests")


class EnrollTools(unittest.TestCase):
    def test_tools_enroll_tests_pass(self):
        if not os.path.isdir(ENROLL_TESTS):
            self.skipTest("this tree has no tools/enroll/tests")
        # imported here, not at the top: oft.tests.parallel imports this module for ENROLL_TESTS and EnrollTools, and
        # test_parallel imports oft.tests.parallel, so the import at the top fails where this module loads first (as
        # under `python -m oft.tests.parallel`), and would bring test_parallel's imports, lint among them, into every
        # process of the pool
        from oft.tests import test_parallel

        test_parallel.recorded_run_passes(self, "discover", "-s", ENROLL_TESTS)


if __name__ == "__main__":
    unittest.main()
