"""tools/enroll/tests, run by the tools' own test runner, so that pr.yml's tests job runs them.

tools/enroll/'s tests load their scripts by path (none of them is a package), so they run as their own unittest
discovery in a process of their own, as outcome_record.py records it: each test's id, outcome and seconds, or "not
run".  This class prints that whole output where they pass, and fails, with it in the failure message, when any of
them fails.
"""
import os
import unittest

from oft.tests import test_parallel

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ENROLL_TESTS = os.path.join(TOOLS, "enroll", "tests")


class EnrollTools(unittest.TestCase):
    def test_tools_enroll_tests_pass(self):
        if not os.path.isdir(ENROLL_TESTS):
            self.skipTest("this tree has no tools/enroll/tests")
        test_parallel.recorded_run_passes(self, "discover", "-s", ENROLL_TESTS)


if __name__ == "__main__":
    unittest.main()
