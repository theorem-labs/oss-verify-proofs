"""tools/budgetwit's tests, run by the tools' own test runner, so that pr.yml's tests job runs them.

tools/budgetwit is a package of the repository root (its tests import it as tools.budgetwit and run
`python -m tools.budgetwit`), so each of its test modules runs as its own unittest in a process of its own, from the
repository root; one class here per module, so that oft.tests.parallel runs them at once.  A class fails, with the
module's whole output, when any of its tests fails.  Layer 2 of its group census, and the tests that read a released
unit, are in dev/stream/budgetwit-layer2/ (its LAYER2.md), which only the internal repository has.  The
stream_outside_tests job runs that directory's layer-2 tests (dev/stream/tests/outside_tests.tsv) in every merge queue
group, and a change under tools/budgetwit/ starts the stream tools' jobs, slow and fast, on a pull request, and this job
runs its released-unit tests,
test_released.py: BudgetwitReleased runs them where that file is, and skips, saying so, where it is not.  They read
released.RELEASED_UNITS at released.RELEASED_PIN, the census commit, and not at the change: in the leg of pr.yml's tests
job that runs them (parallel.py --holds says which), the job reads the pin from released.py and checks them out there
into a path of its own, and stream_outside_tests has no such checkout.

Each module runs under outcome_record.py, which records each test's id, outcome and seconds, or "not run"; a class
prints that output where the module passes, as its failure message holds it where the module fails.
"""
import os
import unittest

from oft.tests import test_parallel
from oft.tests.helpers import REPO

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/migration-pin.yaml",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/proof-times.tsv",
)
TEST_FOLDERS = (
    "/tools/budgetwit/carriers",
    "/tools/budgetwit/lean/control",
    "/tools/oft/ci",
    "/tools/oft/schemas",
    "/tools/oft/templates",
)
# What module_names looks for
TEST_SCANS = {"/tools/budgetwit": {"kinds": ("test_*.py",)}}
TEST_NAMED = (
    "/dev",
    "/oft",
    "/tests",
    "/tools",
    "/tools/budgetwit/groups.py",
    ".",
    "fixtures",
)
# The test files whose tests BudgetwitReleased and each _Module class run: their input lists join this file's.
TEST_INNER = ("/tools/budgetwit",)
CUT_SKIP_REASONS = (
    "this tree has no dev/stream/budgetwit-layer2/test_released.py: the tests that read a released unit run only in "
    "the internal repository, and a release carries no dev/stream/",
)

BUDGETWIT = os.path.join(REPO, "tools", "budgetwit")
#: Layer 2 of the group census and the released-unit tests (internal: a release has no dev/stream/).
LAYER2 = os.path.join(REPO, "dev", "stream", "budgetwit-layer2")


class _Module(object):
    """Run tools.budgetwit.<MODULE>'s tests."""
    MODULE = None

    def test_its_tests_pass(self):
        test_parallel.recorded_run_passes(self, "tools.budgetwit." + self.MODULE)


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
    released.RELEASED_PIN, from the checkout of the released units that only this job has, so
    they run here, and the stream_outside_tests job, which runs that directory's other tests, excludes them.  unittest
    discovers the file from the repository root, its directory first on the path, as it imports released.py beside it
    and puts the root on its path for tools.budgetwit itself."""
    MODULE = "test_released"

    def test_its_tests_pass(self):
        if not (os.path.isdir(LAYER2) and os.path.isfile(os.path.join(LAYER2, self.MODULE + ".py"))):
            self.skipTest("this tree has no dev/stream/budgetwit-layer2/test_released.py: the tests that read a "
                          "released unit run only in the internal repository, and a release carries no dev/stream/")
        test_parallel.recorded_run_passes(self, "discover", "-s", LAYER2, "-p", self.MODULE + ".py")


def module_names(directory):
    """The test modules under `directory`, as dotted names from it."""
    return {os.path.relpath(os.path.join(root, name), directory)[:-3].replace(os.sep, ".")
            for root, dirs, names in os.walk(directory) for name in names
            if name.startswith("test_") and name.endswith(".py")}


class BudgetwitModules(unittest.TestCase):
    def test_each_test_module_of_tools_budgetwit_has_its_class_here(self):
        """A test module added under tools/budgetwit runs in pr.yml's tests job only through a class here."""
        here = {c.MODULE for c in globals().values() if isinstance(c, type) and issubclass(c, _Module) and c.MODULE}
        self.assertEqual(module_names(BUDGETWIT), here)


if __name__ == "__main__":
    unittest.main()
