"""The tests of tools/oft.

Importing this package gives the process a TMPDIR of its own, removed when the process ends, so that a run of these
tests leaves nothing behind on a shared box (INFRA-1547; tmpdir.py says why, and what to set to keep it).
This is the one place every runner of these tests reaches before any test module: `unittest discover`, `unittest`
given a test's id (pr.yml's whole_tree_lint job), the parallel runner that pr.yml's tests job runs them in, and pytest
all import the package first.
"""
import os

from oft.tests import tmpdir

TMPDIR = tmpdir.own_tmpdir()

# With GIT_DIR from the caller's shell, the git of a test's throwaway repository commits to and resets the repository
# that it names, and with GIT_COMMON_DIR or GIT_OBJECT_DIRECTORY it writes its objects there
for variable in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY",
                 "GIT_NAMESPACE"):
    os.environ.pop(variable, None)
