"""The tests of tools/oft.

Importing this package gives the process a TMPDIR of its own, removed when the process ends, so that a run of these
tests leaves nothing behind on a shared box (INFRA-1547; tmpdir.py says why, and what to set to keep it).
This is the one place every runner of these tests reaches before any test module: `unittest discover`, `unittest`
given a test's id (pr.yml's whole_tree_lint job), the parallel runner that pr.yml's tests job runs them in, and pytest
all import the package first.
"""
from oft.tests import tmpdir

TMPDIR = tmpdir.own_tmpdir()
