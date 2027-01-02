"""A sparse workspace that does not hold a proof library (INFRA-1385 R12, A11).

A Legion issue pod writes the libraries its issue names and no other (.legion/hooks/checkout).  A tool
that reads the working tree across units would read an empty place where a library is, so `oft
generate`, a local `oft check` and a local facts run each refuse and name the two commands that add the
library.  After the library is added, each runs as in a full workspace.
"""
import io
import shutil
import tempfile
import unittest

from oft import check, generate, layout
from oft.tests.helpers import git, git_repo, tree

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = (
    "/theories",
    "/tools",
)

UNIT = "zlib/checksum_fuzzer"
LIB = "proofs/zlib/checksum_fuzzer/lib"          # the old layout, which the fixture is in


class SparseWorkspace(unittest.TestCase):

    def setUp(self):
        self.ctx = tree()
        self.t = self.ctx.__enter__()
        self.addCleanup(self.ctx.__exit__, None, None, None)
        self.root = self.t.root
        self.t.write(LIB + "/Statements.v", "(* the proof library *)\n")
        # the library's dune file is generated: render it, so that the tree `oft generate --check` reads is
        # the one the facts produce and a refusal is the only thing these tests change
        self.assertEqual(generate.run(self.root, out=io.StringIO()), 0)
        git_repo(self.root)
        self.facts = tempfile.mkdtemp(prefix="oft-facts-")
        self.addCleanup(shutil.rmtree, self.facts, True)

    def make_sparse(self, hold_the_library):
        """Set git's sparse checkout to the patterns the hook writes, with or without this library.  git
        takes the files off disk and puts them back, as it does in a pod."""
        patterns = ["/*", "!/proofs/*/*/lib/"] + (["/%s/" % LIB] if hold_the_library else [])
        git(self.root, "sparse-checkout", "set", "--no-cone", "--skip-checks", *patterns)

    def generate_check(self):
        out = io.StringIO()
        return generate.run(self.root, check=True, out=out), out.getvalue()

    def facts_run(self, units=(UNIT,)):
        """A local facts run: `python3 -m oft.check --facts-to DIR`, which loads the whole tree."""
        out = io.StringIO()
        return check.run(self.root, list(units), facts_to=self.facts, out=out), out.getvalue()

    def unit_check(self):
        out = io.StringIO()
        return check.run(self.root, [UNIT], parts="findings", out=out), out.getvalue()

    # ------------------------------------------------------------------ a full workspace

    def test_a_full_workspace_is_not_refused(self):
        """Nothing changes where the whole tree is on disk: sparse() is false, so no tool asks any further."""
        self.assertFalse(layout.sparse(self.root))
        self.assertEqual(layout.unwritten_libraries(self.root, [UNIT]), [])
        rc, out = self.generate_check()
        self.assertEqual(rc, 0, out)
        rc, out = self.facts_run()
        self.assertEqual(rc, 0, out)

    # ------------------------------------------------------------------ a library the workspace lacks

    def test_the_missing_library_is_named_with_both_commands(self):
        self.make_sparse(hold_the_library=False)
        self.assertEqual(layout.unwritten_libraries(self.root, [UNIT]), [(UNIT, LIB)])
        said = layout.unwritten_libraries_message("oft check", [(UNIT, LIB)], self.root)
        self.assertIn("jj sparse set --add %s" % LIB, said)
        self.assertIn("git sparse-checkout add /%s/" % LIB, said)
        self.assertIn(UNIT, said)

    def test_generate_refuses_instead_of_writing_partial_output(self):
        """Without the refusal the render would write this library's dune file into a directory the
        workspace does not hold, and --check would report every generated file of it as missing."""
        self.make_sparse(hold_the_library=False)
        rc, out = self.generate_check()
        self.assertEqual(rc, 1, out)
        self.assertIn("oft generate", out)
        self.assertIn("jj sparse set --add %s" % LIB, out)
        self.assertIn("git sparse-checkout add /%s/" % LIB, out)
        self.assertNotIn("differs from its rendering", out)

    def test_a_local_check_of_the_unit_refuses(self):
        self.make_sparse(hold_the_library=False)
        rc, out = self.unit_check()
        self.assertEqual(rc, 1, out)
        self.assertIn("oft check", out)
        self.assertIn("git sparse-checkout add /%s/" % LIB, out)


if __name__ == "__main__":
    unittest.main()
