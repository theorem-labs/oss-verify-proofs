"""The rendering driver runs under the audit without trusting oft's command dispatcher."""
import os
import subprocess
import sys
import tempfile
import unittest

import test_generators as generators
import test_projects as projects

TEST_DATA = ("/buck2/checker_files.bzl", "../audit.py", "../dune.py", "../facts_inputs.py", "../generators.bzl",
             "../golden.bzl", "../projects.py", "../rendered.py", "/.buckconfig", "/BUCK")
TEST_PATTERNS = ("/tools/oft/*",)
TEST_FOLDERS = ("/tools/oft/schemas", "/tools/oft/templates", "/tools/oft/tests/fixtures/program",
                "/tools/oft/tests/fixtures/tree")
CUT_SKIP_REASONS = ("no module checker_files: a release's tree, whose cut removes the CI commands",)

DRIVER = "buck2/gen/rendered.py"


def setUpModule():
    if generators.checker_files is None:
        raise unittest.SkipTest(projects.NO_CHECKER_FILES)


def invoke(own, tree, code, record=None):
    return subprocess.run([sys.executable, "-I", "-B", os.path.join(own, "buck2/gen/audit.py"), "--root", own,
        "--generator", DRIVER, "--code", code, "--data", tree, "--wheels", generators.WHEELS,
        *(["--record", record] if record else []), "--", "--root", tree], capture_output=True, text=True, timeout=90)


class Rendered(unittest.TestCase):
    def test_the_audited_driver_checks_the_tree_even_if_the_command_dispatcher_always_passes(self):
        with projects.program_copy() as tree, tempfile.TemporaryDirectory() as raw:
            own = generators.lay_code(os.path.join(raw, "code"))
            code = generators.code_file(os.path.join(raw, "code.txt"))
            dispatcher = os.path.join(own, "tools/oft/__main__.py")
            with open(dispatcher, "w") as output:
                output.write("raise SystemExit(0)\n")
            run = invoke(own, tree.root, code)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            wrong = "projects/toy/prog/Statements.v"
            tree.write(wrong, "wrong rendering\n")
            run = invoke(own, tree.root, code)
            self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
            self.assertIn(wrong + ": differs", run.stdout)
            for rel in ("projects/zlib/checksum_fuzzer/README.md", "projects/toy/prog/proofs/extra/dune"):
                with self.subTest(rel=rel):
                    if rel.endswith("README.md"):
                        with open(tree.path(rel), "a") as output:
                            output.write("x")
                    else:
                        tree.write(rel, "(rocq.theory (name Extra))\n")
                    run = invoke(own, tree.root, code)
                    self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
                    self.assertIn(rel if rel.endswith("README.md") else os.path.dirname(rel), run.stdout)


if __name__ == "__main__":
    unittest.main()
