#!/usr/bin/env python3
"""tests/test_check.py: tests/check.sh and tests/negative.py fail when a control does not do what it claims.

    python3 tests/test_check.py        (from the repository root)

tests/check.sh runs it with the controls, but not with --scripted.

Each test of check.sh copies it into a temporary tree that holds what the script requires: the .vo files of a built
tree, toolchain/allowed-axioms.txt, two positive controls, one negative control and an instance control of
tests/instances/ that needs no Rocq.  A stand-in `rocq` comes first on PATH, and a stand-in tests/negative.py prints
the line of a refused control.  The tree's own tests/test_check.py is empty, so check.sh does not start this file again.
"""
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

TEST_DATA = ("check.sh", "negative.py", "/tools/oft/check.py", "/tools/oft/phrasebook.yaml")
TEST_FOLDERS = ("instances/no_lemma",)
TEST_NAMED = (".", "instances", "negative", "proofs", "test_check.py", "toy", "/toolchain", "/tools")

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)

# `rocq dep -sort ... FILES` prints the files.  The compile of a wrapper writes ./assumptions.out: the candidate's
# `STUB-AXIOM <name>` as an axiom, else "Closed under the global context".
ROCQ = r'''#!/usr/bin/env python3
import os, re, sys
args = sys.argv[1:]
if args[0] == "dep":
    print(" ".join(a for a in args if a.endswith(".v")))
elif os.path.basename(args[-1]) == "Wrapper.v":
    cand = next(args[i - 1] for i, a in enumerate(args) if a.startswith("Candidate.") and args[i - 2] == "-Q")
    axiom = re.search(r"STUB-AXIOM (\w+)", open(os.path.join(cand, "Proof.v")).read())
    with open("assumptions.out", "w") as out:
        out.write("Axioms:\nCandidate.Proof.%s : False\n" % axiom.group(1) if axiom
                  else "Closed under the global context\n")
'''
REFUSED = "print('REFUSED negative/axiom at axioms (cheat)')\nprint('refused:1')\n"
NOT_REFUSED = "print('BROKEN  negative/axiom')\nprint('refused:0')\n"


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


class Controls(unittest.TestCase):

    def run_check(self, proof="", negative=REFUSED):
        """check.sh --part build+controls on the tree whose second positive control is proof, and whose
        tests/negative.py is negative: (its exit status, its output)."""
        root = tempfile.mkdtemp(prefix="test-check-")
        self.addCleanup(shutil.rmtree, root, True)
        os.makedirs(os.path.join(root, "tests", "negative", "axiom"))
        shutil.copy2(os.path.join(HERE, "check.sh"), os.path.join(root, "tests", "check.sh"))
        write(os.path.join(root, "tests", "negative.py"), negative)
        write(os.path.join(root, "tests", "test_check.py"), "")
        shutil.copytree(os.path.join(HERE, "instances", "no_lemma"),
                        os.path.join(root, "tests", "instances", "no_lemma"))
        os.symlink(os.path.join(REPO, "tools"), os.path.join(root, "tools"))
        write(os.path.join(root, "toolchain", "allowed-axioms.txt"), "# allowed\nStdlib.Logic.Classical_Prop.classic\n")
        for vo in ("theories/Shapes.vo", "theories/Images.vo", "tests/toy/exit0/Statements.vo",
                   "tests/toy/exit0/Images.vo"):
            write(os.path.join(root, "_build", "default", vo), "")
        for stmt, text in (("closed", ""), ("other", proof)):
            write(os.path.join(root, "tests", "proofs", "toy", "exit0", stmt, "Proof.v"), text)
        rocq = os.path.join(root, "stub-bin", "rocq")
        write(rocq, ROCQ)
        os.chmod(rocq, 0o755)
        r = subprocess.run(["bash", "tests/check.sh", "--part", "build+controls"], cwd=root,
                           env=dict(os.environ, PATH=os.path.dirname(rocq) + os.pathsep + os.environ["PATH"],
                                    TMPDIR=root),
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600)
        return r.returncode, r.stdout

    def test_controls_that_do_what_they_claim_pass(self):
        rc, out = self.run_check()
        self.assertEqual(rc, 0, out)

    def test_a_positive_control_that_assumes_an_axiom_fails_the_script(self):
        rc, out = self.run_check(proof="(* STUB-AXIOM cheat *)\n")
        self.assertEqual(rc, 1, out)
        self.assertIn("FAIL    toy/exit0/other (holds): refused at axioms; see ", out)
        self.assertIn("positive controls passed: 1 of 2", out)

    def test_a_negative_control_that_is_not_refused_or_is_gone_fails_the_script(self):
        """tests/negative.py that refuses none, and this repository's own on a tree with one of its folders."""
        with open(os.path.join(HERE, "negative.py"), encoding="utf-8") as f:
            real = f.read()
        for negative, said in ((NOT_REFUSED, "negative controls refused as claimed: 0 of 1"),
                               (real, "negative.py: tests/negative/ holds 1 controls, not ")):
            with self.subTest(said=said):
                rc, out = self.run_check(negative=negative)
                self.assertEqual(rc, 1, out)
                self.assertIn(said, out)


class Judge(unittest.TestCase):

    def test_a_control_counts_as_refused_only_by_a_verdict_for_its_own_reason(self):
        sys.path.insert(0, os.path.join(REPO, "tools"))
        self.addCleanup(sys.path.remove, os.path.join(REPO, "tools"))
        spec = importlib.util.spec_from_file_location("negative", os.path.join(HERE, "negative.py"))
        negative = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(negative)
        said = ("FAIL projects/toy/c/proofs/plain_halts: axioms outside the allowlist: cheat\nCOMPILED 7 file(s)\n"
                "oft check: 1 step(s) passed, 1 failed; work files in /w\n")
        for case, because, rc, more, want in (("accepted", "cheat", 0, "", "FAIL"),
                                              ("the right reason", "cheat", 1, "", "REFUSED"),
                                              ("a wrong reason", "other", 1, "", "BROKEN"),
                                              ("no verdict", "cheat", 7, "VOID: x; NOT A VERDICT\n", "BROKEN")):
            with self.subTest(case=case):
                line = negative.judge("c", {"refused_at": "axioms", "because": because}, rc, said + more)
                self.assertEqual(line.split()[0], want, line)
                self.assertIn(more.strip(), line)


if __name__ == "__main__":
    unittest.main()
