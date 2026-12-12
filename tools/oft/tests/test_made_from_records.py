"""The records step of pr.yml's made_from job (.github/scripts/pr/made-from-records.sh), run as the job runs it
(`bash --noprofile --norc -eo pipefail`, from the top of a checkout that holds base/ and head/) over a temporary
checkout with the real generator and its lexer.  A unit whose build record states a count of its Rocq files that the
tree does not hold ends its --check with exit 7 (STALE_COUNT in dev/licence/made_from.py): the step reports it with an
error of its own and fails the unit, a proofs-only unit as a strict one.  A record whose counts the tree holds passes.
"""
import importlib.util
import json
import os
import shutil
import subprocess
import tempfile
import unittest

from oft.tests.helpers import REPO

SCRIPT = os.path.join(REPO, ".github", "scripts", "pr", "made-from-records.sh")
GENERATOR = os.path.join(REPO, "dev", "licence", "made_from.py")
UNIT = "projects/p/h"
LICENCE = UNIT + "/proofs/provenance/evidence/licence/"


@unittest.skipUnless(os.path.isfile(SCRIPT) and os.path.isfile(GENERATOR), "no .github/scripts/pr/ or dev/licence/")
class StaleBuildRecordCount(unittest.TestCase):
    """The unit holds one .v file, which carries Anthropic's copyright line, and states in provenance/PROVENANCE.md
    that it holds 1 of its N Rocq files."""

    def setUp(self):
        spec = importlib.util.spec_from_file_location("licence_made_from", GENERATOR)
        self.mf = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.mf)
        tmp = tempfile.TemporaryDirectory(prefix="oft-made-from-records-")
        self.addCleanup(tmp.cleanup)
        self.ws = tmp.name
        for side in ("base", "head"):
            for rel in ("dev/licence/made_from.py", self.mf.LEXER):
                os.makedirs(os.path.dirname(os.path.join(self.ws, side, rel)), exist_ok=True)
                shutil.copy(os.path.join(REPO, rel), os.path.join(self.ws, side, rel))
        subprocess.run(["git", "init", "-q", os.path.join(self.ws, "head")], check=True)

    def put(self, rel, text):
        path = os.path.join(self.ws, "head", rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)

    def build(self, rocq_files):
        """The unit, whose build record says that it holds 1 of its ROCQ_FILES Rocq files (the tree holds 1 of 1)."""
        unit_file = ('"""made_from.py of p/h: this unit\'s data for the rule of dev/licence/made_from.py."""\n'
                     "DONORS = ()\nHISTORY = None\n\n" + self.mf.FIXED_BLOCK)
        self.put(LICENCE + "made_from.py", unit_file)
        self.put(LICENCE + "made-from.tsv", self.mf.HEADER + "\n")
        self.put(LICENCE + "first-added.tsv", "path\tfirst_added_commit_time\nlib/Src.v\t1\n")
        self.put(UNIT + "/images/dune", "(rule (targets Pic.v) (action (run true)))\n")
        self.put(UNIT + "/proofs/lib/Src.v", "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: "
                 "Apache-2.0 OR MIT *)\nLemma src_aa : forall x y : nat, x + y = y + x.\n")
        self.put(UNIT + "/proofs/provenance/PROVENANCE.md",
                 f"origin: written here.\n1 of its {rocq_files} Rocq files carry Anthropic's licence header.\n")

    def step(self, strict):
        """The step over the unit, as a strict unit or as a proofs-only unit: (its exit, its output)."""
        env = dict(os.environ, UNITS=json.dumps([UNIT] if strict else []), PROOFS=json.dumps([] if strict else [UNIT]),
                   HOLD="none", KIND="maintainer", RUNNER_TEMP=os.path.join(self.ws, "tmp"))
        os.makedirs(env["RUNNER_TEMP"])
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", SCRIPT], cwd=self.ws, env=env,
                           capture_output=True, text=True)
        shutil.rmtree(env["RUNNER_TEMP"])
        return r.returncode, r.stdout + r.stderr

    def test_a_stale_count_fails_each_kind_of_unit_with_exit_7_and_a_message_of_its_own(self):
        self.build(2)
        for strict in (True, False):
            with self.subTest(strict=strict):
                rc, out = self.step(strict)
                self.assertEqual(rc, 1, out)
                self.assertIn("provenance/PROVENANCE.md:2: '1 of its 2 Rocq files', the tree holds 1 of 1", out)
                [error] = [line for line in out.splitlines() if line.startswith("::error::")]
                self.assertTrue(error.startswith(f"::error::{LICENCE}made_from.py --check exited 7: the unit's build "
                                                 "record (provenance/PROVENANCE.yaml or PROVENANCE.md) states a count"),
                                out)
                self.assertNotIn("the record differs from what its generator gives", out)
                self.assertNotIn("::warning::", out)

    def test_a_build_record_that_cannot_be_read_fails_a_proofs_only_unit_with_the_text_of_exit_1(self):
        self.build(1)
        with open(os.path.join(self.ws, "head", UNIT, "proofs", "provenance", "PROVENANCE.md"), "wb") as f:
            f.write(b"\xff")   # not UTF-8
        rc, out = self.step(False)
        self.assertEqual(rc, 1, out)
        self.assertIn("provenance/PROVENANCE.md cannot be read: ", out)
        self.assertIn(f"{LICENCE}made_from.py --check exited 1: the record differs from what its generator gives "
                      "(the rows + and - above), or a build record could not be read (the message above names it)", out)

    def test_control_a_count_that_the_tree_holds_passes_each_kind_of_unit(self):
        self.build(1)
        for strict in (True, False):
            with self.subTest(strict=strict):
                rc, out = self.step(strict)
                self.assertEqual(rc, 0, out)
                self.assertIn(f"{LICENCE}made_from.py --check: the record matches its generator", out)
                self.assertNotIn("::error::", out)
                self.assertNotIn("::warning::", out)


if __name__ == "__main__":
    unittest.main()
