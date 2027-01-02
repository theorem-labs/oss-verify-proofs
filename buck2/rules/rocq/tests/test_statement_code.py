"""Tests of statement_code.py, the program of rocq_statement_code and rocq_code, and of the stub toolchain's stand-in
compiler (standin.c), which the pod builds here with `cc -static` from its source."""

import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SCRIPT = HERE.parent / "statement_code.py"
STANDIN = HERE / "standin.c"
sys.path.insert(0, str(ROOT / "tools"))

from oft import facts, keys  # noqa: E402

STATEMENTS = """\
(* The statements of a fuzz target. *)
From Stdlib Require Import ZArith.

(** A definition, with a comment (* nested *) inside. *)
Definition halts (n : nat) : Prop :=
  n = n.

Definition label := "a (* string, not a comment *)".
"""


class Scratch(unittest.TestCase):
    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)


class StatementCode(Scratch):
    def setUp(self):
        super().setUp()
        self.pydeps = self.tmp / "pydeps"
        self.pydeps.mkdir()

    def code(self, data: bytes) -> bytes:
        """statement_code.py's output for a Statements.v of data."""
        src, out = self.tmp / "in" / "Statements.v", self.tmp / "out" / "Statements.v"
        src.parent.mkdir(exist_ok=True)
        out.parent.mkdir(exist_ok=True)
        src.write_bytes(data)
        run = subprocess.run([sys.executable, "-I", "-B", str(SCRIPT), "--tools", str(ROOT / "tools"), "--pydeps",
                              str(self.pydeps), str(src), str(out)], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        return out.read_bytes()

    def test_a_comment_and_layout_edit_gives_equal_bytes(self):
        edited = (STATEMENTS.replace("(* The statements of a fuzz target. *)", "(* Other words,\n   on two lines. *)")
                  .replace("  n = n.", "      n   =   n.").replace("\n\n", "\n\n\n"))
        self.assertNotEqual(edited, STATEMENTS)
        self.assertEqual(self.code(edited.encode()), self.code(STATEMENTS.encode()))

    def test_a_code_edit_changes_the_bytes(self):
        edited = STATEMENTS.replace("n = n.", "n = S n.")
        self.assertNotEqual(self.code(edited.encode()), self.code(STATEMENTS.encode()))

    def test_a_string_literal_is_code(self):
        edited = STATEMENTS.replace("a (* string", "a (* String")
        self.assertNotEqual(self.code(edited.encode()), self.code(STATEMENTS.encode()))

    def test_each_byte_read_shape_comes_out_as_its_bytes(self):
        plain = STATEMENTS.encode()
        fixtures = {
            "over facts.MAX_BYTES": plain + b"(*" + b" " * (facts.MAX_BYTES - len(plain)) + b"*)\n",
            "NUL": plain + b"(* \0 *)\n",
            "carriage return": plain.replace(b"\n", b"\r\n"),
            "not UTF-8": plain + b"(* \xff *)\n",
            "quotation": plain + b"Definition q := 0. (* :{{ *)\n",
            "comment open at the end": plain + b"(* open\n",
            "string open at the end": plain + b'Definition s := "open\n',
            "imeout outside comments": plain + b"Definition timeout := 0.\n",
        }
        self.assertEqual(sorted(fixtures), sorted(name for name, _ in keys.BYTE_READ_SHAPES))
        for name, data in fixtures.items():
            with self.subTest(shape=name):
                self.assertEqual(keys.byte_read_shape(data), name)
                self.assertEqual(self.code(data), data)

    def test_the_outputs_sha256_is_the_code_id_of_keys(self):
        repo = self.tmp / "repo"
        unit = repo / "projects" / "p" / "h"
        unit.mkdir(parents=True)
        (unit / "Statements.v").write_text(STATEMENTS)
        git = ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@invalid"]
        for args in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "t"]):
            subprocess.run(git + args, check=True, capture_output=True)
        commit = subprocess.run(git + ["rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
        ids = keys.statement_ids(keys.Attributes(str(repo), commit, ("projects",)), ["projects/p/h"])
        want = ids["projects/p/h/Statements.v"]
        self.assertEqual("code:" + hashlib.sha256(self.code(STATEMENTS.encode())).hexdigest(), want)

    def test_a_folder_through_a_map_whose_paths_are_from_its_own_folder(self):
        srcs = self.tmp / "srcs"
        (srcs / "lib").mkdir(parents=True)
        (srcs / "A.v").write_text("Definition a := 0. (* a *)\n")
        (srcs / "lib" / "B.v").write_text("Definition   b := 1.\n")
        maps = self.tmp / "elsewhere" / "deep"
        maps.mkdir(parents=True)
        (maps / "map.json").write_text(json.dumps({"A.v": "../../srcs/A.v", "lib/B.v": ["../../srcs/lib/B.v"]}))
        out = self.tmp / "code"
        work = self.tmp / "work"
        work.mkdir()
        run = subprocess.run([sys.executable, "-I", "-B", str(SCRIPT), "--tools", str(ROOT / "tools"), "--pydeps",
                              str(self.pydeps), "--map", str(maps / "map.json"), "--out", str(out)],
                             capture_output=True, text=True, cwd=work)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual((out / "A.v").read_bytes(), b"Definition a := 0.")
        self.assertEqual((out / "lib" / "B.v").read_bytes(), b"Definition b := 1.")


BASE = """\
(* A file of a theory. *)
Lemma l : True.
Proof.
  exact I.
Qed.

Definition d := 0.
"""

# Each edit of BASE, and which of the stand-in's outputs it changes.
EDITS = {
    "comment": (BASE.replace("A file of a theory.", "Other words,\nover two lines."), set()),
    "comment line above a definition": (BASE.replace("Definition d", "(* about d *)\nDefinition d"), set()),
    "nested comment": (BASE.replace("Qed.\n", "Qed.\n(* outer (* inner *) still outer *)\n"), set()),
    "Proof. inside a comment": (BASE.replace("Lemma l", "(* Proof. exact I. Qed. *)\nLemma l"), set()),
    "statement": (BASE.replace("Lemma l : True.", "Lemma l : True /\\ True."), {"interface"}),
    "proof": (BASE.replace("exact I.", "apply I."), {"vo"}),
    "layout inside a proof": (BASE.replace("  exact I.", "    exact I."), {"vo"}),
}


class StandIn(Scratch):
    @classmethod
    def setUpClass(cls):
        cls.bin_dir = pathlib.Path(tempfile.mkdtemp())
        cls.standin = cls.bin_dir / "standin"
        subprocess.run(["cc", "-static", "-O2", "-Wall", "-Werror", "-o", str(cls.standin), str(STANDIN)], check=True)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.bin_dir)

    def compile(self, text, interface=True):
        """{output: bytes} of the stand-in's compile of text as T/A.v, run as the launcher runs it."""
        work = self.tmp / ("w%d" % len(list(self.tmp.iterdir())))
        (work / "src" / "T").mkdir(parents=True)
        (work / "src" / "T" / "A.v").write_text(text)
        flags = ["-q", "-w", "-notation-overridden"] + (["-write-interface"] if interface else [])
        run = subprocess.run([str(self.standin), "compile"] + flags + ["-R", "src/T", "T", "src/T/A.v"],
                             cwd=work, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        outs = {"vo": "A.vo", "glob": "A.glob", "interface": "A.vos"}
        return {k: (work / "src" / "T" / f).read_bytes() for k, f in outs.items() if (work / "src" / "T" / f).exists()}

    def test_each_edit_changes_the_outputs_it_should(self):
        base = self.compile(BASE)
        self.assertEqual(sorted(base), ["glob", "interface", "vo"])
        for name, (text, changed) in EDITS.items():
            with self.subTest(edit=name):
                self.assertNotEqual(text, BASE)
                got = self.compile(text)
                self.assertEqual({k for k in ("vo", "interface") if got[k] != base[k]}, changed)

    def test_without_the_interface_flag_no_interface_is_written(self):
        self.assertEqual(sorted(self.compile(BASE, interface=False)), ["glob", "vo"])

    def test_a_missing_source_fails(self):
        run = subprocess.run([str(self.standin), "compile", "-q", "src/T/Missing.v"], cwd=self.tmp,
                             capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("Missing.v", run.stderr)

    def test_each_print_assumptions_redirect_writes_a_closed_list_in_the_working_folder(self):
        """A wrapper of the unit check, compiled by the stand-in as a stub unit's check compiles it: each line
        `Redirect "<name>" Print Assumptions <term>.` writes <name>.out in the working folder with what Rocq prints
        for a term that assumes nothing; a commented one writes nothing, and nor does a file with no such line."""
        work = self.tmp / "wrapper"
        (work / "wrap").mkdir(parents=True)
        (work / "wrap" / "Wrapper.v").write_text(
            'Require X.\nDefinition certified := X.y.\nRedirect "assumptions" Print Assumptions certified.\n'
            '  Redirect "one_lemma" Print Assumptions X.l.\n(* Redirect "commented" Print Assumptions X.c. *)\n')
        run = subprocess.run([str(self.standin), "compile", "-w", "-all", "-Q", "wrap", "Wrap.x", "wrap/Wrapper.v"],
                             cwd=work, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(sorted(p.name for p in work.glob("*.out")), ["assumptions.out", "one_lemma.out"])
        for name in ("assumptions.out", "one_lemma.out"):
            self.assertEqual((work / name).read_text(), "Closed under the global context\n")
        self.compile(BASE)
        self.assertEqual(list(self.tmp.glob("w[0-9]*/**/*.out")), [])


if __name__ == "__main__":
    unittest.main()
