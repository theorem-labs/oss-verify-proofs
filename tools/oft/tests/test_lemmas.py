"""The list of top lemmas of a whole program's proof library and `oft check --parts lemmas` (OSSV-980, R4; lemmas.py,
check.check_lemmas): the list's form, the audit of what Print Assumptions printed (the outputs Rocq 9.2 wrote,
captured in fixtures/program/assumptions/), and the part on the toy whole program (helpers.program_tree), with
stand-ins for dune and rocq as test_fetch_check.Check runs oft check (test_fetch_check.lemma_tools)."""
import os
import tempfile
import unittest
from unittest import mock

from oft import check, facts, layout, lemmas, yamlio
from oft.tests.helpers import PROGRAM, PROGRAM_LEMMA, PROGRAM_UNIT, REPO, program_lib, program_tree, tree
from oft.tests.test_fetch_check import ASSUMPTIONS, lemma_tools, run

TEST_DATA = (
    "/toolchain/allowed-axioms.txt",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
    "/tools/oft/stackprobe.c",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/program",
    "fixtures/tree",
)
TEST_NAMED = (
    "/common",
    ".",
)

# the stand-in's one allowed axiom (test_fetch_check.Tools prints it for every other wrapper)
ALLOWED = "Corelib.Init.Something.prim"
LIB_MOD = "OssFuzzTheorems.Proofs.toy.prog.lib"


def captured(name):
    """The bytes Rocq wrote, as text, of fixtures/program/assumptions/<name>."""
    return facts.read_raw(os.path.join(ASSUMPTIONS, name))


class Stand(unittest.TestCase):
    """Each case with the stand-ins of lemma_tools on a PATH of its own, as test_fetch_check.Check keeps one."""

    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        self.old_path = os.environ["PATH"]
        self.tl = lemma_tools(self.d.name)

    def tearDown(self):
        os.environ["PATH"] = self.old_path
        self.d.cleanup()

    def toy(self, t, variant="lemmas", lemma_text="", listed=(PROGRAM_LEMMA,)):
        """t with the toy of variant, lemma_text after the lemma of lib/Closed.v and the list naming listed."""
        program_tree(t, variant)
        t.write("toolchain/allowed-axioms.txt", ALLOWED + "\n")
        lib = program_lib(t)
        if lemma_text:
            t.write(lib + "/Closed.v", t.read(lib + "/Closed.v") + lemma_text)
        t.write(lib + "/" + lemmas.LIST, "".join(n + "\n" for n in listed))
        return lib + "/" + lemmas.LIST

    def check(self, t, parts="lemmas", **kw):
        return run(check.run, t.root, [PROGRAM_UNIT], parts=parts, **kw)


class List(Stand):
    """lemmas.parse: one <module>.<lemma> a line, # comments and blank lines, of the list's bytes; a line that is not
    UTF-8 text, a malformed name and a twice-listed one are refused, by oft check (and by lint: test_lint.TopLemmas)."""

    def test_the_list_parses(self):
        text = b"# the top lemmas\n\nClosed.oss980_closed\n  Mem.Heap.alloc_ok  \n# a note\nClosed.other'\n"
        names, refused = lemmas.parse(text)
        self.assertEqual(refused, [])
        self.assertEqual(names, [(3, "Closed.oss980_closed"), (4, "Mem.Heap.alloc_ok"), (6, "Closed.other'")])
        # each module of the list once, in the order of its first name, its lemmas in list order
        self.assertEqual(lemmas.modules([n for _, n in names]),
                         [("Closed", ["oss980_closed", "other'"]), ("Mem.Heap", ["alloc_ok"])])
        with open(os.path.join(PROGRAM, "proofs", "lib", lemmas.LIST), "rb") as f:
            self.assertEqual(lemmas.parse(f.read()), ([(2, PROGRAM_LEMMA)], []))
        self.assertEqual(lemmas.parse(b""), ([], []))   # an empty list names no lemma, and is no error

    def test_a_duplicate_and_a_malformed_name_are_refused(self):
        text = b"Closed.a\nnodot\nClosed.a\nClosed.b # a note\nClosed..c\n1Closed.d\nClosed.e\n"
        names, refused = lemmas.parse(text)
        self.assertEqual(names, [(1, "Closed.a"), (7, "Closed.e")])
        self.assertEqual([n for n, _ in refused], [2, 3, 4, 5, 6])
        self.assertIn("'nodot' is not <module>.<lemma>", refused[0][1])
        self.assertEqual(refused[1][1], "Closed.a is listed twice (line 1 first)")
        # oft check refuses the list, naming each refused line, and compiles nothing of the library for it
        with tree() as t:
            listed = self.toy(t, listed=(PROGRAM_LEMMA, PROGRAM_LEMMA, "nodot"))
            rc, out = self.check(t)
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL lemmas: %s: line 2: Closed.oss980_closed is listed twice (line 1 first); line 3: "
                          "'nodot' is not <module>.<lemma>" % listed, out)
            self.assertNotIn("Wrapper.v", self.tl.calls())

    def test_a_list_that_is_not_utf8_is_refused_with_no_traceback(self):
        """A byte that is not UTF-8 in the list, a comment's line among them (the deep review's M2): the facts phase
        (--facts-to) reads the list with no traceback and writes the names that read, and the lemmas part, from the
        facts or from the tree, refuses the list naming the file and the line, a FAIL judged on its file (never VOID),
        with nothing of the library compiled for it."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            listed = self.toy(t)
            t.write(listed, b"# the top lemmas \xff\nClosed.oss980_closed\n", "wb")
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], facts_to=d)
            self.assertEqual(rc, 0, out)
            self.assertEqual(yamlio.load_file(check.facts_file(d, PROGRAM_UNIT))["top_lemmas"], [PROGRAM_LEMMA])
            refusal = "FAIL lemmas: %s: line 1: the line is not UTF-8 text (byte 0xff at column 18)\n" % listed
            for given in ({}, {"facts_from": d}):
                with self.subTest(given=given):
                    open(self.tl.log, "w").close()
                    rc, out = self.check(t, **given)
                    self.assertEqual(rc, 1, out)
                    self.assertIn(refusal, out)
                    self.assertNotIn("Traceback", out)
                    self.assertNotIn("Wrapper.v", self.tl.calls())


class Audit(Stand):
    """What check_lemmas reads of each lemma's Print Assumptions, and each refusal, which names the lemma."""

    def test_the_audit_reads_each_captured_output(self):
        """The four outputs and the error Rocq 9.2 wrote for the wrapper of fixtures/program/README.md: a closed lemma
        assumes nothing and passes; one that uses proof_irrelevance assumes it, which the allowlist does not hold; an
        Admitted lemma is among its own axioms; a name the library does not define writes an empty file, which is no
        list of assumptions, and its error names its line, which is the line lemmas.wrapper gives that lemma."""
        allowed = check.allowed_axioms(REPO, "toolchain/allowed-axioms.txt")
        self.assertNotIn("Stdlib.Logic.ProofIrrelevance.proof_irrelevance", allowed)
        read = {}
        for out in ("closed", "axiom", "admitted"):
            read[out] = check.wrapper_assumptions(captured(out + ".out"))
        self.assertEqual(read, {"closed": set(), "axiom": {"Stdlib.Logic.ProofIrrelevance.proof_irrelevance"},
                                "admitted": {"Lib.L.admitted_one"}})
        self.assertIsNone(lemmas.judge("Lib.L.closed_one", read["closed"], allowed))
        self.assertEqual(lemmas.judge("Lib.L.axiom_one", read["axiom"], allowed),
                         "assumes axioms outside the allowlist: Stdlib.Logic.ProofIrrelevance.proof_irrelevance")
        self.assertEqual(lemmas.judge("Lib.L.admitted_one", read["admitted"], allowed),
                         "is an axiom (Admitted, Axiom or Parameter), not a lemma whose proof is closed by Qed or "
                         "Defined")
        with self.assertRaises(check.CheckError):
            check.wrapper_assumptions(captured("missing.out"))
        # the captured wrapper's lemmas, in its order: its error's line is the missing name's line of lemmas.wrapper
        text, lines = lemmas.wrapper("Lib", "L", ["closed_one", "axiom_one", "admitted_one", "nothere"])
        at = lemmas.failed_line(captured("missing.err"))
        self.assertEqual((at, lines[at]), (6, "nothere"))
        self.assertEqual(text.split("\n")[:2], ["Require Lib.L.", "Set Printing Fully Qualified."])
        self.assertEqual(text.split("\n")[at - 1], 'Redirect "nothere" Print Assumptions Lib.L.nothere.')
        self.assertIsNone(lemmas.failed_line("Error: not of a wrapper line\n"))

    def test_a_lemma_that_is_admitted_is_refused_and_named(self):
        """An Admitted lemma of the list fails the part, named; the list's closed lemma before it still passes."""
        with tree() as t:
            listed = self.toy(t, lemma_text="\nLemma oss980_admitted : 2 + 2 = 5.\nAdmitted.\n",
                              listed=(PROGRAM_LEMMA, "Closed.oss980_admitted"))
            rc, out = self.check(t)
            self.assertEqual(rc, 1, out)
            self.assertIn("%s: %s: assumptions: closed under the global context\n" % (listed, PROGRAM_LEMMA), out)
            self.assertIn("FAIL lemmas: Closed.oss980_admitted: is an axiom (Admitted, Axiom or Parameter), not a "
                          "lemma whose proof is closed by Qed or Defined\n", out)
            self.assertIn("oft check: 0 step(s) passed, 1 failed", out)

    def test_a_lemma_that_uses_an_axiom_outside_the_list_is_refused_and_named(self):
        with tree() as t:
            listed = self.toy(t, lemma_text="\nFrom Stdlib Require Import ProofIrrelevance.\n"
                                            "Lemma oss980_axiom : forall (P : Prop) (p q : P), p = q.\n"
                                            "Proof. intros P p q. apply proof_irrelevance. Qed.\n",
                              listed=("Closed.oss980_axiom",))
            rc, out = self.check(t)
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL lemmas: Closed.oss980_axiom: assumes axioms outside the allowlist: "
                          "Stdlib.Logic.ProofIrrelevance.proof_irrelevance\n", out)
            # held to the allowlist: with the axiom in it, the lemma passes, and its line counts it
            t.write("toolchain/allowed-axioms.txt", "Stdlib.Logic.ProofIrrelevance.proof_irrelevance\n")
            rc, out = self.check(t)
            self.assertEqual(rc, 0, out)
            self.assertIn("%s: Closed.oss980_axiom: assumptions: 1 axioms, all allowed\n" % listed, out)

    def test_a_lemma_the_library_does_not_define_is_refused_and_named(self):
        """A name the library does not define fails its wrapper's compile on its own line: the refusal names it, says
        its line of the wrapper does not compile and quotes Rocq's error, and names each lemma of the module after it
        as not read; the lemma before it passes.  A module the library does not have fails at its Require: each of its
        lemmas is named."""
        with tree() as t:
            listed = self.toy(t, listed=(PROGRAM_LEMMA, "Closed.oss980_nothere", "Closed.oss980_later", "Nope.x"))
            rc, out = self.check(t)
            self.assertEqual(rc, 1, out)
            self.assertIn("%s: %s: assumptions: closed under the global context\n" % (listed, PROGRAM_LEMMA), out)
            self.assertRegex(out, r"FAIL lemmas: Closed\.oss980_nothere: its line of the wrapper \(Print Assumptions of "
                                  r"it\): does not compile; not read after it: Closed\.oss980_later "
                                  r"\(see \S+/wrapper\.log\)\n")
            self.assertIn("Error: The reference %s.Closed.oss980_nothere was not found in the current environment."
                          % LIB_MOD, out)
            self.assertRegex(out, r"\nNope\.x: not read: the wrapper that requires their module Nope of the library: "
                                  r"does not compile")

    def test_a_wrapper_that_runs_out_of_stack_is_stack_exhausted(self):
        """A wrapper whose compile runs out of stack on a lemma's line (Rocq's `Error: Stack overflow.`) fails that
        lemma as stack exhausted, a class apart from a lemma that does not compile (check._failed_run), with the
        stack the run measured and Rocq's error; the lemmas after it are not read.  (The run's measure of the stack
        goes into the environment: patch.dict takes it out again.)"""
        with tree() as t, mock.patch.dict(os.environ):
            listed = self.toy(t, lemma_text="\nLemma oss980_deep : True.\nProof. (* overflows the stack *) exact I. "
                                            "Qed.\n", listed=(PROGRAM_LEMMA, "Closed.oss980_deep", "Closed.oss980_after"))
            rc, out = self.check(t)
            self.assertEqual(rc, 1, out)
            self.assertIn("%s: %s: assumptions: closed under the global context\n" % (listed, PROGRAM_LEMMA), out)
            self.assertRegex(out, r"FAIL lemmas: Closed\.oss980_deep: its line of the wrapper \(Print Assumptions of "
                                  r"it\): stack exhausted [^\n]*; not read after it: Closed\.oss980_after "
                                  r"\(see \S+/wrapper\.log\)\n")
            self.assertIn("Error: Stack overflow.", out)
            self.assertNotIn("does not compile", out)

    def test_a_lemma_that_is_an_axiom_is_refused(self):
        """A name of the list declared by Axiom or Parameter is no lemma: it is refused, as an Admitted one is."""
        for kind in ("Axiom", "Parameter"):
            with self.subTest(kind=kind), tree() as t:
                self.toy(t, lemma_text="\n%s oss980_assumed : 1 = 1.\n" % kind, listed=("Closed.oss980_assumed",))
                rc, out = self.check(t)
                self.assertEqual(rc, 1, out)
                self.assertIn("FAIL lemmas: Closed.oss980_assumed: is an axiom (Admitted, Axiom or Parameter)", out)


class Check(Stand):
    """The part `lemmas` of oft check on the toy: it builds the library and audits each listed lemma in a wrapper of
    its own, whether the unit has statements or not."""

    def test_the_lemmas_part_compiles_the_library_and_audits_each_lemma(self):
        with tree() as t:
            listed = self.toy(t, listed=(PROGRAM_LEMMA, "Mem.Heap.heap_ok", "Closed.oss980_two"),
                              lemma_text="\nLemma oss980_two : 2 = 2.\nProof. reflexivity. Qed.\n")
            lib = program_lib(t)
            t.write(lib + "/Mem/Heap.v", "Lemma heap_ok : True.\nProof. exact I. Qed.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            rc, out = self.check(t, parts="statements,lemmas")
            self.assertEqual(rc, 0, out)
            calls = self.tl.calls().splitlines()
            # the library, built by dune after the statement side, then one wrapper per module, each compiled once
            lib_build = next(c for c in calls if c.startswith("dune build") and lib + "/Closed.vo" in c)
            self.assertIn(lib + "/Mem/Heap.vo", lib_build)
            wrappers = [c for c in calls if c.startswith("rocq compile") and c.endswith("Wrapper.v")]
            self.assertEqual(len(wrappers), 2, calls)
            self.assertLess(calls.index(lib_build), calls.index(wrappers[0]))
            for c in wrappers:
                self.assertIn(" -Q %s/_build/default/%s %s " % (t.root, lib, LIB_MOD), c)
            texts = []
            for c in wrappers:
                with open(c.split()[-1]) as f:
                    texts.append(f.read())
            self.assertEqual(texts[0].split("\n")[:4], [
                "Require %s.Closed." % LIB_MOD, "Set Printing Fully Qualified.",
                'Redirect "oss980_closed" Print Assumptions %s.Closed.oss980_closed.' % LIB_MOD,
                'Redirect "oss980_two" Print Assumptions %s.Closed.oss980_two.' % LIB_MOD])
            self.assertIn("Require %s.Mem.Heap.\n" % LIB_MOD, texts[1])
            for name in (PROGRAM_LEMMA, "Mem.Heap.heap_ok", "Closed.oss980_two"):
                self.assertIn("%s: %s: assumptions: closed under the global context\n" % (listed, name), out)
            self.assertIn("%s: each of the 3 listed lemma(s) is defined, closed by Qed or Defined, and assumes only "
                          "allowed axioms\n" % listed, out)
            self.assertIn("oft check: 2 step(s) passed, 0 failed", out)

    def test_the_lemmas_part_runs_for_a_unit_with_no_statement(self):
        """The toy with no statement (lemmas) is checked on its lemmas alone, and without --parts on its statements and
        its lemmas; with statements (full) the part runs after them.  A unit with no list (bare) asked for lemmas by
        name fails, as one with no proof asked for proofs does (alone, the part has nothing to check), and without
        --parts has none to check."""
        with tree() as t:
            listed = self.toy(t)
            for parts, steps in (("lemmas", 1), (None, 2)):
                with self.subTest(parts=parts):
                    rc, out = self.check(t, parts=parts)
                    self.assertEqual(rc, 0, out)
                    self.assertIn("%s: %s: assumptions: closed under the global context\n" % (listed, PROGRAM_LEMMA),
                                  out)
                    self.assertIn("oft check: %d step(s) passed, 0 failed" % steps, out)
                    self.assertRegex(out, r"\nCOMPILED [1-9]\d* file\(s\)")
        with tree() as t:
            listed = self.toy(t, variant="full")
            rc, out = self.check(t, parts="statements,lemmas")
            self.assertEqual(rc, 0, out)
            self.assertLess(out.index("statements compiled, each of the 3 listed defined"),
                            out.index("%s: %s: assumptions" % (listed, PROGRAM_LEMMA)))
        with tree() as t:
            program_tree(t, "bare")
            t.write("toolchain/allowed-axioms.txt", ALLOWED + "\n")
            open(self.tl.log, "w").close()   # the calls of this tree's runs alone
            rc, out = self.check(t, parts="statements,lemmas")
            # as test_fetch_check's test_proofs_asked_of_a_unit_with_no_proof_fail: the run compiled nothing, so VOID
            self.assertEqual(rc, check.VOID, out)
            self.assertIn("FAIL %s: nothing to check for part lemmas: the unit has no list of top lemmas "
                          "(top-lemmas.txt in its proof library)" % PROGRAM_UNIT, out)
            rc, out = self.check(t)
            self.assertNotEqual(rc, 0, out)
            self.assertIn("%s: nothing to check for parts lemmas\n" % PROGRAM_UNIT, out)
            rc, out = self.check(t, parts=None)
            self.assertEqual(rc, 0, out)
            self.assertIn("oft check: 1 step(s) passed, 0 failed", out)
            self.assertNotIn("Wrapper.v", self.tl.calls())

    def test_the_facts_carry_the_list_and_a_view_checks_it(self):
        """--facts-to writes the toy's list among its proofs' files and its names as top_lemmas, which a fuzz target's
        facts do not have; --facts-from checks the lemmas part against them, and refuses a view whose list differs
        from the one they were written from, or that holds a list the facts were written without."""
        with tree() as t, tempfile.TemporaryDirectory() as d:
            listed = self.toy(t)
            self.assertEqual(run(check.run, t.root, [PROGRAM_UNIT, "zlib/checksum_fuzzer"], facts_to=d)[0], 0)
            data = yamlio.load_file(check.facts_file(d, PROGRAM_UNIT))
            self.assertEqual(data["top_lemmas"], [PROGRAM_LEMMA])
            self.assertIn(listed, data["sha256"]["proofs"])
            zlib = yamlio.load_file(check.facts_file(d, "zlib/checksum_fuzzer"))
            self.assertNotIn("top_lemmas", zlib)
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="lemmas", facts_from=d)
            self.assertEqual(rc, 0, out)
            self.assertIn("%s: %s: assumptions: closed under the global context\n" % (listed, PROGRAM_LEMMA), out)
            t.write(listed, "")
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="lemmas", facts_from=d)
            self.assertEqual(rc, check.VOID, out)
            self.assertIn("%s differs from the file the facts were written from" % listed, out)
        with tree() as t, tempfile.TemporaryDirectory() as d:
            program_tree(t, "bare")
            t.write("toolchain/allowed-axioms.txt", ALLOWED + "\n")
            self.assertEqual(run(check.run, t.root, [PROGRAM_UNIT], facts_to=d)[0], 0)
            self.assertNotIn("top_lemmas", yamlio.load_file(check.facts_file(d, PROGRAM_UNIT)))
            listed = program_lib(t) + "/" + lemmas.LIST
            t.write(program_lib(t) + "/Closed.v", "Lemma x : True.\nProof. exact I. Qed.\n")
            t.write(listed, "Closed.x\n")
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="statements,lemmas", facts_from=d)
            self.assertEqual(rc, check.VOID, out)
            self.assertIn("%s is not among the files the facts were written from" % listed, out)

    def test_rocqchk_rechecks_the_modules_the_list_names(self):
        """With rocqchk (oft check --rocqchk), once every lemma passed, rocqchk re-checks the library's modules the list
        names, in one run with the wrappers' load path, and holds every assumption of their closures to the allowlist,
        as it does the statements and the proofs; an axiom outside the allowlist fails the part.  Without it, no
        rocqchk runs."""
        with tree() as t:
            listed = self.toy(t, listed=(PROGRAM_LEMMA, "Mem.Heap.heap_ok"))
            lib = program_lib(t)
            t.write(lib + "/Mem/Heap.v", "Lemma heap_ok : True.\nProof. exact I. Qed.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            rc, out = self.check(t)
            self.assertEqual(rc, 0, out)
            self.assertNotIn("rocqchk ", self.tl.calls())
            rc, out = self.check(t, rocqchk=True)
            self.assertEqual(rc, 0, out)
            (chk,) = [c for c in self.tl.calls().splitlines() if c.startswith("rocqchk ")]
            self.assertTrue(chk.endswith(" %s.Closed %s.Mem.Heap" % (LIB_MOD, LIB_MOD)), chk)
            self.assertIn(" -Q %s/_build/default/%s %s " % (t.root, lib, LIB_MOD), chk)
            self.assertIn("%s: each of the 2 listed lemma(s) is defined, closed by Qed or Defined, and assumes only "
                          "allowed axioms; rocqchk over the 2 module(s) of the list: 1 axioms, all allowed\n" % listed,
                          out)
            with tempfile.TemporaryDirectory() as d:
                lemma_tools(d, extra_axiom="Lib.L.outside")
                rc, out = self.check(t, rocqchk=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL lemmas: axioms outside the allowlist: Lib.L.outside\n", out)

    def test_the_wrappers_and_rocqchk_load_the_shared_library_of_a_unit_that_opts_in(self):
        """A library whose proofs folder opts in to the shared proof library, common/ (layout.COMMON_MARKER), holds
        modules that require it, so Rocq loads it with them: the wrapper and rocqchk have its folder in _build on their
        load path.  The control: without the marker neither has.  (The stand-in dune makes no folder of it.)"""
        for opts_in in (True, False):
            with self.subTest(opts_in=opts_in), tree() as t:
                self.toy(t)
                t.write("common/Tiny.v", "Definition tiny := 0.\n")
                if opts_in:
                    lib = program_lib(t)
                    t.write(lib + "/UsesCommon.v", "From OssFuzzTheorems.Common Require Import Tiny.\n")
                    t.write(os.path.join(os.path.dirname(lib), layout.COMMON_MARKER), "")
                self.assertEqual(t.generate(), 0, t.last_output)
                os.makedirs(t.path("_build", "default", "common"))
                open(self.tl.log, "w").close()   # the calls of this tree's run alone
                rc, out = self.check(t, rocqchk=True)
                self.assertEqual(rc, 0, out)
                calls = self.tl.calls().splitlines()
                (wrapper,) = [c for c in calls if c.startswith("rocq compile") and c.endswith("Wrapper.v")]
                (chk,) = [c for c in calls if c.startswith("rocqchk ")]
                q = " -Q %s/_build/default/common OssFuzzTheorems.Common " % t.root
                for call in (wrapper, chk):
                    self.assertEqual(q in call, opts_in, call)

    def test_check_lemmas_takes_the_arguments_its_outside_callers_give_it(self):
        """oft check's own run calls check_lemmas by position, as it calls check_proof, after compile_lib, with the
        library compile_lib built (libs); rocqchk follows libs and the compilation counter is a keyword with a default,
        as on check_proof (test_fetch_check's
        test_the_compile_helpers_keep_the_signatures_their_outside_callers_use)."""
        import inspect
        params = inspect.signature(check.check_lemmas).parameters
        self.assertEqual(list(params), ["root", "h", "allowed", "work", "out", "libs", "rocqchk", "compilation"])
        self.assertIs(params["rocqchk"].default, False)
        self.assertIsNone(params["compilation"].default)


if __name__ == "__main__":
    unittest.main()
