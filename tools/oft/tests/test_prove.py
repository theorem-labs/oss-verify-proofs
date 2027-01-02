"""prove.py (oft prove, ./theorem prove): between a base and a head commit of one fuzz target, the class of each
function of each build, each contract's state, and the source lines of each function that changed, in one report."""
import os
import subprocess
import unittest

from oft import prove, symbols
from oft.tests.helpers import THEOREM, tree
from oft.tests.test_contracts import (CONTRACT_LIB, CRC, ENTRY, FACT, LIB, STATE, TABLE, contract_repo, put_row,
                                      rebuild_fact)
from oft.tests.test_keys import UNIT, commit

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/oft",
    "/theorem",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/findings",
    "fixtures/tree",
)
TEST_NAMED = (
    "/.gitattributes",
    ".",
)

LLVM = "plain:LLVMFuzzerTestOneInput"


def add_row(t, sym):
    """Add sym to UNIT's plain symbol fact (test_contracts.rebuild_fact)."""
    rebuild_fact(t, FACT, lambda rows: rows + [sym])


def func(name, address, label, lines="-"):
    """A stand-in function of 8 bytes: label marks its exact and its masked bytes."""
    return symbols.Sym(name, "func", address, 8, label * 32, label[::-1] * 32, "-", lines)


def contract(r, path):
    return next(c for c in r.contracts if c["file"] == path)


def states(r):
    return {c["file"]: c["state"] for c in r.contracts}


def unchanged(*paths):
    return {p: "unchanged" for p in paths}


def fn(name, cls, lines="-"):
    """A function of the plain build as a contract's row of the report lists it."""
    return {"build": "plain", "name": name, "class": cls, "lines": lines}


def components(row):
    """The names of the work-key components of a contract's row that differ from the base's, or None."""
    return None if row["changed"] is None else [c["component"] for c in row["changed"]]


class Prove(unittest.TestCase):
    """The fixture: test_contracts.contract_repo, four contracts of zlib/checksum_fuzzer (entry names
    LLVMFuzzerTestOneInput, crc names crc32_z.llvm.42 and .got, table names crc_table, state names _start, g_file_len
    and .bss) and the plain build's stand-in symbol fact, at a base commit and at a head commit."""

    def report(self, t, base, head):
        return prove.report(t.root, UNIT, base, head)

    def test_a_changed_function_marks_its_contract_needs_work(self):
        """A function a contract names whose instructions are other (changed), new (added) or gone (removed): the
        contract needs work, and why names the function and its class.  A contract that names a function the head
        lacks has no work key there; the function is the one the base's symbol fact gives that name."""
        with tree() as t:
            base = contract_repo(t)
            put_row(t, "LLVMFuzzerTestOneInput", exact="1e" * 32, masked="2d" * 32, lines="fuzz/checksum.c:3-9")
            r = self.report(t, base, commit(t))
            self.assertEqual(states(r), dict(unchanged(CRC, STATE, TABLE), **{ENTRY: "needs work"}))
            entry = contract(r, ENTRY)
            self.assertEqual((entry["why"], components(entry), entry["functions"]),
                             (LLVM + " changed", [LLVM],
                              [fn("LLVMFuzzerTestOneInput", "changed", "fuzz/checksum.c:3-9")]))
        with tree() as t:
            gone = "%s/Prog/gone_c.v" % LIB
            t.write(gone, "Definition G : Z := Symbols.Plain.s_unused.\n")
            base = contract_repo(t)
            put_row(t, "unused")
            r = self.report(t, base, commit(t))
            self.assertEqual(states(r), dict(unchanged(CRC, ENTRY, STATE, TABLE), **{gone: "needs work"}))
            row = contract(r, gone)
            self.assertEqual((row["why"], row["functions"]),
                             ("plain:unused removed; lib/Prog/gone_c.v:1: Symbols.Plain.s_unused cannot be resolved: "
                              "the symbol fact of plain has no row that Symbols.v names s_unused",
                              [fn("unused", "removed")]))
        with tree() as t:
            new = "%s/Prog/new_c.v" % LIB
            t.write(new, "Definition N : Z := Symbols.Plain.s_newfn.\n")
            base = contract_repo(t)
            add_row(t, func("newfn", 0x11320, "7a", "zlib/new.c:1-4"))
            r = self.report(t, base, commit(t))
            self.assertEqual(states(r), dict(unchanged(CRC, ENTRY, STATE, TABLE), **{new: "needs work"}))
            self.assertEqual(contract(r, new)["why"],
                             "plain:newfn added; at the base: lib/Prog/new_c.v:1: Symbols.Plain.s_newfn cannot be "
                             "resolved: the symbol fact of plain has no row that Symbols.v names s_newfn")
            self.assertEqual(contract(r, new)["functions"], [fn("newfn", "added", "zlib/new.c:1-4")])

    def test_a_changed_contract_file_is_a_changed_contract(self):
        """A contract whose own file changed, or is new, is a changed contract, whatever else changed with it: also one
        with no work key, and one whose checkout attributes alone changed (its key's contract component)."""
        with tree() as t:
            base = contract_repo(t)
            t.write(TABLE, CONTRACT_LIB["Prog/table_c.v"] + "Definition TABLE_END : Z := TABLE + 1.\n")
            t.write(ENTRY, CONTRACT_LIB["Prog/entry_c.v"] + "(* the entry's contract, changed *)\n")
            put_row(t, "LLVMFuzzerTestOneInput", exact="1e" * 32, masked="2d" * 32)
            added = "%s/Prog/added_c.v" % LIB
            t.write(added, "Definition A : Z := Symbols.Plain.s_crc_table.\n")
            r = self.report(t, base, commit(t))
            self.assertEqual(states(r), dict(unchanged(CRC, STATE),
                                             **{p: "changed contract" for p in (TABLE, ENTRY, added)}))
            self.assertEqual({p: contract(r, p)["why"] for p in (TABLE, ENTRY, added)},
                             {TABLE: "the contract file changed",
                              ENTRY: "the contract file changed; %s changed" % LLVM,
                              added: "the contract file is new"})
            self.assertEqual(contract(r, added)["changed"], None)
        with tree() as t:
            whole = "%s/Prog/import_c.v" % LIB
            t.write(whole, "Import Symbols.Plain.\nDefinition E : Z := s_LLVMFuzzerTestOneInput.\n")
            base = contract_repo(t)
            t.write(whole, "Import Symbols.Plain.\nDefinition E : Z := s_crc32_z_llvm_42.\n")
            t.write(".gitattributes", t.read(".gitattributes") + "%s eol=crlf\n" % STATE)
            r = self.report(t, base, commit(t))
            self.assertEqual(states(r), dict(unchanged(CRC, ENTRY, TABLE),
                                             **{whole: "changed contract", STATE: "changed contract"}))
            self.assertEqual({p: (contract(r, p)["why"], components(contract(r, p))) for p in (whole, STATE)},
                             {whole: ("the contract file changed; lib/Prog/import_c.v:1: Symbols.Plain is used as a "
                                      "module, so the names it brings into scope cannot be read", None),
                              STATE: ("the contract file changed", ["contract"])})

    def test_a_contract_with_no_work_key_is_unknown(self):
        """No function it names changed, and its work key cannot be computed at the head, or at the base: why carries
        the reason."""
        with tree() as t:
            base = contract_repo(t)
            put_row(t, "_start")
            r = self.report(t, base, commit(t))
            self.assertEqual(states(r), dict(unchanged(CRC, ENTRY, TABLE), **{STATE: "unknown"}))
            self.assertEqual(contract(r, STATE)["why"], "lib/Prog/state_c.v:1: Symbols.Plain.s__start cannot be "
                                                        "resolved: the symbol fact of plain has no row that Symbols.v "
                                                        "names s__start")
        with tree() as t:
            obj = "%s/Prog/obj_c.v" % LIB
            t.write(obj, "Definition O : Z := Symbols.Plain.s_g_new.\n")
            base = contract_repo(t)
            add_row(t, symbols.Sym("g_new", "object", 0x15010, 8, "-", "-", "-", "-"))
            r = self.report(t, base, commit(t))
            self.assertEqual(states(r), dict(unchanged(CRC, ENTRY, STATE, TABLE), **{obj: "unknown"}))
            self.assertEqual(contract(r, obj)["why"], "at the base: lib/Prog/obj_c.v:1: Symbols.Plain.s_g_new cannot "
                                                      "be resolved: the symbol fact of plain has no row that "
                                                      "Symbols.v names s_g_new")

    def test_the_same_commit_as_base_and_head_changes_nothing(self):
        with tree() as t:
            head = contract_repo(t)
            r = self.report(t, "HEAD", "HEAD")
            self.assertEqual((r.base, r.head), (head, head))
            self.assertEqual({c: n for c, n in r.counts.items() if n}, {"identical": 3})
            self.assertEqual(set(states(r).values()), {"unchanged"})
            self.assertIn("No function changed, was added or was removed.", prove.markdown(r))

    def test_theorem_passes_its_arguments_to_oft(self):
        with tree() as t:
            base = contract_repo(t)
            put_row(t, "LLVMFuzzerTestOneInput", exact="1e" * 32, masked="2d" * 32, lines="fuzz/checksum.c:3-9")
            head = commit(t)
            done = subprocess.run([THEOREM, "--root", t.root, "prove", UNIT, "--base", base, "--head", head],
                                  capture_output=True, text=True)
            self.assertEqual((done.returncode, done.stderr), (0, ""))
            self.assertEqual(done.stdout, prove.markdown(self.report(t, base, head)))


class WithSymbolFacts(unittest.TestCase):
    """prove.with_symbol_facts: whether each unit has a symbol fact at the base or at the head.  prove.yml's job
    reports and posts only on a unit that has one."""

    def test_a_symbol_fact_at_either_commit_counts(self):
        with tree() as t:
            with_fact = contract_repo(t)
            os.remove(t.path(FACT))
            without = commit(t)
            for base, head in ((with_fact, without), (without, with_fact), (with_fact, with_fact)):
                with self.subTest(base=base, head=head):
                    self.assertEqual(prove.with_symbol_facts(t.root, [UNIT, "json/fuzzer-parse_bjdata"], base, head),
                                     [(UNIT, True), ("json/fuzzer-parse_bjdata", False)])
            self.assertEqual(prove.with_symbol_facts(t.root, [UNIT], without, without), [(UNIT, False)])
            self.assertEqual(prove.with_symbol_facts(t.root, [], without, without), [])

    def test_a_unit_or_a_commit_that_does_not_exist_is_refused(self):
        with tree() as t:
            head = contract_repo(t)
            with self.assertRaises(prove.keys.NoKey):
                prove.with_symbol_facts(t.root, [UNIT], "no-such-ref", head)
            for unit in ("zlib", "zlib/a/b", "../x", "zlib/.."):
                with self.subTest(unit=unit), self.assertRaises(ValueError):
                    prove.with_symbol_facts(t.root, [unit], head, head)


if __name__ == "__main__":
    unittest.main()
