"""contracts.py (oft plan --contracts): the work key of each contract file of a fuzz target, which says which contracts
need an agent after a change, and never a basis for verdict reuse."""
import hashlib
import json
import os
import subprocess
import sys
import unittest

from oft import contracts, layout, names, symbols
from oft.tests.helpers import tree
from oft.tests.test_keys import TOOLS, UNIT, commit, repo

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/findings",
    "fixtures/tree",
)
TEST_NAMED = (
    "/dune-project",
    "/oft",
    "/theories",
    "/toolchain/allowed-axioms.txt",
    "/tools/oft/contracts.py",
    "README.md",
)


# the proof library of UNIT in the fixture's layout, and the module path its files are under
LIB = layout.proof_lib_dir("zlib", "checksum_fuzzer", layout.OLD)
# the fixture's namespace (its release.yaml names none) and the harness theory of UNIT in it
NAMESPACE = names.NAMESPACE_DEFAULT
# four contracts: entry and crc require Lib/Mem.v, which requires Lib/Deep.v (Deep names crc_table by its size);
# table requires nothing, and names nothing else, in a comment; state names what has no bytes: a function of size 0,
# an object and a section with no file contents.  Lib/Other.v no contract requires, and Lib/Old/Deep.v neither: Rocq
# loads the library whose path is the whole name, From prefix and all, when there is one
def contract_lib(namespace=NAMESPACE):
    """CONTRACT_LIB with its Require commands in namespace."""
    lib_module = names.rocq_proof(namespace, "zlib", "checksum_fuzzer", "lib")
    return {
        "Lib/Deep.v": "Definition TABLE_LEN := Symbols.Plain.Size.s_crc_table.\n",
        "Lib/Old/Deep.v": "Definition TABLE_LEN := 1024.\n",
        "Lib/Mem.v": "From %s.Lib Require Import Deep.\nDefinition cell := 8.\n" % lib_module,
        "Lib/Other.v": "Definition other := 1.\n",
        "Prog/entry_c.v": ("From %s.Lib Require Import\n  Mem.\n"
                           "Definition ENTRY : Z := Symbols.Plain.s_LLVMFuzzerTestOneInput.\n" % lib_module),
        # a partly qualified library under a From prefix, as `From Stdlib Require Import Lia` loads
        # Stdlib.micromega.Lia
        "Prog/crc_c.v": ("From %s Require Import Lib.Mem.\n" % namespace
                         + "Definition CRC : Z := Symbols.Plain.s_crc32_z_llvm_42.\n"
                         "Definition GOT : Z := Symbols.Plain.Sec.s_got.\n"),
        "Prog/table_c.v": ("(* From %s.Lib Require Import Other.  Symbols.Plain.s_LLVMFuzzerTestOneInput *)\n"
                           "Definition TABLE : Z := Symbols.Plain.s_crc_table.\n" % lib_module),
        "Prog/state_c.v": ("Definition START : Z := Symbols.Plain.s__start.\n"
                           "Definition LEN : Z := Symbols.Plain.s_g_file_len.\n"
                           "Definition BSS : Z := Symbols.Plain.Sec.s_bss.\n"),
    }


CONTRACT_LIB = contract_lib()
ENTRY, CRC, TABLE, STATE = ("%s/Prog/%s_c.v" % (LIB, n) for n in ("entry", "crc", "table", "state"))
FACT = layout.symbol_fact("zlib", "checksum_fuzzer", "plain")


def contract_repo(t, namespace=NAMESPACE):
    """t as repo() makes it, with contract_lib(namespace) in UNIT's proof library and the stand-in symbol fact of
    UNIT's plain build, with a data object in .bss (no file contents) and a function no contract names added: its first
    commit."""
    for rel, text in contract_lib(namespace).items():
        t.write("%s/%s" % (LIB, rel), text)
    pin, rows = symbols.load(t.path(FACT))
    rows += [symbols.Sym("g_file_len", "object", 0x15008, 8, "-", "-", "-", "-"),
             symbols.Sym("unused", "func", 0x11310, 8, "5f" * 32, "6e" * 32, "-", "-")]
    symbols.write(t.path(FACT), sorted(rows, key=lambda r: (r.address, r.name)), pin)
    return repo(t)


def rebuild_fact(t, path, change):
    """Rewrite the symbol fact at path in t with change ([Sym] -> [Sym]) made to its rows, as a rebuilt binary's: under
    another SHA-256, since in two facts of one SHA-256 no function changed (classify.py)."""
    pin, rows = symbols.load(t.path(path))
    symbols.write(t.path(path), sorted(change(rows), key=lambda r: (r.address, r.name)),
                  hashlib.sha256(pin.encode()).hexdigest())


def put_row(t, name, **fields):
    """Rewrite the row of name in UNIT's plain symbol fact with fields changed (rebuild_fact); with no fields, remove
    it."""
    rebuild_fact(t, FACT, lambda rows: [r._replace(**fields) if r.name == name else r for r in rows
                                        if r.name != name or fields])


def unchanged(*paths):
    return {p: "unchanged from the base" for p in paths}


class ContractKeys(unittest.TestCase):
    """contracts.contract_keys: a work key, which says which contracts need an agent after a change; never a verdict
    key.  A contract's key is its file, the code of the files of the proof library and of the statement library it
    requires, the proof environment (theories/, toolchain/allowed-axioms.txt, the project's dune-project stanzas, the
    harness's statement folder but its source, its pins and its Rocq files), the masked bytes or the size of what it
    names from Symbols.v, the checker and the checker image; never an address, a comment or a file it does not read."""

    def keys(self, t, head, base):
        return contracts.contract_keys(t.root, UNIT, head, base=base)

    def whys(self, t, head, base):
        return {p: r["why"] for p, r in self.keys(t, head, base).items()}

    def test_a_function_with_other_masked_bytes_changes_the_keys_that_name_it(self):
        with tree() as t:
            base = contract_repo(t)
            put_row(t, "LLVMFuzzerTestOneInput", exact="1e" * 32, masked="2d" * 32)
            self.assertEqual(self.whys(t, commit(t), base),
                             dict(unchanged(CRC, STATE, TABLE), **{ENTRY: "changed: plain:LLVMFuzzerTestOneInput"}))

    def test_a_function_whose_targets_are_unresolved_has_no_key(self):
        """`?` targets say that the fact cannot tell what an address immediate of the function points at, so no key
        of it says that a call or a read of it changed: the contract that names it is unknown, never unchanged."""
        with tree() as t:
            base = contract_repo(t)
            put_row(t, "LLVMFuzzerTestOneInput", targets="?")
            got = self.keys(t, commit(t), base)
            self.assertIsNone(got[ENTRY]["key"])
            self.assertEqual(got[ENTRY]["why"], "lib/Prog/entry_c.v:3: Symbols.Plain.s_LLVMFuzzerTestOneInput is a "
                             "function with an address immediate that the symbol fact of plain cannot resolve, so "
                             "no key says what it points at")
            self.assertEqual({p: r["why"] for p, r in got.items() if p != ENTRY}, unchanged(CRC, STATE, TABLE))

    def test_a_changed_contract_file_changes_its_key_alone(self):
        with tree() as t:
            base = contract_repo(t)
            t.write(TABLE, CONTRACT_LIB["Prog/table_c.v"] + "Definition TABLE_END : Z := TABLE + 1.\n")
            self.assertEqual(self.whys(t, commit(t), base),
                             dict(unchanged(CRC, ENTRY, STATE), **{TABLE: "changed: contract"}))

    def test_a_changed_required_file_changes_every_key_that_requires_it(self):
        """Lib/Deep.v is required by Lib/Mem.v, which both entry and crc require: a change to it changes both keys
        and names it, by its path in the proofs folder."""
        with tree() as t:
            base = contract_repo(t)
            t.write("%s/Lib/Deep.v" % LIB, CONTRACT_LIB["Lib/Deep.v"] + "Definition deeper := 0.\n")
            self.assertEqual(self.whys(t, commit(t), base),
                             dict(unchanged(STATE, TABLE), **{p: "changed: lib/Lib/Deep.v" for p in (ENTRY, CRC)}))

    def test_each_part_of_the_proof_environment_is_in_every_key(self):
        """A proof is checked against the core theories, the axiom allowlist, the project's dune-project stanzas
        and its harness's statement library (its dune file): a change to any of them changes every key, with the
        contract files and the symbol facts as they were, and why names it as the build key does."""
        for component, path, text in (("theories", "theories/Extra.v", "Definition extra := 1.\n"),
                                      ("allowed-axioms", "toolchain/allowed-axioms.txt", "Corelib.Init.Other.prim\n"),
                                      ("harness", "projects/zlib/checksum_fuzzer/dune", None),
                                      ("dune-project", "dune-project", None)):
            with self.subTest(component=component), tree() as t:
                base = contract_repo(t)
                if component == "harness":
                    text = t.read(path).replace("(theories Stdlib", "(theories Stdlib Extra")
                elif component == "dune-project":
                    text = t.read(path) + "(generate_opam_files false)\n"
                t.write(path, text)
                self.assertEqual(set(self.whys(t, commit(t), base).values()), {"changed: " + component})

    def test_a_reference_that_cannot_be_resolved_is_unknown(self):
        """A reference to a build with no symbol fact, to a name the fact lacks (gone from the build, or shared by
        two or more of its rows, so that Symbols.v defines no identifier for it), is no part of a key: the contract,
        and each contract that requires the file, has no key, and why says where."""
        no_fact = "cannot be resolved: ubsan has no symbol fact"
        cases = (
            ("a build with no symbol fact", "Prog/u_c.v", "Definition T : Z := Symbols.Ubsan.s_crc_table.\n", None,
             "lib/Prog/u_c.v:1: Symbols.Ubsan.s_crc_table " + no_fact),
            ("a name the fact lacks", "Prog/gone_c.v", "(* x *)\nDefinition G : Z := Symbols.Plain.s_gone.\n", None,
             "lib/Prog/gone_c.v:2: Symbols.Plain.s_gone cannot be resolved: the symbol fact of plain has no row that "
             "Symbols.v names s_gone"),
            ("a section the fact lacks", "Prog/sec_c.v", "Definition G : Z := Symbols.Plain.Sec.Size.s_data.\n", None,
             "lib/Prog/sec_c.v:1: Symbols.Plain.Sec.Size.s_data cannot be resolved: the symbol fact of plain has no "
             "row that Symbols.v names Sec.Size.s_data"),
            ("a name two rows share", "Prog/dup_c.v", "Definition D : Z := Symbols.Plain.s_dummy.\n", "dummy",
             "lib/Prog/dup_c.v:1: Symbols.Plain.s_dummy cannot be resolved: the symbol fact of plain has no row that "
             "Symbols.v names s_dummy"),
            ("in a required file", "Lib/Mem.v", CONTRACT_LIB["Lib/Mem.v"] + "Definition U := Symbols.Ubsan.s_x.\n",
             None, "lib/Lib/Mem.v:3: Symbols.Ubsan.s_x " + no_fact))
        for what, rel, text, shared, reason in cases:
            with self.subTest(what), tree() as t:
                base = contract_repo(t)
                if shared:
                    pin, rows = symbols.load(t.path(FACT))
                    rows += [symbols.Sym(shared, "func", a, 4, "7a" * 32, "7b" * 32, "-", "-")
                             for a in (0x11320, 0x11330)]
                    symbols.write(t.path(FACT), sorted(rows, key=lambda r: (r.address, r.name)), pin)
                t.write("%s/%s" % (LIB, rel), text)
                got = self.keys(t, commit(t), base)
                want = [ENTRY, CRC] if rel == "Lib/Mem.v" else ["%s/%s" % (LIB, rel)]
                self.assertEqual({p: (r["state"], r["key"], r["why"]) for p, r in got.items() if p in want},
                                 {p: ("unknown", None, reason) for p in want})
                self.assertEqual({r["state"] for p, r in got.items() if p not in want}, {"keyed"})
        with tree() as t:
            base = contract_repo(t)
            put_row(t, "_start")
            reason = ("lib/Prog/state_c.v:1: Symbols.Plain.s__start cannot be resolved: the symbol fact of plain has "
                      "no row that Symbols.v names s__start")
            self.assertEqual(self.keys(t, commit(t), base)[STATE],
                             {"state": "unknown", "key": None,
                              "references": [{"build": "plain", "written": "Sec.s_bss", "name": ".bss",
                                              "status": "resolved", "kind": "section"},
                                             {"build": "plain", "written": "s__start", "name": None,
                                              "status": "unresolved", "kind": None},
                                             {"build": "plain", "written": "s_g_file_len", "name": "g_file_len",
                                              "status": "resolved", "kind": "object"}],
                              "unknown": reason, "base": "keyed at the base", "base_unknown": None, "changed": None,
                              "why": reason})

    def test_oft_plan_contracts_on_the_command_line_refuses_a_verdict_store(self):
        """`oft plan --contracts` prints contract_keys.  A contract key is a work key, never a basis for reusing a
        verdict, so --store is refused; so is every other option of the parts' plan (--tools, --units, --pr-kind,
        --rocqchk), which no contract key reads."""
        with tree() as t:
            base = contract_repo(t)
            t.write(TABLE, CONTRACT_LIB["Prog/table_c.v"] + "(* changed *)\n")
            head = commit(t)
            oft = [sys.executable, "-B", "-m", "oft", "--root", t.root, "plan", "--contracts", UNIT]
            env = dict(os.environ, PYTHONPATH=TOOLS)
            done = subprocess.run(oft + ["--change", head, "--base", base], capture_output=True, text=True, env=env)
            self.assertEqual((done.returncode, json.loads(done.stdout)), (0, self.keys(t, head, base)), done.stderr)
            for extra, named in ((["--store", head], "--store"),
                                 (["--store", head, "--pr-kind", "maintainer"], "--pr-kind, --store")):
                done = subprocess.run(oft + extra, capture_output=True, text=True, env=env)
                self.assertEqual((done.returncode, done.stdout, done.stderr),
                                 (2, "", "oft plan: --contracts reads only --change and --base, not %s\n" % named))
