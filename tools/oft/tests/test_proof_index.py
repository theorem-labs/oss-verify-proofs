"""The released-proof index's builder, .github/proof-index.py: what it reads of a branch's proofs in both layouts
(tools/oft/layout.py): a fuzz target's proofs in proofs/<p>/<h>/ and in projects/<p>/<h>/proofs/; what it reads of a
file that holds others whole, each as a module; the names it gives the C++ functions of a symbol table; and when a run
reads a file of the last index again.

The builder is in the internal repository only (`oft release-tree` removes it), so these tests skip where it is not:
in a released tree. They run its index_rows
over commits of a scratch git repository: nothing is fetched and nothing is pushed."""
import importlib.util
import os
import shutil
import subprocess
import tempfile
import unittest
import unittest.mock

from oft import layout
from oft.tests.helpers import REPO

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_NAMED = (
    "/.github",
    ".",
    "README.md",
)
CUT_SKIP_REASONS = ("no .github/proof-index.py: the internal repository alone has it",)

BUILDER = os.path.join(REPO, ".github", "proof-index.py")
HAVE_BUILDER = os.path.exists(BUILDER)
NO_BUILDER = "no .github/proof-index.py: the internal repository alone has it"


def load_builder():
    spec = importlib.util.spec_from_file_location("proof_index", BUILDER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


SHA = "f" * 64          # the sha256 of the stand-in build every fuzz target below names
ENTRY = 0x1234          # the address that build's table gives the function `foo`


def repository(d, files):
    """A git repository in d with one commit of files ({path: text}): that commit."""
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@x", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
    for rel, text in files.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        with open(os.path.join(d, rel), "w") as f:
            f.write(text)
    for args in (["init", "-q"], ["add", "-A"], ["commit", "-qm", "t"]):
        subprocess.run(["git", "-C", d] + args, check=True, env=env, capture_output=True)
    return subprocess.run(["git", "-C", d, "rev-parse", "HEAD"], check=True, env=env, capture_output=True,
                          text=True).stdout.strip()


def harness_yaml():
    return "builds:\n  plain:\n    sha256: %s\n" % SHA


@unittest.skipUnless(HAVE_BUILDER, NO_BUILDER)
class ProofIndex(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pi = load_builder()

    def test_a_per_project_proof_file_is_scanned_under_its_unit(self):
        """A tree with one fuzz target in each layout: both units' proof files are searched by address, with the
        unit's build's symbol table, and both are listed in names.tsv."""
        files = {}
        for unit, lay in (("zlib/checksum_fuzzer", layout.OLD), ("libreac/fuzz_grant", layout.NEW)):
            p, h = unit.split("/")
            files["projects/%s/%s/harness.yaml" % (p, h)] = harness_yaml()
            files[layout.proofs_dir(p, h, lay) + "/plain_halts/Proof.v"] = "Definition at := 0x%x.\n" % ENTRY
        with tempfile.TemporaryDirectory() as d:
            head = repository(d, files)
            rows, coverage, names, _read = self.pi.index_rows(d, {"main": head}, {SHA: ("table", {ENTRY: ["foo"]})},
                                                              None)
        by_address = sorted((r[2], r[3]) for r in rows if r[1] == "by-address" and r[0] == "foo")
        self.assertEqual(by_address, [("libreac/fuzz_grant", "projects/libreac/fuzz_grant/proofs/plain_halts/Proof.v"),
                                      ("zlib/checksum_fuzzer", "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v")])
        self.assertEqual(sorted(c[0] for c in coverage), ["libreac/fuzz_grant", "zlib/checksum_fuzzer"])
        self.assertEqual(names, [("projects/libreac/fuzz_grant/proofs/plain_halts/Proof.v", "main", ""),
                                 ("proofs/zlib/checksum_fuzzer/plain_halts/Proof.v", "main", "")])

    def first_index(self, demangled_row):
        """(repository, head, tables, rows, coverage) of a unit whose one proof file holds the address of
        demangled_row, its plain build's one line of a symbol table, indexed with no last index."""
        files = {"projects/boost-json/fuzz_parse/harness.yaml": harness_yaml(),
                 "projects/boost-json/fuzz_parse/proofs/plain_halts/Proof.v": "Definition at := %s.\n"
                 % demangled_row.split("\t")[0]}
        d = tempfile.mkdtemp(prefix="proof-index-test-")
        self.addCleanup(shutil.rmtree, d, True)
        head = repository(d, files)
        tables = {SHA: ("table-blob", self.pi.table_of(demangled_row))}
        rows, coverage, _names, _read = self.pi.index_rows(d, {"main": head}, tables, None)
        return d, head, tables, rows, coverage

    def test_a_kept_file_whose_rows_hold_an_old_cut_name_is_scanned_again(self):
        """A file and its unit's table are as the last index read them, but the last index's rows name the function
        by the old cut (at the first `(`), so table_of now gives other names at that address: the file is read
        again, and its rows take the new name. Planted error: a file was kept while its unit's table blob was the
        same, so a change of table_of's rule never reached the published index."""
        new, old = "std::__1::hash<boost::json::array>::operator()", "std::__1::hash<boost::json::array>::operator"
        d, head, tables, rows, coverage = self.first_index(OPERATOR_CALL)
        self.assertIn(new, {r[0] for r in rows})
        planted = [(old,) + r[1:] if r[0] == new else r for r in rows]
        again, _coverage, _names, read = self.pi.index_rows(d, {"main": head}, tables, ({"main": head}, planted,
                                                                                        coverage, []))
        self.assertEqual(read, 1)
        self.assertEqual(again, rows)

    def named(self, files, old=None):
        """(the commit, its index's rows, its names.tsv rows, the files read) of index_rows over a repository of files
        ({path: text}), on the branch main, with no symbol table."""
        d = tempfile.mkdtemp(prefix="proof-index-test-")
        self.addCleanup(shutil.rmtree, d, True)
        head = repository(d, files)
        rows, _coverage, names, read = self.pi.index_rows(d, {"main": head}, {}, old and old(head))
        return head, rows, names, read

    def test_only_a_whole_module_is_read_as_a_file(self):
        """Of these modules, I_first, I_last, F_some (an Export with a filter), Outer, the one inside each of the last
        two and F_tight (no space between its filter and its name) are read: a name in a comment or a string, an alias,
        a functor and what it holds, a module with a type and a Module Type are no file. Each `End` closes the last
        open block of its name, a section's too, and an alias opens none, one of its module's own name neither."""
        text = ("#[local] Module I_first.\nModule I_first := List.\nSection I_first.\nLemma first_spec : True.\n"
                "End I_first.\nLemma later_spec : True.\nEnd I_first.\n"
                "(* Module I_comment.\nModule I_quoted. \"*)\" End I_quoted. End I_comment. *)\n"
                "Definition s := \"(*\nModule I_string.\nEnd I_string.\n\".\n"
                "Module I_alias := I_first.\nModule I_functor (P : T).\nModule I_inner.\nEnd I_inner.\nEnd I_functor.\n"
                "Module I_typed : T with Definition t := nat.\nModule I_within.\nEnd I_within.\nEnd I_typed.\n"
                "Module Type I_type.\nEnd I_type.\n"
                "Module Outer. Module I_nested. End I_nested. End Outer. Module\n  Import I_last .\nEnd\nI_last.\n"
                "Module Export(notations) F_some.\nModule Import -\n (coercions) F_most.\nEnd F_most.\nEnd F_some.\n"
                "Module Import (hints) F_alias := List.\nModule Import -(hints)F_tight.\nEnd F_tight.\n")
        path = "projects/acme/fuzz/proofs/lib/All.v"
        _head, rows, names, _read = self.named({path: text})
        self.assertEqual([(r[0], r[1], r[3], r[6]) for r in rows], [
            ("first", "I", path, "I_first"), ("last", "I", path, "I_last"), ("later", "I", path, "I_first"),
            ("most", "F", path, "F_some.F_most"), ("nested", "I", path, "Outer.I_nested"),
            ("some", "F", path, "F_some"), ("tight", "F", path, "F_tight")])
        self.assertEqual(names, [(path, "main", m) for m in ("", "F_some", "F_some.F_most", "F_tight", "I_first",
                                                             "I_last", "Outer", "Outer.I_nested")])


# Real lines of the proof index's table of the plain build of boost-json/fuzz_parse, `git show
# origin/proof-index:symbols/22b0a959394aec2aadae27a110ae1853fd2390fe221b5bc9e6bd79879488b962.tsv` at proof-index
# (index v6): lines 52, 146 and 339, each with more than one `(`, and line 48,
# a template function.
OPERATOR_CALL = ("0x4a338\t288\t_ZNKSt3__14hashIN5boost4json5arrayEEclERKS3_\t"
                 "std::__1::hash<boost::json::array>::operator()(boost::json::array const&) const")


if __name__ == "__main__":
    unittest.main()
