"""The `provenance-path` rule of `oft lint` (Dispatch issue OSSV-289, R7).

The rule reads the provenance lines of each `.v` file under `projects/*/*/proofs/`, in either layout: in the first 10
lines, `copied from`, `relocated from`, `ported from` or `made from` (in any case) and a path as the next word.  It
refuses a judged line whose path is neither a file nor a folder that holds one, among the paths that git's index holds
and that are on disk or that a sparse checkout leaves out.  It also reads the lines that hold `by derive_y.py`
anywhere in a file (OSSV-595's terms), the leading comments of a file for its sources, the entries of
tools/oft/lint-exceptions.yaml of its own kind, and, when a change deletes or renames a proof file or edits a line of
one of the --changed-only commit that a verdict on another file can read, every proof file.  When a change adds a proof
file, it judges every entry.  In a tree with tools/publish/ it reads no hold.  A cut tree reads two keys of
lint-exceptions.yaml, removed_by_cut and taken_from_public, which list fuzz targets.  There a path in the proofs folder
of a listed fuzz target, in the layout of the file that names the path, is not refused, and a line whose search reaches
a source in a listed fuzz target passes by rule (i): each path of the line, read in that source, lands in the proofs
folder of a listed fuzz target, in the source's layout.  No entry's line passes so.  The rule judges each file of a fuzz
target of removed_by_cut.  It judges a file of a fuzz target of taken_from_public only in a --changed-only run whose
change adds or edits it, and then only the lines that the change adds or alters.  For such a file, a path in its own
fuzz target is not exempt, and rule (i) does not apply.  An absent fuzz target that neither key lists stays refused.  It
is a cross-project step (plan D1) and runs in every kind of run.

Each test builds a fixture tree (helpers.Tree) and drives `lint.run` through `Tree.lint`.  A fixture tree plants no
`tools/publish/`, so it is a cut tree (plan D3, "A cut tree"): every test but the tests of the cut-tree rows plants a
stand-in file of tools/publish/, so that the exemption does not apply to it.  Every test that expects no finding for
its own lines plants a control as well, a line that the rule must refuse, and asserts the control's finding: such a
test fails while the rule does not exist."""
import contextlib
import io
import os
import tempfile
import unittest

from oft import lint
from oft.tests.helpers import Tree, build_record, git, git_commit, git_repo

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = ("/tools/oft/phrasebook.yaml",)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = (
    "/.gitignore",
    "/projects",
    ".",
    "fixtures",
)

RULE = "provenance-path"
COPYRIGHT = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
LIB = "projects/zlib/checksum_fuzzer/proofs/lib/"   # the proof library of the fuzz target of the files below
CONTROL = LIB + "Control.v"
REASON = "names no file of this tree; listed when the provenance-path rule came (OSSV-289)"
# the list of the projects that a platform release holds whole beside those that facts.hold holds, which this
# repository's lint does not read
HOLD_LIST = lint.PUBLISH_DIR + "/withheld.yaml"


def proof(*lines):
    """The text of a proof file: Anthropic's two lines (lines 1 and 2), each of lines (from line 3), a definition."""
    return COPYRIGHT + "".join(line + "\n" for line in lines) + "Definition x := 0.\n"


def copied(path, verb="copied"):
    """A licence line of a changed file that says it was `verb` from path."""
    return "(* Modified by Theorem Labs, 2026-11: %s from %s with its module paths changed. *)" % (verb, path)


def entry(path, line, **kw):
    """An entry of tools/oft/lint-exceptions.yaml of rule provenance-path."""
    return dict({"path": path, "rule": RULE, "line": line, "reason": REASON}, **kw)


def put_entries(t, *entries, **keys):
    """Write the lint-exceptions.yaml of t with the entries `entries` and each other key of keys (removed_by_cut,
    taken_from_public)."""
    t.put_yaml(lint.EXCEPTIONS, dict({"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": list(entries)},
                                     **keys))


def judged(t, **kw):
    """The findings of the rule `provenance-path` of a lint of t with kw."""
    with contextlib.redirect_stderr(io.StringIO()):
        return [f for f in t.lint(**kw) if f.rule == RULE]


def judged_saying(t, **kw):
    """(the findings of the rule, what the lint wrote on stderr)."""
    err = io.StringIO()
    with contextlib.redirect_stderr(err):
        found = [f for f in t.lint(**kw) if f.rule == RULE]
    return found, err.getvalue()


def wheres(found):
    return sorted(f.where for f in found)


class Trees:
    """The trees and the controls of the tests below."""

    def tree(self, publish=True):
        """A fixture tree that the test closes: the internal tree (plan D3: with tools/publish/), or, with publish
        False, a cut tree."""
        t = Tree()
        self.addCleanup(t.close)
        if publish:
            t.write(lint.PUBLISH_DIR + "/needles.txt", "a needle\n")
        return t

    def control(self, t):
        """Plant a judged line that names a path no file holds, in a folder the tree holds."""
        t.write(CONTROL, proof(copied("lib/Nowhere.v")))

    def assert_only_the_control(self, found):
        """found is the finding of the control's line, and no other."""
        self.assertEqual(wheres(found), [CONTROL + ":3"], [str(f) for f in found])
        self.assertIn(LIB + "Nowhere.v", found[0].msg)

    def donor(self, t, memchr=True):
        """Plant the class's SOURCE, whose line 3 is its LINE, and, with memchr, the lib/R_memchr.v that LINE names
        there, in the class's DONOR, the proof library of SOURCE."""
        t.write(self.SOURCE, proof(self.LINE))
        if memchr:
            t.write(self.DONOR + "R_memchr.v", "Definition memchr := 0.\n")

    def pending_base(self, t):
        """Commit t as the base, and give a git checkout of that commit outside the tree: pr.yml's pending base."""
        base = git_repo(t.root)
        tmp = tempfile.TemporaryDirectory(prefix="oft-provenance-")
        self.addCleanup(tmp.cleanup)
        checkout = os.path.join(tmp.name, "base")
        git(t.root, "worktree", "add", "-q", "--detach", checkout, base)
        self.addCleanup(git, t.root, "worktree", "remove", "--force", checkout)
        return checkout


# the words and the paths of the table of Judged.test_each_verb_and_layout_with_a_missing_path_gives_a_finding: (the
# word as the line writes it, the path the rule reads from it), for a file of the fuzz target zlib/checksum_fuzzer
OLD_PATH = ("proofs/cgif/cgif_file_fuzzer/lib/Gone.v", "projects/cgif/cgif_file_fuzzer/proofs/lib/Gone.v")
NEW_PATH = ("projects/cgif/cgif_file_fuzzer/proofs/lib/Gone.v", "projects/cgif/cgif_file_fuzzer/proofs/lib/Gone.v")
LIB_PATH = ("lib/Gone.v", LIB + "Gone.v")
FORMS = {"old": OLD_PATH, "new": NEW_PATH, "lib": LIB_PATH}
VERBS = ("copied", "Relocated", "relocated", "ported", "made")


class Judged(Trees, unittest.TestCase):
    """The lines the rule judges, the path each names, what holds, and what exempts a line."""

    def verb_files(self, t):
        """One file of the fuzz target zlib/checksum_fuzzer for each verb and each form of path, whose line 3 says it
        was made from a path that no file holds: {where of the line: (word, path read)}."""
        table = {}
        for verb in VERBS:
            for form, (word, read) in FORMS.items():
                rel = LIB + "%s_%s.v" % (verb, form)
                t.write(rel, proof(copied(word, verb)))
                table[rel + ":3"] = (word, read)
        return table

    def test_each_verb_and_layout_with_a_missing_path_gives_a_finding(self):
        t = self.tree()
        table = self.verb_files(t)
        for kind in ("maintainer", "contributor"):   # the rule runs in every kind of run
            with self.subTest(pr_kind=kind):
                found = judged(t, pr_kind=kind)
                self.assertEqual(wheres(found), sorted(table), [str(f) for f in found])
                for f in found:
                    word, read = table[f.where]
                    self.assertIn(word, f.msg)
                    self.assertIn(read, f.msg)

    def test_a_line_at_line_11_gives_none(self):
        """Line 10 is the last line of the head: a line there is judged, one at line 11 is not."""
        t = self.tree()
        t.write(LIB + "Late.v", proof(*["(* a *)"] * 7, copied("lib/Gone10.v"), copied("lib/Gone11.v")))
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Late.v:10"], [str(f) for f in found])
        self.assertIn(LIB + "Gone10.v", found[0].msg)

    def test_the_same_lines_with_a_held_path_give_none(self):
        t = self.tree()
        self.verb_files(t)
        self.control(t)
        for read in {read for _, read in FORMS.values()}:
            t.write(read, "Definition held := 0.\n")
        self.assert_only_the_control(judged(t))

    def test_a_commit_on_the_line_gives_none(self):
        """Seven or more characters of [0-9a-f], with no letter or digit beside them, are a commit (R7's words,
        read literally: seven decimal digits are one too)."""
        t = self.tree()
        pinned = ("0123abc", "deadbeef", "b7b0f490", "c70f0d10ee21", "1234567", "a" * 40)
        judged_lines = ("abcdef", "0123ab", "123456", "g0123abc", "0123abcg")
        for i, token in enumerate(pinned + judged_lines):
            t.write(LIB + "Pin%d.v" % i, proof(copied("lib/Gone%d.v at %s." % (i, token))))
        found = judged(t)
        self.assertEqual(wheres(found), sorted(LIB + "Pin%d.v:3" % i for i in range(len(pinned), len(pinned) + 5)),
                         [str(f) for f in found])


class Malformed(Trees, unittest.TestCase):
    """A word after a verb that is no path, and no fuzz target of the tree, names no path and raises nothing, on a
    judged line, on a line of the leading comments past line 10, and in the compare of the head-edit trigger: the fleet
    tool shacite writes `copied from cgif_file lib/A/AD1r.v by rules ..., generator <hex>`, a word with no slash and
    then a lib/ path (an IndexError, before this rule's fix)."""
    WORDS = ("cgif_file", "a/b/c", "/", "a//b", "/b", "a/", "projects", "x" * 300)

    class Anything:
        """Targets that hold every word, the worst that a caller can give."""

        def __contains__(self, word):
            return True

    def test_a_word_that_is_no_fuzz_target_names_no_path_whatever_the_targets_hold(self):
        own = ("zlib", "checksum_fuzzer")
        for word in self.WORDS:
            with self.subTest(word=word[:20]):
                self.assertIsNone(lint._provenance_path(word, "lib/Gone.v", own, self.Anything()))
                line = "(* made from %s lib/Gone.v *)" % word
                for number in (3, 20):
                    scanned = lint.scan_provenance_paths({number: line}, LIB + "A.v", self.Anything(), last=30)
                    self.assertEqual(scanned, [])
        found = {}
        for read in (None, (), ("p",), ("p", "h"), ("p", "h", "r", "s")):
            lint._named(read, "w", lint.layout.NEW, found)
        self.assertEqual(found, {})

    def test_such_a_word_on_a_judged_line_and_on_a_line_of_the_leading_comments_raises_nothing(self):
        """Both lines name no path: no finding but the control's, in a whole lint and in a --changed-only lint of an
        edit of the file, which reads every proof file, and the compare reads the file."""
        t = self.tree()
        self.control(t)
        odd = LIB + "Odd.v"
        later = ["(* line %d *)" % n for n in range(4, 12)]
        lines = [copied("lib/Held.v"), *later, "(* made from cgif_file lib/A/AD1r.v by rules r1,r2 *)",
                 "(* made from a/b/c lib/Nowhere.v *)"]
        t.write(LIB + "Held.v", "Definition held := 0.\n")
        t.write(odd, proof(*lines))
        base = git_repo(t.root)
        self.assert_only_the_control(judged(t))
        t.write(odd, proof(copied("lib/Held.v") + " ", *lines[1:]))
        self.assert_only_the_control(judged(t, changed_only=base))
        numbered = lint.provenance_lines(odd, t.read(odd).encode())
        self.assertEqual(lint._compared_lines(odd, numbered)[1], [])


class DeriveY(Trees, unittest.TestCase):
    """The lines that hold `by derive_y.py` keep the terms of OSSV-595's rule: anywhere in the file, a commit on the
    line not read, no entry of lint-exceptions.yaml clears one."""

    @staticmethod
    def derived(path):
        return ("(* Modified by Theorem Labs, 2026-11: derived from %s of this library by derive_y.py: module names "
                "A.Axyz -> AU.Yxyz. *)" % path)

    @staticmethod
    def copied_by(path, extra=""):
        return ("(* Modified by Theorem Labs, 2026-11: copied from %s%s, with its module names changed by "
                "derive_y.py. *)" % (path, extra))

    def test_a_derived_from_line_that_names_no_file_gives_a_finding_anywhere_in_the_file(self):
        t = self.tree()
        t.write(LIB + "Far.v", proof(*["(* a *)"] * 37, self.derived("lib/Gone.v")))   # line 40
        t.write(LIB + "Plain.v", proof(*["(* a *)"] * 37, "(* derived from lib/Gone2.v of this library *)"))
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Far.v:40"], [str(f) for f in found])
        self.assertIn(LIB + "Gone.v", found[0].msg)
        t.write(LIB + "Gone.v", "Definition held := 0.\n")   # the file the line names
        self.assertEqual(judged(t), [])

    def test_a_copied_from_line_with_a_commit_is_judged_and_its_commit_ignored(self):
        t = self.tree()
        path = "proofs/zlib/api-driver/lib/Gone.v"
        t.write(LIB + "Derived.v", proof(self.copied_by(path, " (commit 2f6c88f44b55)")))
        t.write(LIB + "Far.v", proof(*["(* a *)"] * 20, self.copied_by(path, " (commit 2f6c88f44b55)")))
        t.write(LIB + "Plain.v", proof(copied(path + " (commit 2f6c88f44b55)")))   # no derive_y.py: a commit exempts it
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Derived.v:3", LIB + "Far.v:23"], [str(f) for f in found])
        for f in found:
            self.assertIn("projects/zlib/api-driver/proofs/lib/Gone.v", f.msg)

    def test_a_copied_from_line_in_the_per_project_layout(self):
        t = self.tree()
        path = "projects/zlib/api-driver/proofs/lib/Gone.v"
        t.write(LIB + "Derived.v", proof(self.copied_by(path)))
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Derived.v:3"], [str(f) for f in found])
        self.assertIn(path, found[0].msg)
        t.write(path, "Definition held := 0.\n")
        self.assertEqual(judged(t), [])
        t.write(LIB + "Held.v", proof(self.copied_by("proofs/zlib/api-driver/lib/Gone.v")))   # the old layout's form
        self.assertEqual(judged(t), [])

    def test_no_entry_clears_a_derive_y_line(self):
        t = self.tree()
        derived, plain = self.derived("lib/Gone.v"), copied("lib/Gone2.v")
        t.write(LIB + "Derived.v", proof(derived))
        t.write(LIB + "Plain.v", proof(plain))
        self.assertEqual(wheres(judged(t)), [LIB + "Derived.v:3", LIB + "Plain.v:3"])
        put_entries(t, entry(LIB + "Derived.v", derived), entry(LIB + "Plain.v", plain))
        found = [f for f in judged(t) if f.where != lint.EXCEPTIONS]
        self.assertEqual(wheres(found), [LIB + "Derived.v:3"], [str(f) for f in found])


class Entries(Trees, unittest.TestCase):
    """The entries of tools/oft/lint-exceptions.yaml of rule provenance-path: path, rule, line and reason."""

    FILE = LIB + "Listed.v"
    # the tests of a rewritten line: LINE, the line of FILE that the base's entry lists; WORDS, LINE with new words
    # beside the same path; TWO, LINE with a second path, lib/Other.v, which no file holds either; FLEET, a line in the
    # fleet form `<project>/<harness> lib/...`, in which the word that names the path is the fuzz target alone
    LINE = copied("lib/Nowhere.v")
    WORDS = LINE.replace("with its module paths changed", "on a working branch, with its module paths changed")
    TWO = LINE.replace(" with", " and copied from lib/Other.v with")

    def entries_tree(self, publish=True):
        """A tree with Old.v and New.v, whose line 3 names a file no file holds, and a control; the base commit: the
        entry of Old.v is in it.  (the tree, the base commit, a git checkout of it outside the tree: pr.yml's pending
        base, the line.)  The tree is a cut tree when publish is False (Trees.tree)."""
        t = self.tree(publish)
        line = copied("lib/Nowhere.v")
        t.write(LIB + "Old.v", proof(line))
        t.write(LIB + "New.v", proof(line))
        self.control(t)
        put_entries(t, entry(LIB + "Old.v", line), entry(CONTROL, copied("lib/Nowhere.v")))
        return t, self.pending_base(t), line

    def entry_findings(self, found):
        return [f for f in found if f.where == lint.EXCEPTIONS]

    def test_a_listed_line_gives_none(self):
        t = self.tree()
        line = copied("lib/Nowhere.v")
        t.write(self.FILE, proof(line, line))   # an entry clears every refused line of its file with its text
        self.control(t)
        self.assertEqual(wheres(judged(t)), [CONTROL + ":3", self.FILE + ":3", self.FILE + ":4"])
        put_entries(t, entry(self.FILE, line))
        self.assert_only_the_control(judged(t))

    def test_an_entry_new_against_the_base_gives_a_finding(self):
        t, checkout, line = self.entries_tree()
        put_entries(t, entry(LIB + "Old.v", line), entry(CONTROL, line), entry(LIB + "New.v", line))
        found = judged(t, changed=[lint.EXCEPTIONS], pending_base=checkout)
        self.assertEqual(wheres(found), [lint.EXCEPTIONS], [str(f) for f in found])
        self.assertIn(LIB + "New.v", found[0].msg)
        self.assertNotIn(LIB + "Old.v", found[0].msg)
        self.assertNotIn(CONTROL, found[0].msg)

    def test_an_entry_whose_file_is_gone_gives_a_finding(self):
        t = self.tree()
        line = copied("lib/Nowhere.v")
        self.control(t)
        put_entries(t, entry(CONTROL, line), entry(LIB + "Gone.v", line))
        found = judged(t)
        entries = self.entry_findings(found)
        self.assertEqual(len(entries), 1, [str(f) for f in found])
        self.assertIn(LIB + "Gone.v", entries[0].msg)
        self.assertNotIn(CONTROL, entries[0].msg)
        self.assertEqual(wheres(found), [lint.EXCEPTIONS])   # the control's line is cleared


class Carried(Trees, unittest.TestCase):
    """A line that a file carries byte for byte from a source, a proof file that a provenance line of the file names
    (with a pin or not), is judged in that source (docs/adding-a-proof.md, requirement 7, the provenance-path item).
    The donor is the fuzz target zlib/checksum_fuzzer: its lib/R_memchr.v, and its lib/Prog/bcmp_c.v (SOURCE), whose
    line 3 is LINE, which names lib/R_memchr.v.  A copy in another fuzz target carries LINE as its line 3, and names
    its source in its line 4: there LINE names a lib/R_memchr.v that no file holds."""

    LINE = "(* Modified by Theorem Labs, 2026-10: copied from lib/R_memchr.v. *)"
    DONOR = LIB
    SOURCE = DONOR + "Prog/bcmp_c.v"
    API = "projects/zlib/api-driver/proofs/lib/"
    JSON = "projects/json/fuzzer-parse_bjdata/proofs/lib/"
    COPY = API + "Prog/bcmp_c.v"

    def copy_of(self, source, *more):
        """The text of a copy of the file that the path source names: LINE, a line that names source, then more."""
        return proof(self.LINE, copied(source), *more)

    def test_a_new_copy_passes_in_a_maintainers_run_against_the_base(self):
        """The base, main, holds the donor; the change adds and commits a copy.  No entry lists its LINE, and no entry
        could: the run refuses an entry that is new against the base, unless a source line that the base lists carries
        its line, and the base lists no line of SOURCE."""
        t = self.tree()
        self.donor(t)
        self.control(t)
        checkout = self.pending_base(t)
        t.write(self.COPY, self.copy_of("proofs/zlib/checksum_fuzzer/lib/Prog/bcmp_c.v"))   # the old layout
        git_commit(t.root)   # git's index holds the copy, as it does in the commit CI checks out
        self.assert_only_the_control(judged(t, changed=[self.COPY], pending_base=checkout, pr_kind="maintainer"))

    def test_a_line_that_is_not_carried_is_judged_in_its_own_fuzz_target(self):
        other = self.LINE.replace("2026-10", "2026-12")
        for what, text, number in (("a line that the source does not have",
                                    self.copy_of(self.SOURCE, copied("lib/R_memchr.v")), 5),
                                   ("a carried text that differs by one character",
                                    proof(other, copied(self.SOURCE)), 3)):
            with self.subTest(what):
                t = self.tree()
                self.donor(t)
                self.control(t)
                t.write(self.COPY, text)
                found = judged(t)
                where = "%s:%d" % (self.COPY, number)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3", where]), [str(f) for f in found])
                self.assertIn(self.API + "R_memchr.v", [f for f in found if f.where == where][0].msg)

    def test_a_loop_of_sources_gives_the_findings_of_both_files(self):
        """Two files that name each other as the file they were copied from, and that both carry LINE, which is false
        in both."""
        t = self.tree()
        self.control(t)
        a, b = self.COPY, self.JSON + "Prog/bcmp_c.v"
        t.write(a, self.copy_of(b))
        t.write(b, self.copy_of(a))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", a + ":3", b + ":3"]), [str(f) for f in found])


class Taken(Trees, unittest.TestCase):
    """The key `taken_from_public` of tools/oft/lint-exceptions.yaml, which a release (a platform release or a project
    publication) writes: the fuzz targets whose folder its tree took from the public repository, those of a held
    project, each kept unit, a fuzz target whose model is not public, and each unit that a platform release leaves out
    (--exclude-unit), but the held entries and each unit whose proofs folder a platform release takes from the internal
    tree (--held-proofs-from-source).  A cut tree (no tools/publish/) leaves their files
    alone, but for a change.  The lines of an unchanged proof file of one are not judged, and a run with no change
    judges no line of one.  In a --changed-only run whose change adds or edits a file of one, also when the per-file
    rules read every file, the lines that the change adds or alters are judged: a path in the file's own fuzz target is
    not exempt for them, and rule (i) does not apply.  An entry whose path is in a taken fuzz target is judged for its
    keys alone, and a judged path in the proofs folder of one, in the layout of the file that names the path, is not
    refused.  TAKEN is such a fuzz target.  A test that compares it with the fuzz target of LIB, which the key does not
    name, plants the same lines in both."""
    TAKEN = "zlib/api-driver"
    TAKEN_LIB = "projects/zlib/api-driver/proofs/lib/"

    def test_the_lines_of_a_taken_fuzz_target_are_not_judged_and_those_of_another_are(self):
        t = self.tree(publish=False)
        derived = "(* derived from lib/Gone.v of this library by derive_y.py *)"
        for lib in (LIB, self.TAKEN_LIB):
            t.write(lib + "Copied.v", proof(copied("lib/Nowhere.v")))
            t.write(lib + "Derived.v", proof(*["(* a *)"] * 20, derived))   # line 23
        lines = ["Copied.v:3", "Derived.v:23"]
        self.assertEqual(wheres(judged(t)), sorted(lib + line for lib in (LIB, self.TAKEN_LIB) for line in lines))
        put_entries(t, taken_from_public=[self.TAKEN])
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + line for line in lines], [str(f) for f in found])

    def test_a_file_that_a_change_adds_to_a_taken_fuzz_target_is_judged_when_every_file_is_read(self):
        """Review round 5: the change adds EVIL to TAKEN, and edits RECORD, TAKEN's build record, which a contributor's
        change may touch.  A changed build record makes the per-file rules read every file (the run has no scope, and
        says so).  The rule still judges EVIL against the commit that --changed-only names: the contributor's run
        refuses EVIL's line 3.  The control: the same change without EVIL is no finding."""
        evil, record = self.TAKEN_LIB + "Evil.v", "projects/zlib/api-driver/proofs/provenance/PROVENANCE.yaml"
        t = self.tree(publish=False)
        put_entries(t, taken_from_public=[self.TAKEN])
        t.write(record, build_record(proofs={"origin": "a stand-in"}))
        base = git_repo(t.root)
        t.write(record, build_record(proofs={"origin": "another stand-in"}))
        run = dict(changed_only=base, pr_kind="contributor")
        found, err = judged_saying(t, changed=[record], **run)
        self.assertEqual(found, [], [str(f) for f in found])
        self.assertIn("the per-file rules read every file", err)
        t.write(evil, proof(copied("lib/Nowhere.v")))
        git(t.root, "add", evil)   # git's index holds the new file, as it does in the commit CI checks out
        found, err = judged_saying(t, changed=[record, evil], **run)
        self.assertEqual(wheres(found), [evil + ":3"], [str(f) for f in found])
        self.assertIn("the per-file rules read every file", err)


class Shipped(Trees, unittest.TestCase):
    """This repository's lint reads no hold (docs/adding-a-proof.md, requirement 7, the provenance-path item): it
    judges every line with all its sources present, so a hold changes no verdict on a file that ships.  A cut tree
    gives such a file the same verdict by rule (i): a line whose search reaches a source in a listed fuzz target (taken
    from public main by a platform release, or removed by a cut) passes there when its paths, read in that source,
    land in a listed proofs folder, in the source's layout.  The donor is json/fuzzer-parse_bjdata: its
    lib/Prog/bcmp_c.v (SOURCE), whose line 3 is Carried.LINE, which names lib/R_memchr.v there.  COPY, in
    zlib/api-driver, carries LINE as its line 3 and names SOURCE in its line 4.  HOLDS holds json back in each of the
    ways that the release reads."""
    LINE, API, COPY = Carried.LINE, Carried.API, Carried.COPY
    DONOR = Carried.JSON
    SOURCE = DONOR + "Prog/bcmp_c.v"
    TAKEN = "json/fuzzer-parse_bjdata"   # the donor's fuzz target, as taken_from_public or removed_by_cut names it
    HOLDS = {
        "release: private": lambda t: t.put_yaml("projects/json/project.yaml",
                                                 dict(t.yaml("projects/json/project.yaml"), release="private")),
        "private_harnesses": lambda t: t.put_yaml("projects/json/project.yaml", dict(
            t.yaml("projects/json/project.yaml"), private_harnesses=["fuzzer-parse_bjdata"])),
        "withheld.yaml": lambda t: t.write(HOLD_LIST, "withheld:\n- json\n"),
    }

    def test_a_hold_changes_no_verdict_on_a_copy_that_ships(self):
        """While json ships, and once json is held in each way, COPY's LINE passes in SOURCE with no entry of its own,
        and an entry for it is a finding that asks to remove it."""
        for how, hold in self.HOLDS.items():
            with self.subTest(how):
                t = self.tree()
                self.donor(t)
                self.control(t)
                t.write(self.COPY, proof(self.LINE, copied(self.SOURCE)))
                for held in (False, True):
                    if held:
                        hold(t)
                    put_entries(t)
                    self.assert_only_the_control(judged(t))
                    put_entries(t, entry(self.COPY, self.LINE))
                    found = judged(t)
                    self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
                    msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
                    self.assertIn(self.COPY, msg)
                    self.assertIn("Remove the entry", msg)

    def test_a_line_that_an_entry_of_a_held_file_lists_needs_its_own_entry_in_a_file_that_ships(self):
        """The donor holds no lib/R_memchr.v, so SOURCE's LINE is refused there, and an entry of SOURCE clears it.
        COPY, and AGAIN, a copy of SOURCE in json itself, carry LINE.  Each needs its own entry, and its finding says
        so, while json ships and once json is held in each way: a file's verdict never depends on another file's entry.
        With an entry of each, the rule refuses nothing.  The control: without any entry, the LINE of each of the three
        files is refused."""
        again = self.DONOR + "Prog/Again.v"
        for how, hold in self.HOLDS.items():
            with self.subTest(how):
                t = self.tree()
                self.donor(t, memchr=False)
                self.control(t)
                for copy in (self.COPY, again):
                    t.write(copy, proof(self.LINE, copied(self.SOURCE)))
                for held in (False, True):
                    if held:
                        hold(t)
                    put_entries(t, entry(self.SOURCE, self.LINE))
                    found = judged(t)
                    self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3", again + ":3"]),
                                     [str(f) for f in found])
                    for rel in (self.COPY, again):
                        msg = [f for f in found if f.where == rel + ":3"][0].msg
                        self.assertIn("%s needs its own entry" % rel, msg)
                    put_entries(t, entry(self.SOURCE, self.LINE), entry(self.COPY, self.LINE), entry(again, self.LINE))
                    self.assert_only_the_control(judged(t))
                put_entries(t)
                found = judged(t)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + [rel + ":3" for rel in (self.SOURCE,
                                                                                                   self.COPY, again)]),
                                 [str(f) for f in found])

    def test_a_copy_that_ships_gets_the_same_verdict_here_and_in_the_platform_tree(self):
        """This tree holds json back by `release: private`, or by a line of tools/publish/withheld.yaml, as
        test_verify.Platform holds plugin-hostd, and reads no hold: COPY's LINE passes in SOURCE with no entry of its
        own, and an entry for it is a finding that asks to remove it.  The platform tree, a cut tree, takes json from
        public main and names its fuzz target under taken_from_public.  Public main's json holds SOURCE as this tree
        does, or holds another SOURCE, with no LINE.  In either platform tree COPY's LINE passes by rule (i), and an
        entry for it is no finding.  So the two trees give COPY the same verdict: it needs no entry.  So does a regular
        cut, which removes json's proofs folder and names its fuzz target under removed_by_cut.  The control: TWO,
        another file of zlib/api-driver, carries ZLINE from ZSRC, a third one, which has an entry for ZLINE.  TWO needs
        an entry of its own in every tree: with ZSRC's entry alone each tree refuses TWO's ZLINE, and without either
        entry each tree refuses the ZLINE of TWO and of ZSRC.  And a platform tree without the key reads public main's
        SOURCE: COPY's LINE passes in the one that holds LINE, and is refused with the other.  A regular cut without
        the key refuses COPY's LINE, and its line 4, which names SOURCE."""
        two, zsrc = self.API + "Prog/Two.v", self.API + "Prog/ZSrc.v"
        zline = copied("lib/Gone.v")
        refused = sorted([CONTROL + ":3", two + ":3", zsrc + ":3"])
        zlines = (entry(zsrc, zline), entry(two, zline))   # the entries of ZSRC and TWO

        def plant(t, donor=True):
            if donor:
                self.donor(t)
            self.control(t)
            t.write(self.COPY, proof(self.LINE, copied(self.SOURCE)))
            t.write(zsrc, proof(zline))
            t.write(two, proof(zline, copied(zsrc)))

        def two_needs_its_entry(t, **keys):
            """With ZSRC's entry alone, t refuses TWO's ZLINE, and the finding asks for TWO's own entry."""
            put_entries(t, entry(zsrc, zline), **keys)
            found = judged(t)
            self.assertEqual(wheres(found), sorted([CONTROL + ":3", two + ":3"]), [str(f) for f in found])
            self.assertIn("%s needs its own entry" % two, [f for f in found if f.where == two + ":3"][0].msg)

        for how in ("release: private", "withheld.yaml"):
            with self.subTest(tree="this repository", hold=how):
                internal = self.tree()
                self.HOLDS[how](internal)
                plant(internal)
                put_entries(internal, *zlines)
                self.assert_only_the_control(judged(internal))
                put_entries(internal, *zlines, entry(self.COPY, self.LINE))
                found = judged(internal)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
                msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
                self.assertIn(self.COPY, msg)
                self.assertIn("Remove the entry", msg)
                two_needs_its_entry(internal)
                put_entries(internal)
                found = judged(internal)
                self.assertEqual(wheres(found), refused, [str(f) for f in found])
        for what, holds in (("public main's SOURCE holds LINE", True), ("public main's SOURCE has no LINE", False)):
            with self.subTest(tree="the platform tree", source=what):
                t = self.tree(publish=False)
                plant(t)
                if not holds:
                    t.write(self.SOURCE, proof("(* a line that names no path *)"))
                put_entries(t, *zlines, taken_from_public=[self.TAKEN])
                self.assert_only_the_control(judged(t))
                put_entries(t, *zlines, entry(self.COPY, self.LINE), taken_from_public=[self.TAKEN])
                self.assert_only_the_control(judged(t))
                two_needs_its_entry(t, taken_from_public=[self.TAKEN])
                put_entries(t, taken_from_public=[self.TAKEN])
                found = judged(t)
                self.assertEqual(wheres(found), refused, [str(f) for f in found])
                put_entries(t, *zlines)   # no key
                found = judged(t)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + ([] if holds else [self.COPY + ":3"])),
                                 [str(f) for f in found])
        with self.subTest(tree="a regular cut"):
            t = self.tree(publish=False)
            plant(t, donor=False)
            put_entries(t, *zlines, removed_by_cut=[self.TAKEN])
            self.assert_only_the_control(judged(t))
            put_entries(t, *zlines, entry(self.COPY, self.LINE), removed_by_cut=[self.TAKEN])
            self.assert_only_the_control(judged(t))
            two_needs_its_entry(t, removed_by_cut=[self.TAKEN])
            put_entries(t, removed_by_cut=[self.TAKEN])
            found = judged(t)
            self.assertEqual(wheres(found), refused, [str(f) for f in found])
            put_entries(t, *zlines)   # no key
            found = judged(t)
            self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3", self.COPY + ":4"]),
                             [str(f) for f in found])


class Deletion(Trees, unittest.TestCase):
    """A change that deletes or renames a proof file makes the rule read the lines of every proof file, and a sparse
    checkout is judged against git's index."""
    A, B, C, U = (LIB + name for name in ("A.v", "B.v", "C.v", "U.v"))

    def base_tree(self):
        """A.v names B.v, which the base holds; U.v holds a refused line that no change touches; C.v is named by no
        line.  (the tree, the base commit)."""
        t = self.tree()
        t.write(self.A, proof(copied("lib/B.v")))
        t.write(self.B, "Definition b := 0.\n")
        t.write(self.C, "Definition c := 0.\n")
        t.write(self.U, proof(copied("lib/Nowhere.v")))
        return t, git_repo(t.root)

    def test_changed_only_with_proofs_lib_left_out_a_changed_lib_file_is_judged_against_the_index(self):
        """pr.yml's lint job leaves the proof libraries out of its checkout and checks out each changed file: a line
        that names a file left out names a file of the index, and one that names a file nobody holds is refused.  The
        changed file is new: a change that edits a line that the rule reads in a file of the --changed-only commit
        reads every proof file, and the lint job checks such a change out whole."""
        t = self.tree()
        changed, left = LIB + "Changed.v", LIB + "Left.v"
        t.write(left, "Definition left := 0.\n")
        base = git_repo(t.root)
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % LIB, "/" + changed)
        self.assertEqual(lint.left_out(t.root) & {changed, left}, {left})
        t.write(changed, proof(copied("lib/Left.v"), copied("lib/Nope.v")))
        git(t.root, "add", changed)
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [changed + ":4"], [str(f) for f in found])
        self.assertIn(LIB + "Nope.v", found[0].msg)

    def test_deleting_a_file_that_an_unchanged_files_line_names_gives_a_finding(self):
        t, base = self.base_tree()
        t.write("docs/x.md", "one\n")   # a change that deletes nothing: the files that changed are read, and no other
        self.assertEqual(judged(t, changed_only=base), [])
        self.assertEqual(wheres(judged(t)), [self.U + ":3"])
        git(t.root, "rm", "-q", self.B)
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(wheres(found), [self.A + ":3", self.U + ":3"], [str(f) for f in found])
        self.assertIn(self.B, [f for f in found if f.where == self.A + ":3"][0].msg)
        self.assertTrue("delet" in err.lower() or self.B in err, err)   # the run says why it reads every file


class Release(Trees, unittest.TestCase):
    """The cut removes the proofs folder of a project that is not released, and tools/publish/ with it, and names the
    fuzz target in the key removed_by_cut of lint-exceptions.yaml: in a tree with no tools/publish/, a path in the
    proofs folder of a fuzz target that the key names, in the layout of the file that names the path, is not refused in
    a file of another fuzz target, in every run (plan D3, Departure 4).  A path in a proofs folder that holds no file
    and that the key does not name is refused."""
    FILE = LIB + "Own.v"
    LISTED = "cgif/cgif_file_fuzzer"
    REMOVED = ("proofs/cgif/cgif_file_fuzzer/lib/Gone.v", "projects/cgif/cgif_file_fuzzer/proofs/lib/Gone.v")

    def test_release_on_a_cut_tree_a_path_in_a_removed_proofs_folder_gives_none(self):
        t = self.tree(publish=False)
        put_entries(t, removed_by_cut=[self.LISTED])
        t.write(self.FILE, proof(*[copied(path) for path in self.REMOVED]))
        self.control(t)
        self.assert_only_the_control(judged(t, release=True))

    def test_a_pull_request_lint_on_a_cut_tree_a_path_in_a_removed_proofs_folder_gives_none(self):
        """The public repository's runs: --changed-only and a contributor's kind, with no --release.  The control is a
        file of its own: a file whose lines name a source in a listed fuzz target can have a refused line pass by rule
        (i)."""
        t = self.tree(publish=False)
        put_entries(t, removed_by_cut=[self.LISTED])
        for rel in (self.FILE, CONTROL):
            t.write(rel, proof("(* a *)"))
        base = git_repo(t.root)
        t.write(self.FILE, proof(*[copied(path) for path in self.REMOVED]))
        self.control(t)
        self.assert_only_the_control(judged(t, changed_only=base, pr_kind="contributor", changed=[self.FILE, CONTROL]))

    def test_on_a_cut_tree_a_missing_path_in_a_present_proofs_folder_is_refused(self):
        t = self.tree(publish=False)
        put_entries(t, removed_by_cut=[self.LISTED])
        t.write(self.FILE, proof(copied("lib/Nowhere.v"), copied("proofs/zlib/checksum_fuzzer/lib/Nowhere.v")))
        for release in (False, True):
            with self.subTest(release=release):
                found = judged(t, release=release)
                self.assertEqual(wheres(found), [self.FILE + ":3", self.FILE + ":4"], [str(f) for f in found])
                self.assertTrue(all(LIB + "Nowhere.v" in f.msg for f in found), [str(f) for f in found])

    def test_with_tools_publish_a_removed_proofs_folder_is_refused(self):
        """The internal tree reads no key removed_by_cut: a value there, a list or not, changes no verdict."""
        t = self.tree(publish=True)
        t.write(self.FILE, proof(*[copied(path) for path in self.REMOVED]))
        for release in (False, True):
            for key in ([self.LISTED], "no list of fuzz targets"):
                with self.subTest(release=release, key=key):
                    put_entries(t, removed_by_cut=key)
                    found = judged(t, release=release)
                    self.assertEqual(wheres(found), [self.FILE + ":3", self.FILE + ":4"], [str(f) for f in found])
                    self.assertTrue(all(self.REMOVED[1] in f.msg for f in found), [str(f) for f in found])

    def test_the_same_line_is_exempt_without_tools_publish_and_refused_with_it(self):
        """Two trees that differ in tools/publish/ alone, and one judged line naming a missing path in a proofs folder
        the tree does not hold, of a fuzz target that removed_by_cut names: the cut tree exempts it, and this repository
        (with tools/publish/) never does.  The control: the cut tree with no key refuses it."""
        internal, cut = self.tree(publish=True), self.tree(publish=False)
        for t in (internal, cut):
            put_entries(t, removed_by_cut=[self.LISTED])
            t.write(self.FILE, proof(copied(self.REMOVED[0])))
        self.assertEqual(wheres(judged(internal)), [self.FILE + ":3"])
        self.assertEqual(judged(cut), [])
        put_entries(cut)
        self.assertEqual(wheres(judged(cut)), [self.FILE + ":3"])
