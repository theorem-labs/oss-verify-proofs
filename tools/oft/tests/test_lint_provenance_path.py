"""The `provenance-path` rule of `oft lint` (Dispatch issue OSSV-289, R7).

The rule reads the provenance lines of each `.v` file under `projects/*/*/proofs/`, in either layout: in the first 10
lines, `copied from`, `relocated from`, `ported from` or `made from` (in any case) and a path as the next word.  It
refuses a judged line whose path is neither a file nor a folder that holds one, among the paths that git's index holds
and that are on disk or that a sparse checkout leaves out.  It also reads the lines that hold `by derive_y.py`
anywhere in a file (OSSV-595's terms), the leading comments of a file for its sources, the entries of
tools/oft/lint-exceptions.yaml of its own kind, and, when a change deletes or renames a proof file or edits a line of
one of the --changed-only commit that a verdict on another file can read, every proof file.  When a change adds a proof
file, it judges every entry.  In a tree with tools/publish/ it reads no hold.  A cut tree reads two keys of
lint-exceptions.yaml, removed_by_cut and taken_from_public, which list fuzz targets.  There a path in a listed fuzz
target is not refused, and a line whose search reaches a source in a listed fuzz target passes by rule (i): each path
of the line, read in that source, lands in a listed fuzz target.  No entry's line passes so.  The rule judges each file
of a fuzz target of removed_by_cut.  It judges a file of a fuzz target of taken_from_public only in a --changed-only run
whose change adds or edits it, and then only the lines that the change adds or alters.  For such a file, a path in its
own fuzz target is not exempt, and rule (i) does not apply.  An absent fuzz target that neither key lists stays
refused.  It is a cross-project step (plan D1) and runs in every kind of run.

Each test builds a fixture tree (helpers.Tree) and drives `lint.run` through `Tree.lint`, except the tests of
LongLines, which time scan_provenance_paths alone.  A fixture tree plants no `tools/publish/`, so it is a cut tree
(plan D3, "A cut tree"): every test but the tests of the cut-tree rows plants a stand-in file of tools/publish/, so
that the exemption does not apply to it.  Every test that expects no finding for its own lines plants a control as
well, a line that the rule must refuse, and asserts the control's finding: such a test fails while the rule does not
exist."""
import collections
import contextlib
import io
import os
import shutil
import subprocess
import tempfile
import time
import unittest
from unittest import mock

from oft import keys, layout, lint, port
from oft.tests.helpers import HERE, Tree, add_findings, build_record, git, git_commit, git_repo

RULE = "provenance-path"
COPYRIGHT = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
LIB = "projects/zlib/checksum_fuzzer/proofs/lib/"   # the proof library of the fuzz target of the files below
CONTROL = LIB + "Control.v"
FIXTURES = os.path.join(HERE, "fixtures", "provenance-lines")
REASON = "names no file of this tree; listed when the provenance-path rule came (OSSV-289)"
# the list of the projects that a platform release holds whole beside those that facts.hold holds, which this
# repository's lint does not read
HOLD_LIST = lint.PUBLISH_DIR + "/withheld.yaml"
LONG = 1 << 20   # about 1 MB: the length of the long part of each line of LongLines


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

# the fixtures of fixtures/provenance-lines/: the verbatim lines of the tree (t1 of the plan), one file for each shape
Shape = collections.namedtuple("Shape", "name read word at unpin derive_y")


def shape(name, read=None, word=None, at=0, unpin=None, derive_y=False):
    """What the rule says of the fixture `name`: read, the path it reads from the judged line (None: the line names
    no path the rule judges); word, the word of the line as it is written; at, the index of the judged line among the
    fixture's lines; unpin, a function that gives the lines of the fixture without what exempts them (None: nothing
    does); derive_y, whether the judged line holds `by derive_y.py`."""
    return Shape(name, read, word, at, unpin, derive_y)


SHAPES = [
    shape("copied-from-proofs", "projects/cgif/cgif_file_fuzzer/proofs/lib/A/AB1n.v",
          "proofs/cgif/cgif_file_fuzzer/lib/A/AB1n.v,"),
    shape("relocated-from-projects", "projects/libreac/fuzz_pcap/proofs/lib/Prog/memchr.v",
          "projects/libreac/fuzz_pcap/proofs/lib/Prog/memchr.v"),
    shape("ported-from-proofs", "projects/plugin-hostd/fuzz_reply/proofs/lib/A/CfRBridgePrim.v",
          "proofs/plugin-hostd/fuzz_reply/lib/A/CfRBridgePrim.v"),
    shape("made-from-lib-s", LIB + "A/DMdrainTF.v", "lib/A/DMdrainTF.v's"),
    shape("copied-from-range-list"),
    shape("copied-from-range", "projects/cgif/cgif_file_fuzzer/proofs/lib/YG0u.v",
          "proofs/cgif/cgif_file_fuzzer/lib/YG0u.v:13-205,", at=1),
    shape("range-ellipsis", "projects/cgif/cgif_file_fuzzer/proofs/lib/YFhy.v..YFjg.v",
          "proofs/cgif/cgif_file_fuzzer/lib/YFhy.v..YFjg.v", at=1),
    shape("made-from-fuzz-target-sha256", "projects/libdiginet/fuzz_frame/proofs/lib/A/FrameAFacts.v",
          "libdiginet/fuzz_frame", unpin=lambda lines: [l.replace("(file sha256 4bd2511c3bc0;", "(") for l in lines]),
    shape("generator-digest"),
    shape("derived-from-this-library", LIB + "A/APgBase.v", derive_y=True),
    shape("copied-from-proofs-derive-y", "projects/reac-pw/fuzz_headamp/proofs/lib/A/AB13.v", derive_y=True),
    shape("pin-on-the-next-line", "projects/jsoncons/fuzz_bigint/proofs/lib/PlanRegenK.v",
          "projects/jsoncons/fuzz_bigint/proofs/lib/PlanRegenK.v", unpin=lambda lines: lines[:1]),
]


def fixture_lines(name):
    """The verbatim lines of the fixture `name`: every line of its file after the header comment."""
    with open(os.path.join(FIXTURES, name + ".txt"), encoding="utf-8") as f:
        text = f.read()
    assert text.endswith("\n"), name
    return [line for line in text[:-1].split("\n") if not line.startswith("#")]


class Judged(Trees, unittest.TestCase):
    """The lines the rule judges, the path each names, what holds, and what exempts a line."""

    @unittest.skipUnless(shutil.which("jj") and keys.checkout_command(".", "ls-files")[0] != "git",
                         "needs jj and the internal checkout reader")
    def test_an_untracked_provenance_source_is_refused_in_git_and_jj(self):
        t = self.tree()
        source = LIB + "Untracked.v"
        borrowed = LIB + "Borrowed.v"
        ignored_path = LIB + "Ignored.v"
        tracked_ignored_path = LIB + "TrackedIgnored.v"
        t.write(borrowed, proof(copied("lib/Untracked.v")))
        with open(t.path(".gitignore"), "a") as ignored:
            ignored.write("\n/" + ignored_path + "\n/" + tracked_ignored_path + "\n")
        git_repo(t.root)
        t.write(tracked_ignored_path, proof())
        git(t.root, "add", "-f", tracked_ignored_path)
        git(t.root, "commit", "-qm", "Track an ignored source")
        with tempfile.TemporaryDirectory() as temp:
            workspace = os.path.join(temp, "jj")
            subprocess.run(["jj", "git", "clone", "--no-colocate", t.root, workspace],
                           capture_output=True, check=True)
            self.assertTrue(os.path.isdir(os.path.join(workspace, ".jj")))
            self.assertFalse(os.path.lexists(os.path.join(workspace, ".git")))
            for root in (t.root, workspace):
                with self.subTest(root=root):
                    with open(os.path.join(root, source), "w") as f:
                        f.write(proof())
                    with open(os.path.join(root, ignored_path), "w") as f:
                        f.write(proof())
                    walked = lint.walk(root)
                    self.assertIn(source, walked)
                    self.assertIn(tracked_ignored_path, walked)
                    self.assertNotIn(ignored_path, walked)
                    findings = lint.run(root, jobs=1)
                    self.assertFalse([str(f) for f in findings if f.where.startswith(".jj/")])
                    found = [f for f in findings if f.rule == RULE and f.where == borrowed + ":3"]
                    self.assertEqual(len(found), 1, [str(f) for f in found])
                    self.assertIn(source + ", which is neither a file nor a folder of git's index", found[0].msg)
            subprocess.run(["jj", "-R", workspace, "status"], capture_output=True, check=True)
            self.assertIn(source, lint.index_files(workspace))
            self.assertNotIn(ignored_path, lint.index_files(workspace))

    def test_a_broken_jj_workspace_refuses_before_judging_the_tree(self):
        t = self.tree()
        os.mkdir(t.path(".jj"))
        findings = lint.run(t.root, jobs=1)
        self.assertTrue(any(f.rule == "paths" and f.where == t.root and "nothing was examined" in f.msg
                            for f in findings), findings)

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

    def test_made_from_a_fuzz_target_and_a_lib_path_is_judged_under_that_fuzz_target(self):
        t = self.tree()
        json = "projects/json/fuzzer-parse_bjdata/proofs/lib/"
        t.write(LIB + "Gone.v", proof(copied("json/fuzzer-parse_bjdata lib/A/Gone.v", "made")))
        t.write(LIB + "Held.v", proof(copied("json/fuzzer-parse_bjdata lib/A/Held.v", "made")))
        t.write(json + "A/Held.v", "Definition held := 0.\n")
        t.write(LIB + "NoFuzzTarget.v", proof(copied("nosuch/target lib/A/Gone.v", "made")))   # no such fuzz target
        t.write(LIB + "NoLib.v", proof(copied("json/fuzzer-parse_bjdata theories/Gone.v", "made")))   # not lib/
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Gone.v:3"], [str(f) for f in found])
        self.assertIn(json + "A/Gone.v", found[0].msg)
        self.assertNotIn(LIB + "A/Gone.v", found[0].msg)

    def test_a_file_of_the_shared_proof_library_is_judged_with_no_fuzz_target_of_its_own(self):
        """A file of common/ (layout.COMMON_DIR), at its top or deeper, is a proof file of no fuzz target: a path of a
        fuzz target's proofs folder, in either layout's form, is judged as in any proof file, and a path relative to
        the file's own proofs folder (`lib/<rest>`, and derive_y.py's) is read below common/.  A line that it carries
        byte for byte from its source passes there."""
        t = self.tree()
        t.write(LIB + "Held.v", "Definition held := 0.\n")
        t.write(LIB + "Source.v", proof(copied("lib/Held.v")))
        t.write("common/A/Held.v", proof(copied(LIB + "Held.v"), copied("proofs/zlib/checksum_fuzzer/lib/Held.v"),
                                         copied("zlib/checksum_fuzzer lib/Held.v", "made")))
        t.write("common/Carried.v", proof(copied(LIB + "Source.v"), copied("lib/Held.v")))
        t.write("common/Gone.v", proof(copied(LIB + "Gone.v"), copied("lib/Held.v"),
                                       "(* derived from A/Gone.v of this library by derive_y.py *)",
                                       "(* derived from A/Held.v of this library by derive_y.py *)"))
        self.assertEqual(t.generate(), 0, t.last_output)
        for only in (None, git_repo(t.root)):
            with self.subTest(changed_only=only is not None):
                if only is not None:   # an edit of each file, so that the run compares it with the base's copy
                    for rel in ("common/A/Held.v", "common/Carried.v", "common/Gone.v"):
                        t.write(rel, t.read(rel) + "Definition y := 0.\n")
                found = judged(t, changed_only=only)
                self.assertEqual(wheres(found), ["common/Gone.v:%d" % n for n in (3, 4, 5)],
                                 [str(f) for f in found])
                for f, read in zip(sorted(found, key=lambda f: f.where),
                                   (LIB + "Gone.v", "common/lib/Held.v", "common/A/Gone.v")):
                    self.assertIn("read as %s, which is neither a file nor a folder of git's index" % read, f.msg)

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

    def test_a_folder_that_holds_a_file_passes(self):
        t = self.tree()
        t.write("projects/cgif/cgif_file_fuzzer/proofs/lib/Dir/Inner.v", "Definition inner := 0.\n")
        t.write(LIB + "Sub/Inner.v", "Definition inner := 0.\n")
        t.write(LIB + "Dir.v", proof(copied("proofs/cgif/cgif_file_fuzzer/lib/Dir/ (a folder)")))
        t.write(LIB + "Sub.v", proof(copied("lib/Sub (a folder)")))
        t.write(LIB + "Prefix.v", proof(copied("lib/Su (the start of a folder's name)")))
        t.write(LIB + "Empty.v", proof(copied("lib/Empty/ (a folder that nothing holds)")))
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Empty.v:3", LIB + "Prefix.v:3"], [str(f) for f in found])

    def test_a_proofs_folder_with_nothing_after_it_names_the_folder(self):
        """`proofs/<p>/<h>/` and `projects/<p>/<h>/proofs/` with nothing after them name the proofs folder of <p>/<h>,
        in both layouts (R7): the line is refused while the folder holds no file of git's index, and passes when the
        folder holds one."""
        t = self.tree()
        folder = "projects/cgif/cgif_file_fuzzer/proofs/"
        lines = {LIB + "OldFolder.v:3": "proofs/cgif/cgif_file_fuzzer/", LIB + "NewFolder.v:3": folder}
        for where, word in lines.items():
            t.write(where[:-2], proof(copied(word)))
        self.control(t)
        git_repo(t.root)
        t.write(folder + "lib/Held.v", "Definition held := 0.\n")   # on disk, and not in git's index
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + list(lines)), [str(f) for f in found])
        for f in found:
            if f.where in lines:
                self.assertIn("names %s, read as %s," % (lines[f.where], folder), f.msg)
        git(t.root, "add", folder + "lib/Held.v")   # now git's index holds it
        self.assert_only_the_control(judged(t))

    def test_the_trailing_forms_are_removed(self):
        """Line 3 of each file names a file that the tree holds, line 4 one that it does not, each with the trailing
        form: only line 4 is refused, and it names the path with no trailing form."""
        t = self.tree()
        t.write(LIB + "Held.v", "Definition held := 0.\n")
        forms = [".", ",", ";", ":", ")", "'s", ":53", ":53-267", ":13-205,", ":33-63)."]
        for i, form in enumerate(forms):
            held, gone = "lib/Held.v" + form, "lib/Gone%d.v%s" % (i, form)
            t.write(LIB + "Form%d.v" % i, proof(copied(held), copied(gone)))
        found = judged(t)
        self.assertEqual(wheres(found), sorted(LIB + "Form%d.v:4" % i for i in range(len(forms))),
                         [str(f) for f in found])
        by_where = {f.where: f for f in found}
        for i, form in enumerate(forms):
            with self.subTest(form=form):
                f = by_where[LIB + "Form%d.v:4" % i]
                self.assertIn("lib/Gone%d.v%s" % (i, form), f.msg)   # the word as written
                self.assertIn(LIB + "Gone%d.v" % i, f.msg)   # the path it reads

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

    def test_a_file_sha256_or_generator_digest_gives_none(self):
        t = self.tree()
        digest = "ed5c0821ce98f1d99fcd7466c0aa65f7671a8daf838ab8f2b2da9f5038f22ee4"
        t.write(LIB + "Sha.v", proof(copied("json/fuzzer-parse_bjdata lib/A/Gone.v (file sha256 4bd2511c3bc0; "
                                            "reworked)", "made")))
        t.write(LIB + "ShaUnpinned.v", proof(copied("json/fuzzer-parse_bjdata lib/A/Gone.v (reworked)", "made")))
        t.write(LIB + "Generator.v", proof(copied("lib/Gone2.v by rules r1,r2, generator " + digest)))
        t.write(LIB + "GeneratorUnpinned.v", proof(copied("lib/Gone2.v by rules r1,r2")))
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "GeneratorUnpinned.v:3", LIB + "ShaUnpinned.v:3"],
                         [str(f) for f in found])

    def test_a_pin_on_the_next_line_of_the_same_comment_gives_none(self):
        t = self.tree()
        t.write(LIB + "Commit.v", proof("(* Modified by Theorem Labs, 2026-11: copied from lib/Gone.v, with its",
                                        "   module paths changed, at origin/main 2f6c88f44b55. *)"))
        t.write(LIB + "Lps.v", proof("(* Made from projects/cgif/cgif_file_fuzzer/proofs/lib/Gone.v and",
                                     "   lib/Other.v (their LPS 727298f3",
                                     "   start-up certificate regeneration), over this unit's plan and state types."))
        t.write(LIB + "Unpinned.v", proof("(* Modified by Theorem Labs, 2026-11: copied from lib/Gone.v, with its",
                                          "   module paths changed. *)"))   # the same comment, with no pin
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Unpinned.v:3"], [str(f) for f in found])

    def test_a_pin_after_the_comment_closed_does_not_exempt(self):
        """A pin on the next line exempts only while the comment that holds the match does not close after the match,
        on the match's own line; and it is the next line alone that exempts."""
        t = self.tree()
        t.write(LIB + "Closed.v", proof(copied("lib/Gone.v"),
                                        "(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3. *)"))
        t.write(LIB + "Third.v", proof("(* Modified by Theorem Labs, 2026-11: copied from lib/Gone.v, with its",
                                       "   module paths changed and",
                                       "   its statements restated at origin/main 2f6c88f44b55. *)"))
        t.write(LIB + "Next.v", proof("(* Modified by Theorem Labs, 2026-11: copied from lib/Gone.v, with its",
                                      "   module paths changed at origin/main 2f6c88f44b55. *)"))   # pin on next line
        found = judged(t)
        self.assertEqual(wheres(found), [LIB + "Closed.v:3", LIB + "Third.v:3"], [str(f) for f in found])

    def test_a_line_with_no_path_gives_none(self):
        t = self.tree()
        for i, words in enumerate(("copied from the library files of the package", "made from scratch",
                                   "ported from Rocq 9.1 to Rocq 9.2", "copied from theories/Gone.v",
                                   "relocated from https://example.org/gone.v", "made from library/Gone.v",
                                   "copied from libs/Gone.v", "ported from nosuch/target")):
            t.write(LIB + "None%d.v" % i, proof("(* Modified by Theorem Labs, 2026-11: %s. *)" % words))
        self.control(t)
        self.assert_only_the_control(judged(t))

    def test_the_fixture_lines(self):
        """Each fixture's lines, placed in a proof file from line 3 under Anthropic's two lines, get the verdict that
        the plan gives their shape: a path that no held file matches is a finding, and a pin exempts; with the file
        that the line names planted, none."""
        self.assertEqual(sorted(s.name for s in SHAPES),
                         sorted(f[:-4] for f in os.listdir(FIXTURES) if f.endswith(".txt")))

        def planted(variant):
            t = self.tree()
            self.control(t)
            # a fuzz target that the shape `made-from-fuzz-target-sha256` names: it has a harness.yaml
            t.write("projects/libdiginet/fuzz_frame/harness.yaml",
                    t.read("projects/json/fuzzer-parse_bjdata/harness.yaml"))
            for s in SHAPES:
                lines = fixture_lines(s.name)
                if variant == "unpinned" and s.unpin is not None:
                    lines = s.unpin(lines)
                t.write(LIB + "Fixture_%s.v" % s.name.replace("-", "_"), proof(*lines))
                if variant == "held" and s.read is not None:
                    t.write(s.read, "Definition held := 0.\n")
            return t

        def where(s):
            return LIB + "Fixture_%s.v:%d" % (s.name.replace("-", "_"), 3 + s.at)

        judged_shapes = [s for s in SHAPES if s.read is not None]   # the shapes whose line names a path the rule judges
        for variant, expected in (("missing", {where(s): s for s in judged_shapes if s.unpin is None}),
                                  ("held", {}),
                                  ("unpinned", {where(s): s for s in judged_shapes})):
            with self.subTest(variant=variant):
                found = judged(planted(variant))
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + list(expected)), [str(f) for f in found])
                for f in found:
                    if f.where != CONTROL + ":3":
                        s = expected[f.where]
                        self.assertIn(s.read, f.msg)
                        if s.word is not None:
                            self.assertIn(s.word, f.msg)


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
    FLEET = copied("zlib/checksum_fuzzer lib/Nowhere.v", "made")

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

    def rewritten(self, before, listed, after, now, needed=True):
        """A tree whose FILE holds the lines before (from line 3), whose line 3 the rule refuses unless needed is
        False, with the control, and whose entries list the lines listed of FILE, committed as the base; then FILE
        holds the lines after, and the entries list the lines now.  (the tree, the checkout of the base: pr.yml's
        pending base, the keywords of a lint against the base as CI's lint job runs it: --pending-base and
        --changed-only.)"""
        t = self.tree()
        t.write(self.FILE, proof(*before))
        self.control(t)
        self.assertEqual(self.FILE + ":3" in wheres(judged(t)), needed)   # whether the base needs its entry
        put_entries(t, *(entry(self.FILE, line) for line in listed))
        checkout = self.pending_base(t)
        run = {"changed": [self.FILE, lint.EXCEPTIONS], "pending_base": checkout,
               "changed_only": git(t.root, "rev-parse", "HEAD")}
        t.write(self.FILE, proof(*after))
        put_entries(t, *(entry(self.FILE, line) for line in now))
        return t, checkout, run

    def assert_new(self, found, line, other=None):
        """found is the control's finding and one finding of FILE's entry for line as new against the base, which names
        neither the control nor FILE's entry for the line other."""
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        msg = self.entry_findings(found)[0].msg
        self.assertIn("new against the base", msg)
        self.assertIn("%s (line %r)" % (self.FILE, line), msg)
        self.assertNotIn(CONTROL, msg)
        if other is not None:
            self.assertNotIn(repr(other), msg)

    def unreadable(self, root):
        """A patch of lint._head_blobs under which git gives no file of the checkout root."""
        real = lint._head_blobs

        def head_blobs(at, rels, links=True, rev="HEAD"):
            return ({}, sorted(rels)) if at == root else real(at, rels, links, rev)
        return mock.patch.object(lint, "_head_blobs", head_blobs)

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

    def test_an_entry_that_takes_the_new_words_of_its_line_is_not_new(self):
        """The change rewrites words of FILE's listed line, beside the same path, and its entry takes the new line in
        place of the base's.  The lint against the base does not refuse that entry as new: it stands for the base's
        entry, whose line names the same path.  The rule reads the base's copy of FILE from the base's checkout.  The
        control: where git cannot give that copy, it matches nothing, and the entry is new."""
        t, checkout, run = self.rewritten([self.LINE], [self.LINE], [self.WORDS], [self.WORDS])
        self.assert_only_the_control(judged(t, **run))
        with self.unreadable(checkout):
            self.assert_new(judged(t, **run), self.WORDS)

    def test_an_entry_that_keeps_its_paths_at_another_line_is_not_new(self):
        """The same, with a line added above the rewritten line: where the line stands does not matter."""
        t, _, run = self.rewritten([self.LINE], [self.LINE], ["(* a line above it *)", self.WORDS], [self.WORDS])
        self.assert_only_the_control(judged(t, **run))

    def test_an_entry_whose_line_changes_a_path_is_new(self):
        line = copied("lib/Elsewhere.v")
        t, _, run = self.rewritten([self.LINE], [self.LINE], [line], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_adds_a_path_is_new(self):
        t, _, run = self.rewritten([self.LINE], [self.LINE], [self.TWO], [self.TWO])
        self.assert_new(judged(t, **run), self.TWO)

    def test_an_entry_whose_line_drops_a_path_is_new(self):
        t, _, run = self.rewritten([self.TWO], [self.TWO], [self.LINE], [self.LINE])
        self.assert_new(judged(t, **run), self.LINE)

    def test_an_entry_whose_line_changes_a_path_with_the_same_word_is_new(self):
        """The fleet form names its path with two words, of which the rule keeps the fuzz target as the word: a change
        of the path that keeps that word is a changed path."""
        line = self.FLEET.replace("lib/Nowhere.v with", "lib/Elsewhere.v on a branch, with")
        t, _, run = self.rewritten([self.FLEET], [self.FLEET], [line], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_names_its_path_in_another_form_is_not_new(self):
        """The rewritten line names the same path in the layout's whole form, the file's own proofs folder's
        `projects/<p>/<h>/proofs/lib/...`, in place of `lib/`: the paths, read as the rule reads them, are the same."""
        line = self.WORDS.replace("lib/Nowhere.v", LIB + "Nowhere.v")
        t, _, run = self.rewritten([self.LINE], [self.LINE], [line], [line])
        self.assert_only_the_control(judged(t, **run))

    def test_an_entry_whose_line_names_a_fleet_path_by_its_whole_path_is_not_new(self):
        """The listed line names lib/Nowhere.v in the fleet form after zlib/checksum_fuzzer, a fuzz target of the tree;
        the rewrite names the same path by its whole path.  No change outside the lines makes either name more."""
        line = self.FLEET.replace("made from zlib/checksum_fuzzer lib/Nowhere.v with", "made from %sNowhere.v on a "
                                  "branch, with" % LIB)
        t, _, run = self.rewritten([self.FLEET], [self.FLEET], [line], [line])
        self.assert_only_the_control(judged(t, **run))

    def test_an_entry_whose_line_loses_the_pin_of_its_next_line_is_new(self):
        """FILE's listed line names lib/A.v, which no file holds, in a comment that closes on the line, and
        lib/Nowhere.v in one that a pin on the next line exempts, so it names lib/A.v alone.  The change rewrites the
        line's words and removes the pin: the line names both paths, and its entry is new.  The control: with the pin
        kept, the new line names lib/A.v alone, and its entry is not new."""
        before = ["(* copied from lib/A.v *) (* copied from lib/Nowhere.v and", "   at 0123abcd *)"]
        line = "(* now copied from lib/A.v *) (* copied from lib/Nowhere.v and"
        t, _, run = self.rewritten(before, [before[0]], [line, "   on a branch *)"], [line])
        self.assert_new(judged(t, **run), line)
        t.write(self.FILE, proof(line, before[1]))
        self.assert_only_the_control(judged(t, **run))

    def test_an_entry_whose_line_brings_in_a_path_behind_the_pin_of_its_next_line_is_new(self):
        """The change rewrites FILE's listed line, which names lib/Nowhere.v, to a line that names lib/Nowhere.v in a
        comment that closes on the line and lib/Other.v in one that a pin on the next line exempts.  As the rule reads
        it, the line names lib/Nowhere.v alone, as the base's does, but its entry is new: a later change that removes
        the pin, and leaves the entry as it is, would leave lib/Other.v, which no file holds, to the entry."""
        line = "(* now copied from lib/Nowhere.v *) (* copied from lib/Other.v and"
        t, _, run = self.rewritten([self.LINE], [self.LINE], [line, "   at 0123abcd *)"], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_brings_in_a_path_of_a_fuzz_target_the_tree_lacks_is_new(self):
        """The change rewrites FILE's listed line and adds `made from acme/fuzz_new lib/Secret.v`, in the fleet form,
        for acme/fuzz_new, which is no fuzz target of the tree.  As the rule reads it, the line names lib/Nowhere.v
        alone, as the base's does, but its entry is new: a later change that adds acme/fuzz_new's harness.yaml, and
        leaves the line and the entry as they are, would leave its lib/Secret.v, which no file holds, to the entry."""
        line = self.WORDS.replace(" with", " and made from acme/fuzz_new lib/Secret.v with", 1)
        t, _, run = self.rewritten([self.LINE], [self.LINE], [line], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_moves_a_path_from_behind_a_pin_to_behind_a_fuzz_target_is_new(self):
        """FILE's listed line names lib/Nowhere.v, and acme/new's lib/S.v in a comment that a pin on the next line
        exempts.  The rewrite drops the pin and names lib/S.v in the fleet form after acme/new, which is no fuzz target
        of the tree.  Read with no pin, or as the rule reads it, the line names no path that the base's does not, but
        its entry is new: a later change that adds acme/new's harness.yaml would leave lib/S.v to the entry, which the
        pin kept from the base's line."""
        before = ["(* copied from lib/Nowhere.v *) (* copied from projects/acme/new/proofs/lib/S.v and",
                  "   at 0123abcd *)"]
        line = "(* now copied from lib/Nowhere.v *) (* made from acme/new lib/S.v *)"
        t, _, run = self.rewritten(before, [before[0]], [line], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_moves_a_path_from_behind_a_fuzz_target_to_behind_a_pin_is_new(self):
        """FILE's listed line names lib/Nowhere.v, and lib/S.v in the fleet form after acme/new, which is no fuzz target
        of the tree.  The rewrite names lib/S.v by its whole path, in a comment that a pin on the next line exempts.
        With each `<p>/<h>` read as a fuzz target, or as the rule reads it, the line names no path that the base's does
        not, but its entry is new: a later change that removes the pin would leave lib/S.v to the entry, which no
        change outside the base's line could bring in without acme/new's harness.yaml."""
        before = "(* copied from lib/Nowhere.v *) (* made from acme/new lib/S.v *)"
        line = "(* now copied from lib/Nowhere.v *) (* copied from projects/acme/new/proofs/lib/S.v and"
        t, _, run = self.rewritten([before], [before], [line, "   at 0123abcd *)"], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_brings_in_a_path_behind_both_a_pin_and_a_fuzz_target_is_new(self):
        """The rewrite adds `made from acme/new lib/S.v`, acme/new no fuzz target of the tree, in a comment that a pin
        on the next line exempts.  With no pin, or with each `<p>/<h>` read as a fuzz target, or as the rule reads it,
        the line names lib/Nowhere.v alone, as the base's does, but its entry is new: a later change that removes the
        pin and adds acme/new's harness.yaml would leave lib/S.v to the entry."""
        line = "(* now copied from lib/Nowhere.v *) (* made from acme/new lib/S.v and"
        t, _, run = self.rewritten([self.LINE], [self.LINE], [line, "   at 0123abcd *)"], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_names_a_gated_path_again_behind_a_pin_is_new(self):
        """FILE's listed line names acme/x's lib/S.v in the fleet form after acme/x, which is no fuzz target of the
        tree.  The rewrite keeps that and names the same path again by its whole path, in a comment that a pin on the
        next line exempts.  As the rule reads it, and with each `<p>/<h>` read as a fuzz target, the line names what the
        base's does, but its entry is new: a later change that removes the pin would leave lib/S.v to the entry, which
        the base's line names only once acme/x is added."""
        before = "(* copied from lib/Nowhere.v *) (* made from acme/x lib/S.v *)"
        line = ("(* now copied from lib/Nowhere.v *) (* made from acme/x lib/S.v and copied from "
                "projects/acme/x/proofs/lib/S.v")
        t, _, run = self.rewritten([before], [before], [line, "   at 0123abcd *)"], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_names_a_path_through_another_fuzz_target_is_new(self):
        """FILE's listed line names acme/fy's lib/S.v in the fleet form; the rewrite names the same path through acme/fx
        (`acme/fx lib/../../../fy/proofs/lib/S.v`), neither a fuzz target of the tree.  With every `<p>/<h>` read as a
        fuzz target both lines name the same paths, but the entry is new: a later change that adds acme/fx's
        harness.yaml alone would leave lib/S.v to the entry, which the base's line names only once acme/fy is added."""
        before = "(* copied from lib/Nowhere.v *) (* made from acme/fy lib/S.v *)"
        line = "(* now copied from lib/Nowhere.v *) (* made from acme/fx lib/../../../fy/proofs/lib/S.v *)"
        t, _, run = self.rewritten([before], [before], [line], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_brings_in_a_path_after_a_fuzz_target_with_an_ending_is_new(self):
        """The rewrite adds `made from acme/fx, lib/S.v`: the rule strips the comma from acme/fx, which is no fuzz
        target of the tree, and reads the fleet form.  The entry is new: a later change that adds acme/fx's
        harness.yaml would leave lib/S.v to the entry."""
        line = self.WORDS.replace(" with", " and made from acme/fx, lib/S.v with", 1)
        t, _, run = self.rewritten([self.LINE], [self.LINE], [line], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_adds_a_second_fuzz_target_for_its_path_is_new(self):
        """FILE's listed line names acme/st's lib/W.v in the fleet form; the rewrite keeps that and names the same path
        again through acme/uv (`acme/uv lib/../../../st/proofs/lib/W.v`), neither a fuzz target of the tree.  The entry
        is new: a later change that adds acme/uv's harness.yaml alone would leave lib/W.v to the entry, which the base's
        line names only once acme/st is added."""
        before = "(* copied from lib/Nowhere.v *) (* made from acme/st lib/W.v *)"
        line = ("(* now copied from lib/Nowhere.v *) (* made from acme/st lib/W.v and made from acme/uv "
                "lib/../../../st/proofs/lib/W.v *)")
        t, _, run = self.rewritten([before], [before], [line], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_puts_its_paths_behind_the_pin_of_its_next_line_is_new(self):
        """The rewrite leaves its comment open and adds lib/Other.v, with a pin on the next line: the rule judges no
        path of the line, and its entry clears no finding, but the entry is new: the line names, as the rule reads it,
        not the base's paths, and a later change that removes the pin would leave lib/Other.v to the entry."""
        line = "(* now copied from lib/Nowhere.v and copied from lib/Other.v and"
        t, _, run = self.rewritten([self.LINE], [self.LINE], [line, "   at 0123abcd *)"], [line])
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_moves_its_pin_to_the_next_line_is_new(self):
        """FILE's listed line pins lib/Nowhere.v on the line itself, so the rule judges no path of it; the rewrite moves
        the pin to the next line and keeps the comment open, so the rule still judges none.  The entry is new: a later
        change that removes the next line's pin would leave lib/Nowhere.v to the entry, while no change outside the
        base's line removes the pin on that line."""
        before = "(* copied from lib/Nowhere.v at 1234567 *)"
        line = "(* now copied from lib/Nowhere.v and"
        t, _, run = self.rewritten([before], [before], [line, "   at 0123abcd *)"], [line], needed=False)
        self.assert_new(judged(t, **run), line)

    def test_an_entry_whose_line_drops_a_path_that_the_pin_of_its_next_line_hid_is_not_new(self):
        """FILE's listed line names lib/Nowhere.v, and lib/Other.v in a comment that a pin on the next line exempts.
        The change rewrites its words and drops lib/Other.v and the pin: the line names lib/Nowhere.v alone, as the
        base's does as the rule reads it, and it names no path that the base's line does not."""
        before = ["(* copied from lib/Nowhere.v *) (* copied from lib/Other.v and", "   at 0123abcd *)"]
        t, _, run = self.rewritten(before, [before[0]], [self.WORDS], [self.WORDS])
        self.assert_only_the_control(judged(t, **run))

    def test_an_entry_whose_text_names_other_paths_in_a_second_copy_is_new(self):
        """FILE's listed line names lib/Nowhere.v in a comment that closes on the line and lib/Other.v in one that a pin
        on the next line exempts.  The change rewrites its words and keeps the pin: the line names lib/Nowhere.v, and
        its entry is not new.  A second copy of the new line, with no pin on the next line, names both paths, and the
        entry is new."""
        before = ["(* copied from lib/Nowhere.v *) (* copied from lib/Other.v and", "   at 0123abcd *)"]
        line = "(* now copied from lib/Nowhere.v *) (* copied from lib/Other.v and"
        pinned = [line, before[1]]
        t, _, run = self.rewritten(before, [before[0]], pinned, [line])
        self.assert_only_the_control(judged(t, **run))
        t.write(self.FILE, proof(*pinned, line, "   on a branch *)"))
        self.assert_new(judged(t, **run), line)

    def test_a_second_new_entry_for_one_base_entry_is_new(self):
        """The change writes two lines with new words in place of FILE's listed line, each beside the same path, and an
        entry for each.  Both could stand for the one base entry: the first in the order of lint-exceptions.yaml stands
        for it, and the second is new, in either order."""
        other = self.LINE.replace("with its module paths changed", "with its module paths and its names changed")
        for first, second in ((self.WORDS, other), (other, self.WORDS)):
            with self.subTest(first=first):
                t, _, run = self.rewritten([self.LINE], [self.LINE], [self.WORDS, other], [first, second])
                self.assert_new(judged(t, **run), second, first)

    def test_a_new_entry_beside_its_base_entry_is_new(self):
        """The change keeps FILE's listed line and its entry, and adds a copy of the line with new words and an entry
        for it.  The tree still holds the base's entry, so the new entry stands for no base entry, and it is new."""
        t, _, run = self.rewritten([self.LINE], [self.LINE], [self.LINE, self.WORDS], [self.LINE, self.WORDS])
        self.assert_new(judged(t, **run), self.WORDS, self.LINE)

    def test_an_entry_that_keeps_its_paths_in_a_left_out_file_is_not_new(self):
        """The change of test_an_entry_that_takes_the_new_words_of_its_line_is_not_new, committed, in a checkout that
        leaves FILE out.  The rule reads the tree's copy of FILE from git's objects at HEAD, and the entry is not new.
        The lint names no --changed-only commit: with one, a change that edits the provenance lines of a left-out file
        asks for the whole checkout (HeadEdit).  The control: where git cannot give the tree's copy, it matches nothing,
        and the entry is new."""
        t, _, run = self.rewritten([self.LINE], [self.LINE], [self.WORDS], [self.WORDS])
        git_commit(t.root)
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/" + self.FILE)
        self.assertEqual(lint.left_out(t.root), {self.FILE})
        del run["changed_only"]
        self.assert_only_the_control(judged(t, **run))
        with self.unreadable(t.root):
            self.assert_new(judged(t, **run), self.WORDS)

    def test_without_a_base_no_entry_is_new(self):
        t, checkout, line = self.entries_tree()
        put_entries(t, entry(LIB + "Old.v", line), entry(CONTROL, line), entry(LIB + "New.v", line))
        with_base = judged(t, changed=[lint.EXCEPTIONS], pending_base=checkout)
        self.assertEqual(wheres(with_base), [lint.EXCEPTIONS], [str(f) for f in with_base])
        self.assertEqual(judged(t), [])   # a local lint: no base
        self.assertEqual(judged(t, changed=[lint.EXCEPTIONS]), [])   # a change, and no base to compare with

    def test_in_a_cut_tree_no_entry_is_new_against_the_base(self):
        """A cut tree has no tools/publish/.  Its entries came through the cut from the internal tree, whose lint
        refused a new one, and a publication brings the entries of the files that it publishes, so the base's list does
        not judge them.  The same tree with a stand-in file of tools/publish/ is the control."""
        t, checkout, line = self.entries_tree(publish=False)
        put_entries(t, entry(LIB + "Old.v", line), entry(CONTROL, line), entry(LIB + "New.v", line))
        self.assertEqual(judged(t, changed=[lint.EXCEPTIONS], pending_base=checkout), [])
        t.write(lint.PUBLISH_DIR + "/needles.txt", "a needle\n")
        found = judged(t, changed=[lint.EXCEPTIONS], pending_base=checkout)
        self.assertEqual(wheres(found), [lint.EXCEPTIONS], [str(f) for f in found])
        self.assertIn(LIB + "New.v", found[0].msg)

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

    def test_an_entry_whose_line_is_gone_gives_a_finding(self):
        line = copied("lib/Nowhere.v")
        for what, text in (("the line was edited", proof(copied("lib/Nowhere.v").replace("2026-11", "2026-12"))),
                           ("the line is at line 11", proof(*["(* a *)"] * 7, "(* b *)", line))):
            with self.subTest(what):
                t = self.tree()
                self.control(t)
                t.write(self.FILE, text)
                put_entries(t, entry(CONTROL, line), entry(self.FILE, line))
                found = judged(t)
                entries = self.entry_findings(found)
                self.assertEqual(len(entries), 1, [str(f) for f in found])
                self.assertIn(self.FILE, entries[0].msg)
                self.assertNotIn(CONTROL, entries[0].msg)

    def test_an_entry_whose_line_now_names_a_file_gives_a_finding_in_a_changed_only_run(self):
        """Whether an entry's line names a file needs no read of the entry's file, so a --changed-only run that does not
        read it judges it: the change adds the file that the line names."""
        t = self.tree()
        line = copied("lib/Later.v")
        t.write(self.FILE, proof(line))
        self.control(t)
        put_entries(t, entry(self.FILE, line), entry(CONTROL, copied("lib/Nowhere.v")))
        base = git_repo(t.root)
        self.assertEqual(judged(t), [])
        t.write(LIB + "Later.v", "Definition later := 0.\n")
        git(t.root, "add", LIB + "Later.v")   # git's index holds the new file, as it does in the commit CI checks out
        for kw in ({"changed_only": base}, {}):
            with self.subTest(kw):
                found = judged(t, **kw)
                self.assertEqual(wheres(found), [lint.EXCEPTIONS], [str(f) for f in found])
                self.assertIn(self.FILE, found[0].msg)
                self.assertNotIn(CONTROL, found[0].msg)

    def test_an_entry_that_is_not_exact_gives_a_finding(self):
        line = copied("lib/Nowhere.v")
        exact = entry(self.FILE, line)
        cases = {"no reason": {k: v for k, v in exact.items() if k != "reason"},
                 "another key": dict(exact, count=1),
                 "an empty reason": dict(exact, reason=""),
                 "a line that is no string": dict(exact, line=3),
                 "an empty line": dict(exact, line="")}
        for what, bad in cases.items():
            with self.subTest(what):
                t = self.tree()
                t.write(self.FILE, proof(line))
                self.control(t)
                put_entries(t, entry(CONTROL, copied("lib/Nowhere.v")), bad)
                found = judged(t)
                entries = self.entry_findings(found)
                self.assertGreaterEqual(len(entries), 1, [str(f) for f in found])
                self.assertTrue(all(self.FILE in f.msg and CONTROL not in f.msg for f in entries),
                                [str(f) for f in entries])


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

    def test_a_chain_of_two_copies_passes(self):
        """SOURCE, a copy of it in zlib/api-driver, and a copy of that copy in json/fuzzer-parse_bjdata, which names
        the first copy alone: each copy carries LINE."""
        t = self.tree()
        self.donor(t)
        self.control(t)
        t.write(self.COPY, self.copy_of(self.SOURCE))
        t.write(self.JSON + "Prog/bcmp_c.v", self.copy_of(self.COPY))
        self.assert_only_the_control(judged(t))

    def test_a_chain_longer_than_the_bound_is_not_carried(self):
        """Copies in zlib/api-driver: the first is a copy of SOURCE, and each other one a copy of the one before it.
        The copy whose chain reads lint.CARRIED_DEPTH sources to reach SOURCE passes, and the next one is judged in its
        own fuzz target."""
        t = self.tree()
        self.donor(t)
        self.control(t)
        source = self.SOURCE
        for i in range(1, lint.CARRIED_DEPTH + 2):
            copy = self.API + "Chain%d.v" % i
            t.write(copy, self.copy_of(source))
            source = copy
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", source + ":3"]), [str(f) for f in found])

    def test_a_chain_whose_files_also_name_their_successors_keeps_the_bound(self):
        """The chain of test_a_chain_longer_than_the_bound_is_not_carried, with each copy naming the next one too, so
        the files form loops.  The search reaches a file once, at the least number of steps, so it keeps the bound: the
        copy that is lint.CARRIED_DEPTH sources from SOURCE passes, and the next one, one source further, is judged in
        its own fuzz target."""
        t = self.tree()
        self.donor(t)
        self.control(t)
        names = [self.API + "Chain%d.v" % i for i in range(1, lint.CARRIED_DEPTH + 2)]
        for i, copy in enumerate(names):
            before = names[i - 1] if i else self.SOURCE
            after = [copied(names[i + 1])] if i + 1 < len(names) else []
            t.write(copy, self.copy_of(before, *after))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", names[-1] + ":3"]), [str(f) for f in found])

    def test_fifty_files_that_name_each_other_are_judged_at_once(self):
        """50 files of one fuzz target hold the same refused line 3 and name each other, as the files of
        test_files_that_name_each_other_are_each_read_a_bounded_number_of_times do, ten of them.  The run reads each
        file at most four times (the judge reads it, and a search reads it as a source), refuses each line 3, and takes
        well under 5 s, where a search of every chain of sources does not end."""
        t = self.tree()
        ring = ["Ring%02d.v" % i for i in range(50)]
        for name in ring:
            others = (copied("lib/" + other) for other in ring if other != name)
            t.write(LIB + name, proof(copied("lib/Gone.v"), *others))
        reads, real = [0], lint.provenance_lines_on_disk

        def counted(rel, path):
            reads[0] += 1
            return real(rel, path)

        started = time.monotonic()
        with mock.patch.object(lint, "provenance_lines_on_disk", counted):
            found = judged(t, jobs=1)
        self.assertLess(time.monotonic() - started, 5)
        self.assertLessEqual(reads[0], 4 * len(ring), "%d reads of %d files" % (reads[0], len(ring)))
        self.assertEqual(wheres(found), sorted(LIB + name + ":3" for name in ring), [str(f) for f in found])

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

    def test_a_source_that_the_index_does_not_hold_carries_nothing(self):
        """The donor's files are on disk, and not in git's index: the copy's line 3 is judged in its own fuzz target,
        and SOURCE's own line 3 is refused too.  When git's index holds them, the line is carried."""
        t = self.tree()
        self.control(t)
        git_repo(t.root)
        self.donor(t)
        t.write(self.COPY, self.copy_of(self.SOURCE))
        git(t.root, "add", self.COPY)
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.SOURCE + ":3", self.COPY + ":3",
                                                self.COPY + ":4"]), [str(f) for f in found])
        self.assertIn(self.API + "R_memchr.v", [f for f in found if f.where == self.COPY + ":3"][0].msg)
        git(t.root, "add", self.SOURCE, LIB + "R_memchr.v")
        self.assert_only_the_control(judged(t))

    def test_a_line_that_an_entry_of_its_source_lists_needs_its_own_entry(self):
        """The donor holds no lib/R_memchr.v, so LINE is refused in SOURCE, and an entry of SOURCE clears it there.  The
        copy's LINE is refused all the same: a file's verdict never depends on another file's entry.  Its finding says
        that the line is carried from a source line that an entry lists, and that the copy needs its own entry for the
        line.  Without SOURCE's entry, SOURCE's LINE is refused too, and the copy's finding asks for no entry.  The
        control: where the donor holds lib/R_memchr.v, LINE is refused nowhere, and the copy's LINE passes in SOURCE
        by its paths."""
        t = self.tree()
        self.donor(t, memchr=False)
        self.control(t)
        t.write(self.COPY, self.copy_of(self.SOURCE))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.SOURCE + ":3", self.COPY + ":3"]),
                         [str(f) for f in found])
        self.assertNotIn("needs its own entry", [f for f in found if f.where == self.COPY + ":3"][0].msg)
        put_entries(t, entry(self.SOURCE, self.LINE))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3"]), [str(f) for f in found])
        msg = [f for f in found if f.where == self.COPY + ":3"][0].msg
        self.assertIn(self.API + "R_memchr.v", msg)
        self.assertIn("carried from a source line that an entry lists", msg)
        self.assertIn("%s needs its own entry of rule %s for the line %r" % (self.COPY, RULE, self.LINE), msg)
        self.assertNotIn("needs its own entry", [f for f in found if f.where == CONTROL + ":3"][0].msg)
        put_entries(t)
        t.write(self.DONOR + "R_memchr.v", "Definition memchr := 0.\n")
        self.assert_only_the_control(judged(t))

    def test_an_entry_of_a_line_that_an_entry_of_its_source_lists_is_needed(self):
        """The tree of the test above, with an entry of SOURCE and an entry of the copy for LINE: the copy's entry
        clears its LINE, and it is no finding.  LINE does not pass in SOURCE by its paths, so the entry is not
        unneeded.  The control: with SOURCE's entry alone, the copy's LINE is refused."""
        t = self.tree()
        self.donor(t, memchr=False)
        self.control(t)
        t.write(self.COPY, self.copy_of(self.SOURCE))
        put_entries(t, entry(self.SOURCE, self.LINE), entry(self.COPY, self.LINE))
        self.assert_only_the_control(judged(t))
        put_entries(t, entry(self.SOURCE, self.LINE))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3"]), [str(f) for f in found])

    def test_an_entry_of_a_line_that_the_base_lists_in_its_source_is_not_new(self):
        """The base holds the donor, with no lib/R_memchr.v, and SOURCE's entry for LINE.  The change adds the copy,
        whose line 5 is OWN, a line that no source holds, and an entry of the copy for LINE and for OWN.  The lint
        against the base (--pending-base) does not refuse the entry for LINE as new: LINE is carried from SOURCE's
        line, which the base already lists.  The control: it refuses the entry for OWN as new."""
        t = self.tree()
        self.donor(t, memchr=False)
        self.control(t)
        put_entries(t, entry(self.SOURCE, self.LINE))
        checkout = self.pending_base(t)
        own = copied("lib/Own.v")
        t.write(self.COPY, self.copy_of(self.SOURCE, own))
        put_entries(t, entry(self.SOURCE, self.LINE), entry(self.COPY, self.LINE), entry(self.COPY, own))
        git_commit(t.root)   # git's index holds the copy, as it does in the commit CI checks out
        found = judged(t, changed=[self.COPY, lint.EXCEPTIONS], pending_base=checkout)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
        self.assertIn("new against the base", msg)
        self.assertIn(repr(own), msg)
        self.assertNotIn(repr(self.LINE), msg)

    def test_an_entry_that_the_base_lists_and_the_tree_removes_gives_no_leave(self):
        """The base holds the donor, with no lib/R_memchr.v, and SOURCE's entry for LINE.  The change adds the copy and
        an entry of the copy for LINE, and removes SOURCE's entry.  The lint against the base (--pending-base) refuses
        the copy's entry as new: leave needs an entry that the base and the tree both hold.  SOURCE's LINE is refused
        too, since no entry clears it now.  The control: with SOURCE's entry kept, the copy's entry has leave."""
        t = self.tree()
        self.donor(t, memchr=False)
        self.control(t)
        put_entries(t, entry(self.SOURCE, self.LINE))
        checkout = self.pending_base(t)
        t.write(self.COPY, self.copy_of(self.SOURCE))
        put_entries(t, entry(self.COPY, self.LINE))
        git_commit(t.root)   # git's index holds the copy, as it does in the commit CI checks out
        kw = {"changed": [self.COPY, lint.EXCEPTIONS], "pending_base": checkout}
        found = judged(t, **kw)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.SOURCE + ":3", lint.EXCEPTIONS]),
                         [str(f) for f in found])
        msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
        self.assertIn("new against the base", msg)
        self.assertIn(self.COPY, msg)
        put_entries(t, entry(self.SOURCE, self.LINE), entry(self.COPY, self.LINE))
        self.assert_only_the_control(judged(t, **kw))

    def test_two_new_files_that_name_each_other_give_their_new_entries_no_leave(self):
        """A, in zlib/api-driver, and B, in json/fuzzer-parse_bjdata, are new files that name each other and carry
        LINE, which neither fuzz target holds lib/R_memchr.v for, with a new entry each.  The lint against a base
        without them refuses both entries as new: an entry gives leave to a new entry only when the base lists it too,
        so A's new entry gives B's none, and B's gives A's none.  The controls: where the base holds B and B's entry,
        A's entry has leave, from B's line; where the base holds SOURCE, with no lib/R_memchr.v, and SOURCE's entry,
        and A names SOURCE too, A's entry has leave, and so has B's, down the chain through A."""
        a, b = self.COPY, self.JSON + "Prog/bcmp_c.v"
        for what in ("no base entry", "B's entry in the base", "SOURCE's entry in the base"):
            with self.subTest(what):
                t = self.tree()
                self.control(t)
                base, a_text = [], self.copy_of(b)
                if what == "B's entry in the base":
                    t.write(b, self.copy_of(a))
                    base = [entry(b, self.LINE)]
                elif what == "SOURCE's entry in the base":
                    self.donor(t, memchr=False)
                    base = [entry(self.SOURCE, self.LINE)]
                    a_text = self.copy_of(b, copied(self.SOURCE))
                put_entries(t, *base)
                checkout = self.pending_base(t)
                t.write(a, a_text)
                t.write(b, self.copy_of(a))
                put_entries(t, *base, entry(a, self.LINE), entry(b, self.LINE))
                git_commit(t.root)   # git's index holds A and B, as it does in the commit CI checks out
                found = judged(t, changed=[a, b, lint.EXCEPTIONS], pending_base=checkout)
                if what == "no base entry":
                    self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS, lint.EXCEPTIONS]),
                                     [str(f) for f in found])
                    msgs = [f.msg for f in found if f.where == lint.EXCEPTIONS]
                    self.assertTrue(all("new against the base" in msg for msg in msgs), msgs)
                    self.assertEqual(sorted(rel for rel in (a, b) for msg in msgs if "for %s " % rel in msg),
                                     sorted([a, b]), msgs)
                else:
                    self.assert_only_the_control(found)

    def test_a_finding_names_one_entry_where_two_entries_of_its_file_begin_alike(self):
        """The copy carries CARRIED from SOURCE, where it passes, and has its own OWN, which is refused in the copy's
        fuzz target.  The two lines begin with the same 70 characters, and an entry of the copy lists each.  The rule
        asks to remove the entry of CARRIED alone, and its finding gives that entry's whole line, so that a reader
        removes that entry and not the other."""
        carried = "(* Modified by Theorem Labs, 2026-10: copied from lib/R_memchr.v, with its first walk. *)"
        own = "(* Modified by Theorem Labs, 2026-10: copied from lib/R_memchr.v, with its second walk. *)"
        self.assertEqual(carried[:70], own[:70])
        t = self.tree()
        t.write(self.SOURCE, proof(carried))
        t.write(LIB + "R_memchr.v", "Definition memchr := 0.\n")
        self.control(t)
        t.write(self.COPY, proof(carried, copied(self.SOURCE), own))
        put_entries(t, entry(self.COPY, carried), entry(self.COPY, own))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
        self.assertIn(repr(carried), msg)
        self.assertNotIn(repr(own), msg)
        self.assertIn("Remove the entry", msg)

    def test_an_entry_of_a_source_clears_no_derive_y_line(self):
        """SOURCE's line 3 is a derive_y.py line that names a lib/Gone.v that no file holds, and an entry lists it.  No
        entry clears a derive_y line, so SOURCE's line is refused, and the copy that carries it is refused too.  The
        copy's finding asks for no entry of its own, since no entry would clear its line."""
        derived = "(* derived from lib/Gone.v of this library by derive_y.py *)"
        t = self.tree()
        t.write(self.SOURCE, proof(derived))
        self.control(t)
        t.write(self.COPY, proof(derived, copied(self.SOURCE)))
        put_entries(t, entry(self.SOURCE, derived))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.SOURCE + ":3", self.COPY + ":3"]),
                         [str(f) for f in found])
        self.assertNotIn("needs its own entry", [f for f in found if f.where == self.COPY + ":3"][0].msg)

    def test_a_line_of_the_leading_comments_after_line_10_names_a_source(self):
        """The copy names SOURCE only on its line 12, which is in its leading comments, the comments from line 1 to its
        first code: SOURCE is a source, and the copy's LINE passes there.  The control: the same lines after a line of
        code at line 11, so line 12 is not in the leading comments, and the copy's LINE is refused."""
        header = ["(* a line of the header *)"] * 7   # lines 4 to 10
        for what, eleven, passes in (("in the leading comments", "(* the header goes on *)", True),
                                     ("after a line of code", "Definition y := 0.", False)):
            with self.subTest(what):
                t = self.tree()
                self.donor(t)
                self.control(t)
                t.write(self.COPY, proof(self.LINE, *header, eleven, copied(self.SOURCE)))
                found = judged(t)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + ([] if passes else [self.COPY + ":3"])),
                                 [str(f) for f in found])

    def test_two_files_that_name_each_other_each_need_their_own_entry(self):
        """A copy in zlib/api-driver and a copy in json/fuzzer-parse_bjdata name each other as their source, carry
        LINE, and hold an entry each for it, since neither fuzz target holds a lib/R_memchr.v.  Neither entry is
        unneeded: LINE passes by its paths in neither file, and an entry of one file makes no line of the other pass.
        The control: once the json file's entry is removed, its LINE is refused, and the finding asks for its entry."""
        t = self.tree()
        self.control(t)
        a, b = self.COPY, self.JSON + "Prog/bcmp_c.v"
        t.write(a, self.copy_of(b))
        t.write(b, self.copy_of(a))
        put_entries(t, entry(a, self.LINE), entry(b, self.LINE))
        self.assert_only_the_control(judged(t))
        put_entries(t, entry(a, self.LINE))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", b + ":3"]), [str(f) for f in found])
        self.assertIn("%s needs its own entry" % b, [f for f in found if f.where == b + ":3"][0].msg)

    def test_an_entry_whose_line_passes_by_its_paths_only_past_the_bound_is_kept(self):
        """A.v names B.v, and B.v names the last of a chain of copies in zlib/api-driver whose first is a copy of
        SOURCE, where LINE passes by its paths: B.v's LINE passes lint.CARRIED_DEPTH sources down, and A.v's LINE one
        source further, past the bound.  Each of A.v and B.v holds an entry for LINE.  The rule refuses B.v's entry
        alone: B.v's LINE passes by its paths, and A.v's LINE passes by its paths nowhere within the bound, and B.v's
        entry does not make it pass.  Once B.v's entry is removed, the rule refuses nothing."""
        t = self.tree()
        self.donor(t)
        self.control(t)
        a, b = self.API + "A.v", self.API + "B.v"
        source = self.SOURCE
        for i in range(1, lint.CARRIED_DEPTH):
            copy = self.API + "Chain%d.v" % i
            t.write(copy, self.copy_of(source))
            source = copy
        t.write(b, self.copy_of(source))
        t.write(a, self.copy_of(b))
        put_entries(t, entry(a, self.LINE), entry(b, self.LINE))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
        self.assertIn(b, msg)
        self.assertNotIn(a, msg)
        self.assertIn("Remove the entry", msg)
        put_entries(t, entry(a, self.LINE))
        self.assert_only_the_control(judged(t))

    def test_down_a_chain_each_file_that_carries_a_listed_line_needs_its_own_entry(self):
        """MIDDLE, in json/fuzzer-parse_bjdata, carries LINE from SOURCE, and the copy carries it from MIDDLE.  No fuzz
        target holds a lib/R_memchr.v, and an entry of SOURCE lists LINE.  The base holds the three files and that
        entry.  The copy and MIDDLE each need their own entry: each finding says so.  With an entry of each, the rule
        refuses nothing, also against the base (--pending-base): each new entry has leave down the chain, from SOURCE's
        entry, which the base lists.  The control: without SOURCE's entry, no finding asks for an entry."""
        t = self.tree()
        middle = self.JSON + "Prog/bcmp_c.v"
        self.donor(t, memchr=False)
        self.control(t)
        t.write(middle, self.copy_of(self.SOURCE))
        t.write(self.COPY, self.copy_of(middle))
        put_entries(t, entry(self.SOURCE, self.LINE))
        checkout = self.pending_base(t)
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", middle + ":3", self.COPY + ":3"]),
                         [str(f) for f in found])
        for rel in (middle, self.COPY):
            self.assertIn("%s needs its own entry" % rel, [f for f in found if f.where == rel + ":3"][0].msg)
        put_entries(t, entry(self.SOURCE, self.LINE), entry(middle, self.LINE), entry(self.COPY, self.LINE))
        self.assert_only_the_control(judged(t))
        self.assert_only_the_control(judged(t, changed=[lint.EXCEPTIONS], pending_base=checkout))
        put_entries(t)
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.SOURCE + ":3", middle + ":3", self.COPY + ":3"]),
                         [str(f) for f in found])
        self.assertFalse(any("needs its own entry" in f.msg for f in found), [str(f) for f in found])

    def test_an_entry_whose_line_is_carried_gives_a_finding(self):
        """The entry lists the copy's LINE.  Where the donor holds lib/R_memchr.v, the rule reads LINE in SOURCE, where
        it holds, so the entry is a finding; where the donor does not, the entry clears the copy's line."""
        t = self.tree()
        self.donor(t)
        self.control(t)
        t.write(self.COPY, self.copy_of(self.SOURCE))
        put_entries(t, entry(self.COPY, self.LINE))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
        self.assertIn(self.COPY, msg)
        self.assertIn("carried from", msg)
        self.assertIn("Remove the entry", msg)
        os.remove(t.path(LIB + "R_memchr.v"))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.SOURCE + ":3"]), [str(f) for f in found])

    def test_a_source_that_a_sparse_checkout_leaves_out_is_read_from_git(self):
        """The base holds the donor and MIDDLE, a copy of SOURCE in json/fuzzer-parse_bjdata, and the sparse checkout
        leaves the two proof libraries out.  The change adds FIRST, a copy of SOURCE, and SECOND, a copy of MIDDLE, in
        zlib/api-driver: LINE passes in SOURCE, which the rule reads from git's objects, for FIRST, and for SECOND
        through MIDDLE, read from git first, then SOURCE.  An entry for FIRST's LINE is then a finding.  Where git
        cannot give the left-out files, they carry nothing: the LINE of each copy is refused, and the entry clears
        FIRST's.  With SECOND alone, the rule reads MIDDLE from git in one call, then SOURCE in a second."""
        t = self.tree()
        middle = self.JSON + "Prog/bcmp_c.v"
        self.donor(t)
        t.write(middle, self.copy_of(self.SOURCE))
        base = git_repo(t.root)
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % LIB, "!/%s*" % self.JSON)
        self.assertEqual(lint.left_out(t.root), {self.SOURCE, LIB + "R_memchr.v", middle})
        first, second, control = (self.API + name for name in ("First.v", "Second.v", "Control.v"))
        t.write(first, self.copy_of(self.SOURCE))
        t.write(second, self.copy_of(middle))
        t.write(control, proof(copied("lib/Nowhere.v")))
        git(t.root, "add", first, second, control)   # git's index holds them, as in the commit CI checks out
        absent = mock.patch.object(lint, "_head_blobs", side_effect=lambda root, rels, **kw: ({}, sorted(rels)))
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [control + ":3"], [str(f) for f in found])
        with absent:
            found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([control + ":3", first + ":3", second + ":3"]), [str(f) for f in found])
        put_entries(t, entry(first, self.LINE))
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([control + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        self.assertIn("carried from", [f for f in found if f.where == lint.EXCEPTIONS][0].msg)
        with absent:
            found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([control + ":3", second + ":3"]), [str(f) for f in found])
        put_entries(t)
        git(t.root, "rm", "-q", "--cached", first)
        os.remove(t.path(first))
        calls, real = [], lint._head_blobs

        # the reads that ask for paths: _head_blobs runs no git for none
        def spy(root, rels, links=True, **kw):
            if rels:
                calls.append(list(rels))
            return real(root, rels, links, **kw)
        with mock.patch.object(lint, "_head_blobs", spy):
            found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [control + ":3"], [str(f) for f in found])
        self.assertEqual(calls, [[middle], [self.SOURCE]])

    def test_a_line_whose_left_out_source_has_an_entry_for_it_names_the_missing_entry(self):
        """The base holds the donor, with no lib/R_memchr.v, and SOURCE's entry for LINE, and the sparse checkout
        leaves the donor's proof library out.  The change adds the copy.  Its LINE waits on SOURCE, which the rule
        reads from git's objects (settle): LINE does not pass there by its paths, so it is refused, and its finding
        names the missing entry, as in a whole checkout.  The control: where git cannot give SOURCE, SOURCE carries
        nothing, and the copy's finding names no entry."""
        t = self.tree()
        self.donor(t, memchr=False)
        put_entries(t, entry(self.SOURCE, self.LINE))
        base = git_repo(t.root)
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % LIB)
        self.assertEqual(lint.left_out(t.root), {self.SOURCE})
        control = self.API + "Control.v"
        t.write(self.COPY, self.copy_of(self.SOURCE))
        t.write(control, proof(copied("lib/Nowhere.v")))
        git(t.root, "add", self.COPY, control)   # git's index holds them, as in the commit CI checks out
        calls, real = [], lint._head_blobs

        def spy(root, rels, links=True, **kw):
            calls.append(list(rels))
            return real(root, rels, links, **kw)
        with mock.patch.object(lint, "_head_blobs", spy):
            found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([control + ":3", self.COPY + ":3"]), [str(f) for f in found])
        self.assertIn([self.SOURCE], calls)
        msg = [f for f in found if f.where == self.COPY + ":3"][0].msg
        self.assertIn("%s needs its own entry of rule %s for the line %r" % (self.COPY, RULE, self.LINE), msg)
        absent = mock.patch.object(lint, "_head_blobs", side_effect=lambda root, rels, **kw: ({}, sorted(rels)))
        with absent:
            found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([control + ":3", self.COPY + ":3"]), [str(f) for f in found])
        self.assertNotIn("needs its own entry", [f for f in found if f.where == self.COPY + ":3"][0].msg)

    def test_a_new_entry_gets_leave_through_a_left_out_source(self):
        """The base holds the donor, with no lib/R_memchr.v, SOURCE's entry for LINE, and MIDDLE, a copy of SOURCE in
        json/fuzzer-parse_bjdata with no entry.  The sparse checkout leaves both proof libraries out.  The change adds
        the copy, a copy of MIDDLE, and an entry for its LINE.  The search for the entry's leave waits on MIDDLE, which
        the rule reads from git's objects (settle), and finds SOURCE's entry, which the base lists: the lint against
        the base (--pending-base) does not refuse the entry as new.  The control: where git cannot give the left-out
        files, the entry has no leave, and the lint refuses it as new."""
        t = self.tree()
        middle = self.JSON + "Prog/bcmp_c.v"
        self.donor(t, memchr=False)
        t.write(middle, self.copy_of(self.SOURCE))
        put_entries(t, entry(self.SOURCE, self.LINE))
        checkout = self.pending_base(t)
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % LIB, "!/%s*" % self.JSON)
        self.assertEqual(lint.left_out(t.root), {self.SOURCE, middle})
        control = self.API + "Control.v"
        t.write(self.COPY, self.copy_of(middle))
        t.write(control, proof(copied("lib/Nowhere.v")))
        put_entries(t, entry(self.SOURCE, self.LINE), entry(self.COPY, self.LINE))
        git(t.root, "add", self.COPY, control, lint.EXCEPTIONS)   # as in the commit CI checks out
        kw = {"changed": [self.COPY, control, lint.EXCEPTIONS], "pending_base": checkout}
        calls, real = [], lint._head_blobs

        def spy(root, rels, links=True, **kw):
            calls.append(list(rels))
            return real(root, rels, links, **kw)
        with mock.patch.object(lint, "_head_blobs", spy):
            found = judged(t, **kw)
        self.assertEqual(wheres(found), [control + ":3"], [str(f) for f in found])
        self.assertIn([middle], calls)   # settle reads MIDDLE, which no entry names, for the search
        absent = mock.patch.object(lint, "_head_blobs", side_effect=lambda root, rels, **kw: ({}, sorted(rels)))
        with absent:
            found = judged(t, **kw)
        self.assertEqual(wheres(found), sorted([control + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
        self.assertIn("new against the base", msg)
        self.assertIn(self.COPY, msg)

    def test_a_line_that_a_pin_exempts_names_a_source(self):
        """The copy names SOURCE only on a line that a pin exempts from the rule: a commit on that line, or on the
        next line of the same comment.  SOURCE is a source still, and the copy's LINE passes there.  The control: the
        same copy with no line that names SOURCE, whose LINE is refused."""
        commit = "1a2b3c4d5e6f"
        for what, more, passes in (
                ("a commit on the line", [copied(self.SOURCE).replace(" with", " at commit %s with" % commit)], True),
                ("a commit on the next line", ["(* Modified by Theorem Labs, 2026-11: copied from %s" % self.SOURCE,
                                               "   at commit %s. *)" % commit], True),
                ("no line that names SOURCE", [], False)):
            with self.subTest(what):
                t = self.tree()
                self.donor(t)
                self.control(t)
                t.write(self.COPY, proof(self.LINE, *more))
                found = judged(t)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + ([] if passes else [self.COPY + ":3"])),
                                 [str(f) for f in found])

    def test_a_symbolic_link_is_no_source(self):
        """LINKED, in the donor's folder, is a symbolic link whose target, the blob that git holds for it, is the text
        of SOURCE.  A copy of LINKED carries LINE.  The rule reads no symbolic link, on disk or, when a sparse checkout
        leaves the link out, in git, so that copy's LINE is refused in its own fuzz target.  The control, a copy of
        SOURCE, passes in both checkouts."""
        t = self.tree()
        self.donor(t)
        linked = LIB + "Prog/Linked.v"
        os.symlink(proof(self.LINE), t.path(linked))
        of_link, of_source = (self.API + name for name in ("OfLink.v", "OfSource.v"))
        t.write(of_link, self.copy_of(linked))
        t.write(of_source, self.copy_of(self.SOURCE))
        git_repo(t.root)
        self.assertEqual(git(t.root, "ls-files", "-s", linked).split()[0], "120000")
        found = judged(t)
        self.assertEqual(wheres(found), [of_link + ":3"], [str(f) for f in found])
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % LIB)
        self.assertEqual(lint.left_out(t.root), {self.SOURCE, LIB + "R_memchr.v", linked})
        found = judged(t)
        self.assertEqual(wheres(found), [of_link + ":3"], [str(f) for f in found])

    def test_files_that_name_each_other_are_each_read_a_bounded_number_of_times(self):
        """RING files of one fuzz target hold the same refused line 3 (lib/Gone.v, which no file holds) and name each
        other in their leading comments, as any pull request, a contributor's included, can write them.  _carried looks
        for the line down the chains of sources, and such files have (RING-1)!/(RING-1-CARRIED_DEPTH)! chains from each
        file: a run that reads a source once per chain reads each file a factorial number of times (before the fix: 5
        files 325 reads, 7 files 13,699 reads and 20 s, 8 files 143 s), so a pull request of a dozen such files holds the
        lint job until its timeout.  The run reads the files a number of times bounded by RING squared, and refuses each
        line 3.  Past that bound the counted read gives no lines, which cuts the search short, so the test fails fast."""
        t = self.tree()
        ring = ["Ring%d.v" % i for i in range(10)]
        for name in ring:
            others = (copied("lib/" + other) for other in ring if other != name)
            t.write(LIB + name, proof(copied("lib/Gone.v"), *others))
        budget = 4 * len(ring) ** 2
        reads = [0]
        real = lint.provenance_lines_on_disk

        def counted(rel, path):
            reads[0] += 1
            return real(rel, path) if reads[0] <= budget else None

        with mock.patch.object(lint, "provenance_lines_on_disk", counted):
            found = judged(t, jobs=1)
        self.assertLessEqual(reads[0], budget, "%d reads of the provenance lines of %d files" % (reads[0], len(ring)))
        self.assertEqual(wheres(found), sorted(LIB + name + ":3" for name in ring), [str(f) for f in found])


class Taken(Trees, unittest.TestCase):
    """The key `taken_from_public` of tools/oft/lint-exceptions.yaml, which a release (a platform release or a project
    publication) writes: the fuzz targets whose folder its tree took from the public repository, those of a held
    project, each kept unit, a fuzz target whose model is not public, and each unit that a platform release leaves out
    (--exclude-unit), but the held entries and each unit whose proofs folder a platform release takes from the internal
    tree (--held-proofs-from-source).  A cut tree (no tools/publish/) leaves their files
    alone, but for a change.  The lines of an unchanged proof file of one are not judged, and a run with no change
    judges no line of one.  In a --changed-only run whose change adds or edits a file of one, also when the per-file
    rules read every file, the lines that the change adds or alters are judged: a path in the file's own fuzz target is
    not exempt for them, and rule (i) does not apply.  An entry whose path is in
    a taken fuzz target is judged for its keys alone, and a judged path in one is not refused.  TAKEN is such a fuzz
    target.  A test that compares it with the fuzz target of LIB, which the key does not name, plants the same lines in
    both."""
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

    def test_an_entry_of_a_taken_fuzz_target_is_judged_for_its_keys_alone(self):
        """Each entry of the three that give a finding for LIB's file gives none for the file of the taken fuzz target:
        its file is not held, its line is gone, and its line now names a file that the tree holds.  An entry of the
        taken fuzz target that lacks a key is a finding still."""
        t = self.tree(publish=False)
        line = copied("lib/Nowhere.v")
        entries = []
        for lib in (LIB, self.TAKEN_LIB):
            t.write(lib + "Present.v", "Definition p := 0.\n")
            t.write(lib + "Edited.v", proof(line.replace("2026-11", "2026-12")))
            t.write(lib + "Listed.v", proof(copied("lib/Present.v")))
            entries += [entry(lib + "Missing.v", line), entry(lib + "Edited.v", line),
                        entry(lib + "Listed.v", copied("lib/Present.v"))]
        shape = dict(entry(self.TAKEN_LIB + "Shape.v", line), reason="")
        put_entries(t, *entries, shape, taken_from_public=[])
        found = [f for f in judged(t) if f.where == lint.EXCEPTIONS]
        self.assertEqual(len(found), 3 + 3 + 1, [str(f) for f in found])
        put_entries(t, *entries, shape, taken_from_public=[self.TAKEN])
        found = [f for f in judged(t) if f.where == lint.EXCEPTIONS]
        self.assertEqual(len(found), 3 + 1, [str(f) for f in found])
        self.assertEqual([f for f in found if self.TAKEN_LIB in f.msg and "Shape.v" not in f.msg], [])
        self.assertEqual(len([f for f in found if self.TAKEN_LIB + "Shape.v" in f.msg]), 1)

    def test_a_path_in_a_taken_fuzz_target_is_not_refused_in_a_cut_tree(self):
        """Built like omx-clap-core/fuzz_preset's lib/AU/MnRefillLocpreset.v:5, which names a file of
        plugin-hostd/fuzz_reply's lib/A/ that public main's copy lacks: LIB's Preset.v, which ships, names
        lib/A/Gone.v of TAKEN in the old layout, and TAKEN's folder holds lib/A/Other.v alone.  In a cut tree whose key
        names TAKEN, the line is not refused.  The same line is refused in a cut tree with no key, or whose key names
        another fuzz target, where TAKEN's folder is present, and in a tree with tools/publish/, with the key or not."""
        preset = LIB + "Preset.v"
        gone = self.TAKEN_LIB + "A/Gone.v"
        for publish, key, refused in ((False, [self.TAKEN], False), (False, None, True),
                                      (False, ["json/fuzzer-parse_bjdata"], True), (True, None, True),
                                      (True, [self.TAKEN], True)):
            with self.subTest(publish=publish, key=key):
                t = self.tree(publish=publish)
                t.write(self.TAKEN_LIB + "A/Other.v", "Definition other := 0.\n")
                t.write(preset, proof(copied("proofs/zlib/api-driver/lib/A/Gone.v")))
                self.control(t)
                put_entries(t, **({} if key is None else {"taken_from_public": key}))
                found = judged(t)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + ([preset + ":3"] if refused else [])),
                                 [str(f) for f in found])
                if refused:
                    self.assertIn(gone, [f for f in found if f.where == preset + ":3"][0].msg)

    def test_a_file_that_a_change_adds_to_a_taken_fuzz_target_is_judged(self):
        """Review round 5: a contributor's change adds EVIL to TAKEN, whose folder holds public main's copy, PUBLIC.
        EVIL's line 3 names a missing lib/Nowhere.v of TAKEN.  The change adds EVIL, so the rule judges EVIL's line, and
        TAKEN is not exempt for EVIL's own lines: the contributor's run refuses EVIL's line 3.  The change also deletes
        OLD, so the run reads every proof file.  The controls: PUBLIC, which the change does not touch, holds the same
        line, and the same run does not refuse it.  A lint of the whole tree with no change refuses no line of TAKEN.
        EVIL with a line that names a missing path of OTHER, another listed fuzz target, is no finding."""
        other = "json/fuzzer-parse_bjdata"
        evil, public, old = self.TAKEN_LIB + "Evil.v", self.TAKEN_LIB + "Public.v", LIB + "Old.v"
        t = self.tree(publish=False)
        put_entries(t, taken_from_public=[self.TAKEN, other])
        t.write(public, proof(copied("lib/Nowhere.v")))
        t.write(old, "Definition old := 0.\n")
        base = git_repo(t.root)
        git(t.root, "rm", "-q", old)   # a deletion: the run reads every proof file, PUBLIC among them
        run = dict(changed_only=base, pr_kind="contributor", changed=[old, evil])
        t.write(evil, proof(copied("lib/Nowhere.v")))
        git(t.root, "add", evil)   # git's index holds the new file, as it does in the commit CI checks out
        found, err = judged_saying(t, **run)
        self.assertEqual(wheres(found), [evil + ":3"], [str(f) for f in found])
        self.assertIn(self.TAKEN_LIB + "Nowhere.v", found[0].msg)
        self.assertIn(HeadEdit.WHOLE, err)
        self.assertEqual(judged(t), [])   # the whole tree, with no change
        t.write(evil, proof(copied("proofs/%s/lib/Gone.v" % other)))
        git(t.root, "add", evil)
        found = judged(t, **run)
        self.assertEqual(found, [], [str(f) for f in found])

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

    def test_only_the_lines_that_a_change_adds_to_a_file_of_a_taken_fuzz_target_are_judged(self):
        """Review round 5: EDITED, a file of TAKEN, holds at the base public main's line 3, which names a missing
        lib/Nowhere.v of TAKEN.  The change adds a line that names a missing lib/Gone.v of TAKEN, after that line or
        above it.  The run refuses the new line alone: by its text, the old line is a line of the base's copy, wherever
        it now stands.  The control: the same edit with a new line that names PRESENT, a file of TAKEN that the tree
        holds, is no finding.  Where git cannot give the base's copy (lint._tree_blobs gives None), the rule judges
        every line of the file: both lines are refused."""
        edited, present = self.TAKEN_LIB + "Edited.v", self.TAKEN_LIB + "Present.v"
        old, new = copied("lib/Nowhere.v"), copied("lib/Gone.v")
        t = self.tree(publish=False)
        put_entries(t, taken_from_public=[self.TAKEN])
        t.write(present, "Definition p := 0.\n")
        t.write(edited, proof(old))
        base = git_repo(t.root)
        run = dict(changed_only=base, pr_kind="contributor", changed=[edited])
        for what, lines, refused in (("a bad line after the old one", (old, new), [4]),
                                     ("a bad line above the old one", (new, old), [3]),
                                     ("a good line after the old one", (old, copied("lib/Present.v")), [])):
            with self.subTest(what):
                t.write(edited, proof(*lines))
                found = judged(t, **run)
                self.assertEqual(wheres(found), ["%s:%d" % (edited, n) for n in refused], [str(f) for f in found])
        t.write(edited, proof(old, new))
        with mock.patch.object(lint, "_tree_blobs", return_value=None):
            found = judged(t, **run)
        self.assertEqual(wheres(found), [edited + ":3", edited + ":4"], [str(f) for f in found])

    def test_a_pin_that_a_change_removes_from_the_next_line_reveals_a_path_that_is_judged(self):
        """Review round 5: at the base, line 3 of EDITED, a file of TAKEN, names PRESENT, which the tree holds, and
        then opens a comment that names a missing lib/Nowhere.v.  Line 4 closes that comment with a commit, which
        exempts the second path alone.  The change removes the commit from line 4 and leaves line 3 as it is.  Line 3
        now names lib/Nowhere.v as well: the rule compares a line by its text and by the paths that it names, so it
        judges line 3 and refuses it.  The control: an edit of line 4 that keeps a commit there is no finding."""
        edited, present = self.TAKEN_LIB + "Edited.v", self.TAKEN_LIB + "Present.v"
        line = "(* copied from lib/Present.v *) (* copied from lib/Nowhere.v"
        t = self.tree(publish=False)
        put_entries(t, taken_from_public=[self.TAKEN])
        t.write(present, "Definition p := 0.\n")
        t.write(edited, proof(line, "   at commit 1a2b3c4d5e6f. *)"))
        base = git_repo(t.root)
        run = dict(changed_only=base, pr_kind="contributor", changed=[edited])
        t.write(edited, proof(line, "   at commit 2b3c4d5e6f7a. *)"))
        found = judged(t, **run)
        self.assertEqual(found, [], [str(f) for f in found])
        t.write(edited, proof(line, "   with its module paths changed. *)"))
        found = judged(t, **run)
        self.assertEqual(wheres(found), [edited + ":3"], [str(f) for f in found])
        self.assertIn(self.TAKEN_LIB + "Nowhere.v", found[0].msg)

    def test_rule_i_does_not_pass_a_line_of_a_file_inside_a_listed_fuzz_target(self):
        """Review round 5: the change adds EVIL to TAKEN, under each key.  EVIL's line 3 names a missing lib/Nowhere.v
        of TAKEN.  Its line 4, which a commit pins, names X.v of GONE, a fuzz target that removed_by_cut lists, so X.v
        is a source of EVIL.  Rule (i) would read line 3 in X.v, where it names a path of GONE, and pass it.  Rule (i)
        does not apply to a file inside a listed fuzz target that the rule judges: the run refuses EVIL's line 3.  The
        control: PLAIN, a file of LIB's fuzz target, which no key lists, holds the same two lines, and its line 3
        passes by rule (i), the residual that requirement 7 states."""
        gone = "gone/fuzz_gone"
        evil, plain = self.TAKEN_LIB + "Evil.v", LIB + "Plain.v"
        text = proof(copied("lib/Nowhere.v"), "(* copied from proofs/%s/lib/X.v at 0123456789ab *)" % gone)
        for key in ("taken_from_public", "removed_by_cut"):
            with self.subTest(key=key):
                t = self.tree(publish=False)
                keys = {"removed_by_cut": [gone]}
                keys[key] = keys.get(key, []) + [self.TAKEN]
                put_entries(t, **keys)
                base = git_repo(t.root)
                for rel in (evil, plain):
                    t.write(rel, text)
                    git(t.root, "add", rel)
                found = judged(t, changed_only=base, pr_kind="contributor", changed=[evil, plain])
                self.assertEqual(wheres(found), [evil + ":3"], [str(f) for f in found])

    def test_a_left_out_source_in_the_file_s_own_fuzz_target_is_read_from_git(self):
        """SOURCE, public main's file of TAKEN, holds LINE as its line 3, which names a missing lib/Gone.v of TAKEN, and
        a commit on its line 4 pins LINE, in the same comment.  The sparse checkout leaves TAKEN's library out, but
        EVIL.  The change adds EVIL, which carries LINE as its line 3, with no pin, and names SOURCE on its line 5.
        TAKEN is not exempt for EVIL, so LINE is refused in EVIL, and its search waits on SOURCE, which the rule reads
        from git's objects (settle).  SOURCE is in EVIL's own fuzz target, so the search reads it, and LINE passes
        there: the pin exempts it.  The control: EVIL with no line that names SOURCE, whose line 3 is refused."""
        line = "(* Modified by Theorem Labs, 2026-10: copied from lib/Gone.v"   # a comment that the next line closes
        source, evil = self.TAKEN_LIB + "Source.v", self.TAKEN_LIB + "Evil.v"
        t = self.tree(publish=False)
        put_entries(t, taken_from_public=[self.TAKEN])
        t.write(source, proof(line, "   at commit 1a2b3c4d5e6f. *)"))
        base = git_repo(t.root)
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % self.TAKEN_LIB, "/" + evil)
        self.assertIn(source, lint.left_out(t.root))
        run = dict(changed_only=base, pr_kind="contributor", changed=[evil])
        for names, refused in ((True, []), (False, [evil + ":3"])):
            with self.subTest(names_source=names):
                more = [copied(source)] if names else []
                t.write(evil, proof(line, "   with its module paths changed. *)", *more))
                git(t.root, "add", evil)
                found = judged(t, **run)
                self.assertEqual(wheres(found), refused, [str(f) for f in found])

    def test_a_file_whose_copy_at_the_base_cannot_be_read_is_judged_whole(self):
        """EDITED, a file of TAKEN, holds public main's line 3, which names a missing lib/Nowhere.v, and the change adds
        line 4, which names a missing lib/Gone.v.  Where the base holds EDITED as a regular file, the run refuses line 4
        alone (the control).  The rule fails closed where it cannot read the base's copy of EDITED, and refuses both
        lines there: where the base holds EDITED as a symbolic link, which the rule never reads (its target is the text
        of the regular file, so a read of the link's blob would find line 3), and where git cannot give the blob of the
        regular file (lint._blob_bytes gives none)."""
        edited = self.TAKEN_LIB + "Edited.v"
        old, new = copied("lib/Nowhere.v"), copied("lib/Gone.v")
        for what, refused in (("a regular file", [4]), ("a symbolic link", [3, 4]), ("a blob that git cannot give",
                                                                                      [3, 4])):
            with self.subTest(what):
                t = self.tree(publish=False)
                put_entries(t, taken_from_public=[self.TAKEN])
                if what == "a symbolic link":
                    os.makedirs(os.path.dirname(t.path(edited)), exist_ok=True)
                    os.symlink(proof(old), t.path(edited))
                else:
                    t.write(edited, proof(old))
                base = git_repo(t.root)
                os.remove(t.path(edited))
                t.write(edited, proof(old, new))
                run = dict(changed_only=base, pr_kind="contributor", changed=[edited])
                no_blob = mock.patch.object(lint, "_blob_bytes", return_value={})
                with no_blob if what == "a blob that git cannot give" else contextlib.nullcontext():
                    found = judged(t, **run)
                self.assertEqual(wheres(found), ["%s:%d" % (edited, n) for n in refused], [str(f) for f in found])

    def test_the_key_changes_nothing_in_a_tree_with_tools_publish(self):
        t = self.tree(publish=True)
        for lib in (LIB, self.TAKEN_LIB):
            t.write(lib + "Copied.v", proof(copied("lib/Nowhere.v")))
        want = sorted(lib + "Copied.v:3" for lib in (LIB, self.TAKEN_LIB))
        self.assertEqual(wheres(judged(t)), want)
        put_entries(t, taken_from_public=[self.TAKEN])
        self.assertEqual(wheres(judged(t)), want)
        # the tree does not read the key, so a value that is no list of fuzz targets gives no finding either
        put_entries(t, taken_from_public="no list of fuzz targets")
        self.assertEqual(wheres(judged(t)), want)

    def test_a_key_that_is_no_list_of_fuzz_targets_is_one_finding_and_names_none(self):
        t = self.tree(publish=False)
        t.write(self.TAKEN_LIB + "Copied.v", proof(copied("lib/Nowhere.v")))
        put_entries(t, taken_from_public=[self.TAKEN])
        self.assertEqual(judged(t), [])   # the control: a list of fuzz targets gives none
        for value in (self.TAKEN, [self.TAKEN, 7], ["zlib"], [None], {self.TAKEN: True}, None):
            with self.subTest(value=value):
                put_entries(t, taken_from_public=value)
                found = judged(t)
                self.assertEqual(wheres(found), sorted([lint.EXCEPTIONS, self.TAKEN_LIB + "Copied.v:3"]),
                                 [str(f) for f in found])
                self.assertIn("taken_from_public", [f for f in found if f.where == lint.EXCEPTIONS][0].msg)


class Shipped(Trees, unittest.TestCase):
    """This repository's lint reads no hold (docs/adding-a-proof.md, requirement 7, the provenance-path item): it
    judges every line with all its sources present, so a hold changes no verdict on a file that ships.  A cut tree
    gives such a file the same verdict by rule (i): a line whose search reaches a source in a listed fuzz target (taken
    from public main by a platform release, or removed by a cut) passes there when its paths, read in that source,
    land in a listed fuzz target.  The donor is json/fuzzer-parse_bjdata: its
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


class HoldMatrix(Trees, unittest.TestCase):
    """The verdict on a copy of a file of a held project, in three trees and for six events of a hold, one test for
    each pair.  The donor is zlib/api-driver: its lib/Prog/bcmp_c.v (SOURCE), whose line 3 is Carried.LINE, and its
    lib/R_memchr.v, which LINE names there.  COPY, in json/fuzzer-parse_bjdata, carries LINE as its line 3 and names
    SOURCE in its line 4: there LINE names a lib/R_memchr.v that no file holds.

    The trees:
    - A, this repository: a fixture tree with tools/publish/.
    - B, a regular cut: no tools/publish/, no file in the donor's proofs folder, and the donor named under
      removed_by_cut, as `oft release-tree` writes the key (release_tree.cut_lint_exceptions).
    - C, a platform tree: no tools/publish/, the donor's folder as public main has it, and the donor named under
      taken_from_public.
    The events:
    1. A hold by `release: private`.
    2. A hold by a line of tools/publish/withheld.yaml.
    3. A hold by a holding finding: helpers.add_findings, as test_hold makes one for its tests of facts.hold, moved to
       the per-project layout of the tree's proof files as `oft port-layout` moves it.
    4. A hold lifted while the trusted base still holds.  In A the base, a pending-base checkout, holds zlib by
       `release: private`, COPY and an entry for COPY's LINE, and the tree lifts the hold: the lint against that base
       refuses nothing as new.  B keeps of the event the donor's folder, still absent, and C the donor, still taken.
    5. A new copy of a held file (`release: private`): the change adds COPY, and the lint compares the entries with the
       base's (--pending-base).
    6. A held project that public main publishes: a line of withheld.yaml in A, as plugin-hostd is held, and the donor
       taken in C.
    A cut tree keeps only a trace of an event: the held form of zlib's project.yaml for events 1 and 5, and the donor's
    folder, absent and listed (B) or public main's (C).  So some cells share one setup.  In B and in C, events 2, 3, 4
    and 6 run one setup: the tree, the donor's folder and the key, with no trace of the event.  Cell a6 runs the setup
    of a2: a line of withheld.yaml.  The cells stay apart, one for each pair, so that the matrix reads whole.

    In A no event changes the verdict: COPY's LINE passes in SOURCE, no entry is needed, and an entry for it is a
    finding that asks to remove it.  In B and C, COPY's LINE passes by rule (i): SOURCE is in a listed fuzz target, and
    LINE, read in SOURCE, names a path there.  An entry for it is no finding: the exemption makes no entry unneeded."""
    LINE = Carried.LINE
    TAKEN, DONOR = Taken.TAKEN, Taken.TAKEN_LIB
    SOURCE = DONOR + "Prog/bcmp_c.v"
    COPY = Carried.JSON + "Prog/bcmp_c.v"
    ZLIB = "projects/zlib/project.yaml"

    def private(self, t):
        """Hold zlib by `release: private`."""
        t.put_yaml(self.ZLIB, dict(t.yaml(self.ZLIB), release="private"))

    def cell(self, tree, event):
        """Build the tree (A, B or C) with the event (1 to 6) and assert the cell's verdict, without and with an entry
        for COPY's LINE."""
        t = self.tree(publish=tree == "A")
        keys = {"B": {"removed_by_cut": [self.TAKEN]}, "C": {"taken_from_public": [self.TAKEN]}}.get(tree, {})
        if tree != "B":
            self.donor(t)
        self.control(t)
        put_entries(t, **keys)
        kw, entry_kw = {}, {}
        if event in (1, 5):
            self.private(t)
            self.assertEqual(lint.facts.hold(lint.facts.load(t.root)).whole, {"zlib"})
        elif event in (2, 6) and tree == "A":
            t.write(HOLD_LIST, "withheld:\n- zlib\n")
        elif event == 3 and tree == "A":
            add_findings(t)
            self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
            self.assertEqual(lint.facts.hold(lint.facts.load(t.root)).whole, {"zlib"})
        elif event == 4 and tree == "A":
            lifted = t.read(self.ZLIB)
            self.private(t)
            t.write(self.COPY, proof(self.LINE, copied(self.SOURCE)))
            put_entries(t, entry(self.COPY, self.LINE))
            checkout = self.pending_base(t)
            self.assertEqual(lint.facts.hold(lint.facts.load(checkout)).whole, {"zlib"})
            t.write(self.ZLIB, lifted)   # the hold is lifted
            put_entries(t)
            self.assertEqual(lint.facts.hold(lint.facts.load(t.root)).whole, set())
            kw = {"changed": [self.ZLIB, lint.EXCEPTIONS], "pending_base": checkout}
            entry_kw = {"changed": [self.ZLIB], "pending_base": checkout}
        if event == 5:
            checkout = self.pending_base(t)
            kw = {"changed": [self.COPY], "pending_base": checkout}
            entry_kw = {"changed": [self.COPY, lint.EXCEPTIONS], "pending_base": checkout}
        t.write(self.COPY, proof(self.LINE, copied(self.SOURCE)))
        if event == 5:
            git_commit(t.root)   # git's index holds the copy, as it does in the commit CI checks out
        self.assert_only_the_control(judged(t, **kw))
        put_entries(t, entry(self.COPY, self.LINE), **keys)
        found = judged(t, **entry_kw)
        if tree == "A":
            self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
            msg = [f for f in found if f.where == lint.EXCEPTIONS][0].msg
            self.assertIn(self.COPY, msg)
            self.assertIn("carried from", msg)
            self.assertIn("Remove the entry", msg)
            self.assertNotIn("new against the base", msg)
        else:
            self.assert_only_the_control(found)

    def test_a1_a_hold_by_release_private(self):
        self.cell("A", 1)

    def test_a2_a_hold_by_a_line_of_withheld_yaml(self):
        self.cell("A", 2)

    def test_a3_a_hold_by_a_holding_finding(self):
        self.cell("A", 3)

    def test_a4_a_hold_lifted_while_the_trusted_base_still_holds(self):
        self.cell("A", 4)

    def test_a5_a_new_copy_of_a_held_file_against_the_base(self):
        self.cell("A", 5)

    def test_a6_a_held_project_that_public_main_publishes(self):
        self.cell("A", 6)

    def test_b1_a_hold_by_release_private(self):
        self.cell("B", 1)

    def test_b2_a_hold_by_a_line_of_withheld_yaml(self):
        self.cell("B", 2)

    def test_b3_a_hold_by_a_holding_finding(self):
        self.cell("B", 3)

    def test_b4_a_hold_lifted_while_the_trusted_base_still_holds(self):
        self.cell("B", 4)

    def test_b5_a_new_copy_of_a_held_file_against_the_base(self):
        self.cell("B", 5)

    def test_b6_a_held_project_that_public_main_publishes(self):
        self.cell("B", 6)

    def test_c1_a_hold_by_release_private(self):
        self.cell("C", 1)

    def test_c2_a_hold_by_a_line_of_withheld_yaml(self):
        self.cell("C", 2)

    def test_c3_a_hold_by_a_holding_finding(self):
        self.cell("C", 3)

    def test_c4_a_hold_lifted_while_the_trusted_base_still_holds(self):
        self.cell("C", 4)

    def test_c5_a_new_copy_of_a_held_file_against_the_base(self):
        self.cell("C", 5)

    def test_c6_a_held_project_that_public_main_publishes(self):
        self.cell("C", 6)


class CutSources(Trees, unittest.TestCase):
    """In a cut tree (no tools/publish/), a refused line passes by rule (i) when _carried's search reaches a named
    source in a listed fuzz target, one that the key removed_by_cut or taken_from_public names: each path of the line,
    read as if the line stood in that source, lands in a listed fuzz target.  The source can be a source of the
    file itself, or a source further down the chain through sources that hold the line in their first 10 lines.  The
    tree does not hold a listed source, so the search does not ask whether it holds the line.  The exemption is for the
    judged lines alone.  Rule (i) does not apply to a file inside a listed fuzz target that the rule judges (Taken,
    RemovedByCut).  The names are HoldMatrix's: SOURCE in zlib/api-driver (REMOVED, the donor), and COPY in
    json/fuzzer-parse_bjdata, which carries LINE.  MIDDLE is a file of zlib/checksum_fuzzer, whose folder holds no
    lib/R_memchr.v."""
    LINE, DONOR, SOURCE, COPY = HoldMatrix.LINE, HoldMatrix.DONOR, HoldMatrix.SOURCE, HoldMatrix.COPY
    REMOVED = HoldMatrix.TAKEN
    MIDDLE = LIB + "Prog/Middle.v"

    def test_a_line_whose_source_is_in_a_removed_fuzz_target_passes(self):
        """The tree holds no file of the donor's proofs folder, which removed_by_cut names, and COPY names SOURCE:
        COPY's LINE passes.  COPY's line 5, which names a missing lib/Gone.v of COPY's own folder, passes too, by the
        residual of rule (i): read in SOURCE, it names a path of the listed donor.  The control: the same COPY with no
        line that names SOURCE, whose LINE and line 4 are refused."""
        t = self.tree(publish=False)
        self.control(t)
        put_entries(t, removed_by_cut=[self.REMOVED])
        t.write(self.COPY, proof(self.LINE, copied(self.SOURCE), copied("lib/Gone.v")))
        self.assert_only_the_control(judged(t))
        t.write(self.COPY, proof(self.LINE, copied("lib/Gone.v")))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3", self.COPY + ":4"]),
                         [str(f) for f in found])

    def test_a_line_whose_source_one_step_down_a_chain_is_in_a_removed_fuzz_target_passes(self):
        """MIDDLE holds LINE and names SOURCE, in the removed and listed folder, and COPY names MIDDLE alone.  LINE is
        refused in MIDDLE's own fuzz target, so the search goes on to MIDDLE's source, and passes there.  The control: a
        MIDDLE that does not hold LINE, so that the search does not go through it, and COPY's LINE is refused."""
        t = self.tree(publish=False)
        self.control(t)
        put_entries(t, removed_by_cut=[self.REMOVED])
        t.write(self.MIDDLE, proof(self.LINE, copied(self.SOURCE)))
        t.write(self.COPY, proof(self.LINE, copied(self.MIDDLE)))
        self.assert_only_the_control(judged(t))
        t.write(self.MIDDLE, proof("(* a line that names no path *)", copied(self.SOURCE)))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3"]), [str(f) for f in found])

    def test_a_line_whose_sources_are_in_present_fuzz_targets_is_refused(self):
        """The negative control of the exemption: COPY names MIDDLE, of a fuzz target that the tree holds and that no
        key names, which does not hold LINE, and names no source in a listed fuzz target.  COPY's LINE names a missing
        path of COPY's own folder, which the tree holds, so it is refused."""
        t = self.tree(publish=False)
        self.control(t)
        put_entries(t, removed_by_cut=[self.REMOVED])
        t.write(self.MIDDLE, proof("(* a line that names no path *)"))
        t.write(self.COPY, proof(self.LINE, copied(self.MIDDLE)))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3"]), [str(f) for f in found])
        self.assertIn(Carried.JSON + "R_memchr.v", [f for f in found if f.where == self.COPY + ":3"][0].msg)

    def test_a_source_in_a_fuzz_target_that_no_key_lists_is_refused(self):
        """The donor's fuzz target is on neither list.  Its proofs folder holds a file, but not SOURCE, which COPY names
        (a hold of single statements leaves such a tree: the cut removes the proofs of the statements that a finding
        breaks and keeps the rest of the fuzz target, facts._held_statements, release_tree.py lines 30-34), or holds no
        file at all.  Either way COPY's LINE is refused, and COPY's line 4, which names SOURCE, too.  The public
        repository is a cut tree, and the pull requests of its contributors are checked there alone, so an absence
        that the cut did not list stays refused."""
        for what in ("a file of its own", "no file"):
            with self.subTest(donor_folder=what):
                t = self.tree(publish=False)
                if what == "a file of its own":
                    t.write(self.DONOR + "Other.v", "Definition other := 0.\n")
                self.control(t)
                t.write(self.COPY, proof(self.LINE, copied(self.SOURCE)))
                found = judged(t)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3", self.COPY + ":4"]),
                                 [str(f) for f in found])

    def test_an_entry_whose_line_passes_only_by_the_exemption_is_no_finding(self):
        """The tree holds no file of the donor's proofs folder, which removed_by_cut names: COPY's LINE passes by rule
        (i) alone, and an entry for it is no finding.  The searches for the entries do not take the exemption, so the
        lint of a cut tree does not call unneeded an entry that the internal tree needs.  The control: once the tree
        holds SOURCE and the donor's lib/R_memchr.v, and no key names the donor, COPY's LINE passes in SOURCE, and the
        entry is a finding that asks to remove it."""
        t = self.tree(publish=False)
        self.control(t)
        t.write(self.COPY, proof(self.LINE, copied(self.SOURCE)))
        put_entries(t, entry(self.COPY, self.LINE), removed_by_cut=[self.REMOVED])
        self.assert_only_the_control(judged(t))
        self.donor(t)
        put_entries(t, entry(self.COPY, self.LINE))
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", lint.EXCEPTIONS]), [str(f) for f in found])
        self.assertIn("Remove the entry", [f for f in found if f.where == lint.EXCEPTIONS][0].msg)

    def test_a_line_that_rule_i_does_not_pass_and_an_entry_of_its_source_lists_needs_its_own_entry(self):
        """The shape of check c13, with a source that has an entry.  The tree holds no file of the donor's proofs
        folder, which removed_by_cut names.  MIDDLE carries MISSING from SOURCE, and COPY carries it from MIDDLE.
        MISSING names a missing lib/Missing.v of zlib/checksum_fuzzer, MIDDLE's fuzz target, which the tree holds and
        no key names.  Read in SOURCE, it names that same path, which no tree holds, so rule (i) does not pass it.  An
        entry of MIDDLE clears MIDDLE's line.  COPY's line is refused all the same, and its finding names the missing
        entry.  With an entry of COPY, it passes, and neither entry is a finding.  The control: without MIDDLE's
        entry, MIDDLE's line and COPY's are refused, and COPY's finding names no entry."""
        missing = copied("projects/zlib/checksum_fuzzer/proofs/lib/Missing.v")
        t = self.tree(publish=False)
        self.control(t)
        t.write(self.MIDDLE, proof(missing, copied(self.SOURCE)))
        t.write(self.COPY, proof(missing, copied(self.MIDDLE)))
        put_entries(t, removed_by_cut=[self.REMOVED])
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.MIDDLE + ":3", self.COPY + ":3"]),
                         [str(f) for f in found])
        self.assertNotIn("needs its own entry", [f for f in found if f.where == self.COPY + ":3"][0].msg)
        put_entries(t, entry(self.MIDDLE, missing), removed_by_cut=[self.REMOVED])
        found = judged(t)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3"]), [str(f) for f in found])
        msg = [f for f in found if f.where == self.COPY + ":3"][0].msg
        self.assertIn(LIB + "Missing.v", msg)
        self.assertIn("%s needs its own entry" % self.COPY, msg)
        put_entries(t, entry(self.MIDDLE, missing), entry(self.COPY, missing), removed_by_cut=[self.REMOVED])
        self.assert_only_the_control(judged(t))

    def test_rule_i_judges_each_line_of_a_file_that_names_a_listed_source_on_its_own(self):
        """COPY, a file of json/fuzzer-parse_bjdata, names SOURCE (line 4), a file of the donor zlib/api-driver, whose
        proofs folder holds no file and which a key lists.  Each other line of COPY is read as if it stood in SOURCE:
        - line 3, LINE, names lib/R_memchr.v, a path of the listed donor there: it passes;
        - line 5 names a missing file of zlib/checksum_fuzzer, a fuzz target that the tree holds, the same path there:
          it is refused;
        - line 6 names a missing lib/Bad.v, a path of the listed donor there: it passes.  This is the residual of rule
          (i), pinned here: a bad relative path in a file that names a listed source passes in a cut tree;
        - line 7, a derive_y line, names a missing lib/Gone.v of COPY's own folder: no derive_y line passes so.
        The controls: the cut tree with no key refuses lines 3 to 7, and this repository, with tools/publish/ and the
        donor present (SOURCE holds LINE), refuses lines 5, 6 and 7."""
        copy, source = self.COPY, self.SOURCE
        text = proof(self.LINE, copied(source), copied("projects/zlib/checksum_fuzzer/proofs/lib/Missing.v"),
                     copied("lib/Bad.v"), "(* derived from lib/Gone.v of this library by derive_y.py *)")
        for key in ("removed_by_cut", "taken_from_public", None):
            with self.subTest(tree="a cut tree", key=key):
                t = self.tree(publish=False)
                self.control(t)
                put_entries(t, **({} if key is None else {key: [self.REMOVED]}))
                t.write(copy, text)
                found = judged(t)
                refused = (5, 7) if key else (3, 4, 5, 6, 7)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + ["%s:%d" % (copy, n) for n in refused]),
                                 [str(f) for f in found])
        with self.subTest(tree="this repository"):
            t = self.tree()
            self.donor(t)
            self.control(t)
            t.write(copy, text)
            found = judged(t)
            self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + ["%s:%d" % (copy, n) for n in (5, 6, 7)]),
                             [str(f) for f in found])


class RemovedByCut(Trees, unittest.TestCase):
    """The key removed_by_cut of tools/oft/lint-exceptions.yaml, which `oft release-tree` and a platform release write:
    the fuzz targets whose proofs folder the cut removed.  A cut tree exempts a
    fuzz target that this key or taken_from_public names, and no other.  The rule judges each file of a fuzz target of
    this key: a change wrote it after the cut removed the folder.  For such a file, a path in its own fuzz target is not
    exempt, and rule (i) does not apply.  INVENTED is a fuzz target that no file of the tree holds, as
    a contributor can write one, and SOURCE a file of it.  FILE is a file of zlib/checksum_fuzzer."""
    INVENTED = "no-such-project/never_a_harness"
    SOURCE = "proofs/no-such-project/never_a_harness/lib/X.v"
    FILE = LIB + "Copied.v"
    # FILE's texts: line 3 names a missing lib/Nowhere.v of FILE's own folder, and FILE names SOURCE in each way that
    # names a source of a file.  (what, FILE's text, its lines that a cut tree with no key refuses)
    NAMED = (
        ("on line 4", proof(copied("lib/Nowhere.v"), copied(SOURCE)), (3, 4)),
        ("as a `made from` on line 16 of the leading comment block",
         proof(copied("lib/Nowhere.v"), *["(* a *)"] * 12, "(* made from %s *)" % SOURCE), (3,)),
        ("on a pinned line", proof(copied("lib/Nowhere.v"), "(* copied from %s at 0123456789ab *)" % SOURCE), (3,)),
        ("in a derive_y line", proof(copied("lib/Nowhere.v"), "(* copied from %s by derive_y.py *)" % SOURCE), (3, 4)),
    )

    def contributor(self, t, text):
        """The findings of the rule in a contributor's run of the cut tree t (--changed-only, kind contributor, no
        --release: the lint job of a contributor's pull request in the public repository) over a change that writes
        FILE with text."""
        t.write(self.FILE, proof("(* a *)"))
        base = git_repo(t.root)
        t.write(self.FILE, text)
        return judged(t, changed_only=base, pr_kind="contributor", changed=[self.FILE])

    def test_a_source_in_an_invented_fuzz_target_makes_no_line_pass(self):
        """A contributor's run of a cut tree.  FILE's line 3 names a
        missing lib/Nowhere.v, and FILE names SOURCE, whose fuzz target's proofs folder holds no file.  Line 3 is
        refused, and so is each judged line that names SOURCE, whichever way FILE names it (NAMED).  The control: the
        same file in a cut tree whose removed_by_cut names INVENTED, where no line is refused."""
        for what, text, lines in self.NAMED:
            for key in (None, [self.INVENTED]):
                with self.subTest(what, key=key):
                    t = self.tree(publish=False)
                    put_entries(t, **({} if key is None else {"removed_by_cut": key}))
                    found = self.contributor(t, text)
                    want = [] if key else sorted("%s:%d" % (self.FILE, n) for n in lines)
                    self.assertEqual(wheres(found), want, [str(f) for f in found])

    def added_to_removed(self, lay):
        """A cut tree, in the layout lay, whose removed_by_cut names
        zlib/api-driver.  The base holds SHIPPED, a file of zlib/checksum_fuzzer whose line 3 names a file of
        zlib/api-driver that the cut removed.  A contributor's change adds EVIL to the proofs folder of zlib/api-driver,
        and EVIL's line 3 names a missing lib/Nowhere.v of that folder.  Each run refuses EVIL's line 3 alone: the
        contributor's --changed-only run, and the whole tree after the change.  EVIL is a file inside a listed fuzz
        target, so its own fuzz target is not exempt for its lines.  zlib/api-driver stays exempt for SHIPPED, which
        the change does not touch.  The control: the whole tree without EVIL refuses nothing."""
        api, own = (layout.proof_lib_dir("zlib", h, lay) + "/" for h in ("api-driver", "checksum_fuzzer"))
        evil, shipped = api + "Evil.v", own + "Shipped.v"
        t = self.tree(publish=False)
        put_entries(t, removed_by_cut=["zlib/api-driver"])
        t.write(shipped, proof(copied("proofs/zlib/api-driver/lib/Gone.v")))
        base = git_repo(t.root)
        t.write(evil, proof(copied("lib/Nowhere.v")))
        git(t.root, "add", evil)   # git's index holds the new file, as it does in the commit CI checks out
        for kw in (dict(changed_only=base, pr_kind="contributor", changed=[evil]), {}):
            with self.subTest(lay=lay, run="--changed-only" if kw else "the whole tree"):
                found = judged(t, **kw)
                self.assertEqual(wheres(found), [evil + ":3"], [str(f) for f in found])
                self.assertIn(api + "Nowhere.v", found[0].msg)
        git(t.root, "rm", "-q", "-f", evil)
        found = judged(t)
        self.assertEqual(found, [], [str(f) for f in found])

    def test_a_file_that_a_change_adds_to_a_removed_fuzz_target_is_judged(self):
        self.added_to_removed(layout.NEW)

    def test_a_file_that_a_change_adds_to_a_removed_fuzz_target_is_judged_in_the_old_layout(self):
        self.added_to_removed(layout.OLD)

    def test_a_shacite_source_of_a_listed_fuzz_target_with_no_harness_yaml_is_read(self):
        """The fleet tool shacite writes a source as `<project>/<harness> lib/...`.  Such a word names a path when the
        tree holds the fuzz target's harness.yaml, or, in a cut tree, when a key lists it.  GONE has no harness.yaml and
        no file.  FILE's line 3 names a missing lib/Nowhere.v, and its line 4 names a source in GONE in shacite's form,
        pinned by its generator.  With GONE in removed_by_cut, line 4 names that source, and line 3 passes by rule (i).
        The controls: with no key, or with a key that names another fuzz target, line 4 names no source, and line 3 is
        refused."""
        gone = "gone/fuzz_gone"
        shacite = "(* copied from %s lib/Prog/X.v by rules r1, generator 0a1b2c3d *)" % gone
        text = proof(copied("lib/Nowhere.v"), shacite)
        for key, refused in (([gone], False), (None, True), ([Release.LISTED], True)):
            with self.subTest(key=key):
                t = self.tree(publish=False)
                self.control(t)
                put_entries(t, **({} if key is None else {"removed_by_cut": key}))
                t.write(self.FILE, text)
                found = judged(t)
                self.assertEqual(wheres(found), sorted([CONTROL + ":3"] + ([self.FILE + ":3"] if refused else [])),
                                 [str(f) for f in found])

    def test_a_key_that_is_no_list_of_fuzz_targets_is_one_finding_and_names_none(self):
        """As for taken_from_public: a value that is no list of texts `<project>/<harness>` is one finding at
        lint-exceptions.yaml, and the rule reads it as an empty list, so FILE's line in INVENTED is refused."""
        t = self.tree(publish=False)
        t.write(self.FILE, proof(copied(self.SOURCE)))
        put_entries(t, removed_by_cut=[self.INVENTED])
        self.assertEqual(judged(t), [])   # the control: a list of fuzz targets gives none
        for value in (self.INVENTED, [self.INVENTED, 7], ["no-such-project"], [None], {self.INVENTED: True}, None):
            with self.subTest(value=value):
                put_entries(t, removed_by_cut=value)
                found = judged(t)
                self.assertEqual(wheres(found), sorted([lint.EXCEPTIONS, self.FILE + ":3"]), [str(f) for f in found])
                self.assertIn("removed_by_cut", [f for f in found if f.where == lint.EXCEPTIONS][0].msg)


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
        reads every proof file (HeadEdit), and the lint job checks such a change out whole."""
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

    def test_deleting_a_file_that_no_line_names_gives_none(self):
        t, base = self.base_tree()
        git(t.root, "rm", "-q", self.C)
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [self.U + ":3"], [str(f) for f in found])   # U.v is read: the one refused line
        self.assertNotIn(self.C, found[0].msg)

    def test_a_rename_counts_as_a_deletion(self):
        t, base = self.base_tree()
        os.makedirs(t.path(LIB + "Rt"))
        git(t.root, "mv", self.B, LIB + "Rt/B.v")
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [self.A + ":3", self.U + ":3"], [str(f) for f in found])
        self.assertIn(self.B, [f for f in found if f.where == self.A + ":3"][0].msg)

    def test_a_deletion_that_is_not_committed_is_seen(self):
        """Git's index still holds a file that was deleted on disk and not staged; the rule holds a path that is in the
        index and on disk, or left out, so a local lint gives the verdict that CI gives for the commit."""
        t, base = self.base_tree()
        self.assertEqual(wheres(judged(t)), [self.U + ":3"])
        os.remove(t.path(self.B))
        for kw in ({"changed_only": base}, {}):
            with self.subTest(kw):
                found = judged(t, **kw)
                self.assertEqual(wheres(found), [self.A + ":3", self.U + ":3"], [str(f) for f in found])
                self.assertIn(self.B, [f for f in found if f.where == self.A + ":3"][0].msg)

    def test_a_deletion_with_left_out_proof_files_asks_for_the_whole_checkout(self):
        t, base = self.base_tree()
        git(t.root, "rm", "-q", self.B)
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % LIB)
        self.assertEqual(lint.left_out(t.root), {self.A, self.C, self.U})
        found = judged(t, changed_only=base)
        self.assertEqual(len(found), 1, [str(f) for f in found])   # the files left out cannot be read
        self.assertIn(self.B, found[0].where + " " + found[0].msg)
        git(t.root, "sparse-checkout", "disable")   # the whole checkout reads them
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [self.A + ":3", self.U + ":3"], [str(f) for f in found])

    def test_a_rule_that_reads_proof_files_chooses_its_processes_from_them(self):
        """sources and provenance-path read proof files, which can be many more than the files of the per-file rules.
        So in a run that is not told --jobs each rule chooses its number of processes from the number of proof files
        that it reads, as the run chooses the per-file rules' number from their files: default_jobs for PARALLEL_FILES
        files or more, else 1.  A run with no scope, such as the cross-project mode's, whose per-file rules read no
        proof file, makes each rule read every proof file.  A --changed-only run makes each read the proof files of
        its scope, but provenance-path reads every proof file when the change deletes one.  A run told --jobs keeps
        its number.  The test reads the number that each step gives forked_map."""
        t, _ = self.base_tree()
        for i in range(40):   # more proof files than the cross-project mode's per-file rules read
            t.write(LIB + "Plain%d.v" % i, "Definition p%d := 0.\n" % i)
        base = git_commit(t.root)
        steps = ("scan_files", "check_sources", "check_provenance_paths")
        real, given = lint.forked_map, collections.defaultdict(list)

        def spy(fn, items, jobs, *rest, **kw):
            """forked_map, which notes jobs under the name of the step that defines fn, and runs on one process: the
            findings do not depend on jobs, and one process forks none."""
            given[fn.__qualname__.split(".")[0]].append(jobs)
            return real(fn, items, 1, *rest, **kw)

        def received(bound, **kw):
            """(the per-file rules' number, sources' number, provenance-path's number) in a lint with kw and
            PARALLEL_FILES at bound."""
            given.clear()
            with mock.patch.object(lint, "forked_map", spy), \
                    mock.patch.object(lint, "default_jobs", return_value=7), \
                    mock.patch.object(lint, "PARALLEL_FILES", bound):
                judged(t, **kw)
            self.assertEqual({step: len(given[step]) for step in steps}, dict.fromkeys(steps, 1), dict(given))
            return tuple(given[step][0] for step in steps)

        proofs = sum(map(lint.proof_rocq, lint.walk(t.root)))
        self.assertEqual(received(proofs, cross=True), (1, 7, 7))   # every proof file; the per-file rules read none
        self.assertEqual(received(proofs + 1, cross=True), (1, 1, 1))   # fewer proof files than PARALLEL_FILES
        self.assertEqual(received(proofs, cross=True, jobs=3), (3, 3, 3))
        t.write("docs/x.md", "one\n")   # a change that deletes nothing, and changes no proof file
        self.assertEqual(received(proofs, changed_only=base), (1, 1, 1))
        git(t.root, "rm", "-q", self.B)
        proofs = sum(map(lint.proof_rocq, lint.walk(t.root)))
        self.assertEqual(received(proofs, changed_only=base), (1, 1, 7))   # provenance-path reads every proof file
        self.assertEqual(received(proofs + 1, changed_only=base), (1, 1, 1))
        self.assertEqual(received(proofs, changed_only=base, jobs=3), (3, 3, 3))


class HeadEdit(Trees, unittest.TestCase):
    """In a --changed-only run, a change that edits, in a proof file of the --changed-only commit, a line that a verdict
    on another file can read makes the rule read every proof file, as a deletion does: a file that did not change can
    carry a line from it (lint.head_altered_proof_files).  Those lines are the first 11 lines of a file, the lines of
    its leading comments that name a source, and each line that holds `by derive_y.py` (lint._compared_lines).  A file
    that the change adds, and an edit of another line, keep the run to the changed files, but a file that the change
    adds makes it judge every entry.  The base holds Carried's donor (SOURCE and its lib/R_memchr.v), Carried's copy of
    SOURCE (COPY), CONTROL and NUMBERED, whose lines 3 to 12 each give their own number."""
    LINE, DONOR, SOURCE, API, COPY = Carried.LINE, Carried.DONOR, Carried.SOURCE, Carried.API, Carried.COPY
    copy_of = Carried.copy_of
    WHOLE = "provenance-path reads the provenance lines of every proof file"
    EDITS = "edits a line that provenance-path reads in 1 proof file(s) that the --changed-only commit holds"
    NUMBERED = LIB + "Numbered.v"
    NUMBERS = proof(*["(* line %d *)" % n for n in range(3, 13)])
    OPEN = "(* Modified by Theorem Labs, 2026-10: copied from lib/Gone.v"   # a comment that the next line closes
    PINNED, UNPINNED = "   at commit 1a2b3c4d5e6f. *)", "   with its module paths changed. *)"
    DERIVED, PLAIN = LIB + "Derived.v", LIB + "Plain.v"

    def base_tree(self):
        """(the tree, the base commit)."""
        t = self.tree()
        self.donor(t)
        t.write(self.COPY, self.copy_of(self.SOURCE))
        t.write(self.NUMBERED, self.NUMBERS)
        self.control(t)
        return t, git_repo(t.root)

    def test_an_edit_of_a_source_s_carried_line_refuses_the_copy_s_line(self):
        """The change edits LINE in SOURCE and leaves COPY as it is: COPY's LINE is no longer carried.  The run reads
        every proof file, COPY and CONTROL among them, and says so."""
        t, base = self.base_tree()
        t.write("docs/x.md", "one\n")
        self.assertEqual(judged(t, changed_only=base), [])   # a change that edits no proof file reads none
        t.write(self.SOURCE, proof("(* a line that names no path *)"))
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", self.COPY + ":3"]), [str(f) for f in found])
        self.assertIn(self.API + "R_memchr.v", [f for f in found if f.where == self.COPY + ":3"][0].msg)
        self.assertIn("%s (%s first)" % (self.EDITS, self.SOURCE), err)
        self.assertIn(self.WHOLE, err)

    def test_a_change_that_adds_a_proof_file_keeps_the_run_to_the_changed_files(self):
        """The change adds and commits a proof file, which the base does not hold: the run reads the changed files
        alone, so CONTROL is not read, and it says nothing of a whole read."""
        t, base = self.base_tree()
        t.write(LIB + "Added.v", proof("(* a line that names no path *)"))
        git_commit(t.root)
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(found, [], [str(f) for f in found])
        self.assertNotIn(self.WHOLE, err)

    def test_a_change_that_adds_only_a_source_of_an_entry_s_line_refuses_the_entry(self):
        """The base holds a copy in zlib/api-driver whose LINE no file carries: it names its source, SOURCE, on a line
        that a commit pins, and no file holds SOURCE.  An entry clears LINE.  The change adds SOURCE alone, with LINE,
        which passes there.  The --changed-only run judges every entry, refuses that entry as carried, and reads no
        other proof file, CONTROL among them.  It does so too where a sparse checkout leaves the copy out: the run
        reads the entry's file from git."""
        t = self.tree()
        t.write(LIB + "R_memchr.v", "Definition memchr := 0.\n")
        pinned = "(* Modified by Theorem Labs, 2026-11: copied from %s at commit 1a2b3c4d5e6f. *)" % self.SOURCE
        t.write(self.COPY, proof(self.LINE, pinned))
        self.control(t)
        put_entries(t, entry(self.COPY, self.LINE))
        base = git_repo(t.root)
        self.assert_only_the_control(judged(t))
        t.write(self.SOURCE, proof(self.LINE))
        git_commit(t.root)
        for what in ("whole", "sparse"):
            with self.subTest(what):
                if what == "sparse":
                    git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % self.API)
                    self.assertIn(self.COPY, lint.left_out(t.root))
                found, err = judged_saying(t, changed_only=base)
                self.assertEqual(wheres(found), [lint.EXCEPTIONS], [str(f) for f in found])
                self.assertIn(self.COPY, found[0].msg)
                self.assertIn("carried from", found[0].msg)
                self.assertNotIn(self.WHOLE, err)

    def test_a_head_edit_with_left_out_proof_files_asks_for_the_whole_checkout(self):
        t, base = self.base_tree()
        git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/%s*" % LIB, "/" + self.NUMBERED)
        self.assertEqual(lint.left_out(t.root), {self.SOURCE, LIB + "R_memchr.v", CONTROL})
        t.write(self.NUMBERED, self.NUMBERS.replace("(* line 3 *)", "(* line three *)"))
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [self.NUMBERED], [str(f) for f in found])   # the files left out cannot be read
        self.assertIn(self.EDITS, found[0].msg)
        self.assertIn("Lint the whole checkout", found[0].msg)
        git(t.root, "sparse-checkout", "disable")   # the whole checkout reads them
        found = judged(t, changed_only=base)
        self.assertEqual(wheres(found), [CONTROL + ":3"], [str(f) for f in found])

    def test_an_edit_below_line_11_keeps_the_run_to_the_changed_files(self):
        """An edit of line 12 of NUMBERED keeps the run to the changed files: CONTROL is not read.  An edit of its line
        11, which can pin line 10, makes the run read every proof file."""
        t, base = self.base_tree()
        t.write(self.NUMBERED, self.NUMBERS.replace("(* line 12 *)", "(* line twelve *)"))
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(found, [], [str(f) for f in found])
        self.assertNotIn(self.WHOLE, err)
        t.write(self.NUMBERED, self.NUMBERS.replace("(* line 11 *)", "(* line eleven *)"))
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(wheres(found), [CONTROL + ":3"], [str(f) for f in found])
        self.assertIn(self.WHOLE, err)

    def test_a_pin_on_line_11_of_a_source_is_read(self):
        """Line 10 of PINNED opens a comment that line 11 closes, and names a lib/Gone.v that no file holds.  A copy
        of PINNED in zlib/api-driver carries that line as its line 3.  A pin on line 11 exempts the line in PINNED, so
        the copy's line passes there.  A change that adds the pin makes the run read every proof file.  A change that
        removes it does too, and the copy's line, which the change does not touch, is refused."""
        t, _ = self.base_tree()
        pinned, copy = LIB + "Pinned.v", self.API + "Pinned.v"
        numbers = ["(* line %d *)" % n for n in range(3, 10)]
        t.write(pinned, proof(*numbers, self.OPEN, self.UNPINNED))
        t.write(copy, proof(self.OPEN, copied(pinned)))
        base = git_commit(t.root)
        t.write(pinned, proof(*numbers, self.OPEN, self.PINNED))
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(wheres(found), [CONTROL + ":3"], [str(f) for f in found])
        self.assertIn("%s (%s first)" % (self.EDITS, pinned), err)
        base = git_commit(t.root)
        t.write(pinned, proof(*numbers, self.OPEN, self.UNPINNED))
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", pinned + ":10", copy + ":3"]), [str(f) for f in found])
        self.assertIn(self.WHOLE, err)

    def test_a_derive_y_line_is_read_wherever_it_stands(self):
        """DERIVED holds a derive_y line at line 40, and PLAIN holds no derive_y line.  An edit of line 40 of PLAIN, an
        edit of line 41 of DERIVED, or a line added at line 20 of DERIVED, which moves its derive_y line to line 41,
        keeps the run to the changed files: CONTROL is not read.  An edit of the derive_y line of DERIVED makes the run
        read every proof file."""
        t, _ = self.base_tree()
        derived = (["(* line %d *)" % n for n in range(3, 40)]
                   + ["(* derived from lib/Prog/bcmp_c.v of this library by derive_y.py *)", "(* line 41 *)"])
        plain = ["(* line %d *)" % n for n in range(3, 42)]
        t.write(self.DERIVED, proof(*derived))
        t.write(self.PLAIN, proof(*plain))
        base = git_commit(t.root)
        for what, rel, lines, whole in (
                ("line 40 of a file with no derive_y line", self.PLAIN, plain[:37] + ["(* line forty *)"] + plain[38:],
                 False),
                ("line 41 of a file with a derive_y line", self.DERIVED, derived[:38] + ["(* line forty-one *)"],
                 False),
                ("a line added above the derive_y line", self.DERIVED,
                 derived[:17] + ["(* a new line *)"] + derived[17:], False),
                ("the derive_y line, line 40", self.DERIVED,
                 derived[:37] + [derived[37].replace("Prog/bcmp_c.v", "R_memchr.v")] + derived[38:], True)):
            with self.subTest(what):
                t.write(rel, proof(*lines))
                found, err = judged_saying(t, changed_only=base)
                self.assertEqual(wheres(found), [CONTROL + ":3"] if whole else [], [str(f) for f in found])
                self.assertEqual(self.WHOLE in err, whole, err)
                git(t.root, "checkout", "-q", "--", rel)

    def test_a_source_statement_of_the_leading_comments_is_read(self):
        """The leading comments of BLOCK run from line 1 to line 35, as those of
        projects/curl/fuzz_bufq/proofs/lib/R/B/YD1mcf.v do.  Its line 19 says that it was relocated from SOURCE, at a
        commit, its line 20 is prose, and its line 40, after code, is a derive_y line.  An edit of the prose of line 20,
        or a line of prose added at line 25, which moves the derive_y line, keeps the run to the changed files: CONTROL
        is not read.  An edit of line 19 makes the run read every proof file."""
        t, _ = self.base_tree()
        header = ["(* the header, line %d *)" % n for n in range(3, 36)]   # lines 3 to 35
        header[16] = "(* Relocated from %s by port_core 1a2b3c4d5e6f. *)" % self.SOURCE   # line 19
        body = (["Definition y%d := 0." % n for n in range(36, 40)]
                + ["(* derived from lib/Prog/bcmp_c.v of this library by derive_y.py *)"])   # line 40
        block = LIB + "Block.v"
        t.write(block, proof(*header, *body))
        base = git_commit(t.root)
        for what, lines, whole in (
                ("the prose of line 20", header[:17] + ["(* the header, line twenty *)"] + header[18:], False),
                ("a line of prose added at line 25", header[:22] + ["(* a new line of the header *)"] + header[22:],
                 False),
                ("the source statement of line 19",
                 header[:16] + [header[16].replace("1a2b3c4d5e6f", "2b3c4d5e6f7a")] + header[17:], True)):
            with self.subTest(what):
                t.write(block, proof(*lines, *body))
                found, err = judged_saying(t, changed_only=base)
                self.assertEqual(wheres(found), [CONTROL + ":3"] if whole else [], [str(f) for f in found])
                self.assertEqual(self.WHOLE in err, whole, err)
                git(t.root, "checkout", "-q", "--", block)

    def test_an_edit_of_a_file_whose_leading_comments_hold_a_shacite_line_past_line_11(self):
        """curl/fuzz_bufq's lib/R/A/AD1rcf.v holds, at line 12 in its leading comments, the fleet tool's line
        `(* copied from cgif_file lib/A/AD1r.v by rules ..., generator <hex> *)`: a word with no slash, then a lib/ path.
        _compared_lines reads such a line for any fuzz target (_TargetShaped), so `cgif_file` was taken for one and the
        path had two parts, and _named raised IndexError: a --changed-only lint of any change to such a file stopped
        with a traceback (before the fix).  The change edits line 3 of such a file to name a file that no file holds:
        the run reads every proof file, refuses that line and the control's, and raises nothing."""
        t = self.tree()
        shacite = LIB + "Shacite.v"
        t.write(LIB + "Held.v", "Definition held := 0.\n")
        later = ["(* line %d *)" % n for n in range(4, 12)]
        fleet = "(* copied from cgif_file lib/A/AD1r.v by rules r1,r2, generator %s *)" % ("ed5c0821" * 8)
        t.write(shacite, proof(copied("lib/Held.v"), *later, fleet))
        self.control(t)
        base = git_repo(t.root)
        t.write(shacite, proof(copied("lib/Gone.v"), *later, fleet))
        found, err = judged_saying(t, changed_only=base)
        self.assertEqual(wheres(found), sorted([CONTROL + ":3", shacite + ":3"]), [str(f) for f in found])
        self.assertIn(self.WHOLE, err)


class Release(Trees, unittest.TestCase):
    """The cut removes the proofs folder of a project that is not released, and tools/publish/ with it, and names the
    fuzz target in the key removed_by_cut of lint-exceptions.yaml: in a tree with no tools/publish/, a path in a fuzz
    target that the key names is not refused in a file of another fuzz target, in every run (plan D3, Departure 4).  A
    path in a proofs folder that holds no file and that the key does not name is refused."""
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
        (i) (CutSources)."""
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

    def test_a_tree_with_no_text_file_fails_provenance_path(self):
        """The canary: a whole-tree run that reads no text file examined nothing, so it gives a finding."""
        t = Tree()
        self.addCleanup(t.close)
        keep = t.read("projects/zlib/project.yaml")
        shutil.rmtree(t.root)
        t.write("projects/zlib/project.yaml", keep)
        self.assertEqual([(f.where, f.msg) for f in judged(t)], [(t.root, "no text files: nothing examined")])
        self.assertEqual(judged(self.tree()), [])   # a tree that holds text files gives none


class LongLines(unittest.TestCase):
    """The scan of a line takes time linear in the length of the line.  Each line here holds about 1 MB, and a proof
    file can hold 5 MiB (facts.MAX_BYTES).  A scan that is slower than linear can hold pr.yml's lint job on one such
    line until its timeout, and the rule reads the line in a contributor's run too."""

    def scan(self, *lines, targets=()):
        """(the line's number, [(the length of the word as written, the path read)]) of each line that the scan of a
        proof file of LIB with lines from line 3 gives, after a check that the scan took less than 5 s.  The lengths
        keep the message of a failure short."""
        numbered = lint.provenance_lines(LIB + "Long.v", proof(*lines).encode())
        started = time.monotonic()
        found = lint.scan_provenance_paths(numbered.lines, LIB + "Long.v", set(targets))
        self.assertLess(time.monotonic() - started, 5, "the scan of a line is not linear in the length of the line")
        return [(read.number, [(len(word), path) for word, path, _ in read.named]) for read in found]

    def test_a_word_that_ends_in_a_long_run_of_parentheses(self):
        word = "lib/Gone.v" + ")" * LONG
        self.assertEqual(self.scan(copied(word)), [(3, [(len(word), LIB + "Gone.v")])])
        # the word after a fuzz target, which the scan reads when it begins `lib/`
        target = "json/fuzzer-parse_bjdata"
        self.assertEqual(self.scan(copied(target + " " + word, "made"), targets=[target]),
                         [(3, [(len(target), "projects/%s/proofs/lib/Gone.v" % target)])])

    def test_a_word_that_ends_in_a_long_run_of_line_numbers(self):
        for ending in (":1", ":13-205"):
            with self.subTest(ending=ending):
                word = "lib/Gone.v" + ending * (LONG // len(ending))
                self.assertEqual(self.scan(copied(word)), [(3, [(len(word), LIB + "Gone.v")])])

    def test_a_line_with_many_matches(self):
        """Each match names a path of its own, and a line names each path once: the second half of the line names
        the paths of its first half again.  A pin exempts the line as it exempts a short one."""
        words = ["lib/a%d.v" % i for i in range(LONG // (2 * len("copied from lib/a12345.v ")))]
        matches = " ".join("copied from " + word for word in words * 2)
        paths = [(3, [(len(word), LIB + word[len("lib/"):]) for word in words])]
        for what, lines, expected in (("a comment that closes on the line", ["(* %s *)" % matches], paths),
                                      ("a pin on the next line, the comment closed on the line",
                                       ["(* %s *)" % matches, "(* at 2f6c88f44b55. *)"], paths),
                                      ("a pin on the next line of the same comment",
                                       ["(* " + matches, "   at 2f6c88f44b55. *)"], []),
                                      ("a pin on the line", ["(* %s at 2f6c88f44b55. *)" % matches], [])):
            with self.subTest(what):
                self.assertEqual(self.scan(*lines), expected)

    def test_a_derive_y_line_with_many_matches(self):
        words = ["proofs/zlib/api-driver/lib/a%d.v" % i
                 for i in range(LONG // (2 * len("copied from proofs/zlib/api-driver/lib/a12345.v ")))]
        line = "(* %s by derive_y.py *)" % " ".join("copied from " + word for word in words * 2)
        self.assertEqual(self.scan(line), [(3, [(len(word), "projects/zlib/api-driver/proofs/lib/a%d.v" % i)
                                                for i, word in enumerate(words)])])
