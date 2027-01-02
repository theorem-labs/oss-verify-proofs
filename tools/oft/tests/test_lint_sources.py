"""The `sources` rule of `oft lint` (Dispatch issue OSSV-289, R1 and R2).

A proof file names a fuzz target when its first 10 lines hold Anthropic's copyright line and a path that begins with
`proofs/<p>/<h>/` or `projects/<p>/<h>/proofs/`.  The build record of the file's own fuzz target must name each other
fuzz target that its files name, in `proofs.sources`.  Each test builds a fixture tree (helpers.Tree), writes proof
files and build records, and drives `lint.run` through `Tree.lint`.  The rule is a cross-project step (plan D1).

Every test that expects no finding for its own pair plants a control pair as well, which the rule must refuse, and
asserts the control's finding: such a test fails while the rule does not exist."""
import contextlib
import io
import unittest

from oft import layout, lint, port
from oft.tests.helpers import Tree, build_record, git_repo
from oft.tests.test_lint_provenance_path import put_entries

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = (".",)

COPYRIGHT = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
OWN, DRIVER, JSON = "zlib/checksum_fuzzer", "zlib/api-driver", "json/fuzzer-parse_bjdata"
RULE = "sources"
OLD, NEW = layout.OLD, layout.NEW


def named(unit, name="Source.v", lay=OLD):
    """The path of a file of the proof library of fuzz target `unit`, in the layout lay: what a licence line names."""
    return "%s/lib/%s" % (layout.proofs_dir(*unit.split("/"), lay), name)


def said(path, words="made from"):
    """A licence line of a changed file that names `path`."""
    return "(* Modified by Theorem Labs, 2026-11: %s %s, with its module paths changed. *)\n" % (words, path)


def proof(*lines, head=COPYRIGHT):
    """The text of a proof file: head, then each of lines, then a definition."""
    return head + "".join(lines) + "Definition x := 0.\n"


class Trees:
    """The fixture trees and the helpers of the tests below.  `lay` is the layout in which a test writes the proof files
    and the build records of its fuzz targets."""
    lay = OLD

    def tree(self, lay=OLD):
        """A fixture tree that the test closes; with NEW, as `oft port-layout` leaves it."""
        t = Tree()
        self.addCleanup(t.close)
        self.lay = lay
        if lay == NEW:
            self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
        return t

    def lib(self, unit=OWN):
        """The proof library of a fuzz target, with a slash, in the layout of the test."""
        return layout.proof_lib_dir(*unit.split("/"), self.lay) + "/"

    def record(self, unit=OWN):
        """The path of the build record of a fuzz target, in the layout of the test."""
        return layout.record_path(*unit.split("/"), self.lay)

    def put(self, t, name, text, unit=OWN):
        t.write(self.lib(unit) + name, text)

    def put_record(self, t, proofs=None, unit=OWN, text=""):
        """The build record of `unit`: with the proofs block `proofs` (None: no such block), then `text` as written."""
        t.write(self.record(unit), build_record(proofs=proofs) + text)

    def sources(self, t, **kw):
        """The findings of the rule `sources` of a lint of t with kw."""
        with contextlib.redirect_stderr(io.StringIO()):
            return [f for f in t.lint(**kw) if f.rule == RULE]

    def control(self, t):
        """Plant a pair that the rule refuses: the file of zlib/api-driver names json/fuzzer-parse_bjdata, and its build
        record names no fuzz target."""
        self.put(t, "Control.v", proof(said(named(JSON, lay=self.lay))), unit=DRIVER)
        self.put_record(t, {"origin": "a stand-in"}, unit=DRIVER)

    def assert_only_the_control(self, found):
        """found is the finding of the pair of control, and no other."""
        self.assertEqual([f.where for f in found], [self.record(DRIVER)], [str(f) for f in found])
        self.assertIn(JSON, found[0].msg)
        self.assertIn(self.lib(DRIVER) + "Control.v", found[0].msg)

    def one(self, found, unit, name, record=OWN):
        """The one finding in found, for the fuzz target `unit` that the file `name` of the library of `record` names:
        it is on the record, and names both."""
        self.assertEqual(len(found), 1, [str(f) for f in found])
        self.assertEqual(found[0].where, self.record(record))
        self.assertIn(unit, found[0].msg)
        self.assertIn(self.lib(record) + name, found[0].msg)
        return found[0]


class SourcesNames(Trees, unittest.TestCase):
    """What a file names, what an entry holds, and the finding of a pair that no entry holds."""

    def test_a_new_layout_path_names_the_fuzz_target(self):
        t = self.tree()
        self.put(t, "A.v", proof(said(named(DRIVER, lay=NEW))))
        self.put_record(t, {"origin": "a stand-in"})
        self.one(self.sources(t), DRIVER, "A.v")
        self.put_record(t, {"sources": ["lib/ files made from %s" % DRIVER]})
        self.assertEqual(self.sources(t), [])

    def test_a_file_without_anthropics_copyright_line_gives_none(self):
        t = self.tree()
        line = said(named(DRIVER))
        self.put(t, "NoLines.v", proof(line, head=""))
        self.put(t, "Mit.v", proof(line, head="(* SPDX-License-Identifier: MIT *)\n"))
        self.put(t, "Changed.v", proof(line, head="(* Copyright (c) 2026 Anthropic PBC *)\n"))
        self.put(t, "Other.v", proof(line, head="(* Copyright 2026 Someone Else *)\n"))
        self.put(t, "Late.v", proof(line, "(* a *)\n" * 9, "(* Copyright 2026 Anthropic PBC *)\n", head=""))   # line 11
        self.put_record(t, {"origin": "a stand-in"})
        self.control(t)
        self.assert_only_the_control(self.sources(t))
        self.put(t, "Kept.v", proof(line))   # the same line under Anthropic's copyright line is the pair
        found = [f for f in self.sources(t) if f.where == self.record()]
        self.one(found, DRIVER, "Kept.v")

    def test_an_entry_that_names_the_fuzz_target_inside_a_path_holds_it(self):
        t = self.tree()
        self.put(t, "A.v", proof(said(named(DRIVER))))
        self.put_record(t, {"sources": ["lib/ files made from another fuzz target"]})
        self.one(self.sources(t), DRIVER, "A.v")
        for text in ("lib/ files made from projects/zlib/api-driver/proofs/ at main",
                     "lib/ files made from proofs/zlib/api-driver/lib/ at main",
                     "lib/ files made from (zlib/api-driver)",
                     "lib/ files made from json/fuzzer-parse_bjdata, zlib/api-driver and others",
                     "lib/ files made from zlib/api-driver: its frame"):
            with self.subTest(entry=text):
                self.put_record(t, {"sources": [text]})
                self.assertEqual(self.sources(t), [])

    def test_a_record_that_does_not_name_a_fuzz_target_a_file_names_gives_a_finding(self):
        t = self.tree()
        self.put(t, "A.v", proof(said(named(DRIVER))))
        self.put(t, "B.v", proof(said(named(JSON))))
        self.put_record(t, {"sources": ["lib/ files made from a fuzz target of another project"]})
        found = self.sources(t)
        self.assertEqual([f.where for f in found], [self.record()] * 2, [str(f) for f in found])
        by_target = {target: [f for f in found if target in f.msg] for target in (DRIVER, JSON)}
        self.assertEqual({k: len(v) for k, v in by_target.items()}, {DRIVER: 1, JSON: 1})
        self.assertIn(self.lib() + "A.v", by_target[DRIVER][0].msg)
        self.assertIn(self.lib() + "B.v", by_target[JSON][0].msg)


class SourcesShape(Trees, unittest.TestCase):
    """`proofs.sources` is a list of strings; any other shape is a finding of its own."""

    def test_sources_that_is_one_string_gives_a_finding(self):
        t = self.tree()
        self.put(t, "A.v", proof("(* a *)\n"))
        self.put_record(t, {"sources": "lib/ files made from another fuzz target"})
        found = self.sources(t)
        self.assertEqual([f.where for f in found], [self.record()], [str(f) for f in found])
        self.assertIn("sources", found[0].msg)
        self.put_record(t, {"sources": ["lib/ files made from another fuzz target"]})   # the same words, in a list
        self.assertEqual(self.sources(t), [])

    def test_sources_that_holds_a_mapping_gives_a_finding(self):
        t = self.tree()
        self.put(t, "A.v", proof(said(named(DRIVER))))
        self.put_record(t, {"sources": ["lib/ files made from %s" % DRIVER, {"from": JSON}]})
        found = self.sources(t)
        # one finding for the shape; the pair is judged against the string item, which holds it
        self.assertEqual([f.where for f in found], [self.record()], [str(f) for f in found])
        self.assertIn("sources", found[0].msg)
        self.assertNotIn(DRIVER, found[0].msg)
        # a list with no string item that holds the pair: the shape, and the pair
        self.put_record(t, {"sources": [{"from": DRIVER}]})
        found = self.sources(t)
        self.assertEqual([f.where for f in found], [self.record()] * 2, [str(f) for f in found])
        self.assertEqual(len([f for f in found if DRIVER in f.msg and self.lib() + "A.v" in f.msg]), 1)
        self.put_record(t, {"sources": ["lib/ files made from %s" % DRIVER]})
        self.assertEqual(self.sources(t), [])


class SourcesTaken(Trees, unittest.TestCase):
    """The key `taken_from_public` of tools/oft/lint-exceptions.yaml, which a release (a platform release or a project
    publication) writes: the fuzz targets whose folder its tree took from the public repository, those of a held
    project, each kept unit, a fuzz target whose model is not public, and each unit that a platform release leaves out
    (--exclude-unit), but the held entries and each unit whose proofs folder a platform release takes from the internal
    tree (--held-proofs-from-source).  A tree with no tools/publish/ (every fixture tree here
    but the ones that plant a stand-in file of it) leaves them alone: a proof file of such a fuzz target names nothing,
    and its build record is not judged.  DRIVER is the fuzz target that the key names in these tests, and OWN is
    another one that it does not name.  A test that compares the two plants the same pair for both (plant), which the
    rule refuses."""

    def plant(self, t, record=None):
        """The pair that the rule refuses, for DRIVER and for OWN: a file that names JSON, and a build record (`record`:
        the proofs block of both, default one that has no sources) that does not hold it."""
        for unit in (DRIVER, OWN):
            self.put(t, "A.v", proof(said(named(JSON, lay=self.lay))), unit=unit)
            self.put_record(t, record or {"origin": "a stand-in"}, unit=unit)

    def test_a_taken_fuzz_target_gives_none_and_another_still_gives_its_finding(self):
        for lay in (OLD, NEW):
            with self.subTest(layout=lay):
                t = self.tree(lay)
                self.plant(t)
                found = self.sources(t)   # the control: the rule refuses both pairs
                self.assertEqual(sorted(f.where for f in found), sorted([self.record(), self.record(DRIVER)]),
                                 [str(f) for f in found])
                put_entries(t, taken_from_public=[DRIVER])
                self.one(self.sources(t), JSON, "A.v")   # OWN's pair stays

    def test_the_shape_of_a_taken_fuzz_targets_record_is_not_judged(self):
        t = self.tree()
        self.plant(t, {"sources": "lib/ files made from another fuzz target"})   # no list: its shape, and its pair
        found = self.sources(t)
        self.assertEqual(sorted(f.where for f in found), sorted([self.record()] * 2 + [self.record(DRIVER)] * 2),
                         [str(f) for f in found])
        put_entries(t, taken_from_public=[DRIVER])
        found = self.sources(t)
        self.assertEqual([f.where for f in found], [self.record()] * 2, [str(f) for f in found])

    def test_a_file_of_another_fuzz_target_that_names_a_taken_fuzz_target_is_judged(self):
        t = self.tree()
        self.put(t, "A.v", proof(said(named(DRIVER))))
        self.put_record(t, {"origin": "a stand-in"})
        put_entries(t, taken_from_public=[DRIVER])
        self.one(self.sources(t), DRIVER, "A.v")
        self.put_record(t, {"sources": ["lib/ files made from %s" % DRIVER]})
        self.assertEqual(self.sources(t), [])

    def test_the_key_changes_nothing_in_a_tree_with_tools_publish(self):
        t = self.tree()
        t.write(lint.PUBLISH_DIR + "/needles.txt", "a needle\n")
        self.plant(t)
        before = [str(f) for f in self.sources(t)]
        self.assertEqual(len(before), 2, before)
        put_entries(t, taken_from_public=[DRIVER, OWN])
        self.assertEqual([str(f) for f in self.sources(t)], before)

    def test_a_key_that_is_no_list_of_fuzz_targets_names_none(self):
        t = self.tree()
        self.plant(t)
        for value in (DRIVER, [DRIVER, 7], ["zlib"], [None], {DRIVER: True}, None):
            with self.subTest(value=value):
                put_entries(t, taken_from_public=value)
                found = self.sources(t)
                self.assertEqual(sorted(f.where for f in found), sorted([self.record(), self.record(DRIVER)]),
                                 [str(f) for f in found])


class SourcesRuns(Trees, unittest.TestCase):
    """The runs that read the rule: --changed-only, the sparse checkout, a contributor's pull request, the merge queue
    and the two modes."""

    def named_by(self, found, unit):
        """The findings of found that name the fuzz target `unit`."""
        return [f for f in found if unit in f.msg]

    def changed_only_a_changed_file(self, lay):
        """The base holds Kept.v, which names json/fuzzer-parse_bjdata, and Changed.v, which names nothing.  The change
        adds a line to Changed.v that names zlib/api-driver.  The record names neither."""
        t = self.tree(lay)
        self.put_record(t, {"origin": "a stand-in"})
        self.put(t, "Changed.v", proof("(* a *)\n"))
        self.put(t, "Kept.v", proof(said(named(JSON, lay=lay))))
        base = git_repo(t.root)
        self.put(t, "Changed.v", proof(said(named(DRIVER, lay=lay))))
        whole = self.sources(t)
        self.assertEqual(sorted(f.where for f in whole), [self.record()] * 2, [str(f) for f in whole])
        found = self.sources(t, changed_only=base)   # Kept.v is not read: the finding of its pair is the whole run's
        self.one(found, DRIVER, "Changed.v")
        self.assertEqual(self.named_by(found, JSON), [])

    def test_changed_only_a_changed_v_file_that_adds_a_line_gives_the_finding(self):
        self.changed_only_a_changed_file(OLD)

    def test_a_release_kind_run_gives_the_finding(self):
        t = self.tree()
        self.put(t, "A.v", proof(said(named(DRIVER))))
        self.put_record(t, {"origin": "a stand-in"})
        self.one(self.sources(t, pr_kind="release"), DRIVER, "A.v")
        self.one(self.sources(t, pr_kind="release", release=True), DRIVER, "A.v")
