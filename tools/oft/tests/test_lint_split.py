"""oft lint in two modes (Dispatch issue OSSV-887, R3): the per-project mode runs, for the projects it names, each step
of lint._run whose findings read one project's files and the shared inputs that the project's input file holds
(lint.write_inputs); the cross-project mode runs every other step; and the whole run is the cross-project part and
every subject's part, in one process.  lint.run(..., parts=) fills {<subject>: {...}, None: {...}} with the findings,
pending, donors and expired of each part, a finding in the part of the step that made it (plan D1 to D11 and D13).

INVENTORY is the plan's table "The step inventory" as data: each row plants one step's finding, and the whole run gives
it exactly once, in the part of the row's mode.  The equality of the modes with the whole run is anchored on those
rows, so a step taken out of both modes fails its row, not only the equality (plan D4)."""
import collections
import contextlib
import datetime
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from oft import __main__ as cli
from oft import facts, layout, lint, names, port, urls
from oft.tests import helpers, test_lint, test_release_tree
from oft.tests.helpers import Public, Tree, add_build_record, edit, git, git_commit, git_repo, port_built
from oft.tests.test_fork_pin import fork_record
from oft.tests.test_lint import CONTRACT, CONTRACT_HEAD, deviation_record, put_contract_fact
from oft.tests.test_records import COPY, port_record

# test_lint.ModelField's own model and checker, read through the module: a TestCase class bound to a name of this
# module would be discovered here too, and the parallel runner counts its tests twice and fails the class
OWN_SEMANTICS, OWN_CHECKER = test_lint.ModelField.SEMANTICS, test_lint.ModelField.CHECKER

TODAY = datetime.date(2026, 11, 22)
LATER = TODAY + datetime.timedelta(days=1)   # the day after TODAY: an entry due on TODAY is late on LATER
# the lists of a run, and of each of its parts: the returned findings, and the three side lists run fills
LISTS = ("findings", "pending", "donors", "expired")
CROSS = "cross"          # the mode of a row whose step runs in the cross-project mode; else the row names its project
ROOT = "<root>"          # a finding that names the tree's root names it so here: a copy of the tree is elsewhere
# what the per-project mode takes of run's arguments: the values of the other flags are in its input file (plan D6),
# but today's: only the cross-project mode reads the date (R3, lint._settle_late), and write_inputs takes none
PROJECT_FLAGS = ("release", "jobs")
INPUT_FLAGS = ("changed", "pr_kind", "changed_only", "pending_base")
INPUT_FORMAT = "oft lint project input v2"
REPORT_FORMAT = "oft lint report v1"
# the values of release.yaml that a per-project step may read, the input file's `release` (images: builder alone)
RELEASE_KEYS = {"namespace", "recipe", "recipes", "sources", "images"}

# each shape is written in parts, since this file is not under projects/ and every rule reads it
MAIL = "someone" + "@" + "example.com"
TOKEN = "gh" + "p_" + "a" * 36
OTHER_CUT = "0b" * 32    # a cut of the model that toolchain/checker.Dockerfile does not pin (helpers.FIXTURE_LPS_TREE)
TWIN = "9b" * 32         # a stand-in for an unstripped twin's sha256, which harness.yaml never pins
WORD = "fa" "rm"         # the old name of the build cluster, which cluster-word refuses in every file and name

CF_RECORD = "proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml"
AD_RECORD = "proofs/zlib/api-driver/provenance/PROVENANCE.yaml"
JSON_RECORD = "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml"
JSON_HARNESS = "projects/json/fuzzer-parse_bjdata/harness.yaml"
AD_MARKER = layout.common_marker("zlib", "api-driver", layout.OLD)
ZLIB_LIB, AD_LIB, JSON_LIB = ("proofs/%s/lib/" % u for u in ("zlib/checksum_fuzzer", "zlib/api-driver",
                                                             "json/fuzzer-parse_bjdata"))
PORT_FIX = b"--- a/zutil.c\n+++ b/zutil.c\n@@ -1 +1 @@\n-a stand-in line\n+a stand-in fix of it\n"
PORT_FIX_NAME = "zlib-checksum_fuzzer.0001-port-fix.patch"
CLUSTER_NOTE = "projects/zlib/checksum_fuzzer/README.md"   # cluster-word's plant: a text file of zlib under projects/
GPL = "(* SPDX-License-Identifier: GPL-2.0-only *)\nDefinition x := 0.\n"
ANTHROPIC = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"


def pending_entry(unit, due="2099-10-31"):
    return {"unit": unit, "rule": "licence-pending", "due": due, "series": "pending",
            "reason": "its licence lines are applied in its own series"}


def put_exceptions(t, entries):
    t.put_yaml(lint.EXCEPTIONS, {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": entries})


def read_from(name, unit, digest):
    return "(* Read from: %s (%s asan) sha256 %s; unstripped twin sha256 %s *)\n" % (name, unit, digest, TWIN)


def donor_file(t, rel=ZLIB_LIB + "A/Moved.v"):
    """A relocated proof file of zlib/checksum_fuzzer: the donor's `Read from:` line, which names a build of
    json/fuzzer-parse_bjdata, then the file's own, which names its own pinned build (test_lint.ReadFromRelocated)."""
    own = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")["builds"]["asan"]["sha256"]
    donor = t.yaml(JSON_HARNESS)["builds"]["asan"]["sha256"]
    t.write(rel, read_from("fuzzer-parse_bjdata.asan", "json/fuzzer-parse_bjdata", donor)
            + read_from("checksum_fuzzer.asan", "zlib/checksum_fuzzer", own) + "Definition x := 0.\n")


def plant_main(t):
    """Give the fixture tree t the plants of INVENTORY's rows of the tree "main", in the old layout: the files of
    zlib's two fuzz targets' proof libraries come first, so their build records go in the old layout too."""
    # per-file text rules in the files of a project; each zlib/checksum_fuzzer file carries no licence line, so that
    # unit has no licence finding, and the licence finding of zlib/api-driver is pending
    t.write(ZLIB_LIB + "Cheat.v", "Lemma cheat : True.\nProof. Admitted.\n")
    t.write(ZLIB_LIB + "Link.v", "(* see https://example.org/page *)\nDefinition x := 0.\n")
    t.write(AD_LIB + "Gpl.v", GPL)
    # check_sources: a file of zlib/api-driver under Anthropic's lines names a file of json/fuzzer-parse_bjdata, which
    # the build record of zlib/api-driver (below: it has a `proofs:` block) does not name in proofs.sources
    t.write(AD_LIB + "Names.v", ANTHROPIC + "(* Modified by Theorem Labs, 2026-11: made from "
                                            "proofs/json/fuzzer-parse_bjdata/lib/Source.v, with its module paths "
                                            "changed. *)\nDefinition x := 0.\n")
    t.write(JSON_LIB + "Gpl.v", GPL)
    t.write(JSON_LIB + "Mail.v", "(* write to %s *)\nDefinition x := 0.\n" % MAIL)
    # cluster-word: a line of a text file of zlib under projects/, in a tree with tools/publish/ (below)
    t.write(CLUSTER_NOTE, t.read(CLUSTER_NOTE) + "\nIts proofs were checked on the build %s.\n" % WORD)
    put_contract_fact(t)
    t.write(CONTRACT, CONTRACT_HEAD + "Definition PCAP_SOURCE_NEXT : Z := 0x132a0.\n")
    pin = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")["builds"]["asan"]["sha256"]
    t.write(ZLIB_LIB + "A/Bogus.v", read_from("no_such_fuzzer.asan", "zlib/checksum_fuzzer", pin)
            + "Definition x := 0.\n")
    donor_file(t)
    # the build records: zlib port-built, a port record for each of its fuzz targets, and json's recipe record
    port_built(t, "zlib")
    records = [port_record(t, "zlib/checksum_fuzzer"), port_record(t, "zlib/api-driver"),
               add_build_record(t, "json/fuzzer-parse_bjdata")]
    if records != [CF_RECORD, AD_RECORD, JSON_RECORD]:
        raise AssertionError("the build records are not in the old layout: %s" % records)
    # R1: a port patch that no patches entry has; R2: a binary archive that is not the project's
    t.write(COPY + PORT_FIX_NAME, PORT_FIX, "wb")
    t.write(COPY + "series", PORT_FIX_NAME + "\n")
    edit(t, CF_RECORD, lambda r: r["port"].update(patches=[
        {"file": PORT_FIX_NAME, "sha256": hashlib.sha256(PORT_FIX).hexdigest(), "harness": "checksum_fuzzer"}]))
    edit(t, AD_RECORD, lambda r: r["binary_asset"].update(sha256="8" * 64))
    edit(t, AD_RECORD, lambda r: r.update(proofs={"origin": "a stand-in for these tests",
                                                  "sources": ["lib/ files made from a fuzz target of json"]}))
    # check_enrolled: `enrolled: true`, and the maintainers' project.yaml in each record names no person
    for rec in (CF_RECORD, AD_RECORD):
        t.put_yaml(os.path.join(os.path.dirname(rec), "port", "projects", "zlib", "project.yaml"),
                   {"repo": "https://github.com/madler/zlib#" + "5" * 40, "language": "c", "primary_contact": "n/a"})
    edit(t, "projects/zlib/project.yaml", lambda y: y.update(enrolled=True))
    # the release-only records rules: an unfinished value, and the one record of three that names another static-asan
    edit(t, JSON_RECORD, lambda r: r["upstream"].update(licence_evidence="TODO: read LICENSE"))
    edit(t, JSON_RECORD, lambda r: r["toolchain"]["static_asan"].update(commit="c1" * 20))
    # placeholders: in release.yaml, and in zlib's project.yaml
    edit(t, "release.yaml", lambda r: r["images"].update(
        checker=r["images"]["checker"].split("@")[0] + "@sha256:" + "0" * 64))
    edit(t, "projects/zlib/project.yaml", lambda y: y["oss_fuzz"].update(commit="0" * 40))
    os.remove(t.path("projects/json/README.md"))   # check_project_pages
    t.write("projects/zlib/checksum_fuzzer/symbols/asan.tsv",
            "not a symbol fact\n")   # check_binary_facts, a symbol fact
    t.write("projects/zlib/checksum_fuzzer/lines/plain.tsv", "not a line fact\n")   # check_binary_facts, a line fact
    # check_trap_checks: zlib/checksum_fuzzer's first check, a trap recorded live: code, whose range (line 17 of its
    # source copy, a .c file of plain C) calls assert and no macro that the file defines
    edit(t, "projects/zlib/checksum_fuzzer/harness.yaml",
         lambda y: y["checks"][0].update(stops_with="trap", live="code"))
    t.write(AD_MARKER, "")   # check_common_marker: a marker of the shared proof library that no file of its folder needs
    # json's harness: a deviation with no recipe to read, an instance whose file is not there, a withheld build that
    # shows its pins, and an original it publishes while NOTICE lacks the sentence on them
    edit(t, JSON_HARNESS, lambda y: y.update(deviation=deviation_record(library_commit="9f" * 20)))
    edit(t, JSON_HARNESS, lambda y: y["statements"]["plain_halts"].update(
        instance={"file": "input.bin", "sha256": "ab" * 32, "bytes": 6, "path": "reaches-harness"}))
    edit(t, JSON_HARNESS, lambda y: y["builds"]["asan"].update(withheld="not-yet-published"))
    edit(t, JSON_HARNESS, lambda y: y.update(originals={"plain": {
        "file": names.original_file("fuzzer-parse_bjdata", "plain"), "bytes": 8192, "sha256": "cc" * 32,
        "segments": [1, 1, 1, 1]}}))
    t.write(lint.NOTICE, "OSS Verify proofs\n\nThe binaries attached to a release are combined works.\n")
    edit(t, "projects/imagemagick/project.yaml",
         lambda y: y["reason_args"].update(text="a note that no sentence uses"))   # check_free_text
    # model-field: json names its own model and checker with a package other than release.yaml's (any project may name
    # its own model since OSSV-775, so the finding is the package's); model-import: a file of json's proof library, at
    # that model, requires theories/Premises.v, which is checked at release.yaml's model alone (the plants of
    # test_lint.ModelField.test_another_package and test_lint.ModelImport)
    edit(t, "projects/json/project.yaml", lambda y: y.update(
        semantics=dict(OWN_SEMANTICS, name="rocq-linux-process-semantics-core"), images={"checker": OWN_CHECKER}))
    t.write("theories/Premises.v", "(* a stand-in for the premise witnesses *)\nDefinition p := 0.\n")
    t.write(JSON_LIB + "Witness.v", "From %s.Core Require Premises.\n" % names.NAMESPACE_DEFAULT)
    # check_provenance_paths: a proof file whose licence line says it was copied from a file that no file holds
    t.write(JSON_LIB + "Copied.v",
            "(* Modified by Theorem Labs, 2026-11: copied from proofs/zlib/checksum_fuzzer/lib/NoSuch.v "
            "with its module paths changed. *)\nDefinition x := 0.\n")
    # check_private_harnesses: json holds a name that is a harness of zlib; check_port_none: json names the port
    # repository `none` in a tree with tools/publish/
    edit(t, "projects/json/project.yaml", lambda y: y.update(private_harnesses=["checksum_fuzzer"]))
    edit(t, "projects/json/project.yaml", lambda y: y["build"].update(
        oss_verify={"repository": "none", "commit": "d" * 40, "path": "projects/json"}))
    t.write("tools/publish/needles.txt", "a needle\n")
    t.put_yaml(lint.THIRD_PARTY, {"files": [{   # a row with no spdx
        "path": JSON_LIB + "Huffman.v", "sha256": "a" * 64,
        "upstream": {"repository": "coq-community/huffman", "commit": "c" * 40}, "notice": {"first": 1, "last": 1}}]})
    # tree.errors: a project.yaml that fails its schema, and a count of release.yaml that is wrong
    t.write("projects/abseil-py/project.yaml", "colour: {shade: blue}\n", "a")
    edit(t, "release.yaml", lambda r: r["counts"].update(available=7))
    # check_paths: per path, and its rules over the whole tree
    t.write("projects/zlib/checksum_fuzzer/scratch/x.log", "a stray file\n")
    t.write("docs/scratch.log", "a stray file\n")
    t.write("projects/json/NOTICE", "a notice\n")
    t.write("projects/json/A.md", "a\n")
    t.write("projects/json/a.md", "a\n")
    t.write("notes/absent.md", "notes\n")
    # per-file text rules outside projects/: a shipped file, the stream's own tools, and an internal path
    t.write("docs/x.md", "write to %s\n" % MAIL)
    t.write("dev/stream/x.md", "a token %s\n" % TOKEN)
    t.write("tools/enroll/creds.txt", "x\n%s\n" % TOKEN)
    put_exceptions(t, [
        {"path": "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c", "rule": "private-data", "key": "0" * 16,
         "count": 1, "reason": "a test"},
        {"path": "docs/x.md", "rule": "private-data", "key": "1" * 16, "count": 1, "reason": "a test"},
        {"path": "projects/gone/x.md", "rule": "private-data", "key": "2" * 16, "count": 1, "reason": "a test"},
        pending_entry("zlib/api-driver"), pending_entry("zlib/checksum_fuzzer"),
        {"rule": "licence-pending", "due": "2099-10-31", "series": "pending", "reason": "an entry with no unit"},
        pending_entry("gone/fuzz_gone", due="2020-01-01")])


def changed_tree(t):
    """A contributor's change of a tool file, and an entry past its due date that the change does not touch."""
    t.write("tools/oft/README.md", "# oft\n")
    put_exceptions(t, [pending_entry("zlib/checksum_fuzzer", due="2020-01-01")])
    return dict(changed=["tools/oft/README.md"], pr_kind="contributor", today=TODAY)


def sparse_tree(t):
    """A git checkout whose last commit changes a proof file that its sparse checkout leaves out."""
    t.write(ZLIB_LIB + "Clean.v", "Definition x := 0.\n")
    git_repo(t.root)
    t.write(ZLIB_LIB + "Clean.v", "Definition x := 1.\n")
    git_commit(t.root, "change Clean.v")
    git(t.root, "sparse-checkout", "set", "--no-cone", "/*", "!/" + ZLIB_LIB)
    assert lint.left_out(t.root) == {ZLIB_LIB + "Clean.v"}
    return dict(changed_only="HEAD~1", today=TODAY)


def old_layout_tree(t):
    """A per-project path in the fixture, whose other fuzz targets' files are in the old layout."""
    t.write("projects/zlib/checksum_fuzzer/proofs/lib/New.v", "Definition x := 0.\n")
    return dict(today=TODAY)


def canary_tree(t):
    """No text file outside projects/: the tree holds zlib's project.yaml alone (plan D9)."""
    keep = t.read("projects/zlib/project.yaml")
    shutil.rmtree(t.root)
    t.write("projects/zlib/project.yaml", keep)
    return dict(today=TODAY)


def main_tree(t):
    """The plants of plant_main, linted as a release with a public reader that finds the model's cut another and
    every pinned commit on no branch or tag."""
    plant_main(t)
    return dict(release=True, public=Public(refs=(), cut=OTHER_CUT), today=TODAY)


def plant_late(t):
    """Three licence-pending entries due on TODAY, so late on LATER (c-lint-split row 13): zlib/api-driver's, series
    pending, whose GPL file's licence finding is pending; zlib/checksum_fuzzer's, series #539, whose one proof file
    carries no licence line, so that the unit has no licence finding; and json/fuzzer-parse_bjdata's, series #441,
    whose GPL file has a licence finding, which the cross-project mode reads by the per-file rules over its files."""
    t.write(AD_LIB + "Gpl.v", GPL)
    t.write(ZLIB_LIB + "Clean.v", "Definition x := 0.\n")
    t.write(JSON_LIB + "Gpl.v", GPL)
    put_exceptions(t, [pending_entry("zlib/api-driver", due=TODAY.isoformat()),
                       dict(pending_entry("zlib/checksum_fuzzer", due=TODAY.isoformat()), series="#539"),
                       dict(pending_entry("json/fuzzer-parse_bjdata", due=TODAY.isoformat()), series="#441")])


def late_tree(t):
    """plant_late's tree, linted the day after its entries' due date, with no change to judge."""
    plant_late(t)
    return dict(today=LATER)


def fork_build_tree(t):
    """release.yaml holds the record of the real fork build of the checker as images.checker_build, its copies of the
    model's values made the tree's (test_fork_pin.fork_record), whose rocq.opam_version is not the fixture's
    rocq.version, the stock Rocq's 9.2.0.  A tree of its own: in plant_main's tree, json's own checker, which has no
    record, would give a model-field finding beside release.yaml's record."""
    edit(t, "release.yaml", lambda r: r["images"].update(checker_build=fork_record(t.root)))
    return dict(today=TODAY)


# a workflow the release keeps, in which held_tree names a fuzz target of a project held whole
HELD_WORKFLOW = ".github/workflows/kept.yml"


def held_tree(t):
    """A change that names json/fuzzer-parse_bjdata, a fuzz target of json, in a workflow the release keeps, in a tree
    that holds json whole (`release: private`) and has tools/publish/, as the internal tree has (lint.check_held)."""
    test_release_tree.make_private(t, "json")
    os.makedirs(t.path(lint.PUBLISH_DIR))
    t.write(HELD_WORKFLOW, "# json/fuzzer-parse_bjdata\n")
    return dict(changed=[HELD_WORKFLOW], pr_kind="maintainer", today=TODAY)


def build_files_tree(t):
    """A root BUCK that the release keeps and that names an internal path outside a marked block, in a tree that has
    tools/publish/, as the internal tree has, linted with no change list (lint.check_build_files)."""
    os.makedirs(t.path(lint.PUBLISH_DIR))
    t.write("BUCK", 'alias(\n    name = "tool",\n    actual = "//buck2/internal/ci:tool",\n)\n')
    return dict(today=TODAY)


def whole_program_tree(t):
    """The toy whole program (helpers.program_tree, OSSV-980) in a project that is not `release: private`
    (check_whole_program_private)."""
    helpers.program_tree(t)
    edit(t, helpers.PROGRAM_PROJECT, lambda y: y.pop("release"))
    return dict(today=TODAY)


def whole_program_library_tree(t):
    """The toy whole program with its proof library (helpers.program_tree's lemmas) and its list of top lemmas taken
    away (check_top_lemmas)."""
    helpers.program_tree(t, "lemmas")
    os.remove(t.path(helpers.program_lib(t), "top-lemmas.txt"))
    return dict(today=TODAY)


def whole_program_dependencies_tree(t):
    """The toy whole program with the model as a dependency (helpers.program_tree's shapes), its dependency file
    naming a path outside the registry (check_dependencies) and a module of the model's folder that extracts
    (check_dependency_modules)."""
    helpers.program_tree(t, "shapes")
    t.write(helpers.program_lib(t) + "/dependencies.yaml",
            "schema: oss-fuzz-theorems/dependencies/1\ndependencies: [docs]\n")
    t.write(helpers.PROGRAM_MODEL + "/Out.v", 'Extraction "out.ml" nat.\n')
    return dict(today=TODAY)


# the trees of INVENTORY: each a function that plants a fresh fixture tree and gives the flags it is linted with
TREES = {"main": main_tree, "changed": changed_tree, "sparse": sparse_tree, "old-layout": old_layout_tree,
         "canary": canary_tree, "late": late_tree, "held": held_tree, "build-files": build_files_tree,
         "program": whole_program_tree, "program-library": whole_program_library_tree,
         "program-dependencies": whole_program_dependencies_tree, "fork-build": fork_build_tree}

Row = collections.namedtuple("Row", "step mode tree rule where phrase side")


def row(step, mode, rule, where, phrase, tree="main", side="findings"):
    return Row(step, mode, tree, rule, where, phrase, side)


INVENTORY = [
    row("tree.errors: a project.yaml that fails its schema", CROSS, "schema", "projects/abseil-py/project.yaml",
        "unknown key 'colour'"),
    row("tree.errors: a count of release.yaml", CROSS, "schema", "release.yaml", "counts.available is 7 but"),
    row("check_paths, per path: a file of a project", "zlib", "paths", "projects/zlib/checksum_fuzzer/scratch/x.log",
        "matches no path pattern"),
    row("check_paths, per path: a file outside projects/", CROSS, "paths", "docs/scratch.log",
        "matches no path pattern"),
    row("check_paths, per path: the NOTICE of a project that is not private", "json", "paths", "projects/json/NOTICE",
        "json's does not, so a release would publish this file"),
    row("check_paths, the case rule", CROSS, "paths", "projects/json/a.md", "equal up to case to projects/json/A.md"),
    row("check_paths, the old-layout rule", CROSS, "paths", "patches/zlib/example-patch.patch",
        "an old-layout path in a per-project tree", tree="old-layout"),
    row("check_paths, the notes rule", CROSS, "paths", "notes/absent.md",
        "notes for a project this release does not list"),
    row("check_binary_facts, a symbol fact", "zlib", "schema", "projects/zlib/checksum_fuzzer/symbols/asan.tsv",
        "not '# oss-fuzz-theorems/symbols/"),
    row("check_binary_facts, a line fact", "zlib", "schema", "projects/zlib/checksum_fuzzer/lines/plain.tsv",
        "line 1: not '# oss-fuzz-theorems/lines/1 sha256=<sha256>'"),
    row("check_trap_checks", "zlib", "schema", "projects/zlib/checksum_fuzzer/harness.yaml",
        'checks[0]: live: code needs a trap macro in its source copy (docs/facts.md, "A check"): the range calls no '
        "macro defined once as do { if (!(c)) __builtin_trap(); } while (0)"),
    row("check_common_marker", "zlib", "proofs", AD_MARKER, "and no Rocq file of proofs/zlib/api-driver requires"),
    row("check_deviation", "json", "schema", JSON_HARNESS, "deviation: the build record cannot be read"),
    row("check_instances", "json", "schema", JSON_HARNESS, "statements.plain_halts.instance.file: "),
    row("check_whole_program_private", "toy", "whole-program-private", helpers.PROGRAM_HARNESS,
        "does not say `release: private`", tree="program"),
    row("check_top_lemmas", "toy", "top-lemmas", "proofs/toy/prog/lib",
        "lists its top lemmas, which `oft check --parts lemmas` compiles and audits", tree="program-library"),
    row("check_dependencies", "toy", "dependencies", "proofs/toy/prog/lib/dependencies.yaml",
        "names 'docs', which is no dependency a proof may read", tree="program-dependencies"),
    row("check_disclosure", "json", "withheld", JSON_HARNESS, "builds.asan is withheld but shows"),
    row("check_enrolled", "zlib", "schema", "projects/zlib/project.yaml",
        "names no primary_contact, so remove `enrolled`"),
    row("check_model_field", CROSS, "model-field", "projects/json/project.yaml",
        "semantics.name is 'rocq-linux-process-semantics-core' and release.yaml's is 'linux-process-semantics'"),
    row("check_private_harnesses", CROSS, "schema", "projects/json/project.yaml",
        "private_harnesses names 'checksum_fuzzer', which is also a harness of zlib"),
    row("check_dependency_modules", CROSS, "dependencies", helpers.PROGRAM_MODEL + "/Out.v",
        "'Extraction' is not allowed in a module of the dependency dev/gateway-model", tree="program-dependencies"),
    row("check_port_none", CROSS, "schema", "projects/json/project.yaml", "build.oss_verify.repository is none"),
    row("check_free_text", "imagemagick", "free-text", "projects/imagemagick", "reason_args.text is not used"),
    row("check_fork_build", CROSS, "release", "release.yaml", "and rocq.version is 9.2.0: one is a copy of the other",
        tree="fork-build"),
    row("load_third_party", CROSS, "licence", lint.THIRD_PARTY, "missing key 'spdx'"),
    row("check_notice", CROSS, "licence", lint.NOTICE, "publishes a classifier or an original"),
    row("check_placeholders, release.yaml", CROSS, "schema", "release.yaml", "checker is a placeholder digest"),
    row("check_placeholders, project.yaml", "zlib", "schema", "projects/zlib/project.yaml", "is a placeholder digest"),
    row("check_project_pages", "json", "paths", "projects/json", "no README.md"),
    row("check_records, per record", "json", "records", JSON_RECORD, "unfinished values"),
    row("check_records, the static-asan majority", CROSS, "records", JSON_RECORD,
        "every build record names the one static-asan commit"),
    row("check_records_every_lint, R2", "zlib", "records", AD_RECORD,
        "binary_asset is not projects/zlib/project.yaml's assets.bin"),
    row("check_records_every_lint, R1", "zlib", "records", CF_RECORD,
        "no patches entry of projects/zlib/project.yaml has its bytes"),
    row("check_model", CROSS, "model", "toolchain/checker.Dockerfile", "LPS_TREE_SHA256 is "),
    row("check_pins", CROSS, "pins", "release.yaml", "is on no branch or tag"),
    row("check_changes", CROSS, "paths", "tools/oft/README.md", "outside the proofs and counterexamples folders",
        tree="changed"),
    row("changed_unread", CROSS, "paths", ZLIB_LIB + "Clean.v", "this sparse checkout leaves it out", tree="sparse"),
    row("check_held", CROSS, "held", HELD_WORKFLOW, "names json/fuzzer-parse_bjdata, a fuzz target of held project "
        "json", tree="held"),
    row("check_build_files", CROSS, "build-files", "BUCK", "names buck2/internal/ci, read as a path, which the cut "
        "removes", tree="build-files"),
    row("check_model_import", CROSS, "model-import", JSON_LIB + "Witness.v", "requires theories/Premises.v"),
    row("check_sources", CROSS, "sources", AD_RECORD, "json/fuzzer-parse_bjdata"),
    row("check_provenance_paths", CROSS, "provenance-path", JSON_LIB + "Copied.v", "NoSuch.v"),
    row("per-file text rules of a project's file: private-data", "json", "private-data", JSON_LIB + "Mail.v",
        "an e-mail address"),
    row("per-file text rules of a project's file: links", "zlib", "links", ZLIB_LIB + "Link.v",
        "a link that is not on the allowlist"),
    row("per-file text rules of a project's file: proofs", "zlib", "proofs", ZLIB_LIB + "Cheat.v",
        "'Admitted' is not allowed"),
    row("per-file text rules of a project's file: licence", "json", "licence", JSON_LIB + "Gpl.v",
        "is neither licence"),
    row("per-file text rules of a project's file: contract-literals", "zlib", "contract-literals", CONTRACT,
        "is inside .text of plain"),
    row("per-file text rules of a project's file: read-from", "zlib", "read-from", ZLIB_LIB + "A/Bogus.v",
        "which is no build of zlib/checksum_fuzzer"),
    row("scan_file: cluster-word", "zlib", "cluster-word", CLUSTER_NOTE, "the old name of the build cluster"),
    row("per-file text rules of a file outside projects/", CROSS, "private-data", "docs/x.md", "an e-mail address"),
    row("per-file text rules of the stream's tools (internal_only)", CROSS, "private-data", "dev/stream/x.md",
        "an access token"),
    row("scan_internal_secrets", CROSS, "private-data", "tools/enroll/creds.txt", "an access token"),
    row("the canary", CROSS, "private-data", ROOT, "no text files: nothing examined", tree="canary"),
    row("apply_exceptions, an entry of a project", "zlib", "paths", lint.EXCEPTIONS,
        "private-data projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c that is not used"),
    row("apply_exceptions, an entry of a file outside projects/", CROSS, "paths", lint.EXCEPTIONS,
        "private-data docs/x.md that is not used"),
    row("apply_exceptions, an entry of a project that is not a subject", CROSS, "paths", lint.EXCEPTIONS,
        "private-data projects/gone/x.md that is not used"),
    row("apply_pending, a pending licence finding", "zlib", "licence", AD_LIB + "Gpl.v", "is neither licence",
        side="pending"),
    # the two rules of an entry that read the date are the cross-project part's, for every project's entries (R3)
    row("apply_pending, an entry past its due date that the change does not touch", CROSS, "paths", lint.EXCEPTIONS,
        "unit zlib/checksum_fuzzer: its licence series pending was due 2020-01-01", tree="changed", side="expired"),
    row("apply_pending, an entry past its due date, with no change to judge", CROSS, "paths", lint.EXCEPTIONS,
        "unit zlib/api-driver: its licence series pending was due %s" % TODAY.isoformat(), tree="late"),
    row("apply_pending, an entry of series #N past its due date whose unit has no licence finding", CROSS, "paths",
        lint.EXCEPTIONS, "unit zlib/checksum_fuzzer has no licence finding: its licence series #539", tree="late"),
    row("apply_pending, an entry of series pending whose unit has no licence finding", "zlib", "paths",
        lint.EXCEPTIONS, "unit zlib/checksum_fuzzer has no licence finding: its licence series pending"),
    row("apply_pending, a malformed entry", CROSS, "paths", lint.EXCEPTIONS,
        "an exception for licence-pending None must have exactly unit"),
    row("apply_pending, an entry of a removed project", CROSS, "paths", lint.EXCEPTIONS,
        "unit gone/fuzz_gone: its licence series pending was due 2020-01-01"),
    row("split_donors", "zlib", lint.READ_FROM_DONOR, ZLIB_LIB + "A/Moved.v", "which is another fuzz target's binary",
        side="donors"),
]


def scratch(test, prefix="oft-split-"):
    """A new directory that the test removes when it ends."""
    d = tempfile.TemporaryDirectory(prefix=prefix)
    test.addCleanup(d.cleanup)
    return d.name


def text(f, root):
    """A finding as str() gives it, with the tree's root written ROOT."""
    return str(f).replace(root, ROOT)


def counter(lists, root):
    """Counter of (list, text) over the four lists of a run or of a part."""
    return collections.Counter((k, text(f, root)) for k in LISTS for f in lists.get(k, ()))


def union(parts, root):
    total = collections.Counter()
    for part in parts.values():
        total.update(counter(part, root))
    return total


def lint_run(root, **kw):
    """lint.run over root with kw, its side lists given and its parts asked for: ({list: [Finding]}, with the returned
    list as "findings"; the parts the run filled)."""
    side, parts = {k: [] for k in LISTS[1:]}, {}
    with contextlib.redirect_stderr(io.StringIO()):
        found = lint.run(root, parts=parts, **side, **kw)
    return dict(side, findings=found), parts


def write_inputs(root, out, **flags):
    """lint.write_inputs of the tree at root into out, with the flags whose values the per-project mode takes from its
    input file (plan D6); the paths it wrote."""
    with contextlib.redirect_stderr(io.StringIO()):
        return lint.write_inputs(root, out, jobs=1, **{k: v for k, v in flags.items() if k in INPUT_FLAGS})


def project_run(root, projects, inputs, **flags):
    return lint_run(root, projects=list(projects), inputs=inputs,
                    **{k: v for k, v in flags.items() if k in PROJECT_FLAGS})


def run_modes(test, root, inputs=None, **flags):
    """{mode: (run, parts)}: the whole run ("whole"), the cross-project mode (CROSS) and the per-project mode of each
    subject of the tree at root (by its name), each with flags; the per-project runs read the input files that
    write_inputs writes with the same flags, into inputs (a new directory by default)."""
    inputs = scratch(test) if inputs is None else inputs
    write_inputs(root, inputs, **flags)
    ran = {"whole": lint_run(root, **flags), CROSS: lint_run(root, cross=True, **flags)}
    for p in lint.subjects(lint.walk(root)):
        ran[p] = project_run(root, [p], inputs, **flags)
    return ran


def part_key(mode):
    """The key of a mode's part in parts: None for the cross-project part, else the subject."""
    return None if mode == CROSS else mode


def assert_modes_equal_the_whole_run(test, ran, root):
    """Each run is the union of its parts, and holds only its own; each mode's part is that part of the whole run;
    and the parts of the modes, together, are the whole run, as Counter of str() over the four lists."""
    whole, whole_parts = ran["whole"]
    test.assertEqual(union(whole_parts, root), counter(whole, root), "the whole run is not the union of its parts")
    modes = collections.Counter()
    for mode, (run, parts) in ran.items():
        if mode == "whole":
            continue
        key = part_key(mode)
        test.assertLessEqual(set(parts), {key}, "the %s mode filled parts other than its own" % mode)
        test.assertEqual(union(parts, root), counter(run, root), "the %s mode is not the union of its parts" % mode)
        test.assertEqual(counter(parts.get(key, {}), root), counter(whole_parts.get(key, {}), root),
                         "the %s mode is not its part of the whole run" % mode)
        modes.update(union(parts, root))
    test.assertEqual(modes, counter(whole, root), "the parts of the modes are not the whole run")


def matches(r, f, root):
    where = root if r.where == ROOT else r.where
    return f.rule == r.rule and (f.where == where or f.where.startswith(where + ":")) and r.phrase in f.msg


def copy_files(root, rels, dest):
    """Copy the files rels of the tree at root into dest, links as links, and return dest."""
    for rel in rels:
        src, to = os.path.join(root, rel), os.path.join(dest, rel)
        os.makedirs(os.path.dirname(to), exist_ok=True)
        if os.path.islink(src):
            os.symlink(os.readlink(src), to)
        else:
            shutil.copy2(src, to)
    return dest


def file_bytes(d):
    """{file name: bytes} of the files in d."""
    out = {}
    for name in sorted(os.listdir(d)):
        with open(os.path.join(d, name), "rb") as f:
            out[name] = f.read()
    return out


def canonical(data):
    """The canonical form of the input file and the report."""
    return json.dumps(data, sort_keys=True, indent=1, ensure_ascii=False) + "\n"


def load_json(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def put_json(path, data):
    with open(path, "w", encoding="utf-8") as f:
        f.write(canonical(data))


def commit_base_and_head(test, t, change):
    """Commit t as the base, apply change, commit it as the head: (the base commit, the changed paths, a git checkout
    of the base commit outside t, which pr.yml's lint takes as its findings ledger's base and its pending base)."""
    base = git_repo(t.root)
    change(t)
    git_commit(t.root, "the change")
    changed = git(t.root, "diff", "--name-only", base, "HEAD").splitlines()
    checkout = os.path.join(scratch(test), "base")
    git(t.root, "worktree", "add", "-q", "--detach", checkout, base)
    test.addCleanup(git, t.root, "worktree", "remove", "--force", checkout)
    return base, changed, checkout


def head_change(t):
    """A release pull request's change: a proof file, a fact and a doc."""
    t.write(ZLIB_LIB + "Link.v", "(* see https://example.org/other *)\nDefinition x := 1.\n")
    edit(t, "projects/json/project.yaml", lambda y: y.update(homepage="https://json.nlohmann.me/"))
    t.write("docs/x.md", "write to %s, or to the list\n" % MAIL)


def pr_yml_flags(base, changed, checkout):
    """The flags that public pr.yml's lint step passes for a release pull request (but --skeleton)."""
    return dict(changed=changed, pr_kind="release", base=checkout, pending_base=checkout, changed_only=base,
                today=TODAY)


# check_enrolled's finding of the project foo that stray_project makes
STRAY_ENROLLED = "schema projects/foo/project.yaml: enrolled is False"


def stray_project(t, folder):
    """Copy zlib's project folder to folder of t, with `enrolled: false` in its project.yaml: check_enrolled, a
    per-project step, refuses that field of the project that facts.load loads from the copy."""
    shutil.copytree(t.path("projects/zlib"), t.path(folder), symlinks=True)
    edit(t, folder + "/project.yaml", lambda y: y.update(enrolled=False))


class StepInventory(unittest.TestCase):
    """Each step of lint._run gives the finding that its plant gives exactly once in the whole run, in the part of its
    mode: the planted project's part for a step of the per-project mode, the cross-project part for any other.  And on
    every tree of the inventory the parts of the modes are the whole run."""

    def test_every_step_gives_its_finding_once_in_its_mode(self):
        for name, plant in TREES.items():
            t = Tree()
            self.addCleanup(t.close)
            flags = plant(t)
            ran = run_modes(self, t.root, **flags)
            with self.subTest(tree=name, what="the parts of the modes are the whole run"):
                assert_modes_equal_the_whole_run(self, ran, t.root)
            whole, whole_parts = ran["whole"]
            for r in (r for r in INVENTORY if r.tree == name):
                with self.subTest(step=r.step):
                    self.assertEqual(len([f for f in whole[r.side] if matches(r, f, t.root)]), 1,
                                     [text(f, t.root) for f in whole[r.side]])
                    holding = [k for k, part in whole_parts.items()
                               if any(matches(r, f, t.root) for f in part.get(r.side, ()))]
                    self.assertEqual(holding, [part_key(r.mode)], "the part of the whole run that holds it")
                    _, parts = ran[r.mode]
                    self.assertEqual(len([f for f in parts.get(part_key(r.mode), {}).get(r.side, ())
                                          if matches(r, f, t.root)]), 1, "the %s mode does not give it" % r.mode)

    def test_every_rule_of_the_docstring_has_a_row(self):
        """Each rule that the table of lint.py's module docstring names has a row of INVENTORY, and each tree of TREES
        plants a row."""
        table = lint.__doc__.split("\n\n")[1]
        rules = re.findall(r"^ {4}([a-z][a-z-]*)", table, re.M)
        self.assertGreaterEqual(len(rules), 13, table)
        self.assertEqual(sorted(set(rules) - {r.rule for r in INVENTORY}), [])
        self.assertEqual(sorted(set(TREES) - {r.tree for r in INVENTORY}), [])

    def test_a_per_project_step_s_finding_of_no_part_of_the_run_is_an_error(self):
        """A finding of a per-project step goes to the part that its file or folder names (lint._step_project), or to
        the cross part for a project that the steps judge and that is no subject.  One that names no part of the run
        would go to one part in the whole run and to another in a mode, so the run stops with an error that names it
        and the finding: in zlib's per-project mode, a file of json and a file of no project; in the whole run, a file
        of a project that is no subject and that no per-project step judges."""
        t = Tree()
        self.addCleanup(t.close)
        inputs = scratch(self)
        write_inputs(t.root, inputs)
        zlib = dict(projects=["zlib"], inputs=inputs)
        for mode, kw, where, part in (("zlib", zlib, "projects/json/project.yaml", "project json"),
                                      ("zlib", zlib, "docs/x.md:3", "no project"),
                                      ("whole", dict(today=TODAY), "projects/gone/x.md:3", "project gone")):
            with self.subTest(mode=mode, where=where):
                f = lint.Finding("schema", where, "a stand-in finding of check_enrolled")
                with mock.patch.object(lint, "check_enrolled", return_value=[f]):
                    with self.assertRaises(RuntimeError) as raised:
                        lint_run(t.root, **kw)
                msg = str(raised.exception)
                self.assertIn(part, msg)
                self.assertIn(str(f), msg)


class ModesEqualTheWholeRun(unittest.TestCase):
    """The per-project mode for every subject, with the cross-project mode, gives the findings of the whole run, each
    one time (c-lint-split rows 1, 2, 3 and 9), on a tree with the plants of the inventory's main tree, and on trees
    with a project folder that walk does not list."""

    @classmethod
    def setUpClass(cls):
        cls.t = Tree()
        cls.addClassCleanup(cls.t.close)
        plant_main(cls.t)
        cls.paths = lint.walk(cls.t.root)

    def test_with_release(self):
        ran = run_modes(self, self.t.root, release=True, public=Public(refs=(), cut=OTHER_CUT), today=TODAY)
        self.assertGreaterEqual(len([m for m in ran if m not in ("whole", CROSS)]), 2)
        assert_modes_equal_the_whole_run(self, ran, self.t.root)
        self.assertLessEqual({"records", "model", "pins"}, {f.rule for f in ran["whole"][0]["findings"]})

    def test_without_release(self):
        ran = run_modes(self, self.t.root, today=TODAY)
        assert_modes_equal_the_whole_run(self, ran, self.t.root)
        self.assertFalse([str(f) for f in ran["whole"][0]["findings"] if f.rule in ("model", "pins")])

    def test_each_per_project_run_gives_only_the_projects_it_names(self):
        inputs = scratch(self)
        write_inputs(self.t.root, inputs)
        _, whole_parts = lint_run(self.t.root, today=TODAY)
        for named in (["zlib"], ["json"], ["zlib", "json"]):
            with self.subTest(projects=named):
                run, parts = project_run(self.t.root, named, inputs)
                self.assertLessEqual(set(parts), set(named))
                self.assertEqual(union(parts, self.t.root), counter(run, self.t.root))
                for p in named:
                    self.assertTrue(whole_parts[p]["findings"], p)
                    self.assertEqual(counter(parts.get(p, {}), self.t.root),
                                     counter(whole_parts[p], self.t.root), p)

    def test_a_copy_gives_the_same_findings(self):
        """A plain copy (no .git) of the files that mode_files lists, with the input files beside it and not in it,
        with release and without, so that the release-only steps of the per-project mode are confined too."""
        inputs = scratch(self)
        write_inputs(self.t.root, inputs)
        for p in [None] + lint.subjects(self.paths):
            copy = copy_files(self.t.root, lint.mode_files(self.paths, p), scratch(self))
            for release in (False, True):
                flags = dict(release=True, public=Public(refs=(), cut=OTHER_CUT)) if release else {}
                with self.subTest(release=release, mode=p or CROSS):
                    if p is None:
                        on_tree, on_copy = (lint_run(r, cross=True, today=TODAY, **flags) for r in (self.t.root, copy))
                    else:
                        on_tree, on_copy = (project_run(r, [p], inputs, **flags) for r in (self.t.root, copy))
                    self.assertEqual(union(on_copy[1], copy), union(on_tree[1], self.t.root))
                    self.assertEqual(counter(on_copy[0], copy), counter(on_tree[0], self.t.root))

    def test_a_copy_gives_the_same_findings_with_public_pr_yml_flags(self):
        """Each subject's per-project mode on a plain copy of its files, its input file written with the flags; and
        the cross-project mode, whose files are every file, on a git clone of the committed tree, since
        --changed-only reads git."""
        t = Tree()
        self.addCleanup(t.close)
        plant_main(t)
        base, changed, checkout = commit_base_and_head(self, t, head_change)
        flags = pr_yml_flags(base, changed, checkout)
        inputs = scratch(self)
        write_inputs(t.root, inputs, **flags)
        paths = lint.walk(t.root)
        for p in lint.subjects(paths):
            with self.subTest(mode=p):
                copy = copy_files(t.root, lint.mode_files(paths, p), scratch(self))
                on_tree, on_copy = (project_run(r, [p], inputs) for r in (t.root, copy))
                self.assertEqual(union(on_copy[1], copy), union(on_tree[1], t.root))
        with self.subTest(mode=CROSS):
            clone = os.path.join(scratch(self), "clone")
            git(t.root, "clone", "-q", t.root, clone)
            on_tree, on_clone = (lint_run(r, cross=True, **flags) for r in (t.root, clone))
            self.assertEqual(union(on_clone[1], clone), union(on_tree[1], t.root))
            self.assertTrue(on_tree[1][None]["findings"])

    # the child of test_the_per_project_mode_opens_only_its_files: each run of argv[1], (root, project, inputs), under
    # an audit hook, and the open, os.listdir and os.scandir events of each under its root, into the file argv[2]
    AUDIT = ("import json, os, sys\n"
             "from oft import lint\n"
             "events = []\n"
             "def hook(event, args):\n"
             "    if event in ('open', 'os.listdir', 'os.scandir') and args and isinstance(args[0], (str, bytes)):\n"
             "        events.append((event, os.path.abspath(os.fsdecode(args[0]))))\n"
             "runs, out = json.loads(sys.argv[1]), []\n"
             "sys.addaudithook(hook)\n"
             "for root, project, inputs in runs:\n"
             "    del events[:]\n"
             "    lint.run(root, projects=[project], inputs=inputs, release=True, jobs=1)\n"
             "    out.append([e for e in events if e[1] == root or e[1].startswith(root + os.sep)])\n"
             "with open(sys.argv[2], 'w') as f:\n"
             "    json.dump(out, f)\n")

    def test_the_per_project_mode_opens_only_its_files(self):
        """In a process of its own, since an audit hook cannot be taken off: on a copy of the files that mode_files
        lists, each file that the per-project mode, with release, opens (or tries to open: the event comes first) is
        one of them, and each directory it lists (or opens) holds one of them."""
        inputs = scratch(self)
        write_inputs(self.t.root, inputs)
        runs = []
        for p in lint.subjects(self.paths):
            files = lint.mode_files(self.paths, p)
            runs.append((copy_files(self.t.root, files, os.path.realpath(scratch(self))), p, files))
        tools = os.path.dirname(os.path.dirname(os.path.abspath(lint.__file__)))
        seen = os.path.join(scratch(self), "events.json")
        r = subprocess.run([sys.executable, "-B", "-c", self.AUDIT, json.dumps([(c, p, inputs) for c, p, _ in runs]),
                            seen], capture_output=True, text=True,
                           env=helpers.child_environment(helpers.NO_HOME, PYTHONPATH=tools))
        self.assertEqual(r.returncode, 0, r.stderr)
        for (copy, p, files), events in zip(runs, load_json(seen)):
            with self.subTest(project=p):
                listed = {os.path.join(copy, rel) for rel in files}
                self.assertTrue([path for event, path in events if path in listed], "it opened none of its files")
                for event, path in events:
                    if event == "open" and not os.path.isdir(path):
                        self.assertIn(path, listed, "opened a file that mode_files does not list")
                    else:
                        self.assertTrue(any(f.startswith(path.rstrip(os.sep) + os.sep) for f in listed),
                                        "%s %s: a directory that holds no file of mode_files" % (event, path))

    def test_with_public_pr_yml_flags(self):
        """--changed, --pr-kind release, --base, --pending-base and --changed-only on a committed tree; and --skeleton
        on a small tree of its own that has no release.yaml."""
        t = Tree()
        self.addCleanup(t.close)
        plant_main(t)
        base, changed, checkout = commit_base_and_head(self, t, head_change)
        ran = run_modes(self, t.root, **pr_yml_flags(base, changed, checkout))
        assert_modes_equal_the_whole_run(self, ran, t.root)
        self.assertTrue(ran["whole"][0]["findings"])
        with self.subTest(skeleton=True):
            root = scratch(self)
            for rel, body in (("tools/oft/README.md", "# oft\n"), ("docs/x.md", "write to %s\n" % MAIL),
                              ("projects/zlib/stray.md", "a stray file\n")):
                os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
                with open(os.path.join(root, rel), "w") as f:
                    f.write(body)
            ran = run_modes(self, root, skeleton=True, changed=["docs/x.md"], pr_kind="release", today=TODAY)
            self.assertIn("zlib", ran)
            assert_modes_equal_the_whole_run(self, ran, root)

    # A project folder that walk does not list, so that its project is no subject, and from which facts.load loads a
    # project or a build record, which the per-project steps of the whole run judge: those steps' findings of it are
    # the cross part's, in the whole run and in the cross-project mode (the review of pull request 3294: they raised
    # RuntimeError, "no part of this run")

    def assert_the_cross_part_holds(self, t, starts):
        """On t, with release and without: the modes are the whole run, foo and bar are no subjects, and each of
        starts begins the text of one finding of the whole run, which is in its cross part, and of the cross-project
        mode."""
        for release in (False, True):
            flags = dict(release=True, public=Public(refs=(), cut=OTHER_CUT)) if release else {}
            with self.subTest(release=release):
                ran = run_modes(self, t.root, today=TODAY, **flags)
                self.assertFalse({"foo", "bar"} & set(ran), "a per-project mode of a project folder walk does not list")
                assert_modes_equal_the_whole_run(self, ran, t.root)
                whole, whole_parts = ran["whole"]
                for start in starts:
                    for what, run in (("the whole run", whole), ("its cross part", whole_parts[None]),
                                      ("the cross-project mode", ran[CROSS][1][None])):
                        held = [text(f, t.root) for f in run["findings"]]
                        self.assertEqual(len([s for s in held if s.startswith(start)]), 1, (what, start, held))

    def test_a_project_folder_that_is_a_symbolic_link(self):
        """projects/foo, a symbolic link to a copy of zlib's folder elsewhere in the tree: walk lists the link, a path
        of no project, which check_paths names.  facts.load reads no project.yaml through the link, since it reads a
        project.yaml as a file of the tree, with no symbolic link on its path (facts.read_tree_file): it loads no
        project foo, so check_enrolled has no field of it to refuse, and the schema rule names the refusal."""
        t = Tree()
        self.addCleanup(t.close)
        stray_project(t, "elsewhere/foo")
        os.symlink("../elsewhere/foo", t.path("projects/foo"))
        self.assert_the_cross_part_holds(t, ["paths projects/foo: ",
                                             "schema projects/foo/project.yaml: a symbolic link on its path"])

    def test_a_project_folder_that_git_leaves_out(self):
        """projects/foo, a copy of zlib's folder that a git checkout does not track and that its .git/info/exclude
        names: walk lists none of its files."""
        t = Tree()
        self.addCleanup(t.close)
        git_repo(t.root)
        stray_project(t, "projects/foo")
        t.write(".git/info/exclude", "/projects/foo/\n", mode="a")
        self.assertFalse([rel for rel in lint.walk(t.root) if rel.startswith("projects/foo")])
        self.assert_the_cross_part_holds(t, [STRAY_ENROLLED])

    def test_a_linked_folder_of_a_build_record_and_no_project_yaml(self):
        """projects/bar, a symbolic link to a folder that holds a fuzz target's build record and no project.yaml:
        facts.load loads no project bar, and the records steps judge the record of every fuzz target (record_units)."""
        t = Tree()
        self.addCleanup(t.close)
        shutil.copytree(helpers.RECORD, t.path("elsewhere/bar/checksum_fuzzer/proofs/provenance"))
        os.symlink("../elsewhere/bar", t.path("projects/bar"))
        record = "projects/bar/checksum_fuzzer/proofs/provenance/PROVENANCE.yaml"
        self.assert_the_cross_part_holds(t, ["paths projects/bar: ",
                                             "records %s: binary_asset is not projects/bar/project.yaml's" % record])


class ProjectInputs(unittest.TestCase):
    """The per-project input file (lint.write_inputs, plan D5 and "Interfaces"): it holds what the project's steps read
    of the whole tree and of the flags, and no date, and a change in another project leaves it as it is (c-lint-split
    row 8)."""

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)

    def inputs(self):
        d = scratch(self)
        write_inputs(self.t.root, d)
        return file_bytes(d)

    def test_a_url_change_in_another_project_leaves_the_input_the_same(self):
        before = self.inputs()
        edit(self.t, "projects/json/project.yaml", lambda y: y.update(homepage="https://json.nlohmann.me/"))
        after = self.inputs()
        self.assertEqual(after["zlib.json"], before["zlib.json"])
        self.assertNotEqual(after["json.json"], before["json.json"])   # the control: json's own links moved

    def test_a_link_that_only_another_projects_url_admits_is_judged_alike(self):
        """A link of a json file that only a URL of zlib's facts admits, written plain, with character references and
        in Markdown; and beside them a link that no fact admits, which both runs refuse."""
        rel = "projects/json/fuzzer-parse_bjdata/README.md"
        manual = "https://www.zlib.net/manual.html"
        self.t.write(rel, self.t.read(rel) + "\nThe manual: %s, %s and [the manual](%s).\nElsewhere: %s.\n"
                     % (manual, manual.replace(":", "&#58;").replace("/", "&#x2F;"), manual,
                        "https://elsewhere.example/page"))
        d = scratch(self)
        write_inputs(self.t.root, d)
        known = load_json(os.path.join(d, "json.json"))["fact_urls"]
        self.assertIn("https://www.zlib.net", known)
        self.assertNotIn("https://github.com/madler/zlib", known)   # a URL of zlib that no json file links
        whole, parts = lint_run(self.t.root, today=TODAY)
        alone, _ = project_run(self.t.root, ["json"], d)

        def links(run):
            return sorted(str(f) for f in run["findings"] if f.rule == "links" and f.where.startswith(rel))
        self.assertEqual(links(alone), links(parts["json"]))
        self.assertEqual(links(alone), links(whole))
        self.assertTrue(links(alone))
        self.assertFalse([f for f in links(alone) if "zlib.net" in f], links(alone))

    def test_a_donor_line_that_names_another_projects_build_is_judged_alike(self):
        donor_file(self.t)
        d = scratch(self)
        write_inputs(self.t.root, d)
        self.assertLessEqual({"fuzzer-parse_bjdata.asan", "checksum_fuzzer.asan"},
                             set(load_json(os.path.join(d, "zlib.json"))["donor_names"]))
        self.assertEqual(load_json(os.path.join(d, "json.json"))["donor_names"], [])
        whole, parts = lint_run(self.t.root, today=TODAY)
        alone, _ = project_run(self.t.root, ["zlib"], d)
        self.assertEqual(len(whole["donors"]), 1, [str(f) for f in whole["donors"]])
        self.assertEqual([str(f) for f in alone["donors"]], [str(f) for f in parts["zlib"]["donors"]])
        self.assertEqual([str(f) for f in alone["donors"]], [str(f) for f in whole["donors"]])

    def test_an_enrolment_change_of_release_yaml_leaves_every_input_the_same(self):
        before = self.inputs()

        def enrol(r):
            r["counts"].update(harnesses=r["counts"]["harnesses"] + 1, binaries=r["counts"]["binaries"] + 4)
            r["image_libraries"] = {"libgmp.a": {"library": "GMP", "licence": "LGPL-3.0-or-later", "copyleft": True,
                                                 "in_sysroot_src": False}}
        edit(self.t, "release.yaml", enrol)
        self.assertIsNotNone(facts.load(self.t.root).release)
        self.assertEqual(self.inputs(), before)
        # the control: a value that a per-project step reads moves every input file
        edit(self.t, "release.yaml", lambda r: r["images"]["builder"].append(
            "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain-rust@sha256:" + "6" * 64))
        after = self.inputs()
        self.assertEqual(sorted(after), sorted(before))
        self.assertFalse([name for name in after if after[name] == before[name]])

    def test_the_per_project_steps_read_only_the_release_values_of_the_input(self):
        """The values of release.yaml that the input file leaves out (all but RELEASE_KEYS, and of images all but
        builder) change, and no subject's part of the whole run moves: only the cross-project part reads them.  So the
        whole run's per-project steps give what they give from the input file's values alone, on a tree whose plants
        read release.yaml (the records of a release, the source bundles).  The control: namespace, a value of the
        input file, moves json's part (scan_namespace finds the default namespace in its files)."""
        plant_main(self.t)
        flags = dict(release=True, public=Public(refs=(), cut=OTHER_CUT), today=TODAY)
        _, before = lint_run(self.t.root, **flags)

        def others(r):
            r["counts"].update(projects=r["counts"]["projects"] + 1)
            r["image_libraries"] = {"libgmp.a": {"library": "GMP", "licence": "LGPL-3.0-or-later", "copyleft": True,
                                                 "in_sysroot_src": False}}
            r["semantics"].update(commit="2b" * 20)
            r["oss_fuzz"].update(commit="3c" * 20)
            r["images"].update(runner=r["images"]["runner"].split("@")[0] + "@sha256:" + "9" * 64)
            r["rocq"].update(version="9.2.1")
            r.update(release="2026.11.1", date="2026-11-03")
        edit(self.t, "release.yaml", others)
        self.assertIsNotNone(facts.load(self.t.root).release)
        _, after = lint_run(self.t.root, **flags)
        self.assertNotEqual(counter(after.get(None, {}), self.t.root), counter(before.get(None, {}), self.t.root))
        for p in sorted(k for k in set(before) | set(after) if k is not None):
            with self.subTest(project=p):
                self.assertEqual(counter(after.get(p, {}), self.t.root), counter(before.get(p, {}), self.t.root))
        edit(self.t, "release.yaml", lambda r: r.update(namespace="OssVerify"))
        _, renamed = lint_run(self.t.root, **flags)
        self.assertNotEqual(counter(renamed["json"], self.t.root), counter(after["json"], self.t.root))

    def test_a_mixed_layout_tree_gives_the_whole_trees_patch_paths(self):
        """zlib's patch in the per-project layout, json's counterexample in the old one: the whole tree's facts layout
        is old, so zlib's patches entry names patches/zlib/, and the file in projects/zlib/patches/ is no entry's.  A
        copy of zlib's files alone would read the new layout, and its input file gives it the old one."""
        rel = "projects/zlib/patches/example-patch.patch"
        os.makedirs(os.path.dirname(self.t.path(rel)))
        os.rename(self.t.path("patches/zlib/example-patch.patch"), self.t.path(rel))
        self.assertEqual(facts.load(self.t.root).layout, "old")
        d = scratch(self)
        write_inputs(self.t.root, d)
        self.assertEqual(load_json(os.path.join(d, "zlib.json"))["layout"], "old")
        paths = lint.walk(self.t.root)
        copy = copy_files(self.t.root, lint.mode_files(paths, "zlib"), scratch(self))
        _, whole_parts = lint_run(self.t.root, today=TODAY)
        alone, parts = project_run(copy, ["zlib"], d)
        self.assertIn("paths %s: no patches entry of zlib names it" % rel, [str(f) for f in alone["findings"]])
        self.assertEqual(counter(parts["zlib"], copy), counter(whole_parts["zlib"], self.t.root))

    def test_an_entry_past_its_due_date_leaves_the_input(self):
        """No input file reads the clock (R3; c-lint-split row 13 on a larger tree, DueDates): written on an entry's
        due date and on the day after, with no path changed, every input file is byte-equal.  The clock is
        lint.utc_today, so a write that read it would see each date.  The control: the entry is in zlib's file."""
        entry = pending_entry("zlib/checksum_fuzzer", due=TODAY.isoformat())
        put_exceptions(self.t, [entry])
        written = []
        for day in (TODAY, LATER):
            with mock.patch.object(lint, "utc_today", return_value=day):
                written.append(self.inputs())
        on_the_day, after = written
        self.assertEqual(after, on_the_day)
        self.assertEqual(json.loads(after["zlib.json"])["exceptions"], [entry])

    def test_the_bytes_are_stable(self):
        """Two writes of one tree give the same bytes, one file <subject>.json for each subject, in the canonical form
        of "Interfaces"."""
        a, b = scratch(self), scratch(self)
        written = write_inputs(self.t.root, a)
        write_inputs(self.t.root, b)
        subjects = lint.subjects(lint.walk(self.t.root))
        self.assertEqual(sorted(written), [os.path.join(a, p + ".json") for p in subjects])
        self.assertEqual(file_bytes(a), file_bytes(b))
        for p in subjects:
            with self.subTest(project=p):
                raw = file_bytes(a)[p + ".json"].decode("utf-8")
                data = json.loads(raw)
                self.assertEqual(raw, canonical(data))
                self.assertEqual((data["format"], data["project"], data["layout"]), (INPUT_FORMAT, p, "old"))
                self.assertLessEqual(set(data["release"]), RELEASE_KEYS)
                self.assertEqual(set(data["release"]["images"]), {"builder"})
                self.assertEqual((data["changed"], data["changed_only"]), (None, None))

    def test_write_inputs_carries_the_internal_tree(self):
        """A per-project run reads a copy of its project's files, which holds no tools/publish/, so whether the tree it
        judges is the internal one (it has lint.PUBLISH_DIR, where cluster-word reads) is in each input file,
        internal_tree: false for the fixture, true once it has tools/publish/, and a run on the copy reads it from
        there.  An input file without the key, as a lint before it wrote one, is refused."""
        self.t.write(CLUSTER_NOTE, self.t.read(CLUSTER_NOTE) + "\nIts proofs were checked on the build %s.\n" % WORD)
        copy = copy_files(self.t.root, lint.mode_files(lint.walk(self.t.root), "zlib"), scratch(self))
        ran = {}
        for internal in (False, True):
            if internal:
                os.makedirs(self.t.path(lint.PUBLISH_DIR))
            d = ran[internal] = scratch(self)
            write_inputs(self.t.root, d)
            with self.subTest(internal_tree=internal):
                self.assertEqual({json.loads(raw)["internal_tree"] for raw in file_bytes(d).values()}, {internal})
                run, _ = project_run(copy, ["zlib"], d)
                self.assertEqual([f.where for f in run["findings"] if f.rule == "cluster-word"],
                                 ["%s:%d" % (CLUSTER_NOTE, self.t.read(CLUSTER_NOTE).count("\n"))] * internal)
        self.assertFalse(os.path.exists(os.path.join(copy, lint.PUBLISH_DIR)))
        zlib = load_json(os.path.join(ran[True], "zlib.json"))
        del zlib["internal_tree"]
        put_json(os.path.join(ran[True], "zlib.json"), zlib)
        with self.assertRaises(lint.Refused) as refused:
            project_run(copy, ["zlib"], ran[True])
        self.assertIn("internal_tree", str(refused.exception))

    def test_a_project_named_alone_gets_the_bytes_of_the_whole_write(self):
        """A write may name some projects alone (`oft lint-inputs --project`, so that OSSV-892 can write the input
        files in shards): the file that write_inputs(projects=[P]) writes is byte-equal to P's file from a write of
        every project, with no flags and with changed, pr_kind, changed_only and pending_base set, and so through the
        command.  Each value has a reason here to read another project: a README of json links a URL of zlib's facts
        (fact_urls), and a proof file of zlib carries a donor line that names json's build (donor_names)."""
        rel = "projects/json/fuzzer-parse_bjdata/README.md"
        self.t.write(rel, self.t.read(rel) + "\nThe manual: https://www.zlib.net/manual.html.\n")
        donor_file(self.t)
        base, changed, checkout = commit_base_and_head(self, self.t, head_change)
        subjects = lint.subjects(lint.walk(self.t.root))
        self.assertGreaterEqual(len(subjects), 2)

        def write(projects=None, **flags):
            d = scratch(self)
            with contextlib.redirect_stderr(io.StringIO()):
                lint.write_inputs(self.t.root, d, projects=projects, jobs=1, **flags)
            return file_bytes(d)
        for name, flags in (("no flags", {}),
                            ("pr.yml's flags", dict(changed=changed, pr_kind="release", changed_only=base,
                                                    pending_base=checkout))):
            whole = write(**flags)
            self.assertIn("https://www.zlib.net", json.loads(whole["json.json"])["fact_urls"])
            self.assertIn("fuzzer-parse_bjdata.asan", json.loads(whole["zlib.json"])["donor_names"])
            for p in subjects:
                with self.subTest(flags=name, project=p):
                    self.assertEqual(write([p], **flags), {p + ".json": whole[p + ".json"]})
        # the command, once: `oft lint-inputs --project zlib` writes zlib's file of a write of every project
        alone, every = scratch(self), scratch(self)
        for out, argv in ((alone, ["--project", "zlib"]), (every, [])):
            rc, said = oft("--root", self.t.root, "lint-inputs", "--out", out, *argv)
            self.assertEqual(rc, 0, said)
        self.assertEqual(file_bytes(alone), {"zlib.json": file_bytes(every)["zlib.json"]})


def in_order(lists, root):
    """{list: [text]} of the four lists of a run or of a part, each in its order: what the run prints of them."""
    return {k: [text(f, root) for f in lists.get(k, ())] for k in LISTS}


class DueDates(unittest.TestCase):
    """Only the cross-project mode reads the date (c-lint-split row 13; R3, review thread PRRT_kwDOVPDUpc66p4YW), on
    plant_late's tree, linted on its entries' due date and on the day after with no path changed: each subject's input
    file, and its per-project findings, are byte-equal at both dates; on the later date the cross-project mode gives
    each late entry's finding and applies the rule of a series #N entry whose unit has no licence finding, for which
    it reads json's licence verdict (its late #441 entry's unit has a licence finding) by the per-file rules over that
    unit's files; and at both dates the parts of the modes are the whole run (row 1).  The clock, lint.utc_today, is
    set to each date for every write and run, so that a write or a per-project run that read it would see the date."""

    def test_only_the_cross_project_mode_reads_the_date(self):
        t = Tree()
        self.addCleanup(t.close)
        plant_late(t)
        subjects = lint.subjects(lint.walk(t.root))
        self.assertLessEqual({"zlib", "json"}, set(subjects))
        late = ["paths %s: unit %s: its licence series %s was due %s" % (lint.EXCEPTIONS, unit, series, TODAY)
                for unit, series in (("json/fuzzer-parse_bjdata", "#441"), ("zlib/api-driver", "pending"),
                                     ("zlib/checksum_fuzzer", "#539"))]
        stale = ("paths %s: unit zlib/checksum_fuzzer has no licence finding: its licence series #539 removes its "
                 "licence-pending entry" % lint.EXCEPTIONS)

        def entries(lists):   # the findings of lint-exceptions.yaml's entries, sorted
            return sorted(text(f, t.root) for f in lists.get("findings", ()) if f.where == lint.EXCEPTIONS)
        inputs, ran = {}, {}
        for day, dated in ((TODAY, []), (LATER, sorted(late + [stale]))):
            d = scratch(self)
            with mock.patch.object(lint, "utc_today", return_value=day):
                ran[day] = run_modes(self, t.root, inputs=d, today=day)
            inputs[day] = file_bytes(d)
            with self.subTest(day=day):
                assert_modes_equal_the_whole_run(self, ran[day], t.root)
                whole, whole_parts = ran[day]["whole"]
                self.assertEqual(entries(ran[day][CROSS][1].get(None, {})), dated, "the cross-project mode")
                self.assertEqual(entries(whole), dated, "the whole run")
                self.assertEqual({p: entries(whole_parts[p]) for p in subjects}, {p: [] for p in subjects})
                # the control: the GPL files' licence findings are pending, in zlib's and json's parts
                self.assertEqual(sorted(text(f, t.root).split(":")[0] for f in whole["pending"]),
                                 ["licence " + JSON_LIB + "Gpl.v", "licence " + AD_LIB + "Gpl.v"])
        self.assertEqual(sorted(inputs[TODAY]), [p + ".json" for p in subjects])
        self.assertEqual(len(json.loads(inputs[TODAY]["zlib.json"])["exceptions"]), 2)
        for p in subjects:
            with self.subTest(project=p):
                self.assertEqual(inputs[LATER][p + ".json"], inputs[TODAY][p + ".json"],
                                 "the date moved %s's input file" % p)
                self.assertEqual(in_order(ran[LATER][p][0], t.root), in_order(ran[TODAY][p][0], t.root),
                                 "the date moved %s's per-project findings" % p)


class FactUrls(unittest.TestCase):
    """The facts' URLs that admitting finds for a link (lint.fact_url_index), which the input file holds as fact_urls,
    are those by which judge admits it (lint._prefix_of, segment=True): so the per-project mode judges a link as the
    whole run does."""
    # with and without a trailing /, a prefix that ends inside a segment, a link's whole path, the default port written
    # out, another port, scheme and host, and no URL
    KNOWN = ("https://example.org", "https://example.org/docs", "https://example.org/docs/", "https://example.org/do",
             "https://example.org/docs/page", "https://example.org/docs/page.html", "https://example.org/docs/a/b/",
             "https://Example.ORG:443/docs/a", "https://example.org:8443/docs", "http://example.org/docs",
             "https://other.example/docs", "not a url")
    LINKS = ("https://example.org/docs/page.html", "https://example.org/docs", "https://example.org/docs/",
             "https://example.org/document", "https://example.org/", "https://example.org/docs/a/b/c",
             "https://example.org/docs//page.html", "https://example.org:8443/docs/x", "http://example.org/docs/x",
             "https://other.example/docs")

    def test_admitting_finds_the_urls_that_judge_admits_by(self):
        index = lint.fact_url_index(self.KNOWN)
        admitted = {}
        for link in self.LINKS:
            u = urls.parse(link)
            with self.subTest(link=link):
                admitted[link] = sorted(lint.admitting(u, index))
                self.assertEqual(admitted[link], sorted(k for k in self.KNOWN if lint._prefix_of(u, k, segment=True)))
        # the control: a link that some of the URLs admit and others do not
        self.assertEqual(admitted["https://example.org/docs/page.html"],
                         ["https://example.org", "https://example.org/docs", "https://example.org/docs/",
                          "https://example.org/docs/page.html"])


class Subjects(unittest.TestCase):
    """The projects of a tree (lint.subjects, lint.project_of; plan D2) and the files of each mode (lint.mode_files)."""

    def test_every_project_a_path_names_is_a_subject(self):
        owners = {"projects/zlib/project.yaml": "zlib", "projects/nodir/notes.md": "nodir",
                  "projects/bad/project.yaml": "bad", "proofs/oldp/h/lib/A.v": "oldp",
                  "findings/fp/h/x/finding.yaml": "fp", "findings/up/unpatched.yaml": "up", "patches/pp/x.patch": "pp",
                  "counterexamples/cp/h/s/expect.yaml": "cp", "notes/np.md": None, "proofs/lib/X.v": None,
                  "projects/README.md": None, "docs/x.md": None, "release.yaml": None}
        for rel, owner in owners.items():
            self.assertEqual(lint.project_of(rel), owner, rel)
        self.assertEqual(lint.subjects(list(owners)), ["bad", "cp", "fp", "nodir", "oldp", "pp", "up", "zlib"])
        with helpers.tree() as t:
            t.write("projects/abseil-py/project.yaml", "colour: {shade: blue}\n", "a")   # fails its schema
            t.write("projects/nodir/notes.md", "a directory with no project.yaml\n")
            self.assertNotIn("abseil-py", facts.load(t.root).projects)
            self.assertEqual(lint.subjects(lint.walk(t.root)),
                             ["abseil-py", "imagemagick", "json", "nodir", "tcmalloc", "zlib"])

    def test_mode_files(self):
        paths = ["LICENSES/a-LICENSE", "LICENSES/sub/b", lint.THIRD_PARTY, "tools/oft/lint.py", "release.yaml",
                 "projects/zlib/project.yaml", "patches/zlib/x.patch", "proofs/zlib/h/lib/A.v", "notes/zlib.md",
                 "projects/json/project.yaml", "docs/x.md"]
        self.assertEqual(lint.mode_files(paths, "zlib"), sorted([
            "LICENSES/a-LICENSE", lint.THIRD_PARTY, "patches/zlib/x.patch", "projects/zlib/project.yaml",
            "proofs/zlib/h/lib/A.v"]))
        self.assertEqual(lint.mode_files(paths, "json"),
                         sorted(["LICENSES/a-LICENSE", lint.THIRD_PARTY, "projects/json/project.yaml"]))
        self.assertEqual(lint.mode_files(paths, None), sorted(paths))
        self.assertEqual(lint.mode_files(paths), sorted(paths))
        bare = [p for p in paths if not p.startswith(("LICENSES/", "tools/"))]
        self.assertEqual(lint.mode_files(bare, "json"), ["projects/json/project.yaml"])


# RuleFiles' tree (plant_rule_tree): the fixture in the new layout, where rule_files leaves out each other project's
# proofs and counterexamples.  json/fuzzer-parse_bjdata has its counterexample, whose note gives a URL of json's facts
# (JSON_ISSUE), and no build record; zlib/checksum_fuzzer a proof file, a build record and a .gitattributes; and a
# README of json links a page that zlib's homepage alone admits (ZLIB_MANUAL)
JSON_CX = "projects/json/fuzzer-parse_bjdata/counterexamples/plain_halts/"
JSON_README = "projects/json/fuzzer-parse_bjdata/README.md"
JSON_ISSUE = "https://github.com/nlohmann/json/issues/1"
ZLIB_PROOFS = "projects/zlib/checksum_fuzzer/proofs/"
ZLIB_RECORD = ZLIB_PROOFS + "provenance/PROVENANCE.yaml"
ZLIB_MANUAL = "https://www.zlib.net/manual.html"


def plant_rule_tree(t):
    """Move the fixture tree t to the new layout and give it RuleFiles' plants, rendered: the README's link after the
    render, which writes the README."""
    assert port.port_worktree(t.root, out=io.StringIO()) == 0
    t.write(ZLIB_PROOFS + "lib/A.v", "Definition a := 0.\n")
    assert add_build_record(t, "zlib/checksum_fuzzer") == ZLIB_RECORD
    for rel in (".gitattributes", ZLIB_PROOFS + ".gitattributes"):
        t.write(rel, "*.bin binary\n")
    edit(t, JSON_CX + "expect.yaml", lambda y: y.update(note="%s It is %s." % (y["note"], JSON_ISSUE)))
    assert t.generate() == 0, t.last_output
    t.write(JSON_README, t.read(JSON_README) + "\nThe manual: %s.\n" % ZLIB_MANUAL)


def tree_copy(test, t):
    """A copy of the tree t, as a Tree of its own that the test closes."""
    u = Tree(render=False)
    test.addCleanup(u.close)
    shutil.rmtree(u.root)
    shutil.copytree(t.root, u.root, symlinks=True)
    return u


def tree_bytes(root):
    """{path: bytes} of each file of the tree at root that walk lists."""
    out = {}
    for rel in lint.walk(root):
        with open(os.path.join(root, rel), "rb") as f:
            out[rel] = f.read()
    return out


def to_old_layout(t, unit):
    """Move each file of the fuzz target unit's proofs/ and counterexamples/ folders in the new layout to its place in
    the old layout."""
    p, h = unit.split("/")
    for new, old in ((layout.proofs_dir(p, h, layout.NEW), layout.proofs_dir(p, h, layout.OLD)),
                     (layout.counterexamples_dir(p, h, layout.NEW), layout.counterexamples_dir(p, h, layout.OLD))):
        for rel in t.files():
            if rel.startswith(new + "/"):
                os.renames(t.path(rel), t.path(old + rel[len(new):]))


# row 12's changes, each (its kind, what it is, its function on a copy of RuleFiles' tree): an edit (a changed URL in a
# YAML file, an added line in a text file), a delete, an add of a file beside one, and a move to the old layout, of
# files of json/fuzzer-parse_bjdata and of zlib/checksum_fuzzer, so that each project has a change of each kind to a
# file of another project; and a change of zlib's homepage alone, a fact
RULE_CHANGES = [
    ("edit", "a changed URL in json's expect.yaml", lambda t: edit(
        t, JSON_CX + "expect.yaml", lambda y: y.update(note=y["note"].replace(JSON_ISSUE, JSON_ISSUE[:-1] + "2")))),
    ("edit", "an added line in zlib's proof file",
     lambda t: t.write(ZLIB_PROOFS + "lib/A.v", "Definition b := 1.\n", "a")),
    ("edit", "an added line in a licence text of zlib's build record",
     lambda t: t.write(ZLIB_PROOFS + "provenance/LICENSES/zlib-LICENSE", "\nOne more line.\n", "a")),
    ("delete", "a delete of json's input.bin", lambda t: os.remove(t.path(JSON_CX + "input.bin"))),
    ("delete", "a delete of zlib's proof file", lambda t: os.remove(t.path(ZLIB_PROOFS + "lib/A.v"))),
    ("add", "an add beside json's expect.yaml", lambda t: t.write(JSON_CX + "notes.txt", "a note\n")),
    ("add", "an add beside zlib's proof file", lambda t: t.write(ZLIB_PROOFS + "lib/B.v", "Definition b := 0.\n")),
    ("move", "a move of json/fuzzer-parse_bjdata to the old layout",
     lambda t: to_old_layout(t, "json/fuzzer-parse_bjdata")),
    ("move", "a move of zlib/checksum_fuzzer to the old layout", lambda t: to_old_layout(t, "zlib/checksum_fuzzer")),
    ("fact", "zlib's homepage", lambda t: edit(t, "projects/zlib/project.yaml",
                                               lambda y: y.update(homepage="https://zlib.net/"))),
]
# the changes of RULE_CHANGES that move another project's input file and per-project findings, so that a path of each
# must be in that project's rule: {change: (the project, the start of a finding its run gains)}.  Row 12's controls
# fail on them: a rule of mode_files alone on zlib's homepage, which json's link reads through json's fact_urls, and a
# rule that leaves out the old layout's folders on json's move, which makes the facts layout of zlib's input file old
RULE_MOVES = {
    "zlib's homepage": ("json", "links %s:" % JSON_README),
    "a move of json/fuzzer-parse_bjdata to the old layout": (
        "zlib", "paths projects/zlib/patches/example-patch.patch: no patches entry of zlib names it"),
}


class RuleFiles(unittest.TestCase):
    """W4's path rule, lint.rule_files (c-lint-split row 12): for each project P, a change of no path of
    rule_files(paths, P) leaves P's input file and per-project findings the same.  The tree is the fixture in the new
    layout (plant_rule_tree): in the old layout the rule leaves out nothing."""

    @classmethod
    def setUpClass(cls):
        cls.t = Tree()
        cls.addClassCleanup(cls.t.close)
        plant_rule_tree(cls.t)
        cls.paths = lint.walk(cls.t.root)
        cls.subjects = lint.subjects(cls.paths)

    def inputs(self, root):
        """(a new directory of the input files of the tree at root, {file name: bytes} of them)."""
        d = scratch(self)
        write_inputs(root, d)
        return d, file_bytes(d)

    def findings(self, root, p, inputs):
        """{release: Counter of p's per-project run on the tree at root}, without release and with it."""
        return {release: counter(project_run(root, [p], inputs, release=release)[0], root) for release in (False, True)}

    def test_a_change_of_no_path_of_the_rule_leaves_the_input_and_the_findings(self):
        """For each change C of RULE_CHANGES and each project P: a path of C is in P's rule, or P's input file, byte for
        byte, and P's per-project findings are the same after C.  C's paths are those whose bytes differ between the
        tree before C and after it: each path it changes, deletes or adds, and a move's old and new paths.  P's rule is
        rule_files of the paths of both trees, so that each path of C is one of them, and a path that C adds is left
        out where its like is (W4 leaves out no path that the tree lacks, so this asks more of the rule).  Each project
        has an edit, a delete and an add of no path of its rule; and the changes of RULE_MOVES do move their project's
        input file and findings."""
        before = tree_bytes(self.t.root)
        base, base_inputs = self.inputs(self.t.root)
        base_found = {p: self.findings(self.t.root, p, base) for p in self.subjects}
        outside = collections.defaultdict(set)   # {project: the kinds of the changes of no path of its rule}
        for kind, name, change in RULE_CHANGES:
            u = tree_copy(self, self.t)
            change(u)
            after = tree_bytes(u.root)
            paths = sorted(set(before) | set(after))
            changed = [rel for rel in paths if before.get(rel) != after.get(rel)]
            self.assertTrue(changed, name)
            d, inputs = self.inputs(u.root)
            self.assertEqual(sorted(inputs), sorted(base_inputs), name)
            for p in self.subjects:
                with self.subTest(change=name, project=p):
                    if RULE_MOVES.get(name, (None,))[0] == p:
                        gained = sorted(s for k, s in self.findings(u.root, p, d)[False] - base_found[p][False]
                                        if k == "findings")
                        self.assertNotEqual(inputs[p + ".json"], base_inputs[p + ".json"],
                                            "the change leaves %s's input file the same" % p)
                        self.assertTrue([s for s in gained if s.startswith(RULE_MOVES[name][1])], gained)
                    rule = lint.rule_files(paths, p)
                    if set(changed) & set(rule):
                        continue
                    outside[p].add(kind)
                    self.assertEqual(inputs[p + ".json"], base_inputs[p + ".json"],
                                     "%s's input file moved, and no path of the change is in its rule: %s"
                                     % (p, changed))
                    self.assertEqual(self.findings(u.root, p, d), base_found[p],
                                     "%s's findings moved, and no path of the change is in its rule: %s" % (p, changed))
        for p in self.subjects:
            self.assertLessEqual({"edit", "delete", "add"}, outside[p], p)

    def test_the_rule_holds_what_every_input_file_is_built_from(self):
        """Each project's rule holds its mode_files, each project.yaml of another project that holds a URL, another
        project's build record, every source/ file and every .gitattributes, one of them in another project's proofs
        folder; and leaves out some path."""
        sources = [rel for rel in self.paths if "/source/" in rel]
        attributes = [rel for rel in self.paths if os.path.basename(rel) == ".gitattributes"]
        self.assertGreaterEqual(len(sources), 2)
        self.assertIn(ZLIB_PROOFS + ".gitattributes", attributes)
        for p in self.subjects:
            with self.subTest(project=p):
                rule = set(lint.rule_files(self.paths, p))
                self.assertLess(rule, set(self.paths), "a rule that leaves out nothing")
                self.assertLessEqual(set(lint.mode_files(self.paths, p)), rule)
                linking = [rel for rel in ("projects/%s/project.yaml" % q for q in self.subjects if q != p)
                           if "https://" in self.t.read(rel)]
                self.assertTrue(linking)
                self.assertLessEqual(set(linking), rule)
                self.assertIn(ZLIB_RECORD, rule)
                self.assertLessEqual(set(sources) | set(attributes), rule)

    def test_what_the_rule_leaves_out(self):
        """The files under another project's fuzz targets' proofs/ and counterexamples/ that read_by_every_verdict does
        not name; nothing while the tree holds a path under proofs/, counterexamples/ or findings/ at its top (but not
        patches/, which leaves the facts layout new); every path for the cross-project mode."""
        json_out = ["projects/json/h/proofs/lib/A.v", "projects/json/h/proofs/s/proof.yaml",
                    "projects/json/h/proofs/provenance/LICENSES/zlib-LICENSE",
                    "projects/json/h/counterexamples/s/expect.yaml", "projects/json/h/counterexamples/s/input.bin"]
        zlib_out = ["projects/zlib/h/counterexamples/s/expect.yaml"]
        paths = json_out + zlib_out + [
            "projects/json/h/proofs/provenance/PROVENANCE.yaml", "projects/json/h/counterexamples/.gitattributes",
            "projects/json/h/source/proofs/a.c", "projects/json/h/symbols/asan.tsv", "projects/json/h/harness.yaml",
            "projects/json/h/findings/f/finding.yaml", "projects/json/h/findings/f/input.bin", "projects/json/NOTICE",
            "projects/json/patches/proofs/x.patch", "projects/json/project.yaml", lint.EXCEPTIONS, lint.THIRD_PARTY,
            "tools/oft/lint.py", "release.yaml", "docs/x.md"]
        self.assertEqual(lint.rule_files(paths, "zlib"), sorted(set(paths) - set(json_out)))
        self.assertEqual(lint.rule_files(paths, "json"), sorted(set(paths) - set(zlib_out)))
        self.assertEqual(lint.rule_files(paths, "imagemagick"), sorted(set(paths) - set(json_out) - set(zlib_out)))
        self.assertEqual(lint.rule_files(paths, None), sorted(paths))
        self.assertEqual(lint.rule_files(paths), sorted(paths))
        for old in ("proofs/lib/X.v", "proofs/json/h/lib/A.v", "counterexamples/json/h/s/expect.yaml",
                    "findings/json/h/f/finding.yaml", "findings/json/unpatched.yaml"):
            with self.subTest(old=old):
                self.assertEqual(lint.rule_files(paths + [old], "zlib"), sorted(paths + [old]))
        self.assertEqual(lint.rule_files(paths + ["patches/json/x.patch"], "zlib"),
                         sorted(set(paths + ["patches/json/x.patch"]) - set(json_out)))


def oft(*argv):
    """(exit status, stdout and stderr) of `oft ARGV`: argparse's refusal exits 2 by SystemExit."""
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        try:
            rc = cli.main([str(a) for a in argv])
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue()


class Cli(unittest.TestCase):
    """The commands (plan "Interfaces"), through oft's main with --root."""

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        self.inputs = scratch(self)

    def lint_inputs(self, *argv):
        rc, out = oft("--root", self.t.root, "lint-inputs", "--out", self.inputs, *argv)
        self.assertEqual(rc, 0, out)

    def project(self, *argv, inputs=None):
        return oft("--root", self.t.root, "lint", "--project", "zlib", "--inputs", inputs or self.inputs, *argv)

    def test_the_project_mode_refuses_the_flags_of_lint_inputs(self):
        self.lint_inputs()
        rc, out = self.project("--release", "--list-pending", "--list-donors", "--jobs", "1")
        self.assertEqual(rc, 0, out)
        changed = os.path.join(scratch(self), "changed.txt")
        with open(changed, "w") as f:
            f.write("docs/x.md\n")
        refused = {"--changed": ("--changed", changed), "--base": ("--base", self.t.root),
                   "--pr-kind": ("--pr-kind", "release"), "--skeleton": ("--skeleton",),
                   "--changed-only": ("--changed-only", "HEAD"), "--pending-base": ("--pending-base", self.t.root)}
        for flag, argv in refused.items():
            with self.subTest(flag=flag):
                rc, out = self.project(*argv)
                self.assertEqual(rc, 2, out)

    def test_a_missing_or_foreign_input_file_is_refused(self):
        self.lint_inputs()
        rc, out = self.project("--project", "json")
        self.assertEqual(rc, 0, out)
        zlib, json_file = (load_json(os.path.join(self.inputs, p + ".json")) for p in ("zlib", "json"))
        cases = {"a missing file": {"zlib": zlib},
                 "a file of another format": {"zlib": dict(zlib, format="oft lint project input v0"),
                                              "json": json_file},
                 "not JSON": {"zlib": "not json\n", "json": json_file},
                 "another release": {"zlib": zlib, "json": dict(json_file, release=None)},
                 "another layout": {"zlib": zlib, "json": dict(json_file, layout="new")},
                 "another internal_tree": {"zlib": zlib, "json": dict(json_file, internal_tree=True)},
                 "anthropic_targets null in one": {"zlib": zlib, "json": dict(json_file, anthropic_targets=None)}}
        for case, files in cases.items():
            with self.subTest(case=case):
                d = scratch(self)
                for p, data in files.items():
                    if isinstance(data, str):
                        with open(os.path.join(d, p + ".json"), "w") as f:
                            f.write(data)
                    else:
                        put_json(os.path.join(d, p + ".json"), data)
                rc, out = self.project("--project", "json", inputs=d)
                self.assertEqual(rc, 2, out)

    def test_a_name_that_is_no_subject_is_refused(self):
        self.lint_inputs()
        rc, out = self.project()
        self.assertEqual(rc, 0, out)
        put_json(os.path.join(self.inputs, "nosuch.json"),
                 dict(load_json(os.path.join(self.inputs, "zlib.json")), project="nosuch"))
        rc, out = oft("--root", self.t.root, "lint", "--project", "nosuch", "--inputs", self.inputs)
        self.assertEqual(rc, 2, out)

    def test_an_unreadable_index_fails_lint_inputs(self):
        """A git that will not list the checkout's files fails `oft lint-inputs` with one line that says so, and no
        traceback; no input file is written."""
        self.t.write(".git", "gitdir: /nowhere\n")
        rc, out = oft("--root", self.t.root, "lint-inputs", "--out", self.inputs)
        self.assertEqual(rc, 1, out)
        self.assertNotIn("Traceback", out)
        fails = [line for line in out.splitlines() if line.startswith("FAIL ")]
        self.assertEqual(len(fails), 1, out)
        self.assertRegex(fails[0], r"^FAIL oft lint-inputs: git could not list this checkout's files \(.+\)$")
        self.assertEqual(os.listdir(self.inputs), [])

    def test_the_report(self):
        """The report of each mode, in the canonical form: the per-project mode gives each subject it names, also one
        with no finding; the exit status is 1 with a finding in the mode's parts and 0 with none."""
        report = os.path.join(scratch(self), "report.json")

        def read():
            with open(report, encoding="utf-8") as f:
                raw = f.read()
            data = json.loads(raw)
            self.assertEqual((data["format"], raw), (REPORT_FORMAT, canonical(data)))
            return data
        self.lint_inputs()
        rc, out = oft("--root", self.t.root, "lint", "--report", report)
        self.assertEqual(rc, 0, out)
        data = read()
        self.assertEqual((data["mode"], data["cross"]), ("whole", {k: [] for k in LISTS}))
        stray = "projects/zlib/checksum_fuzzer/scratch/x.log"
        self.t.write(stray, "a stray file\n")
        rc, out = self.project("--project", "json", "--report", report)
        self.assertEqual(rc, 1, out)
        data = read()
        self.assertEqual((data["mode"], sorted(data["projects"]), data["cross"]), ("project", ["json", "zlib"], None))
        self.assertEqual(data["projects"]["zlib"]["findings"], ["paths %s: matches no path pattern" % stray])
        self.assertEqual(data["projects"]["json"], {k: [] for k in LISTS})
        rc, out = oft("--root", self.t.root, "lint", "--cross-project", "--report", report)
        self.assertEqual(rc, 0, out)
        data = read()
        self.assertEqual((data["mode"], data["cross"]), ("cross", {k: [] for k in LISTS}))
        rc, out = oft("--root", self.t.root, "lint", "--report", report)
        self.assertEqual(rc, 1, out)
        self.assertEqual(read()["projects"]["zlib"]["findings"], ["paths %s: matches no path pattern" % stray])

    def test_an_output_path_that_cannot_be_written_is_a_usage_error(self):
        """oft lint's --report, in each mode, and lint-inputs' --out, on a path that cannot be written (here, below a
        regular file), are refused before the command loads the tree: one line that names the path, no traceback, and
        exit status 2, a usage error.  Not exit 1, which says that the lint found something (plan "Interfaces"), and
        not after a whole run, about 15 minutes on the real tree.  OSSV-892's jobs call the two commands and must tell
        a usage error from a finding or a crash."""
        self.lint_inputs()
        blocker = os.path.join(scratch(self), "a-file")
        with open(blocker, "w") as f:
            f.write("not a folder\n")
        report = os.path.join(blocker, "report.json")
        runs = {"lint": ("lint", "--report", report),
                "lint --cross-project": ("lint", "--cross-project", "--report", report),
                "lint --project": ("lint", "--project", "zlib", "--inputs", self.inputs, "--report", report),
                "lint-inputs": ("lint-inputs", "--out", os.path.join(blocker, "inputs"))}

        def no_load(*a, **kw):
            raise AssertionError("the command loaded the tree before it checked its output path")
        for name, argv in runs.items():
            with self.subTest(command=name):
                try:
                    with mock.patch.object(facts, "load", no_load):
                        rc, out = oft("--root", self.t.root, *argv)
                except Exception as e:   # noqa: BLE001 - an uncaught error, on which python exits 1
                    self.fail("oft %s raised %r" % (" ".join(argv), e))
                self.assertEqual(rc, 2, out)
                self.assertIn(argv[-1], out)
                self.assertNotIn("Traceback", out)


    def test_a_writable_file_in_a_folder_it_may_not_write_in_is_written(self):
        """The other side of the refusal above: a path the command can write is not refused.  A file that exists and
        may be written is written in place, whatever its folder allows: /dev/stdout, the /dev/fd/N of a shell's
        process substitution, or a file made for the run in a folder this user may not write in.  oft lint --report
        wrote each of them before it checked its output path."""
        self.lint_inputs()
        locked = scratch(self)
        report = os.path.join(locked, "report.json")
        open(report, "w").close()
        os.chmod(locked, 0o555)
        self.addCleanup(os.chmod, locked, 0o755)
        if os.access(locked, os.W_OK):
            self.skipTest("this user writes in a folder of mode 555")
        rc, out = oft("--root", self.t.root, "lint", "--report", report)
        self.assertEqual(rc, 0, out)
        self.assertEqual(load_json(report)["format"], REPORT_FORMAT)

    def test_a_link_into_a_folder_that_does_not_exist_is_refused_before_the_run(self):
        """A symbolic link is written through, so it is judged by the path it leads to: a link into a folder that does
        not exist is a path the command cannot write, refused as test_an_output_path_that_cannot_be_written_is_a_usage
        _error refuses one, before the tree is loaded, with one line that names it and exit 2."""
        self.lint_inputs()
        d = scratch(self)
        report = os.path.join(d, "report.json")
        os.symlink(os.path.join(d, "no-such-folder", "report.json"), report)

        def no_load(*a, **kw):
            raise AssertionError("the command loaded the tree before it checked its output path")
        argv = ("lint", "--report", report)
        try:
            with mock.patch.object(facts, "load", no_load):
                rc, out = oft("--root", self.t.root, *argv)
        except Exception as e:   # noqa: BLE001 - an uncaught error, on which python exits 1
            self.fail("oft %s raised %r" % (" ".join(argv), e))
        self.assertEqual(rc, 2, out)
        self.assertIn(report, out)
        self.assertNotIn("Traceback", out)

    def test_a_pipe_given_as_dev_fd_takes_the_output(self):
        """--report /dev/fd/N, N the write end of a pipe, as a shell's process substitution (`--report >(jq ...)`)
        gives it: the command writes its report into the pipe and exits 0.  A pipe is no regular file in a folder, so
        whatever the command asks of its output path before the run, it must still take one."""
        self.lint_inputs()
        r, w = os.pipe()
        try:
            rc, out = oft("--root", self.t.root, "lint", "--report", "/dev/fd/%d" % w)
        finally:
            os.close(w)
        with os.fdopen(r, "rb") as f:
            data = f.read()
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(data)["format"], REPORT_FORMAT)

    def test_a_report_to_its_own_stdout_follows_the_lint_lines(self):
        """--report /dev/stdout, with stdout redirected to a regular file (`oft lint --report /dev/stdout >> out.txt`):
        the report follows the lines the lint printed, and the file keeps what it held before.  A second open() of the
        file starts at its offset 0, and "w" empties it: the report would be written over those lines, and over the
        file's earlier content.  In a process of its own, whose stdout is the file, opened to append."""
        out = os.path.join(scratch(self), "out.txt")
        before, summary = "a line from before the run\n", "oft lint: 0 finding(s)\n"
        with open(out, "w", encoding="utf-8") as f:
            f.write(before)
        tools = os.path.dirname(os.path.dirname(os.path.abspath(lint.__file__)))
        with open(out, "a", encoding="utf-8") as f:
            r = subprocess.run([sys.executable, "-B", "-m", "oft", "--root", self.t.root, "lint", "--report",
                                "/dev/stdout"], cwd=tools, stdout=f, stderr=subprocess.PIPE, text=True,
                               env=helpers.child_environment(helpers.NO_HOME, PYTHONPATH=tools))
        self.assertEqual(r.returncode, 0, r.stderr)
        with open(out, encoding="utf-8") as f:
            lines = f.read().splitlines(keepends=True)
        self.assertEqual(lines[:1], [before], "".join(lines))
        self.assertIn(summary, lines, "".join(lines))
        report = "".join(lines[lines.index(summary) + 1:])
        data = json.loads(report)
        self.assertEqual((data["format"], report), (REPORT_FORMAT, canonical(data)))


class Walk(unittest.TestCase):
    """lint.walk lists a symbolic link to a directory in a tree with no .git, as git lists it, and does not enter it
    (plan D13): check_paths then refuses it on a copy as it does in a git checkout."""
    LINK = "projects/zlib/checksum_fuzzer/source/symbols"

    def test_a_symbolic_link_to_a_directory_is_listed_without_git(self):
        with helpers.tree() as t:
            os.symlink("../symbols", t.path(self.LINK))
            refusals = []
            for how in ("no .git", "git"):
                if how == "git":
                    git_repo(t.root)
                files = lint.walk(t.root)
                self.assertIn(self.LINK, files, how)
                self.assertFalse([f for f in files if f.startswith(self.LINK + "/")], how)
                refusals.append([str(f) for f in t.lint() if f.where == self.LINK])
            self.assertIn("paths %s: a symbolic link" % self.LINK, refusals[1])
            self.assertEqual(refusals[0], refusals[1])


class EdgeRuns(unittest.TestCase):
    """A tree with no file, a git that will not list the files, and the canary (plan D9)."""

    def test_no_files(self):
        root = scratch(self)
        self.assertEqual(lint.subjects(lint.walk(root)), [])
        self.assertEqual(write_inputs(root, scratch(self)), [])
        for mode in ({}, {"cross": True}):
            with self.subTest(mode=mode or "whole"):
                run, parts = lint_run(root, skeleton=True, **mode)
                want = ["paths %s: no files: nothing examined" % root]
                self.assertEqual([str(f) for f in run["findings"]], want)
                self.assertEqual([str(f) for f in parts[None]["findings"]], want)

    def test_an_unreadable_index(self):
        """It stops a run of each mode with the one finding that names the tree."""
        with helpers.tree() as t:
            inputs = scratch(self)
            write_inputs(t.root, inputs)
            t.write(".git", "gitdir: /nowhere/at/all\n")
            modes = (("whole", {}), (CROSS, {"cross": True}), ("zlib", {"projects": ["zlib"], "inputs": inputs}))
            for mode, kw in modes:
                with self.subTest(mode=mode):
                    run, _ = lint_run(t.root, **kw)
                    self.assertEqual([(f.rule, f.where) for f in run["findings"]], [("paths", t.root)])
                    self.assertIn("git could not list this checkout's files", run["findings"][0].msg)

    def test_the_canary_is_the_cross_parts(self):
        """In a tree whose only text file is a project's, the cross-project part reads no text file: the canary of each
        rule that has one (private-data, sources and provenance-path) fires there, in the whole run and in the
        cross-project mode, and not in the project's part.  A text file outside projects/ silences all of them."""
        canary = "no text files: nothing examined"
        with helpers.tree() as t:
            canary_tree(t)
            ran = run_modes(self, t.root, today=TODAY)
            assert_modes_equal_the_whole_run(self, ran, t.root)
            for mode in ("whole", CROSS):
                parts = ran[mode][1]
                self.assertEqual(sorted(str(f) for f in parts[None]["findings"] if canary in f.msg),
                                 sorted("%s %s: %s" % (rule, t.root, canary)
                                        for rule in ("private-data", "provenance-path", "sources")), mode)
            self.assertFalse([f for f in ran["zlib"][0]["findings"] if canary in f.msg])
            t.write("docs/x.md", "a text file outside projects/\n")
            ran = run_modes(self, t.root, today=TODAY)
            self.assertFalse([str(f) for run, _ in ran.values() for f in run["findings"] if canary in f.msg])


if __name__ == "__main__":
    unittest.main()
