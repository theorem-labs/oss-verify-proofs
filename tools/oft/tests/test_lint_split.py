"""oft lint in two modes (Dispatch issue OSSV-887, R3): the per-project mode runs, for the projects it names, each step
of lint._run whose findings read one project's files and the shared inputs that the project's input file holds
(lint.write_inputs); the cross-project mode runs every other step; and the whole run is the cross-project part and
every subject's part, in one process.  lint.run(..., parts=) fills {<subject>: {...}, None: {...}} with the findings,
pending, donors and expired of each part, a finding in the part of the step that made it (plan D1 to D11 and D13).

INVENTORY is the plan's table "The step inventory" as data: each row plants one step's finding, and the whole run gives
it exactly once, in the part of the row's mode.  The equality of the modes with the whole run is anchored on those
rows, so a step taken out of both modes fails its row, not only the equality (plan D4)."""
import ast
import collections
import contextlib
import datetime
import hashlib
import io
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import types
import unittest
from unittest import mock

from oft import __main__ as cli
from oft import facts, layout, lint, names, port, urls
from oft.tests import helpers, test_lint, test_release_tree
from oft.tests.helpers import (Public, Tree, add_build_record, add_findings, edit, git, git_commit, git_repo,
                               port_built)
from oft.tests.test_fork_pin import fork_record
from oft.tests.test_lint import CONTRACT, CONTRACT_HEAD, deviation_record, put_contract_fact
from oft.tests.test_records import COPY, port_record

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/model.yaml",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
    "fixtures/fork-build.json",
    "fixtures/program/NOTICE",
    "fixtures/program/dev/gateway-model/theories/Extract.v",
    "fixtures/program/dev/gateway-model/theories/Trace.v",
    "fixtures/program/dev/gateway-model/theories/TraceProps.v",
    "fixtures/program/harness.yaml",
    "fixtures/program/project.yaml",
    "fixtures/program/proofs/lib/Closed.v",
    "fixtures/program/proofs/lib/dependencies.yaml",
    "fixtures/program/proofs/lib/top-lemmas.txt",
    "fixtures/program/shape/Events.v",
    "fixtures/program/shape/Shape.v",
    "fixtures/program/shape/TrustBase.v",
    "fixtures/program/symbols/plain.tsv",
    "fixtures/program/toy.stripped.hex.txt",
    "/tools/oft/schemas/finding.yaml",
    "/tools/oft/schemas/unpatched.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/record",
    "fixtures/tree",
    "fixtures/findings",
)
TEST_NAMED = (
    "/.gitattributes",
    "/BUCK",
    "/LICENSES",
    "/oft",
    "/projects",
    "/release.yaml",
    "/theories/Premises.v",
    "/toolchain",
    "/toolchain/checker.Dockerfile",
    "/tools/oft/README.md",
    "/tools/oft/lint.py",
    ".",
    "/LICENSES/coq-community-huffman-LICENSE",
    "README.md",
    "/dev/licence/made_from.py",
)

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
    t.write(ZLIB_LIB + "Link.v", "(* see https://github.com/theorem-labs/" + "some-private-repository *)\n"
            "Definition x := 0.\n")
    t.write(ZLIB_LIB + "Comment.v", "Definition x := 0(* zero *).\n")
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
    # the release-only records rule: the one record of three that names another static-asan
    edit(t, JSON_RECORD, lambda r: r["toolchain"]["static_asan"].update(commit="c1" * 20))
    t.write("projects/zlib/checksum_fuzzer/symbols/asan.tsv",
            "not a symbol fact\n")   # check_binary_facts, a symbol fact
    t.write("projects/zlib/checksum_fuzzer/lines/plain.tsv", "not a line fact\n")   # check_binary_facts, a line fact
    # check_trap_checks: zlib/checksum_fuzzer's first check, a trap recorded live: code, whose range (line 17 of its
    # source copy, a .c file of plain C) calls assert and no macro that the file defines
    edit(t, "projects/zlib/checksum_fuzzer/harness.yaml",
         lambda y: y["checks"][0].update(stops_with="trap", live="code"))
    # json's harness: a deviation with no recipe to read, an instance whose file is not there, and a withheld build
    # that shows its pins
    edit(t, JSON_HARNESS, lambda y: y.update(deviation=deviation_record(library_commit="9f" * 20)))
    edit(t, JSON_HARNESS, lambda y: y["statements"]["plain_halts"].update(
        instance={"file": "input.bin", "sha256": "ab" * 32, "bytes": 6, "path": "reaches-harness"}))
    edit(t, JSON_HARNESS, lambda y: y["builds"]["asan"].update(withheld="not-yet-published"))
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


def taken_tree(t):
    """A git checkout of a release's tree, in which a file of zlib/api-driver, a fuzz target that taken_from_public
    names, has a comment right after a character at the base, and the last commit adds another."""
    t.put_yaml(lint.EXCEPTIONS, {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": [],
                                 "taken_from_public": ["zlib/api-driver"]})
    old = "Definition x := 0(* zero *).\n"
    t.write(AD_LIB + "Taken.v", old)
    git_repo(t.root)
    t.write(AD_LIB + "Taken.v", old + "Definition y := 1(* one *).\n")
    git_commit(t.root, "change Taken.v")
    return dict(changed_only="HEAD~1", today=TODAY)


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


def proof_bytes_tree(t):
    """Proof files that differ in their bytes: a Git LFS pointer, a file with a NUL byte, and, in a tree with
    tools/publish/, one that names the build cluster by its old name; and the main file of a proof, which the facts
    see by its name alone."""
    t.write("tools/publish/needles.txt", "a needle\n")
    t.write(JSON_LIB + "Pointer.v", lint.LFS_POINTER + b"\noid sha256:%s\nsize 5\n" % (b"0" * 64), "wb")
    t.write(JSON_LIB + "Nul.v", b"Definition x := 0.\0\n", "wb")
    t.write(JSON_LIB + "Cluster.v", "(* checked on the build %s *)\nDefinition x := 0.\n" % WORD)
    t.write("proofs/json/fuzzer-parse_bjdata/plain_halts/Proof.v", "Definition x := 0.\n")
    return dict(today=TODAY)


# the trees of INVENTORY: each a function that plants a fresh fixture tree and gives the flags it is linted with
TREES = {"main": main_tree, "changed": changed_tree, "sparse": sparse_tree, "late": late_tree, "held": held_tree,
         "build-files": build_files_tree, "program": whole_program_tree, "program-library": whole_program_library_tree,
         "program-dependencies": whole_program_dependencies_tree, "fork-build": fork_build_tree, "taken": taken_tree}
# a tree of the actions' tests alone, since test_lint.LintProgram has a run of the toy for each tree of INVENTORY
ACTION_TREES = {**TREES, "bytes": proof_bytes_tree}

# owner: the action of the build that judges the step for the files that the row's plant is one of.  "files" and "rest"
# are the two phases of lint.STEPS' tree report, "pack" a rule that needs no fact, judged where a pack reads the proof,
# "change" and "dated" the actions of those names, and None a step that no action has: "release" names the scans that
# read the held names instead, and "checkout" a step that asks for a checkout with files left out.
Row = collections.namedtuple("Row", "step mode tree rule where phrase side owner")


def row(step, mode, rule, where, phrase, tree="main", side="findings", owner="files"):
    return Row(step, mode, tree, rule, where, phrase, side, owner)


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
    row("check_binary_facts, a symbol fact", "zlib", "schema", "projects/zlib/checksum_fuzzer/symbols/asan.tsv",
        "not '# oss-fuzz-theorems/symbols/"),
    row("check_binary_facts, a line fact", "zlib", "schema", "projects/zlib/checksum_fuzzer/lines/plain.tsv",
        "line 1: not '# oss-fuzz-theorems/lines/1 sha256=<sha256>'"),
    row("check_trap_checks", "zlib", "schema", "projects/zlib/checksum_fuzzer/harness.yaml",
        'checks[0]: live: code needs a trap macro in its source copy (docs/facts.md, "A check"): the range calls no '
        "macro defined once as do { if (!(c)) __builtin_trap(); } while (0)"),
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
    row("check_fork_build", CROSS, "release", "release.yaml", "and rocq.version is 9.2.0: one is a copy of the other",
        tree="fork-build"),
    row("load_third_party", CROSS, "licence", lint.THIRD_PARTY, "missing key 'spdx'"),
    row("check_records, the static-asan majority", CROSS, "records", JSON_RECORD,
        "every build record names the one static-asan commit"),
    row("check_records_every_lint, R2", "zlib", "records", AD_RECORD,
        "binary_asset is not projects/zlib/project.yaml's assets.bin"),
    row("check_records_every_lint, R1", "zlib", "records", CF_RECORD,
        "no patches entry of projects/zlib/project.yaml has its bytes"),
    row("check_model", CROSS, "model", "toolchain/checker.Dockerfile", "LPS_TREE_SHA256 is "),
    row("check_pins", CROSS, "pins", "release.yaml", "is on no branch or tag"),
    row("check_changes", CROSS, "paths", "tools/oft/README.md", "outside the proofs and counterexamples folders",
        tree="changed", owner="change"),
    row("changed_unread", CROSS, "paths", ZLIB_LIB + "Clean.v", "this sparse checkout leaves it out", tree="sparse",
        owner="checkout"),
    row("check_held", CROSS, "held", HELD_WORKFLOW, "names json/fuzzer-parse_bjdata, a fuzz target of held project "
        "json", tree="held", owner="release"),
    row("check_build_files", CROSS, "build-files", "BUCK", "names buck2/internal/ci, read as a path, which the cut "
        "removes", tree="build-files"),
    row("check_model_import", CROSS, "model-import", JSON_LIB + "Witness.v", "requires theories/Premises.v",
        owner="rest"),
    row("check_sources", CROSS, "sources", AD_RECORD, "json/fuzzer-parse_bjdata", owner="rest"),
    row("check_provenance_paths", CROSS, "provenance-path", JSON_LIB + "Copied.v", "NoSuch.v", owner="rest"),
    row("per-file text rules of a project's file: private-data", "json", "private-data", JSON_LIB + "Mail.v",
        "an e-mail address", owner="rest"),
    row("per-file text rules of a project's file: links", "zlib", "links", ZLIB_LIB + "Link.v",
        "a link that is not allowed", owner="rest"),
    row("per-file text rules of a project's file: proofs", "zlib", "proofs", ZLIB_LIB + "Cheat.v",
        "'Admitted' is not allowed", owner="pack"),
    row("per-file text rules of a project's file: licence", "json", "licence", JSON_LIB + "Gpl.v",
        "is neither licence", owner="rest"),
    row("per-file text rules of a project's file: contract-literals", "zlib", "contract-literals", CONTRACT,
        "is inside .text of plain", owner="rest"),
    row("per-file text rules of a project's file: read-from", "zlib", "read-from", ZLIB_LIB + "A/Bogus.v",
        "which is no build of zlib/checksum_fuzzer", owner="rest"),
    row("scan_file: cluster-word", "zlib", "cluster-word", CLUSTER_NOTE, "the old name of the build cluster"),
    row("scan_file: comment-start", "zlib", "comment-start", ZLIB_LIB + "Comment.v", "a comment starts after a blank",
        owner="pack"),
    row("passed_comments: a comment that a change adds to a fuzz target that a release took from the public repository",
        "zlib", "comment-start", AD_LIB + "Taken.v", "a comment starts after a blank", tree="taken", owner="change"),
    row("per-file text rules of a file outside projects/", CROSS, "private-data", "docs/x.md", "an e-mail address"),
    row("per-file text rules of the stream's tools (internal_only)", CROSS, "private-data", "dev/stream/x.md",
        "an access token"),
    row("scan_internal_secrets", CROSS, "private-data", "tools/enroll/creds.txt", "an access token"),
    row("apply_exceptions, an entry of a project", "zlib", "paths", lint.EXCEPTIONS,
        "private-data projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c that is not used", owner="rest"),
    row("apply_exceptions, an entry of a file outside projects/", CROSS, "paths", lint.EXCEPTIONS,
        "private-data docs/x.md that is not used", owner="rest"),
    row("apply_exceptions, an entry of a project that is not a subject", CROSS, "paths", lint.EXCEPTIONS,
        "private-data projects/gone/x.md that is not used", owner="rest"),
    row("apply_pending, a pending licence finding", "zlib", "licence", AD_LIB + "Gpl.v", "is neither licence",
        side="pending", owner="rest"),
    # the two rules of an entry that read the date are the cross-project part's, for every project's entries (R3)
    row("apply_pending, an entry past its due date that the change does not touch", CROSS, "paths", lint.EXCEPTIONS,
        "unit zlib/checksum_fuzzer: its licence series pending was due 2020-01-01", tree="changed", side="expired",
        owner="dated"),
    row("apply_pending, an entry past its due date, with no change to judge", CROSS, "paths", lint.EXCEPTIONS,
        "unit zlib/api-driver: its licence series pending was due %s" % TODAY.isoformat(), tree="late", owner="dated"),
    row("apply_pending, an entry of series #N past its due date whose unit has no licence finding", CROSS, "paths",
        lint.EXCEPTIONS, "unit zlib/checksum_fuzzer has no licence finding: its licence series #539", tree="late",
        owner="dated"),
    row("apply_pending, an entry of series pending whose unit has no licence finding", "zlib", "paths",
        lint.EXCEPTIONS, "unit zlib/checksum_fuzzer has no licence finding: its licence series pending", owner="rest"),
    row("apply_pending, a malformed entry", CROSS, "paths", lint.EXCEPTIONS,
        "an exception for licence-pending None must have exactly unit", owner="rest"),
    row("apply_pending, an entry of a removed project", CROSS, "paths", lint.EXCEPTIONS,
        "unit gone/fuzz_gone: its licence series pending was due 2020-01-01", owner="dated"),
    row("split_donors", "zlib", lint.READ_FROM_DONOR, ZLIB_LIB + "A/Moved.v", "which is another fuzz target's binary",
        side="donors", owner="rest"),
]
ACTION_INVENTORY = INVENTORY + [
    row("check_paths, per path: the bytes of a proof file", "json", "paths", JSON_LIB + "Pointer.v",
        "a Git LFS pointer", tree="bytes", owner="rest"),
    row("scan_file: a proof file that is not read as text", "json", "proofs", JSON_LIB + "Nul.v", lint.UNREAD_ROCQ,
        tree="bytes", owner="rest"),
    row("scan_file: cluster-word in a proof file", "json", "cluster-word", JSON_LIB + "Cluster.v",
        "the old name of the build cluster", tree="bytes", owner="rest"),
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


def mode_files(paths, project=None):
    """The sorted paths of paths (a tree's files) that a mode may open: for None, the cross-project mode, every path;
    for a project, its own files (lint.project_of), THIRD_PARTY, and the licence texts directly under LICENSES/."""
    return sorted(rel for rel in paths if project is None or lint.project_of(rel) == project
                  or rel == lint.THIRD_PARTY or os.path.dirname(rel) == "LICENSES")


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
            copy = copy_files(self.t.root, mode_files(self.paths, p), scratch(self))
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
                copy = copy_files(t.root, mode_files(paths, p), scratch(self))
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
            files = mode_files(self.paths, p)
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

    def test_a_link_that_only_another_projects_url_admits_is_judged_alike(self):
        """A link of a json file that only a URL of zlib's facts admits, written plain, with character references and
        in Markdown, and beside them a link that no fact admits: no run refuses either."""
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
        self.assertEqual(links(alone), [])

    def test_the_per_project_steps_read_only_the_release_values_of_the_input(self):
        """The values of release.yaml that the input file leaves out (of images all but
        builder) change, and no subject's part of the whole run moves: only the cross-project part reads them.  So the
        whole run's per-project steps give what they give from the input file's values alone, on a tree whose plants
        read release.yaml (the records of a release, the source bundles).  The control: images.builder, a value of the
        input file, moves json's part."""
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
        edit(self.t, "release.yaml", lambda r: r["images"].update(
            builder=["ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:" + "6" * 64]))
        _, moved = lint_run(self.t.root, **flags)
        self.assertNotEqual(counter(moved["json"], self.t.root), counter(after["json"], self.t.root))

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
    """The facts' URLs that admitting finds for a link (lint.fact_url_index), which the input file holds as fact_urls:
    each URL with the link's scheme, host and port whose path is a prefix of the link's that ends where a segment ends
    (lint._segment_prefix)."""
    # with and without a trailing /, a prefix that ends inside a segment, a link's whole path, the default port written
    # out, another port, scheme and host, and no URL
    KNOWN = ("https://example.org", "https://example.org/docs", "https://example.org/docs/", "https://example.org/do",
             "https://example.org/docs/page", "https://example.org/docs/page.html", "https://example.org/docs/a/b/",
             "https://Example.ORG:443/docs/a", "https://example.org:8443/docs", "http://example.org/docs",
             "https://other.example/docs", "not a url")

    def test_admitting_finds_the_urls_whose_path_is_a_segment_prefix_of_the_link_s(self):
        """A link that some of the URLs admit and others do not."""
        index = lint.fact_url_index(self.KNOWN)
        self.assertEqual(sorted(lint.admitting(urls.parse("https://example.org/docs/page.html"), index)),
                         ["https://example.org", "https://example.org/docs", "https://example.org/docs/",
                          "https://example.org/docs/page.html"])


class Subjects(unittest.TestCase):
    """The projects of a tree (lint.subjects, lint.project_of; plan D2)."""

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
# the changes of RULE_CHANGES that move another project's input file, and its per-project findings where a finding is
# named, so that a path of each must be in that project's rule: {change: (the project, the start of a finding its run
# gains, or None)}.  Row 12's controls fail on them: a rule of mode_files alone on zlib's homepage, which json's input
# file holds through json's fact_urls, and a rule that leaves out the old layout's folders on json's move, which makes
# the facts layout of zlib's input file old
RULE_MOVES = {
    "zlib's homepage": ("json", None),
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
        input file, and its findings where RULE_MOVES names a finding."""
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
                        self.assertNotEqual(inputs[p + ".json"], base_inputs[p + ".json"],
                                            "the change leaves %s's input file the same" % p)
                        if RULE_MOVES[name][1] is not None:
                            gained = sorted(s for k, s in self.findings(u.root, p, d)[False] - base_found[p][False]
                                            if k == "findings")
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
                self.assertLessEqual(set(mode_files(self.paths, p)), rule)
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

    def test_a_missing_input_file_or_one_that_is_not_json_is_refused(self):
        self.lint_inputs()
        rc, out = self.project("--project", "json")
        self.assertEqual(rc, 0, out)
        zlib, json_file = (load_json(os.path.join(self.inputs, p + ".json")) for p in ("zlib", "json"))
        cases = {"a missing file": {"zlib": zlib},
                 "not JSON": {"zlib": "not json\n", "json": json_file}}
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
    """A tree with no file, and a git that will not list the files."""

    def test_a_tree_with_no_file_finds_nothing(self):
        root = scratch(self)
        self.assertEqual(lint.subjects(lint.walk(root)), [])
        self.assertEqual(write_inputs(root, scratch(self)), [])
        for mode in ({}, {"cross": True}):
            with self.subTest(mode=mode or "whole"):
                run, parts = lint_run(root, skeleton=True, **mode)
                self.assertEqual([str(f) for f in run["findings"]], [])
                self.assertEqual([str(f) for f in parts[None]["findings"]], [])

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


# ------------------------------------------------------------------------------------- lint by packs
#
# A pack of proof files is read with no fact of the tree: each rule that needs one is a function that reads the text
# into rows and one that judges the rows, and today's function calls both.  The expected findings below are fixed
# texts, so that a change of both halves cannot hide a loss.

UNIT = "projects/zlib/checksum_fuzzer/"
PROOF = UNIT + "proofs/lib/A.v"
HIDDEN = "https://github.com/theorem-labs/" + "some-private-repository"
HOST = "build7" + ".internal"
IP = "10" + ".1.2.3"
ORG = "theorem-" + "labs/"
IMAGE = "ghcr.io/" + ORG + "tool"
SHAPES = ["private-data %s:%s" % (PROOF, f) for f in (
    "1: a host path (key 9997adee761e8c2e)", "1: an access token (key ba94fef946060f5e)",
    "1: a private address (key 8e099943f7370d7e)", "1: a private host name (key b5faa32791942bcc)",
    "2: an e-mail address (key 72497f475e4f76d0)")]


def through_json(rows):
    """rows as a pack's file gives them back."""
    return json.loads(json.dumps(rows))


def said(findings):
    return [str(f) for f in findings]


class RowsEqualScan(unittest.TestCase):
    """For a rule that needs a fact: today's function, and the judge over the rows that a pack's file gives back,
    give the same fixed findings, in their order, for each distinction that a fact makes."""

    maxDiff = None

    def both(self, scan, rows, judge, expected):
        self.assertEqual(said(scan()), expected, "today's function")
        kept = through_json(rows())
        self.assertEqual(kept, rows(), "a pack's file does not give the rows back")
        self.assertEqual(said(judge(kept)), expected, "the judge over a pack's rows")

    def shapes(self, text, expected, where=PROOF, read=None, **known):
        read = read or {}
        self.both(lambda: lint.scan_shapes(text, where, **read, **known), lambda: lint.shape_rows(text, where, **read),
                  lambda rows: lint.judge_shapes(rows, where, **known), expected)

    def test_shapes_of_a_project_s_own_library(self):
        text = "(* %ssecret-lib and %sother-lib *)\n(* %ssecret-lib again *)\n" % ((ORG,) * 3)
        secret, other = ("private-data %s:%%d: a private repository's name (key %s)" % (PROOF, key)
                         for key in ("c7e1846c388a1661", "1e2cb8aa0d2cca54"))
        self.shapes(text, [secret % 1, other % 1, secret % 2])
        self.shapes(text, [other % 1], own_library=lambda no: frozenset({"secret-lib"}))
        self.shapes(text, [other % 1, secret % 2],
                    own_library=lambda no: frozenset({"secret-lib"} if no == 1 else ()))

    def test_shapes_of_the_port_s_internal_copy(self):
        name = lint.schema.INTERNAL_PORT_REPOSITORY
        text = "repository: %s\nnote: %s\n" % (name, name)
        found = ["private-data x.yaml:%d: a private repository's name (key fcc040637ad1a6fe)" % no for no in (1, 2)]
        self.shapes(text, found, where="x.yaml")
        self.shapes(text, found[1:], where="x.yaml", internal_port_lines=frozenset({1, 2}))
        self.shapes(text, [], where="x.yaml", internal_port_source=True)

    def test_an_exempt_name_hides_no_later_one(self):
        """One name in two cases on a line: a name that the project may write is not the first of its text."""
        text = "(* %ssecret-lib %sSecret-Lib *)\n" % (ORG, ORG.title())
        self.shapes(text, ["private-data %s:1: a private repository's name (key %s)" % (PROOF, "c7e1846c388a1661")])
        self.shapes(text, [], own_library=lambda no: frozenset({"secret-lib"}))

    def test_shapes_with_no_fact(self):
        text = "(* %s %s /home" "/ana/x %s\n   write to %s *)\n" % (HOST, IP, TOKEN, MAIL)
        self.shapes(text, SHAPES)
        self.shapes(text, SHAPES[:2], read=dict(source=True))
        self.shapes(text, SHAPES[1:2], read=dict(internal=True))

    def test_the_lines_of_an_upstream_notice(self):
        """A row of the third-party table blanks the lines of its author's notice, and no other line."""
        text = "(* %s *)\n(* %s cold/a *)\n(* %s cold/b *)\n" % (MAIL, MAIL, MAIL)
        blanked = lint._blank_lines(text, 1, 2)
        mail = "private-data %s:%%d: an e-mail address (key %s)" % (PROOF, "72497f475e4f76d0")
        cold = ("private-data %s:%%d: a cold/ branch of this repository or a path in a lane's cold/ folder: cold/%%s "
                "(key %%s)" % PROOF)
        for notice, read, kept in ((None, text, (1, 2, 3)), ((1, 2), blanked, (3,))):
            with self.subTest(notice=notice):
                self.assertEqual(said(lint.scan_shapes(read, PROOF)), [mail % no for no in kept])
                self.assertEqual(said(lint.judge_shapes(through_json(lint.shape_rows(text, PROOF)), PROOF,
                                                        notice=notice)), [mail % no for no in kept])
                branches = [cold % row for row in ((2, "a", "283954d27488452b"), (3, "b", "33fa5b8d994a8014"))
                            if row[0] in kept]
                self.assertEqual(said(lint.scan_branch_names(read, PROOF)), branches)
                self.assertEqual(said(lint.judge_branches(through_json(lint.branch_rows(text)), PROOF, notice)),
                                 branches)

    def test_links(self):
        text = ("(* %s and %s again *)\n(* https://%s/x and https://example.org/ *)\n(* %s *)\n"
                % (HIDDEN, HIDDEN, HOST, IMAGE))
        own = "links %s:1: a link that is not allowed: %s" % (PROOF, HIDDEN)
        rest = ["links %s:2: a link that is not allowed: https://%s/x" % (PROOF, HOST),
                "links %s:3: an image that is not one of ours: %s" % (PROOF, IMAGE)]
        for library, expected in ((frozenset(), [own] + rest), (frozenset({"some-private-repository"}), rest),
                                  (frozenset({"another"}), [own] + rest)):
            with self.subTest(library=library):
                self.both(lambda: lint.scan_links(text, PROOF, own_library=lambda no: library),
                          lambda: lint.link_rows(text, PROOF),
                          lambda rows: lint.judge_links(rows, PROOF, own_library=lambda no: library), expected)

    def test_a_row_of_the_third_party_table(self):
        """The row's pin, the text of its licence and the lines of its notice."""
        digest = "d" * 64
        row = {"path": PROOF, "sha256": digest, "spdx": "LGPL-2.1-or-later", "notice": {"first": 1, "last": 1},
               "upstream": {"repository": "coq-community/huffman", "commit": "c" * 40}}
        licence_text = "LICENSES/coq-community-huffman-LICENSE"
        no_text = ("licence %s: a third-party proof file under LGPL-2.1-or-later has that licence's text in the tree, "
                   "at %s, whose bytes lint pins: the tree holds no file there (docs/adding-a-proof.md, requirement 7)"
                   % (PROOF, licence_text))
        other = ("licence %s: a third-party proof file is the bytes its row of tools/oft/third-party-proofs.yaml "
                 "pins: this file's SHA-256 is %s, the row's %s (docs/adding-a-proof.md, requirement 7)"
                 % (PROOF, digest, "a" * 64))
        beyond = ("licence %s: its row of tools/oft/third-party-proofs.yaml gives lines 1 to 3 as the upstream "
                  "author's notice, and the file has 2 lines" % PROOF)
        cases = ((None, True, [], None, None), (row, True, [], (1, 1), "LGPL-2.1-or-later"),
                 (row, False, [no_text], (1, 1), "LGPL-2.1-or-later"),
                 (dict(row, sha256="a" * 64), True, [other], None, lint._REFUSED),
                 (dict(row, notice={"first": 1, "last": 3}), True, [beyond], (1, 3), lint._REFUSED))
        for given, there, expected, notice, licence in cases:
            with self.subTest(row=given, there=there):
                found, lines, gives = lint.judge_row_licence(digest, 2, PROOF, given, lambda rel: there and
                                                             rel == licence_text)
                self.assertEqual((said(found), lines, gives), (expected, notice, licence))

    def test_the_tokens_of_a_text_have_its_comments(self):
        """_comment_tokens keeps what rocq.strip reads of a text, whichever of its lines are blanked."""
        for text in ('(* a "*)" b\n  x "(*" y *) z\n"q""r" (* s *)\n', '"a" "b""c"\n(*)*) (**) *)\n',
                     'a (* b\n"\n*)\n" c\n', "( * ) (*(*\n*)\nx y\n*) d\n"):
            tokens = lint._comment_tokens(text)
            lines = text.count("\n")
            self.assertEqual(tokens.count("\n"), lines)
            for notice in [None] + [(a, b) for a in range(1, lines + 1) for b in range(a, lines + 1)]:
                with self.subTest(text=text, notice=notice):
                    read, kept = [x if notice is None else lint._blank_lines(x, *notice) for x in (text, tokens)]
                    marked = [[no for no, line in enumerate(x.split("\n"), 1) if re.search(r'\(\*|\*\)|"', line)]
                              for x in (read, kept)]
                    self.assertEqual(marked[1], marked[0])
                    self.assertEqual([no in lint._lines_with_no_comment(kept) for no in marked[0]],
                                     [no in lint._lines_with_no_comment(read) for no in marked[0]])

    def test_a_proof_file_whole(self):
        """scan_file of a proof file is judge_proof over proof_rows, and the internal tree alone reads cluster-word."""
        t = Tree()
        self.addCleanup(t.close)
        rel = PROOF
        text = "(* a build %s, %s *)\nLemma x : True. Proof. Admitted.\n" % (WORD, HIDDEN)
        t.write(rel, text)
        loaded = facts.load(t.root)
        cluster = ("cluster-word %s:1: says \"%s\", the old name of the build cluster; write \"build cluster\" or "
                   "\"cluster\" (Dispatch issue OSSV-665) (key %s)" % (rel, WORD, "03a32b3c3eefec56"))
        rest = ["private-data %s:1: a private repository's name (key %s)" % (rel, "540e42b0352c2f6c"),
                "links %s:1: a link that is not allowed: %s" % (rel, HIDDEN),
                "proofs %s:2: 'Admitted' is not allowed in a proof" % rel]
        for internal, expected in ((True, [cluster] + rest), (False, rest)):
            with self.subTest(internal=internal):
                found, read, bare = lint.scan_file(t.root, rel, loaded, frozenset(), internal_tree=internal)
                self.assertEqual((said(found), read, bare), (expected, True, True))
                found, bare = lint.judge_proof(rel, through_json(lint.proof_rows(rel, text)), loaded,
                                               internal_tree=internal)
                self.assertEqual((said(found), bare), (expected, True))
        self.assertEqual((said(lint.judge_proof(rel, None, loaded)[0])), ["proofs %s: %s" % (rel, lint.UNREAD_ROCQ)])


# ------------------------------------------------------------------------------------- the actions of the build

NO_DUE = datetime.date(2000, 1, 1)   # before every due date: the rules of a late entry are the dated action's


def blob_id(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def read_files(listing, root):
    """The reader that the actions give lint.main, as buck2/rules/lint/read_files.py has it."""
    for path in load_json(listing):
        place = os.path.join(root, path)
        if os.path.islink(place) or not os.path.isfile(place):
            raise ValueError("%s: not a regular file" % path)
        with open(place, "rb") as f:
            data = f.read()
        yield path, "100755" if os.stat(place).st_mode & 0o100 else "100644", blob_id(data), data


def files_of(root):
    """{path: (git mode, blob id)} of the files of the tree at root."""
    files = {}
    for rel in lint.walk(root):
        with open(os.path.join(root, rel), "rb") as f:
            files[rel] = ("100755" if os.stat(f.name).st_mode & 0o100 else "100644", blob_id(f.read()))
    return files


def to_new_layout(t):
    """Move each file of t to its place in the per-project layout, which alone the packs know."""
    for rel in lint.walk(t.root):
        to = layout.canonical(rel)
        if to != rel:
            os.makedirs(os.path.dirname(t.path(to)), exist_ok=True)
            os.rename(t.path(rel), t.path(to))
    for top in layout.OLD_TOPS:
        for dp, dns, fns in os.walk(t.path(top), topdown=False):
            if not os.listdir(dp):
                os.rmdir(dp)


class AnswersOf:
    """A public reader that writes down each answer it gives, in the form of the answers file."""

    def __init__(self, public):
        self.public, self.answers = public, {k: [] for k in lint.PUBLIC_METHODS}

    def _ask(self, method, call, specs=None, *args):
        row = {"repository": args[0], "commit": args[1], "specs": specs}
        try:
            row["answer"] = call(*args)
        except lint.model.ModelError as e:
            row["error"] = str(e)
        if row not in self.answers[method]:
            self.answers[method].append(row)
        if "error" in row:
            raise lint.model.ModelError(row["error"])
        return row["answer"]

    def containing(self, url, commit):
        return self._ask("containing", self.public.containing, None, url, commit)

    def required_tree(self, url, commit):
        return self._ask("required_tree", self.public.required_tree, None, url, commit)

    def cut_sha256(self, url, commit, specs):
        return self._ask("cut_sha256", lambda u, c: self.public.cut_sha256(u, c, specs),
                         list(specs) if specs else None, url, commit)

    def required_cut(self, url, commit, root, read=None):
        return self._ask("required_cut", lambda u, c: self.public.required_cut(u, c, root, read), None, url, commit)

    def close(self):
        self.public.close()


class Build:
    """The lint actions of the build over the tree at root, each run as its rule runs it (lint.main): the packs, the
    two phases, and their inputs, in a directory of their own."""

    def __init__(self, test, root, public=None, release=False, parts=1):
        self.test, self.root, self.dir, self.release = test, root, scratch(test), release
        self.kind = "internal" if os.path.isdir(os.path.join(root, lint.PUBLISH_DIR)) else "public"
        with open(self.path("tree.txt"), "w") as f:
            f.write(self.kind + "\n")
        self.files, self.layers = files_of(root), [root]
        self.list_files("paths", self.files)
        put_json(self.path("facts.json"), lint.facts_paths(self.files))
        self.extra = []
        if release:
            answers = AnswersOf(public)
            tree = facts.load(root)
            lint.check_model(tree, answers), lint.check_pins(tree, answers)
            with open(lint.model.DATA, "rb") as f:
                put_json(self.path("answers.json"), dict(answers.answers, format=lint.PUBLIC_FORMAT,
                                                         model_yaml_sha256=hashlib.sha256(f.read()).hexdigest()))
            self.extra = ["--release"]
        self.packs = {}   # {(unit, part): the pack's file}
        self.make_packs(parts)

    def make_packs(self, parts):
        units = collections.defaultdict(list)
        for rel in self.files:
            if lint.is_packed(rel):
                units["/".join(rel.split("/")[1:3])].append(rel)
        for unit, rels in sorted(units.items()):
            for part in range(parts):
                self.pack(unit, part, sorted(rels)[part::parts])

    def path(self, name):
        return os.path.join(self.dir, name)

    def list_files(self, name, files):
        with open(self.path(name), "w") as f:
            f.write("".join("%s blob %s\t%s\0" % (mode, oid, rel) for rel, (mode, oid) in sorted(files.items())))

    def pack(self, unit, part, rels):
        if not rels:
            return
        put_json(self.path("list.json"), rels)
        out = self.path("pack-%s-%d.jsonl" % (unit.replace("/", "-"), part))
        self.run("pack", "--root", self.root, "--unit", unit, "--part", str(part), "--files", self.path("list.json"),
                 "--out", out)
        self.packs[unit, part] = out

    def main(self, *argv):
        """(exit status, stdout, stderr) of lint.main."""
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = lint.main([str(a) for a in argv], read_files=read_files)
        return code, out.getvalue(), err.getvalue()

    def run(self, *argv):
        code, out, err = self.main(*argv)
        self.test.assertEqual(code, 0, err)
        return out

    def common(self):
        return ["--tree", self.path("tree.txt"), "--paths", self.path("paths")]

    def layer_argv(self):
        return [x for layer in self.layers for x in ("--layer", layer)]

    def files_argv(self):
        return (["tree", "--phase", "files", *self.layer_argv(), "--out", self.path("files.json")] + self.common()
                + self.extra + (["--answers", self.path("answers.json")] if self.release else []))

    def rest_argv(self, part):
        """The action of the rest phase that judges the steps of part."""
        put_json(self.path("packs.json"), [self.packs[k] for k in sorted(self.packs)])
        return (["tree", "--phase", "rest", "--part", part, *self.layer_argv(), "--out", self.path(part + ".json"),
                 "--packs", self.path("packs.json")] + self.common() + self.extra)

    def rest_parts(self, *more):
        """Run each action of the rest phase that judges, with the arguments more."""
        for part in lint.REST_PARTS:
            self.run(*self.rest_argv(part), *more)

    def join_argv(self):
        """The one that settles what both phases found."""
        return ["join", "--files-report", self.path("files.json"), "--facts-paths", self.path("facts.json"), "--out",
                self.path("rest.json"), "--coverage-out", self.path("coverage.jsonl"), "--late", self.path("late.json"),
                *self.common(), *(self.path(part + ".json") for part in lint.REST_PARTS)]

    def files_report(self):
        self.run(*self.files_argv())
        return load_json(self.path("files.json"))

    def join_report(self):
        self.run(*self.join_argv())
        return load_json(self.path("rest.json"))

    def rest_report(self):
        self.rest_parts()
        return self.join_report()

    def report(self):
        """The tree report of the two phases."""
        self.files_report()
        return self.rest_report()

    def pack_findings(self):
        """The findings of the rules that need no fact, as the packs hold them."""
        out = []
        for pack in self.packs.values():
            with open(pack) as f:
                for line in list(f)[1:]:
                    text = json.loads(line)["text"]
                    out += [str(lint.Finding(*r)) for r in (text["proof"] + text["every"] if text else ())]
        return out


class CutBuild(Build):
    """The lint actions of the build over a cut, whose files stand at root.  The actions read none of them there: the
    cut gives its list, and the folder late with each file that is neither a proof nor source's; source, the tree that
    the cut was made from, gives its files and its packs; and the proofs that public main (main) alone has make packs
    of their own."""

    def __init__(self, test, root, source, main, **kw):
        self.source, self.main_root = Build(test, source, parts=2), main
        super().__init__(test, root, **kw)

    def make_packs(self, parts):
        self.packs, self.held, self.cut_paths = dict(self.source.packs), ["zlib/api-driver"], sorted(self.files)
        heads, self.main_files, self.rows, public = self.source.files, files_of(self.main_root), [], {}
        for rel, entry in sorted(self.files.items()):
            origin = "head" if heads.get(rel) == entry else "public" if self.main_files.get(rel) == entry else "written"
            self.rows.append([rel, *entry, origin])
            if origin != "head" and not lint.is_packed(rel):
                copy_files(self.root, [rel], self.path("late/new"))
                copy_files(self.main_root, [rel] * (rel in self.main_files), self.path("late/old"))
        put_json(self.path("paths"), {"tree": "0" * 40, "files": self.rows})
        put_json(self.path("facts.json"), lint.facts_paths(heads))
        self.layers = [self.path("late/new"), self.source.root]
        for rel in sorted(self.main_files):
            if lint.is_packed(rel) and heads.get(rel) != self.main_files[rel]:
                public.setdefault(rel.split("/")[1], []).append(rel)
        self.put_blobs()
        self.public = {}
        for project, rels in sorted(public.items()):
            folder = self.path("public/" + project)
            copy_files(self.main_root, rels, folder + "/new")
            put_json(folder + "/list.json", rels)
            self.public[project] = self.path("public-packs/" + project)
            self.run("packs", "--root", folder + "/new", "--files", folder + "/list.json", "--per-part", "2",
                     "--out", self.public[project])

    def put_blobs(self, without=None):
        """The archive of the files of public main, no proofs, that source lacks or has otherwise, but for without."""
        rels = {entry[1]: rel for rel, entry in self.main_files.items()
                if not lint.is_packed(rel) and self.source.files.get(rel) != entry and rel != without}
        with open(self.path("public.blobs"), "wb") as f:
            for oid, rel in sorted(rels.items()):
                data = pathlib.Path(self.main_root, rel).read_bytes()
                f.write(b"%s blob %d\n%s" % (oid.encode(), len(data), data))

    def packs_argv(self):
        put_json(self.path("cut-packs.json"), [self.packs[k] for k in sorted(self.packs)] + list(self.public.values()))
        return ["--packs", self.path("cut-packs.json")]

    def rest_argv(self, part):
        return super().rest_argv(part) + self.packs_argv() + ["--cut"]

    def join_argv(self):
        put_json(self.path("held.json"), self.held)
        put_json(self.path("cut-paths.json"), self.cut_paths)
        return super().join_argv() + ["--cut", "--held-units", self.path("held.json"), "--cut-paths",
                                      self.path("cut-paths.json")]

    def change_argv(self):
        self.list_files("main.paths", self.main_files)
        return (["change", "--cut", "--base-paths", self.path("main.paths"), "--old", self.path("late/old"),
                 "--old-blobs", self.path("public.blobs"), "--out", self.path("change.json")] +
                self.common() + self.layer_argv() + self.packs_argv())


API = "projects/zlib/api-driver/"
FINDING = "projects/zlib/checksum_fuzzer/findings/stand-in-abort/finding.yaml"


def cut_of(test, proofs_from_source=False):
    """(the tree of a cut, the flags of a run of it, its CutBuild).  The cut leaves out the internal folder, a proof of
    json, the one proof of a fuzz target and the licence-pending entries; it takes the fuzz target API from public
    main, whose proofs are another one at a path that the source has too, one that the source lacks, executable, and one
    that both have; it writes a fact, the list of exceptions and a file of API; and it copies from the source a finding
    that public main has otherwise.
    proofs_from_source: API's proofs folder is the source's, as release's --held-proofs-from-source has it, and the cut
    does not name API as taken."""
    source, main = Tree(), Tree()
    test.addCleanup(source.close), test.addCleanup(main.close)
    flags = {k: v for k, v in main_tree(source).items() if k in ("release", "public")}
    add_findings(source), add_findings(main)
    to_new_layout(source), to_new_layout(main)
    edit(source, FINDING, lambda y: y.update(summary="A stand-in finding, which the source tells in other words."))
    for t, taken in ((source, "Definition x := 1(* zero *).\nDefinition y := 1(* one *).\n"),
                     (main, "Definition x := 0(* zero *).\n")):
        t.write(API + "proofs/lib/Taken.v", taken)
        t.write(API + "proofs/lib/Alike.v", GPL)
        t.write(API + "shape/Late.v", "Definition %s := 0.\n" % ("x" if t is main else "y"))
    source.write(API + "proofs/lib/Source.v", GPL)
    source.write("projects/zlib/private/proofs/lib/Private.v", GPL)
    main.write(API + "proofs/lib/Public.v", GPL)
    os.chmod(main.path(API + "proofs/lib/Public.v"), 0o755)
    main.write(API + "README.md", "write to %s\n" % MAIL)
    put_exceptions(main, [])
    cut = tree_copy(test, source)
    for folder in (lint.PUBLISH_DIR, "projects/zlib/private", API):
        shutil.rmtree(cut.path(folder))
    shutil.copytree(main.path(API), cut.path(API))
    if proofs_from_source:
        shutil.rmtree(cut.path(API + "proofs"))
        shutil.copytree(source.path(API + "proofs"), cut.path(API + "proofs"))
    os.remove(cut.path("projects/json/fuzzer-parse_bjdata/proofs/lib/Mail.v"))
    taken = [] if proofs_from_source else ["zlib/api-driver"]
    edit(cut, lint.EXCEPTIONS, lambda y: y.update(taken_from_public=taken, exceptions=[
        e for e in y["exceptions"] if e["rule"] != lint.PENDING]))
    edit(cut, "release.yaml", lambda r: r["counts"].update(available=6))
    cut.write(API + "shape/Late.v", "Definition x := 0(* a comment of the cut *).\n")
    return cut, flags, CutBuild(test, cut.root, source.root, main.root, **flags)


def of_checkout(f, root):
    """A finding of a run of the checkout at root as a report of the actions has it, its paths from the tree's top."""
    return str(f).replace(root + "/", "").replace(root, ".")


def report_counter(report):
    """Counter of (list, text) over the parts of a tree report, as counter gives it of a run."""
    return collections.Counter((k, line) for part in report["parts"].values() for k in LISTS for line in part[k])


def built(test, name, **kw):
    """(the fixture tree of ACTION_TREES[name] in the per-project layout, the flags of a run of it that judges no change
    and has no late entry, its Build)."""
    t = Tree()
    test.addCleanup(t.close)
    flags = {k: v for k, v in ACTION_TREES[name](t).items() if k in ("release", "public")}
    if os.path.isdir(t.path(lint.PUBLISH_DIR)):   # git holds no empty folder
        t.write(lint.PUBLISH_DIR + "/needles.txt", "a needle\n")
    if name != "taken":
        to_new_layout(t)
    return t, flags, Build(test, t.root, **flags, **kw)


class RuleOwners(unittest.TestCase):
    """Each rule of a run has an action of the build that judges it (lint.STEPS), and each planted finding stands in the
    output of its owner alone."""

    # the check_ and scan_ functions of a run that judge a part of a step: {function: its step}
    PARTS = {"check_ledger": "check_changes", "scan_provenance_paths": "check_provenance_paths", **dict.fromkeys((
        "scan_branch_names", "scan_build_file", "scan_cluster_word", "scan_comment_start", "scan_every_rocq",
        "scan_files", "scan_links", "scan_notation_strings", "scan_pinned", "scan_port_manifest",
        "scan_project_rocq", "scan_prop_ext", "scan_sealed_modules", "scan_selectors", "scan_shapes",
        "scan_skip_qed", "scan_third_party_text", "scan_universes", "scan_with_definition", "scan_proof",
        "scan_wall_clock"), "scan_file")}
    # what no action of the lint runs: the rule held, which the scan for held names and the cut's own check judge, and
    # the bound on a run's memory
    ELSEWHERE = {"check_held", "check_rss"}

    def without_owner(self, code):
        """The check and scan functions, of lint or of a module that it imports, that a run of the checkout reaches
        in code, the parsed lint.py, and that neither STEPS nor PARTS knows."""
        bound, imported = {}, set()
        for node in code.body:
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                imported.update(a.asname or a.name.split(".")[0] for a in node.names)
            targets = node.targets if isinstance(node, ast.Assign) else [node]
            for name in [getattr(t, "name", getattr(t, "id", None)) for t in targets]:
                bound[name] = node
        reached, todo = set(), ["_run"]
        while todo:
            for node in ast.walk(bound[todo.pop()]):
                name = (node.id if isinstance(node, ast.Name) and node.id in bound.keys() | imported else
                        "%s.%s" % (node.value.id, node.attr)
                        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) else None)
                if name is not None and name not in reached:
                    reached.add(name)
                    todo += [name] * (name in bound)
        known = {step for step, _ in lint.STEPS} | set(self.PARTS) | self.ELSEWHERE
        return sorted(n for n in reached - known if re.search(r"(?:^|\.)(?:check|scan)(?:_|$)", n))

    def test_each_rule_of_a_run_has_an_owner(self):
        """A rule that is added to a run of the checkout alone would pass each action of the build unread: name it in
        STEPS with the action that runs it, or in PARTS when it is a part of a step that the actions run."""
        with open(lint.__file__, encoding="utf-8") as f:
            source = f.read()
        self.assertEqual(self.without_owner(ast.parse(source)), [])
        self.assertEqual(set(self.PARTS.values()) - {step for step, _ in lint.STEPS}, set())
        for caller, added, call, expected in (
                ("_run", "def check_new(tree): return []", "check_new(tree)", ["check_new"]),
                ("_fact_steps", "def check_new(tree): return []", "check_new(tree)", ["check_new"]),
                ("scan_file", "def scan_new(text): return []", "scan_new(text)", ["scan_new"]),
                ("_run", "NEW = (rules.check_new,)", "[f(tree) for f in NEW]", ["rules.check_new"]),
                ("_run", "def check_new(tree): return []", "None", []),
                ("rest_part", "def check_new(tree): return []", "check_new(tree)", [])):
            with self.subTest(caller=caller, call=call):
                code = ast.parse(source)
                next(n for n in code.body if getattr(n, "name", None) == caller).body += ast.parse(call).body
                code.body += ast.parse(added).body
                self.assertEqual(self.without_owner(code), expected)

    def test_each_row_stands_in_its_owner_alone(self):
        for name in ACTION_TREES:
            rows = [r for r in ACTION_INVENTORY if r.tree == name and r.owner in ("files", "rest", "pack")]
            if not rows:
                continue
            t, _, build = built(self, name)
            report = build.report()
            judged = {"files": [str(lint.Finding(*f)) for _, _, f in load_json(build.path("files.json"))["findings"]],
                      "pack": build.pack_findings()}
            for r in rows:
                with self.subTest(step=r.step):
                    where = layout.canonical(r.where)

                    def holds(lines):
                        return len([x for x in lines if x.split(" ", 1)[0] == r.rule and r.phrase in x
                                    and x.split(" ", 1)[1].startswith((where + ":", where + ": "))])
                    key = "" if r.mode == CROSS else r.mode
                    self.assertEqual(holds(report["parts"][key][r.side]), 1, "the report")
                    self.assertEqual({k: holds(v) for k, v in judged.items()},
                                     {k: int(k == r.owner) for k in judged}, "the actions before it")

    def test_a_step_that_no_action_runs_fails_the_rest(self):
        """The rest phase takes a files report only when it ran each step that STEPS gives the files phase, once."""
        _, _, build = built(self, "build-files")
        whole = build.files_report()
        build.rest_parts()
        for change, what in (
                (lambda r: [e for e in r if e[0] != "check_build_files"], "check_build_files of the tree did not run"),
                (lambda r: r + [e for e in r if e[0] == "check_enrolled"], "check_enrolled of the tree ran twice"),
                (lambda r: r + [["check_sources", "tree", 1, None]], "check_sources of the tree is another action's")):
            with self.subTest(what=what):
                put_json(build.path("files.json"), dict(whole, executed=change(whole["executed"])))
                code, _, err = build.main(*build.join_argv())
                self.assertEqual(code, 2)
                self.assertIn(what, err)

    def test_a_step_of_the_join_that_it_does_not_run_is_refused(self):
        _, _, build = built(self, "build-files")
        with mock.patch.dict(lint.STEPS, {("check_new", "tree"): "join"}):
            build.files_report()
            build.rest_parts()
            code, _, err = build.main(*build.join_argv())
        self.assertEqual((code, "check_new of the tree did not run" in err), (2, True), err)

    def test_the_places_of_a_made_from_record(self):
        top = "projects/p/h/proofs/provenance/"
        folder = top + "evidence/licence/"
        for paths, refused in (
                ([folder + "made_from.py", folder + "made-from.tsv"], []),
                ([], []), (["projects/p/h/source/made_from.py", "dev/licence/made_from.py"], []),
                ([folder + "made_from.py"], [folder + "made_from.py"]),
                ([folder + "made-from.tsv"], [folder + "made-from.tsv"]),
                ([top + "port/made_from.py", top + "made-from.tsv"], [top + "made-from.tsv", top + "port/made_from.py"])):
            with self.subTest(paths=paths):
                self.assertEqual([(f.rule, f.where) for f in lint.check_made_from_places(paths)],
                                 [("paths", rel) for rel in refused])


class PacksEqualTheWholeRun(unittest.TestCase):
    """The packs, the files phase and the rest phase together give the four lists of oft lint over the same tree, on
    each planted tree, in the internal and the public form."""

    maxDiff = None

    def equal(self, t, flags, build):
        whole, parts = lint_run(t.root, today=NO_DUE, **flags)
        report = build.report()
        self.assertEqual(report["census"], [])
        self.assertEqual(report_counter(report),
                         collections.Counter((k, of_checkout(f, t.root)) for k in LISTS for f in whole[k]))
        self.assertEqual({k or "": {n: sorted(of_checkout(f, t.root) for f in part[n]) for n in LISTS}
                          for k, part in parts.items()}, report["parts"])
        self.assertNotIn(tempfile.gettempdir(), json.dumps(report))
        self.assertEqual((report["files"], report["packed"]),
                         (len(build.files), len([r for r in build.files if lint.is_packed(r)])))
        return report

    def test_each_tree(self):
        for name in ACTION_TREES:
            if name in ("sparse", "taken"):   # a checkout with files left out, and one in the old layout
                continue
            with self.subTest(tree=name):
                t, flags, build = built(self, name)
                report = self.equal(t, flags, build)
                planted = [r for r in ACTION_INVENTORY if r.tree == name and r.owner in ("files", "rest", "pack")]
                self.assertLessEqual(min(len(planted), 1), sum(report_counter(report).values()))

    def test_the_public_form(self):
        """A tree with no tools/publish/, whose exceptions list names a fuzz target taken from the public repository
        and one whose proofs folder the cut removed."""
        t = Tree()
        self.addCleanup(t.close)
        flags = {k: v for k, v in main_tree(t).items() if k in ("release", "public")}
        shutil.rmtree(t.path("tools/publish"))
        edit(t, lint.EXCEPTIONS, lambda y: y.update(taken_from_public=["zlib/api-driver"],
                                                    removed_by_cut=["gone/fuzz_gone"]))
        t.write(AD_LIB + "Taken.v", "Definition x := 0(* zero *).\n")
        to_new_layout(t)
        self.equal(t, flags, Build(self, t.root, public=flags["public"], release=True))

    def test_a_cut(self):
        """The packs of the tree that the cut was made from hold a proof that it leaves out and one that public main has
        with other bytes, and no one of them holds the proof that public main alone has."""
        cut, flags, build = cut_of(self)
        self.assertEqual({row[3] for row in build.rows}, {"head", "public", "written"})
        report = self.equal(cut, flags, build)
        self.assertEqual(report["held_units"], 1)
        said = "\n".join(line for _, line in report_counter(report))
        for rel, judged in (("proofs/lib/Public.v", True), ("README.md", True), ("proofs/lib/Source.v", False)):
            self.assertEqual(API + rel in said, judged, rel)
        with self.subTest(left_out="the packs of public main"):
            build.public = {}
            self.assertIn(API + "proofs/lib/Public.v", "\n".join(build.report()["census"]))

    def test_a_fault_in_each_rule_of_the_rest_phase_of_a_cut(self):
        report = self.equal(*cut_of(self, proofs_from_source=True))
        self.assertLessEqual({"proofs", "sources", "model-import", "provenance-path"},
                             {line.split(" ", 1)[0] for _, line in report_counter(report)})

    def test_a_cut_s_change(self):
        """What oft lint says of the commit that lays the cut over public main, with public pr.yml's flags, is in the
        two reports of the cut, but for which paths a release may touch, which the base's own tools judge."""
        for from_source, new in ((False, ["shape/Late.v:1"]), (True, [])):
            with self.subTest(from_source=from_source):
                found = self.change_of_cut(*cut_of(self, from_source))
                self.assertEqual([x.split(": ", 1)[0] for x in found], ["comment-start " + API + x for x in new])

    def change_of_cut(self, cut, _, build):
        report = build.report()
        build.run(*build.change_argv())
        change = load_json(build.path("change.json"))
        self.assertEqual(change["census"], [])
        t = tree_copy(self, types.SimpleNamespace(root=build.main_root))

        def lay(t):
            for name in os.listdir(t.root):
                if name != ".git":
                    path = t.path(name)
                    shutil.rmtree(path) if os.path.isdir(path) else os.remove(path)
            shutil.copytree(cut.root, t.root, dirs_exist_ok=True)
        base, changed, checkout = commit_base_and_head(self, t, lay)
        self.assertEqual(change["changed_files"], len(git(
            t.root, "diff", "--name-only", "--no-renames", base, "HEAD").splitlines()))
        with mock.patch.object(lint, "check_changes", lambda tree, changed, kind, base: lint.check_ledger(
                tree, changed, base)):
            whole, _ = lint_run(t.root, **dict(pr_yml_flags(base, changed, checkout), today=NO_DUE))
        said = {of_checkout(f, t.root) for f in whole["findings"]}
        own = {line for k, line in report_counter(report) if k == "findings"}
        self.assertEqual(sorted(said - own), change["findings"])
        return change["findings"]

    def test_one_exception_is_settled_once_over_both_phases(self):
        """An entry with count 1 clears the first of two equal findings of one file, wherever they were judged."""
        t = Tree()
        self.addCleanup(t.close)
        key = hashlib.sha256(MAIL.encode()).hexdigest()[:16]
        port = "projects/zlib/checksum_fuzzer/proofs/provenance/port/projects/zlib/"
        t.write(port + "A.v", "(* %s *)\n(* %s *)\n" % (MAIL, MAIL))
        t.write(port + "a.txt", "%s\n%s\n" % (MAIL, MAIL))
        put_exceptions(t, [{"path": port + n, "rule": "private-data", "key": key, "count": 1, "reason": "a test"}
                           for n in ("A.v", "a.txt")])
        to_new_layout(t)
        report = self.equal(t, {}, Build(self, t.root))
        found = [x for x in report["parts"]["zlib"]["findings"] if "an e-mail address" in x]
        self.assertEqual(sorted(x.split(": ", 1)[0] for x in found),
                         ["private-data %s%s:2" % (port, n) for n in ("A.v", "a.txt")])


class FilesReport(unittest.TestCase):
    """What the files phase writes, and what the join of the rest phase refuses of it."""

    def setUp(self):
        self.t, _, self.build = built(self, "bytes")
        self.report = self.build.files_report()

    def test_the_receipts_are_the_files_that_no_pack_reads(self):
        self.assertEqual([r[0] for r in self.report["reads"]],
                         sorted(rel for rel in self.build.files if not lint.is_packed(rel)))
        for rel, mode, oid, size in self.report["reads"]:
            self.assertEqual((mode, oid, size), self.build.files[rel] + (os.path.getsize(self.t.path(rel)),))

    def test_a_report_of_another_tree_is_refused(self):
        self.build.rest_parts()
        for change, what in (
                (dict(format="oft lint files v0"), "is no report of the files phase"),
                (dict(tree="public"), "is of the public tree"),
                (dict(paths_sha256="0" * 64), "is of another list of files"),
                (dict(release=True), "is of a release"),
                (dict(answers_sha256="0" * 64), "is of no release, and names an answers file"),
                (dict(text_files=0), "read no text file")):
            with self.subTest(what=what):
                put_json(self.build.path("files.json"), dict(self.report, **change))
                code, _, err = self.build.main(*self.build.join_argv())
                self.assertEqual((code, what in err), (2, True), err)

    def test_a_part_of_another_tree_is_refused(self):
        self.build.rest_parts()
        for name in lint.REST_PARTS:
            place = self.build.path(name + ".json")
            part = load_json(place)
            others = next([*key, 1, None] for key, of in lint.STEPS.items() if of in lint.REST_PARTS and of != name)
            for change, what in ((dict(format=self.report["format"]), place + ": is no part of the rest phase"),
                                 (dict(tree="public"), place + ": is of the public tree"),
                                 (dict(paths_sha256="0" * 64), place + ": is of another list of files"),
                                 (dict(release=True), " release"),
                                 (dict(executed=part["executed"][1:]), "did not run"),
                                 (dict(executed=part["executed"] + [others]), "is another action's")):
                with self.subTest(part=name, what=what):
                    put_json(place, dict(part, **change))
                    code, _, err = self.build.main(*self.build.join_argv())
                    self.assertEqual((code, what in err), (2, True), err)
            put_json(place, part)

    def test_a_part_over_other_packs_is_refused(self):
        packs = dict(self.build.packs)
        for name in lint.REST_PARTS:
            with self.subTest(part=name):
                self.build.rest_parts()
                self.build.packs.popitem()
                self.build.run(*self.build.rest_argv(name))
                self.build.packs = dict(packs)
                code, _, err = self.build.main(*self.build.join_argv())
                self.assertEqual((code, "is of other packs" in err), (2, True), err)

    def test_a_part_that_is_missing_or_there_twice_or_that_the_phase_does_not_have_is_refused(self):
        self.build.rest_parts()
        places = {name: self.build.path(name + ".json") for name in lint.REST_PARTS}
        argv = [x for x in self.build.join_argv() if x not in places.values()]
        for name, place in places.items():
            others = [p for p in places.values() if p != place]
            for given, what in ((others, "the part %s of the rest phase is missing" % name),
                                ([place, *others, place], "%s: is the part %s" % (place, name))):
                with self.subTest(what=what):
                    code, _, err = self.build.main(*argv, *given)
                    self.assertEqual((code, what in err), (2, True), err)
        foreign = self.build.path("x.json")
        for name in ("x", "join"):
            with self.subTest(foreign=name):
                put_json(foreign, dict(load_json(places["proofs"]), part=name, executed=[]))
                code, _, err = self.build.main(*argv, *places.values(), foreign)
                self.assertEqual((code, "%s: is the part %s" % (foreign, name) in err), (2, True), err)

    def test_a_finding_of_a_project_that_the_tree_does_not_hold_is_refused(self):
        """No part of the report is its project's, so the report would leave it out."""
        lost = ["paths", "projects/gone/README.md", "a planted finding", None]
        put_json(self.build.path("files.json"),
                 dict(self.report, findings=self.report["findings"] + [[0, "gone", lost]]))
        self.build.rest_parts()
        code, _, err = self.build.main(*self.build.join_argv())
        self.assertEqual((code, "no project gone" in err and str(lint.Finding(*lost)) in err), (2, True), err)

    def test_a_release_needs_the_answers(self):
        argv = self.build.files_argv()
        for more, what in ((["--release"], "--release needs --answers"),
                           (["--answers", self.build.path("tree.txt")], "--answers is a release's")):
            code, _, err = self.build.main(*argv, *more)
            self.assertEqual((code, what in err), (2, True), err)

    def test_an_answer_that_the_file_lacks_is_a_finding(self):
        t, flags, build = built(self, "main")
        answers = load_json(build.path("answers.json"))
        put_json(build.path("answers.json"), dict(answers, **{k: [] for k in lint.PUBLIC_METHODS}))
        found = [str(lint.Finding(*f)) for _, _, f in build.files_report()["findings"]]
        self.assertTrue([x for x in found if x.startswith("pins ") and "the public answers hold none" in x], found)

    def test_the_answers_are_of_this_release_and_the_report_names_them(self):
        _, _, build = built(self, "main")
        with open(build.path("answers.json"), "rb") as f:
            digest = hashlib.sha256(f.read()).hexdigest()
        report = build.files_report()
        self.assertEqual((report["answers_sha256"], self.report["answers_sha256"]), (digest, None))
        put_json(build.path("files.json"), dict(report, answers_sha256=None))
        build.rest_parts()
        code, _, err = build.main(*build.join_argv())
        self.assertEqual((code, "is of a release, and names no answers file" in err), (2, True), err)
        put_json(build.path("answers.json"), dict(load_json(build.path("answers.json")), model_yaml_sha256="0" * 64))
        code, _, err = build.main(*build.files_argv())
        self.assertEqual((code, "answers for another tools/oft/model.yaml" in err), (2, True), err)

    def test_the_kind_of_tree_is_the_list_s(self):
        for text, what in (("public\n", "holds tools/publish/, which the public tree has not"),
                           ("internal", "is neither"), ("", "is neither")):
            with self.subTest(text=text):
                with open(self.build.path("tree.txt"), "w") as f:
                    f.write(text)
                code, _, err = self.build.main(*self.build.files_argv())
                self.assertEqual((code, what in err), (2, True), err)


class Layers(unittest.TestCase):
    """lay_tree reads a file of a layer as it stands there: through no link."""

    REL, DATA = "a/b/c.txt", b"the listed bytes\n"

    def setUp(self):
        self.dir = scratch(self)
        self.listing = {self.REL: ("100644", blob_id(self.DATA)), "top.sh": ("100755", blob_id(b"#!/bin/sh\n"))}
        self.good = self.layer("good")
        self.layers = 0

    def layer(self, name):
        """A folder that holds the listed files."""
        root = os.path.join(self.dir, name)
        os.makedirs(os.path.join(root, "a/b"))
        for rel, data, mode in ((self.REL, self.DATA, 0o644), ("top.sh", b"#!/bin/sh\n", 0o755)):
            with open(os.path.join(root, rel), "wb") as f:
                f.write(data)
            os.chmod(f.name, mode)
        return root

    def lay(self, *layers, jobs=1):
        dest = tempfile.mkdtemp(dir=self.dir)
        rows = lint.lay_tree(layers, self.listing, dest, jobs)
        self.assertEqual(rows, [[self.REL, *self.listing[self.REL], len(self.DATA)],
                                ["top.sh", *self.listing["top.sh"], 10]])
        for rel, (mode, oid) in self.listing.items():
            with open(os.path.join(dest, rel), "rb") as f:
                self.assertEqual((blob_id(f.read()), os.lstat(f.name).st_mode & 0o777),
                                 (oid, 0o755 if mode == "100755" else 0o644))

    def test_plain_files(self):
        self.lay(self.good)
        self.lay(self.good, jobs=2)

    def test_the_next_layer_has_what_a_layer_lacks(self):
        """A layer lacks a path where it holds nothing, another file, a folder, or a file in the place of a folder."""
        def other(root):
            with open(os.path.join(root, self.REL), "wb") as f:
                f.write(b"other bytes\n")

        def folder(root):
            os.remove(os.path.join(root, self.REL))
            os.mkdir(os.path.join(root, self.REL))

        def file_above(root):
            shutil.rmtree(os.path.join(root, "a/b"))
            with open(os.path.join(root, "a/b"), "wb") as f:
                f.write(self.DATA)
        for change in (lambda root: shutil.rmtree(os.path.join(root, "a")), other, folder, file_above,
                       lambda root: os.chmod(os.path.join(root, self.REL), 0o755)):
            self.layers += 1
            layer = self.layer("lacks%d" % self.layers)
            change(layer)
            self.lay(layer, self.good)
            with self.assertRaisesRegex(lint.Refused, "no layer holds it"):
                self.lay(layer)

    def refused(self, plant, said, jobs):
        """lay_tree refuses the layer that plant changed, although the next one holds each listed file."""
        self.layers += 1
        layer = self.layer("bad%d" % self.layers)
        plant(layer)
        with self.assertRaises(lint.Refused) as e:
            self.lay(layer, self.good, jobs=jobs)
        self.assertIn(said, str(e.exception))
        self.assertIn(layer, str(e.exception))

    def link(self, rel, to):
        """A plant that puts a link to `to` at rel, in the place of what is there, which it moves to `to`, when that is
        a path of the layer."""
        def plant(root):
            at = os.path.join(root, rel)
            if os.path.isabs(to):
                shutil.rmtree(at) if os.path.isdir(at) else os.remove(at)
            else:
                os.rename(at, os.path.join(os.path.dirname(at), to))
            os.symlink(to, at)
        return plant

    def test_a_link(self):
        """A link is refused also where it leads to the listed bytes, at the file and at each folder above it."""
        for rel, to in ((self.REL, "moved"), (self.REL, os.path.join(self.good, self.REL)), ("a/b", "moved"),
                        ("a", "moved"), ("a", os.path.join(self.good, "a")), (self.REL, "/nonexistent/file"),
                        ("a", "/nonexistent/folder")):
            for jobs in (1, 2):
                with self.subTest(link=rel, to=to, jobs=jobs):
                    self.refused(self.link(rel, to), "%s: %s is a symbolic link" % (self.REL, rel), jobs)


class PackFields(unittest.TestCase):
    """What a pack holds, and that the judgments over the whole tree read it there."""

    maxDiff = None

    def failing_reads(self, n=40):
        """(path, mode, blob id, bytes) of n proof files, each with several findings, some of one line twice."""
        for i in range(n):
            data = ("(* %s, %s and %s; theorem-%s/secret-lib theorem-%s/secret-lib *)\n%sLemma x : True. Admitted.\n"
                    "Definition y := 0(* zero *). Definition z := 0(* zero *).\n"
                    % (MAIL, HIDDEN, HIDDEN, "labs", "labs", "Definition w := 1.\n" * (37 * i % 11))).encode()
            yield UNIT + "proofs/lib/F%03d.v" % i, "100644", blob_id(data), data

    def test_one_process_and_four_write_the_same_bytes(self):
        packs = {}
        for jobs in (1, 4):
            for size in (1, 300, 1 << 20):   # each file its own piece of work, some files, and all of them
                out = io.StringIO()
                with mock.patch.object(lint, "PACK_BYTES", size):
                    lint.write_pack("zlib/checksum_fuzzer", 0, self.failing_reads(), out, jobs)
                packs[jobs, size] = out.getvalue()
        self.assertEqual(len(set(packs.values())), 1)
        rows = [json.loads(line) for line in packs[4, 1].splitlines()[1:]]
        self.assertEqual([r["path"] for r in rows], [p for p, _, _, _ in self.failing_reads()])
        for row in rows:
            text = row["text"]
            self.assertEqual((len(text["shapes"]), len(text["links"]), len(text["proof"]), len(text["comments"])),
                             (5, 1, 1, 2), row["path"])

    def test_an_error_of_the_reader_or_of_a_file_ends_the_pack(self):
        def broken():
            yield from self.failing_reads(5)
            raise ValueError("projects/x: not a regular file")
        with mock.patch.object(lint, "PACK_BYTES", 1):
            for reads, what in ((broken(), "not a regular file"),
                                ((r[:3] + (None,) for r in self.failing_reads(5)), "NoneType")):
                with self.subTest(what=what), self.assertRaisesRegex((ValueError, TypeError), what):
                    lint.write_pack("zlib/checksum_fuzzer", 0, reads, io.StringIO(), 4)

    def test_a_pack_refuses_what_is_not_its_unit_s(self):
        rows = [("projects/zlib/checksum_fuzzer/proofs/lib/%s" % n, "100644", "0" * 40, b"") for n in ("A.v", "B.v")]
        for reads, what in (([], "no proof file"), (rows[::-1], "out of order"), (rows[:1] * 2, "out of order"),
                            ([("projects/zlib/other/proofs/lib/A.v",) + rows[0][1:]], "is no proof file of"),
                            ([("projects/zlib/checksum_fuzzer/proofs/lib/a.txt",) + rows[0][1:]],
                             "is no proof file of")):
            with self.subTest(what=what), self.assertRaisesRegex(lint.Refused, what):
                lint.write_pack("zlib/checksum_fuzzer", 0, iter(reads), io.StringIO())

    def test_a_file_over_its_cap(self):
        rel = UNIT + "proofs/lib/A.v"
        with mock.patch.object(lint.facts, "file_cap", lambda rel: 10):
            row = through_json(lint.file_rows(rel, b"From A Require B.\n(* theorem *)\n", "100644"))
        self.assertEqual((row["size"], row["text"], row["requires"], row["provenance"]), (32, None, None, None))
        with mock.patch.object(lint.facts, "file_cap", lambda rel: 10):
            self.assertEqual(said(lint.path_byte_findings(rel, row["size"], row["elf"], row["lfs"], None, {})),
                             ["paths %s: 32 bytes, over the 10-byte cap" % rel])

    def test_model_import_over_packs(self):
        """A partial name under the namespace alone is judged only in a file that holds the other unit's name beside a
        dot, as a run of the checkout judges it: a longer word that starts with the name after a dot, or ends with it
        before one, holds it too, and a word with the name in its middle does not."""
        t = Tree()
        self.addCleanup(t.close)
        edit(t, "projects/json/project.yaml", lambda y: y.update(
            semantics=dict(OWN_SEMANTICS), images={"checker": OWN_CHECKER}))
        ns = names.NAMESPACE_DEFAULT
        t.write(JSON_LIB + "Own.v", "Definition x := 0.\n")
        t.write(ZLIB_LIB + "Full.v", "From %s.Proofs.json.fuzzer_parse_bjdata.lib Require Own.\n" % ns)
        t.write(ZLIB_LIB + "Partial.v", "From %s Require Own.\n" % ns)
        for name, word in (("Named", "json.x"), ("Longer", "a.jsonlike"), ("Ended", "xjson.y"),
                           ("Inner", "a.xjsonx.y")):
            t.write(ZLIB_LIB + name + ".v", "From %s Require Own.\n(* %s *)\n" % (ns, word))
        to_new_layout(t)
        report = PacksEqualTheWholeRun.equal(self, t, {}, Build(self, t.root))
        lib = layout.canonical(ZLIB_LIB)
        self.assertEqual([x.split(": ", 1)[0] for x in report["parts"][""]["findings"] if x.startswith("model-import")],
                         ["model-import %s%s.v" % (lib, n) for n in ("Ended", "Full", "Longer", "Named")])

    def test_a_row_without_a_field_is_refused(self):
        _, _, build = built(self, "bytes")
        build.files_report()
        pack = next(iter(build.packs.values()))
        with open(pack) as f:
            header, first, *rest = f.read().splitlines(True)
        row = json.loads(first)
        for name in sorted(row) + sorted("text." + k for k in row["text"]):
            with self.subTest(field=name):
                short = json.loads(first)
                (short["text"] if "." in name else short).pop(name.split(".")[-1])
                with open(pack, "w") as f:
                    f.write(header + lint.compact_json(short) + "".join(rest))
                code, _, err = build.main(*build.rest_argv(lint.REST_PARTS[0]))
                self.assertEqual((code, pack in err and name.split(".")[-1] in err), (2, True), err)


class PublicPacks(unittest.TestCase):
    """The packs of the proofs of one project that public main alone has, whose units their list alone names."""

    UNITS = ("projects/zlib/api-driver/proofs/", "projects/zlib/checksum_fuzzer/proofs/")

    def packs(self, *rels):
        t, out = Tree(), scratch(self)
        self.addCleanup(t.close)
        for rel in rels:
            t.write(rel, GPL)
        self.build = Build(self, t.root)
        put_json(self.build.path("list.json"), sorted(rels))
        code, _, err = self.build.main("packs", "--root", t.root, "--files", self.build.path("list.json"), "--out", out,
                                       "--per-part", "3")
        return code, err, out

    def test_each_unit_has_its_own_pack(self):
        code, err, out = self.packs(*(u + n for u in self.UNITS for n in ("lib/A.v", "lib/B.v")))
        self.assertEqual(code, 0, err)
        self.assertEqual(sorted(p.read_bytes() for p in pathlib.Path(out).rglob("*.jsonl")),
                         sorted(pathlib.Path(p).read_bytes() for p in self.build.packs.values()))
        self.assertEqual(len(self.build.packs), 2)


class HeldUnits(unittest.TestCase):
    """The cut names the units that it takes from public main."""

    def setUp(self):
        _, _, self.build = cut_of(self)
        self.build.files_report()
        self.build.rest_parts()

    def test_no_list_fails_and_an_empty_one_passes(self):
        for held, what in ((None, "held.json"), ({}, "held.json"), ([1], "held.json")):
            with self.subTest(held=held):
                self.build.held = held
                code, _, err = self.build.main(*self.build.join_argv())
                self.assertEqual((code, what in err), (2, True), err)
        argv = self.build.join_argv()
        for option in ("--held-units", "--cut-paths"):
            at = argv.index(option)
            with self.subTest(absent=option):
                self.assertEqual(self.build.main(*argv[:at], *argv[at + 2:])[0], 2)
        self.build.held = []
        self.assertEqual(self.build.join_report()["held_units"], 0)

    def test_the_files_read_are_those_that_the_build_gives_the_cut(self):
        """The cut's own list can lose a file that the build still has, and the build's map one of the list."""
        whole, lost = self.build.cut_paths, API + "proofs/lib/Public.v"
        for paths, named in ((whole, 0), (whole + ["docs/lost.md"], "docs/lost.md"),
                             ([rel for rel in whole if rel != lost], lost), (whole + [lost], str(len(whole) + 1))):
            with self.subTest(named=named):
                self.build.cut_paths = paths
                report = self.build.join_report()
                census = report["census"]
                self.assertEqual((len(census), str(named) in "".join(census) or not named), (bool(named), True), census)
                for part in report["parts"].values():
                    part["findings"] = []
                put_json(self.build.path("no-finding.json"), report)
                code = self.build.main("verdict", self.build.path("no-finding.json"))[0]
                self.assertEqual(code, bool(named))

    def test_a_fact_that_the_cut_brings_needs_no_target_of_the_head(self):
        """The build declares the facts of the tree that the cut was made from, and one of those is still asked for."""
        brought = API + "shape/Late.v"
        self.assertEqual(self.build.join_report()["census"], [])
        whole = load_json(self.build.path("facts.json"))
        for rel, named in ((brought, False), (JSON_HARNESS, True)):
            with self.subTest(fact=rel):
                self.assertIn(rel, whole["srcs"])
                put_json(self.build.path("facts.json"), dict(whole, srcs=[r for r in whole["srcs"] if r != rel]))
                self.assertEqual([x.split(": ", 1)[0] for x in self.build.join_report()["census"]], [rel] * named)


class Census(unittest.TestCase):
    """Each file of the tree has one result that the joining action read, and each fact is declared."""

    def setUp(self):
        self.t, _, self.build = built(self, "bytes", parts=2)
        self.build.files_report()
        self.whole = file_bytes(self.build.dir)

    def test_the_coverage_is_what_was_read(self):
        self.assertEqual(self.build.rest_report()["census"], [])
        with open(self.build.path("coverage.jsonl")) as f:
            header, *rows = map(json.loads, f)
        self.assertEqual(header, {"files": len(self.build.files), "format": "oft lint coverage v1"})
        self.assertEqual(rows, [[rel, *self.build.files[rel], "pack" if lint.is_packed(rel) else "files"]
                                for rel in sorted(self.build.files)])

    def test_one_result_left_out_of_the_join_fails_and_names_the_pack(self):
        for key in sorted(self.build.packs):
            with self.subTest(pack=key):
                pack = self.build.packs.pop(key)
                with open(pack) as f:
                    rels = [json.loads(line)["path"] for line in list(f)[1:]]
                report = self.build.rest_report()
                self.build.packs[key] = pack
                others = [p for u, p in self.build.packs if u == key[0] and p != key[1]]
                read = "part %d alone" % others[0] if others else "no pack"
                self.assertEqual(report["census"], ["%s: %s was read, which leaves %d of its proof files with no "
                                                    "result (%s first)" % (key[0], read, len(rels), rels[0])])
                self.assertEqual(self.build.main("verdict", self.build.path("rest.json"))[0], 1)
                with open(self.build.path("coverage.jsonl")) as f:
                    self.assertEqual([r for r in map(json.loads, list(f)[1:]) if r[0] in rels], [])

    def test_a_result_of_another_file_fails(self):
        rel = next(r for r in self.build.files if lint.is_packed(r))
        other = next(r for r in self.build.files if not lint.is_packed(r))
        mode, oid = self.build.files[rel]
        for files, expected in (
                (dict(self.build.files, **{rel: ("100755", oid)}),
                 "%s: the pack read mode 100644 and id %s, and the tree lists mode 100755 and id %s" % (rel, oid, oid)),
                ({k: v for k, v in self.build.files.items() if k != rel}, "%s: a pack holds a file that the tree does "
                                                                          "not list" % rel)):
            with self.subTest(expected=expected):
                self.build.list_files("paths", files)
                put_json(self.build.path("facts.json"), lint.facts_paths(files))
                self.build.files_report()
                self.assertEqual(self.build.rest_report()["census"], [expected])
        self.build.list_files("paths", dict(self.build.files, **{other: ("100644", "0" * 40)}))
        code, _, err = self.build.main(*self.build.files_argv())
        self.assertEqual((code, "%s: no layer holds it with mode 100644 and id %s" % (other, "0" * 40) in err),
                         (2, True), err)

    def test_a_cut_takes_the_rows_of_the_files_that_it_keeps(self):
        """With --cut a pack may hold a file that the tree leaves out, and one with another content is no result."""
        rel = next(r for r in self.build.files if lint.is_packed(r))
        put_json(self.build.path("held.json"), [])
        put_json(self.build.path("cut-paths.json"), sorted(set(self.build.files) - {rel}))
        lists = ["--held-units", self.build.path("held.json"), "--cut-paths", self.build.path("cut-paths.json")]

        def report():
            self.build.files_report()
            self.build.rest_parts("--cut")
            self.build.run(*self.build.join_argv(), "--cut", *lists)
            return load_json(self.build.path("rest.json"))
        self.build.list_files("paths", {k: v for k, v in self.build.files.items() if k != rel})
        put_json(self.build.path("facts.json"), lint.facts_paths(set(self.build.files) - {rel}))
        self.assertEqual(report()["census"], [])
        self.build.list_files("paths", dict(self.build.files, **{rel: ("100644", "0" * 40)}))
        self.assertEqual([x for x in report()["census"] if rel in x],
                         ["%s: %s was read, which leaves 1 of its proof files with no result (%s first)"
                          % ("/".join(rel.split("/")[1:3]), "parts 0 and 1", rel)])

    def test_a_missing_receipt_fails(self):
        report = load_json(self.build.path("files.json"))
        gone, twice = report["reads"][0], report["reads"][1]
        put_json(self.build.path("files.json"), dict(report, reads=report["reads"][1:]))
        self.assertEqual(self.build.rest_report()["census"], ["%s: the files phase gives no receipt of it" % gone[0]])
        put_json(self.build.path("files.json"), dict(report, reads=report["reads"] + [twice]))
        self.assertEqual(self.build.rest_report()["census"], ["%s: two results" % twice[0]])

    def test_a_fact_that_no_rule_declares_fails(self):
        whole = load_json(self.build.path("facts.json"))
        for key, name in (("srcs", "/harness.yaml"), ("srcs", "release.yaml"), ("stand_ins", "/Proof.v")):
            rel = next(r for r in whole[key] if r.endswith(name))
            with self.subTest(fact=rel):
                put_json(self.build.path("facts.json"), dict(whole, **{key: [r for r in whole[key] if r != rel]}))
                self.assertEqual(self.build.rest_report()["census"], ["%s: a fact of the tree that no rule declares (%s)"
                                                         % (rel, key)])

    def test_a_damaged_pack_is_refused(self):
        key = sorted(self.build.packs)[0]
        pack = self.build.packs[key]
        with open(pack) as f:
            header, *rows = f.read().splitlines(True)
        self.assertGreaterEqual(len(rows), 1)
        head = json.loads(header)
        for text, what in (("", "is empty"), (header, "0 row(s), and its header says"),
                           (header + rows[0] * 2, "is out of order"), (header + "".join(rows)[:-1], "is cut short"),
                           (header + "".join(rows)[:-9] + "\n", "is no row"),
                           (lint.compact_json(dict(head, scanner="leak")) + "".join(rows), "is no lint pack"),
                           (lint.compact_json(dict(head, format="v1")) + "".join(rows), "is no lint pack"),
                           (lint.compact_json(dict(head, unit="zlib/other")) + "".join(rows), "is no file of")):
            with self.subTest(what=what):
                with open(pack, "w") as f:
                    f.write(text)
                code, _, err = self.build.main(*self.build.rest_argv(lint.REST_PARTS[0]))
                self.assertEqual((code, pack in err and what in err), (2, True), err)
        with open(pack, "w") as f:
            f.write(header + "".join(rows))
        self.build.packs["again", 0] = pack
        code, _, err = self.build.main(*self.build.rest_argv(lint.REST_PARTS[0]))
        self.assertEqual((code, "is in two packs" in err), (2, True), err)

    def test_the_list_of_files(self):
        listed = self.build.path("paths")
        row = "100644 blob %s\t%s\0"
        for text, what in (("", "holds no file"), (row % ("0" * 40, "../a"), "is no path"),
                           (row % ("0" * 40, "a") * 2, "twice"), (row % ("0" * 39, "a"), "is no row"),
                           ("120000 blob %s\ta\0" % ("0" * 40), "mode 120000"),
                           (json.dumps({"files": []}), "holds no file"),
                           (json.dumps({"files": [["a", "100644", "0" * 40]]}), "is no row")):
            with self.subTest(what=what, text=text[:30]):
                with open(listed, "w") as f:
                    f.write(text)
                with self.assertRaisesRegex(lint.Refused, what):
                    lint.read_listing(listed)
        with open(listed, "w") as f:
            json.dump({"tree": "0" * 40, "files": [["b", "100755", "1" * 40, "head"], ["a", "100644", "0" * 40,
                                                                                      "written"]]}, f)
        self.assertEqual(lint.read_listing(listed), {"a": ("100644", "0" * 40), "b": ("100755", "1" * 40)})


class ModelFacts(unittest.TestCase):
    """The model's theories are facts of the tree where a whole program's dependency file names the model: what the build
    declares of them."""

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        helpers.program_tree(self.t, "shapes")
        to_new_layout(self.t)
        self.model = sorted("%s/%s" % (helpers.PROGRAM_MODEL, name) for name in helpers.PROGRAM_MODEL_FILES)
        self.undeclared = ["%s: a fact of the tree that no rule declares (srcs)" % rel for rel in self.model]

    def built(self):
        """The Build of the tree, whose rule declares each fact but the model's."""
        build = Build(self, self.t.root)
        declared = load_json(build.path("facts.json"))
        declared["srcs"] = sorted(set(declared["srcs"]) - set(self.model))
        put_json(build.path("facts.json"), declared)
        return build

    def test_a_unit_that_names_the_model(self):
        build = self.built()
        self.assertEqual(build.report()["census"], self.undeclared)
        put_json(build.path("facts.json"), lint.facts_paths(build.files, True))
        self.assertEqual(build.report()["census"], [])


class DatedAndPending(unittest.TestCase):
    """The rules that read the date: only the dated action has them, and it reads the date that it is given."""

    maxDiff = None

    def dated(self, late, day):
        late_path, today = os.path.join(self.dir, "late.json"), os.path.join(self.dir, "today")
        put_json(late_path, late)
        with open(today, "w") as f:
            f.write(day)
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = lint.main(["dated", "--late", late_path, "--today", today])
        return code, out.getvalue().splitlines(), err.getvalue()

    def setUp(self):
        self.dir = scratch(self)

    def test_the_day_after_the_due_date_fails(self):
        t = Tree()
        self.addCleanup(t.close)
        plant_late(t)
        to_new_layout(t)
        build = Build(self, t.root)
        with mock.patch.object(lint, "utc_today", side_effect=AssertionError("a report read the clock")):
            report = build.report()
        late = load_json(build.path("late.json"))
        self.assertEqual([len(p[k]) for p in report["parts"].values() for k in ("findings", "expired")
                          if any("due" in x for x in p[k])], [])
        self.assertEqual(self.dated(late, TODAY.isoformat() + "\n"), (0, ["3 entries with a due date"], ""))
        code, lines, _ = self.dated(late, LATER.isoformat())
        self.assertEqual((code, [re.match(r"(\S+) \S+: unit ([\w/-]+)", line).groups() for line in lines[:-1]]), (1, [
            ("paths", unit) for unit in ("json/fuzzer-parse_bjdata", "zlib/api-driver", "zlib/checksum_fuzzer",
                                         "zlib/checksum_fuzzer")]))
        # the same as oft lint says on that day, beside what the two phases say on every day
        whole, _ = lint_run(t.root, today=LATER)
        self.assertEqual(counter(whole, t.root),
                         report_counter(report) + collections.Counter(("findings", x) for x in lines[:-1]))

    def test_an_entry_that_the_cut_drops_is_late_in_the_tree_that_it_was_made_from(self):
        """What `release pending` finds of that tree on the day, by its own call of lint, the dated action finds too."""
        source = Tree()
        self.addCleanup(source.close)
        plant_late(source)
        entries = source.yaml(lint.EXCEPTIONS)["exceptions"]
        put_exceptions(source, entries + [{"rule": lint.PENDING, "due": "2099-10-31", "series": "pending",
                                           "reason": "an entry with no unit"}])
        to_new_layout(source)
        cut = tree_copy(self, source)
        put_exceptions(cut, [])
        late = {}
        for name, t in (("source", source), ("cut", cut)):
            build = Build(self, t.root)
            build.report()
            late[name] = load_json(build.path("late.json"))
        for day, code in ((TODAY, 1), (LATER, 1)):
            asked = [str(f) for f in lint.apply_pending([], source.yaml(lint.EXCEPTIONS)["exceptions"], scope=(),
                                                        today=day)]
            found = self.dated(late["source"], day.isoformat())
            self.assertEqual((found[0], set(asked) - set(found[1])), (code, set()))
            self.assertEqual(len(asked), 1 if day == TODAY else 4)
        self.assertEqual(self.dated(late["cut"], LATER.isoformat())[0], 0)

    def test_no_entry_passes_and_no_list_does_not(self):
        late = {"format": lint.LATE_FORMAT, "entries": [], "licensed": [], "present": []}
        self.assertEqual(self.dated(late, "2026-01-01"), (0, ["0 entries with a due date"], ""))
        refused = "late.json: is no list of the entries with a due date"
        for value, day, what in (({"format": lint.LATE_FORMAT}, "2026-01-01", refused),
                                 ({k: late[k] for k in late if k != "entries"}, "2026-01-01", refused),
                                 (dict(late, format=lint.TREE_FORMAT), "2026-01-01", refused),
                                 ([], "2026-01-01", refused), (late, "today", "is no date")):
            with self.subTest(what=what, value=value):
                code, lines, err = self.dated(value, day)
                self.assertEqual((code, lines, what in err), (2, [], True), err)


class Change(unittest.TestCase):
    """What the change action judges of a change: the ledger, the new entries, and a licence line that it takes away."""

    maxDiff = None
    HEAD = "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-Identifier: Apache-2.0 OR MIT *)\n"
    LICENCE = "projects/%s/proofs/provenance/evidence/licence/"

    def tree(self, public=False):
        t = Tree()
        self.addCleanup(t.close)
        to_new_layout(t)
        if not public:
            t.write("tools/publish/needles.txt", "a needle\n")
        put_exceptions(t, [])
        return t

    def judge(self, t, change, mutate=None, packs=None):
        """The change report of change(t), over git's own lists and base files; mutate changes the inputs first, and
        packs the packs of the head ({(unit, part): file})."""
        base = git_repo(t.root)
        old = {}
        for rel in git(t.root, "ls-files").splitlines():
            with open(t.path(rel), "rb") as f:
                old[rel] = f.read()
        base_list = git(t.root, "ls-tree", "-r", "-z", base)
        change(t)
        git_commit(t.root, "the change")
        build = Build(self, t.root)
        os.makedirs(build.path("change"))
        raw = [git(t.root, *argv, base, "HEAD").encode() for argv in (
            ("diff", "--raw", "-z", "--no-abbrev", "-M"), ("diff", "--name-only", "-z", "--no-renames"))]
        names_ = [n for n in raw[1].decode().split("\0") if n]
        inputs = {"base": base_list, "raw": raw[0], "names": raw[1],
                  "files": {r: d for r, d in old.items() if r in ("release.yaml", lint.EXCEPTIONS)
                            or "/findings/" in r or r.endswith(("unpatched.yaml", "made-from.tsv"))},
                  "changed": {r: old[r] for r in names_ if r in old}}
        if mutate:
            mutate(inputs)
        with open(build.path("base-paths"), "w") as f:
            f.write(inputs["base"])
        with open(build.path("change/diff"), "wb") as f:
            for part in (inputs["raw"], inputs["names"]):
                f.write(len(part).to_bytes(8, "little") + part)
        for name, files in (("base_files", inputs["files"]), ("base_changed", inputs["changed"])):
            with tarfile.open(build.path("change/" + name), "w") as tar:
                for rel, data in sorted(files.items()):
                    info = tarfile.TarInfo(rel)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))
        if packs:
            packs(build.packs)
        put_json(build.path("packs.json"), [build.packs[k] for k in sorted(build.packs)])
        argv = ["change", *build.common(), "--base-paths", build.path("base-paths"), "--packs",
                build.path("packs.json"), "--layer", t.root, "--change", build.path("change"), "--out",
                build.path("change.json")]
        code, _, err = build.main(*argv)
        if code:
            return code, err
        self.report, self.build = load_json(build.path("change.json")), build
        return self.report["findings"]

    def test_a_change_of_a_doc_passes_and_says_how_much_changed(self):
        self.assertEqual(self.judge(self.tree(), lambda t: t.write("docs/x.md", "a line\n")), [])
        self.assertEqual((self.report["changed_files"], self.report["census"], self.report["format"]),
                         (1, [], lint.CHANGE_FORMAT))
        code, out, _ = self.build.main("verdict", self.build.path("change.json"))
        self.assertEqual((code, out.splitlines()[-1]), (0, "oft lint: 0 finding(s), 1 changed file(s)"))

    def test_a_finding_that_goes(self):
        t = self.tree()
        folder = "projects/zlib/checksum_fuzzer/findings/gone/"
        t.write(folder + "finding.yaml", "statements: []\n")
        found = self.judge(t, lambda t: shutil.rmtree(t.path(folder)))
        self.assertIn("paths %sfinding.yaml: a finding is never deleted: %sfinding.yaml" % (folder, folder), found)

    def test_a_list_that_differs_from_the_trees_fails(self):
        """A row that git's raw list gives another letter, mode or id could hide a licence line that goes."""
        rel = "docs/x.md"

        def change(t):
            t.write(rel, "a line\n")
        for was, now in ((b" A\0", b" M\0"), (b":000000 100644", b":000000 100755"),
                         (blob_id(b"a line\n").encode(), b"1" * 40)):
            with self.subTest(now=now):
                def mutate(inputs):
                    self.assertEqual(inputs["raw"].count(was), 1)
                    inputs["raw"] = inputs["raw"].replace(was, now)
                self.assertEqual(self.judge(self.tree(), change, mutate), [])
                self.assertEqual(self.report["census"], ["%s: the change's row of it is not what the two trees hold"
                                                         % rel])

    def test_a_base_without_its_ledger_is_refused(self):
        t = self.tree()
        folder = "projects/zlib/checksum_fuzzer/findings/gone/"
        t.write(folder + "finding.yaml", "statements: []\n")
        code, err = self.judge(t, lambda t: t.write("docs/x.md", "a line\n"),
                               lambda inputs: inputs["files"].pop(folder + "finding.yaml"))
        self.assertEqual((code, folder + "finding.yaml: the change holds no old bytes of it" in err), (2, True), err)

    def test_the_verdict_of_another_file_is_refused_by_its_name(self):
        build = Build(self, self.tree().root)
        for value in ({"format": "x"}, [], dict(format=lint.TREE_FORMAT, files=0)):
            put_json(build.path("x.json"), value)
            code, out, err = build.main("verdict", build.path("x.json"))
            self.assertEqual((code, out, err), (2, "", "oft lint verdict: %s: is no report of a tree or of a change\n"
                                                % build.path("x.json")))

    def test_a_new_entry_of_each_kind(self):
        t = self.tree()
        lib = "projects/zlib/checksum_fuzzer/proofs/lib/"
        t.write(lib + "A.v", "Definition x := 0(* zero *).\n")
        line = "(* copied from lib/NoSuch.v *)"
        t.write(lib + "B.v", line + "\nDefinition x := 0.\n")
        entries = [{"path": lib + "A.v", "rule": "comment-start", "line": 1, "message": "m", "key": "0(*", "count": 1,
                    "reason": "a test"},
                   {"path": lib + "B.v", "rule": "provenance-path", "line": line, "reason": "a test"},
                   pending_entry("zlib/checksum_fuzzer")]

        def with_a_proof(t):
            put_exceptions(t, entries)
            t.write(lib + "C.v", "Definition x := 0.\n")
        found = sorted(self.judge(t, with_a_proof))
        self.assertEqual(len(found), 3, found)
        for finding, rule, entry in zip(found, ("paths", "paths", "provenance-path"),
                                        (lib + "A.v:1 ", "unit zlib/checksum_fuzzer: ", lib + "B.v ")):
            self.assertEqual((finding.split(": ", 1)[0], entry in finding), (rule + " " + lint.EXCEPTIONS, True), finding)

    def without_a_row(self, plant, change, rel, expected):
        """The change gives expected over the head's packs, and is refused, by the name of rel, with the pack of its
        unit left out and with one of an older text of rel."""
        unit = "/".join(rel.split("/")[1:3])

        def tree():
            t = self.tree(public=True)
            plant(t)
            return t

        def judged(packs):
            return self.judge(tree(), change, packs=packs)
        self.assertEqual([x.split(": ", 1)[0] for x in judged(None)], expected)
        older = self.tree(public=True)
        older.write(rel, "Definition older := 0.\n")
        stale = Build(self, older.root).packs[unit, 0]
        for packs in (lambda packs: packs.pop((unit, 0)), lambda packs: packs.update({(unit, 0): stale})):
            code, err = judged(packs)
            self.assertEqual((code, "%s: no pack holds this file of the change" % rel in err), (2, True), err)

    def test_a_new_comment_of_a_taken_unit_needs_its_row(self):
        """No other rule of a public tree's change reads the packs, so a file with no row would pass unread."""
        rel = "projects/zlib/api-driver/proofs/lib/A.v"

        def plant(t):
            t.write(rel, "Definition x := 0.\n")
            t.put_yaml(lint.EXCEPTIONS, {"schema": "oss-fuzz-theorems/lint-exceptions/1", "exceptions": [],
                                         "taken_from_public": ["zlib/api-driver"]})
        self.without_a_row(plant, lambda t: t.write(rel, "Definition x := 0(* zero *).\n"), rel,
                           ["comment-start %s:1" % rel])

    def strips(self, change, *units, bare=None):
        t = self.tree()
        lib = "projects/zlib/checksum_fuzzer/proofs/lib/"
        t.write(lib + "A.v", self.HEAD + "Definition x := 0.\n")
        t.write("projects/json/fuzzer-parse_bjdata/proofs/lib/A.v", self.HEAD + "Definition y := 0.\n")
        for unit in units:
            t.write(self.LICENCE % unit + "made-from.tsv", "path\n")
            t.write(self.LICENCE % unit + "made_from.py", "")

        def both(t):
            change(t, lib)
            if bare is not None:
                t.write(self.LICENCE % "zlib/checksum_fuzzer" + "left-bare.tsv", bare)
        return self.judge(t, both), lib

    LOST = "strip %s: lost Anthropic's copyright line (Copyright <year> Anthropic PBC, in the first 10 lines)%s"

    def test_a_licence_line_that_the_change_takes_away(self):
        def edited(t, lib):
            t.write(lib + "A.v", "Definition x := 0.\n")

        def moved(t, lib):
            os.remove(t.path(lib + "A.v"))
            t.write(lib + "New/B.v", "(* our own *)\nDefinition x := 0.\n")
        for change, name, base in ((edited, "A.v", ""), (moved, "New/B.v", " (at the base: %sA.v)")):
            with self.subTest(change=change.__name__):
                found, lib = self.strips(change, "zlib/checksum_fuzzer")
                self.assertEqual([x.split("; ")[0] for x in found],
                                 [self.LOST % (lib + name, base % lib if base else "")])
                found, lib = self.strips(change)
                self.assertEqual((found, len(self.report["notices"])), ([], 1))

    def test_a_file_that_the_unit_declares_as_its_own(self):
        def edited(t, lib):
            t.write(lib + "A.v", "Definition x := 0.\n")
        for bare, passes in (("lib/A.v\tour own\n", True), ("lib/A.v\t \n", False), ("lib/A.v\n", False),
                             ("lib/A.v\tone\nlib/A.v\ttwo\n", False), ("lib/B.v\tour own\n", False)):
            with self.subTest(bare=bare):
                found, _ = self.strips(edited, "zlib/checksum_fuzzer", bare=bare)
                self.assertEqual(not found, passes, found)

    def test_a_cut_needs_the_old_bytes_that_its_rules_read(self):
        """Public main's copy of a finding, of the list of exceptions and of a changed file of a fuzz target taken from
        there: the folder that the cut wrote or the archive gives it, by its id."""
        _, _, build = cut_of(self)
        argv = build.change_argv()
        self.assertEqual(build.main(*argv)[0], 0)
        blobs = pathlib.Path(build.path("public.blobs"))
        whole, summary = blobs.read_bytes(), b"A stand-in finding for these tests"
        self.assertEqual(whole.count(summary), 1)
        for data in (whole[:-1], whole.replace(summary, summary.upper())):
            with self.subTest(blobs=data[-9:]):
                blobs.write_bytes(data)
                code, _, err = build.main(*argv)
                self.assertEqual((code, blobs.name in err), (2, True), err)
        for rel in (FINDING, lint.EXCEPTIONS, API + "shape/Late.v"):
            build.put_blobs(without=rel)
            old = pathlib.Path(build.path("late/old/" + rel))
            data = old.read_bytes() if old.exists() else None
            self.assertEqual(build.main(*argv)[0], 2 if data is None else 0)
            old.parent.mkdir(parents=True, exist_ok=True)
            for change in (lambda: old.write_bytes(b"other bytes\n"), old.unlink):
                with self.subTest(rel=rel, change=change):
                    change()
                    code, _, err = build.main(*argv)
                    self.assertEqual((code, rel in err), (2, True), err)
            if data is not None:
                old.write_bytes(data)

    def test_inputs_that_do_not_fit_together(self):
        def change(t):
            t.write("docs/x.md", "a line\n")
            t.write("projects/zlib/checksum_fuzzer/proofs/lib/A.v", "Definition x := 0.\n")
        for mutate, what in (
                (lambda i: i.update(names=b"docs/x.md\0"), "A.v: differs from the base, and the change's names"),
                (lambda i: i.update(names=i["names"] + b"no.md\0"), "no.md: the change names it, and neither tree"),
                (lambda i: i.update(names=i["names"] + b"release.yaml\0"),
                 "release.yaml: the change names it, and both"),
                (lambda i: i.update(raw=b""), "the change's two diffs")):
            with self.subTest(what=what):
                self.assertEqual(self.judge(self.tree(), change, mutate), [])
                self.assertEqual(len([x for x in self.report["census"] if what in x]), 1, self.report["census"])

    def test_a_changed_file_with_no_old_bytes_is_refused(self):
        t = self.tree()
        rel = "projects/zlib/checksum_fuzzer/proofs/lib/A.v"
        t.write(rel, "Definition x := 0.\n")
        code, err = self.judge(t, lambda t: t.write(rel, "Definition x := 1.\n"), lambda i: i["changed"].clear())
        self.assertEqual((code, rel in err and "old bytes" in err), (2, True), err)


if __name__ == "__main__":
    unittest.main()
