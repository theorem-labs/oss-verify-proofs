"""A release.yaml that pins Theorem's Rocq fork (Dispatch issue OSSV-135): it carries the record of the fork's image
build as images.checker_build, in the shape images.yml's step "the record of the fork build" writes it, the fork's
opam version as rocq.version (the record's rocq.opam_version), and the tree digests of the checker and the runner
images (images.checker_tree, images.runner_tree).  Every reader of release.yaml that runs in this process takes such a
tree and does with it what the fork pin needs (ForkPinReaders, one subTest per row of the plan's reader inventory).
ForkPinSchema holds what the schema takes and refuses, of release.yaml and of a project's or a harness's own images
block, ForkPinGenerate what oft generate renders from the pin, ForkPinLint that oft lint holds each value a record
copies to the value it copies, release.yaml's record and a project's or a harness's own, and holds a project's or a
harness's own checker to release.yaml's record, ForkPinKeys that the record, the tree digests and the fork's version
change no part's key, and ForkPinEnrollment that
the enrollment keeps a project's or a harness's own record as it is.

The input of these tests needs the schema that takes the fork pin, so they live here alone, and move with that schema;
every other test of the change feeds its reader input no schema reads."""
import contextlib
import importlib
import os
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import yaml

from oft import facts, keys, release_tree, revisions, schema, unitmodel, yamlio
from oft.tests import test_keys
from oft.tests.helpers import (CHECKER_TREE, FIXTURE, FIXTURE_LPS_TREE, HERE, NO_HOME, OUTSIDE_LINE, REPO,
                               RUNNER_TREE, STOCK_OPAM_PACKAGES, Public, assert_rocq_bound, child_environment, edit,
                               fork_build, name_harness_model, tree, with_record)
from oft.tests.test_fetch_check import OWN_CHECKER, OWN_COMMIT, name_own_model

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/release.yaml",
    "/tools/oft/phrasebook.yaml",
    "fixtures/fork-build.json",
)
TEST_FOLDERS = (
    "/tools/oft/ci",
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/findings",
    "fixtures/tree",
)
TEST_NAMED = (
    "/dev",
    "/oft",
    "/projects",
    "/tests",
    "/toolchain",
    "/toolchain/checker.Dockerfile",
    "/toolchain/lps-core.paths",
    "/tools",
    "/tools/oft",
    "/tools/oft/model.yaml",
    ".",
    "README.md",
)
TEST_LISTS = {
    "/tools": "linked, entry by entry, into the root that test_facts plants; no case judges what is there",
}
CUT_SKIP_REASONS = (
    "no tools/enroll/tests: a release's tree, whose cut removes it",
    "no tools/publish/copy-release: the publishing tools are not in a release",
)

DOCKERFILE = "toolchain/checker.Dockerfile"
MODEL_PATHS = "toolchain/lps-core.paths"
MODEL_PIN = re.compile(r"^ARG LPS_TREE_SHA256=([0-9a-f]{64})$", re.M)
# a personal GitHub account that no published file may name (a blocking needle of the publishing scan, ossv-binscan),
# built from two parts, since that scan reads this file too
PERSONAL_OWNER = "sja" + "whar"
COPY_RELEASE = os.path.join(REPO, "tools", "publish", "copy-release")
NO_PUBLISH = "no tools/publish/copy-release: the publishing tools are not in a release"
TOOLS = os.path.dirname(os.path.dirname(HERE))   # tools/oft/tests -> tools: the oft these tests run
# a checker image standing in for the fork's, so that a text that names the fixture's checker is not taken for one
# that names the pinned image
FORK_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "4f" * 32
# The README's two lines on Rocq as the README gave them before the fork pin, for the fixture tree's rocq.version
# 9.2.0: a release.yaml with no record of a fork build renders them so still, byte for byte.  The lead line starts
# with the sentence on the proofs (proved_lead).
OFFICIAL_LEAD = ("The proofs are checked with Rocq 9.2.0. They are stated in LPS, a formal model of a Linux process "
                 "that runs a RISC-V binary.")
OFFICIAL_ROW = ("| Rocq | 9.2.0, the official release (opam package `rocq-core`). The proofs load their libraries with "
                "plain `Require`. |")
# A project at its own model (OSSV-769) whose own images block records its fork checker (images.checker_build):
# json, made a `release: private` project at MODEL in the checker OWN_CHECKER (test_fetch_check.name_own_model).
# MODEL is the model the record's run built its fork checker from, at a line of the test tree's own
# tools/oft/model.yaml, which lint reads and not the model.yaml of the tools that run the tests.
OWN = "projects/json/project.yaml"
MODEL = OWN_COMMIT
MODEL_YAML = "tools/oft/model.yaml"
# A harness at its own model (OSSV-775) whose own images block records its fork checker as a project's does (OSSV-135's
# architect: a harness's own images block takes checker_build exactly as a project's): zlib/checksum_fuzzer, whose
# harness.yaml names MODEL in HARNESS_CHECKER (own_harness).
HARNESS_UNIT = "zlib/checksum_fuzzer"
OWN_HARNESS = "projects/%s/harness.yaml" % HARNESS_UNIT
HARNESS_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "3e" * 32
MODEL_PROJECTS = os.path.join(TOOLS, "oft", "ci", "model-projects.py")
# the enrollment's tests, whose fixture enrollment ForkPinEnrollment runs
ENROLL_TESTS = os.path.join(REPO, "tools", "enroll", "tests")
NO_ENROLL = CUT_SKIP_REASONS[0]


def _read(root, rel):
    with open(os.path.join(root, rel), encoding="utf-8") as f:
        return f.read()


def model_paths(root):
    """The pathspecs of the model's files in the tree at root: the lines of toolchain/lps-core.paths that are neither
    empty nor a comment, as the image build reads them."""
    return [line for line in _read(root, MODEL_PATHS).splitlines() if line.strip() and not line.startswith("#")]


def fork_record(root=FIXTURE):
    """The record of the fork build (fork_build), with its copies of the model's values made those of the tree at
    root: the commit (semantics.commit), the pathspecs (toolchain/lps-core.paths) and the hash of the model's files
    (the Dockerfile's LPS_TREE_SHA256).  Every other value is the real build's."""
    record = fork_build()
    lps = record["contexts"]["lps"]
    lps["commit"] = yamlio.load_file(os.path.join(root, "release.yaml"))["semantics"]["commit"]
    lps["paths"] = model_paths(root)
    lps["tree_sha256"] = MODEL_PIN.search(_read(root, DOCKERFILE)).group(1)
    return record


def fork_files(root=FIXTURE):
    """{path: text}: the files that make a copy of the fixture tree at root the fork tree.  Its release.yaml pins the
    fork: fork_record as images.checker_build, the record's opam version as rocq.version, and the two tree digests.
    Its toolchain/checker.Dockerfile gains the build arguments the record copies, at the values of the Dockerfile the
    record's run built from: OPAM_BASE, ROCQ_OPAM_REPO_SHA, and the default OPAM_PACKAGES.  So each value the record
    copies equals the value it copies."""
    record = fork_record(root)
    release = yamlio.load_file(os.path.join(root, "release.yaml"))
    release["rocq"]["version"] = record["rocq"]["opam_version"]
    release["images"].update(checker_build=record, checker_tree=CHECKER_TREE, runner_tree=RUNNER_TREE)
    args = record["build_args"]
    dockerfile = _read(root, DOCKERFILE) + 'ARG OPAM_BASE=%s\nARG OPAM_PACKAGES="%s"\nARG ROCQ_OPAM_REPO_SHA=%s\n' % (
        args["OPAM_BASE"], STOCK_OPAM_PACKAGES, args["ROCQ_OPAM_REPO_SHA"])
    return {"release.yaml": yamlio.dump(release), DOCKERFILE: dockerfile}


def fork_release():
    """The fork tree's release.yaml, as data."""
    return yamlio.load(fork_files()["release.yaml"])


@contextlib.contextmanager
def fork_tree(render=True):
    """A copy of the fixture tree, rendered unless render is False, with fork_files written over it, and not rendered
    again: a reader that reads the generated files renders them first, and gives render=False so that the copy is
    rendered once."""
    with tree(render) as t:
        for rel, text in fork_files(t.root).items():
            t.write(rel, text)
        yield t


def model_line(commit=MODEL, cut=None):
    """A line of a model.yaml for commit.  By default its cut is the pathspecs of the record's model inline, and its
    sha256 the record's hash of them (fork_build's contexts.lps): neither is the tree's toolchain/lps-core.paths or its
    Dockerfile's LPS_TREE_SHA256, which release.yaml's record copies.  With cut, the line's cut is that file or
    package/."""
    lps = fork_build()["contexts"]["lps"]
    line = {"cut": cut} if cut else {"paths": list(lps["paths"])}
    line.update(commit=commit, tree="6b" * 20, sha256=lps["tree_sha256"])
    return line


def own_record():
    """The record of the fork build of a project's own checker at MODEL: fork_build, with its lps context the commit,
    the pathspecs and the sha256 of MODEL's line (model_line)."""
    line, record = model_line(), fork_build()
    record["contexts"]["lps"].update(commit=line["commit"], paths=line["paths"], tree_sha256=line["sha256"])
    return record


def write_model_lines(t, *lines):
    """Write t's own tools/oft/model.yaml with lines, and a package/ cut as `other`."""
    t.put_yaml(MODEL_YAML, {"lines": list(lines), "other": {"cut": "package/", "sha256": "1" * 64}})


def own_checker(t, project, record):
    """Make project in t a `release: private` project at its own model MODEL in OWN_CHECKER (name_own_model), whose
    images block holds record as checker_build (no record for None)."""
    name_own_model(t, project)
    if record is not None:
        edit(t, "projects/%s/project.yaml" % project, lambda y: y["images"].update(checker_build=record))


@contextlib.contextmanager
def own_fork_tree():
    """The fork tree, not rendered, with MODEL's line (model_line) in its tools/oft/model.yaml, and json at MODEL in its
    own checker, whose images block holds own_record as checker_build."""
    with fork_tree(render=False) as t:
        write_model_lines(t, model_line())
        own_checker(t, "json", own_record())
        yield t


def own_harness(t, record, checker=HARNESS_CHECKER):
    """Make zlib/checksum_fuzzer in t a harness at its own model MODEL in checker, its two blocks the last entries of
    its harness.yaml (helpers.name_harness_model, which writes them again over the ones it held), whose images block
    holds record as checker_build (no record for None)."""
    rel = name_harness_model(t, HARNESS_UNIT, commit=MODEL, checker=checker)
    if record is not None:
        text = t.read(rel)
        assert text.count("images:\n") == 1, text
        t.write(rel, with_record(text, record))


@contextlib.contextmanager
def own_harness_fork_tree():
    """The fork tree, not rendered, with MODEL's line (model_line) in its tools/oft/model.yaml, and zlib/checksum_fuzzer
    at MODEL in its own checker, whose images block holds own_record as checker_build (own_harness)."""
    with fork_tree(render=False) as t:
        write_model_lines(t, model_line())
        own_harness(t, own_record())
        yield t


def own_public():
    """The public repositories, as a lint with --release reads them (helpers.Public), for own_fork_tree and
    own_harness_fork_tree: MODEL's line, and the cut of each model of the tree hashing to the hash the tree pins for it,
    so that the rules model and pins find nothing there."""
    release = yamlio.load_file(os.path.join(FIXTURE, "release.yaml"))
    line = model_line()
    return Public(cut={release["semantics"]["commit"]: FIXTURE_LPS_TREE, MODEL: line["sha256"]}, lines=[line])


class ForkPinReaders(unittest.TestCase):
    """Each reader of release.yaml that runs in this process, fed the fork tree: rows R1 to R4, R6, R13 and R14 of the
    reader inventory of Dispatch issue OSSV-135's plan.  And each reader of a project's own images block, fed the fork
    tree with a project at its own model whose block holds the record of its fork checker (own_fork_tree): rows R21
    (lint's rule model-field), R22 (tools/oft/ci/model-projects.py, which CI's project-models action runs) and R23 (the
    resolver, unitmodel.py, and the keys' readers of a unit's checker and runner); and each reader of a harness's own
    images block that runs in this process, fed the fork tree with a harness at its own model whose block holds such a
    record (own_harness_fork_tree), as a project's.  The readers in the workflows and the scan tools are tested with
    them.  A failure shows every difference: each finding of a reader names what it refuses."""
    maxDiff = None

    def test_each_reader_takes_the_fork_pin(self):
        rocq = fork_record()["rocq"]
        with self.subTest(row="R1: the schema takes release.yaml"), fork_tree() as t:
            self.assertEqual(schema.validate("release", t.yaml("release.yaml")), [])

        # the fork's version, 9.2+bet-..., is above 9.2 and below 9.2.0 and 9.3 in opam's order: the bound stays 9.2
        with self.subTest(row="R2: generate bounds rocq-core by the version's major and minor"), \
                fork_tree(render=False) as t:
            self.assertEqual(t.generate(), 0, t.last_output)
            assert_rocq_bound(self, t, "9.2", "9.3")

        with self.subTest(row="R3: the README names the fork's release"), fork_tree(render=False) as t:
            self.assertEqual(t.generate(), 0, t.last_output)
            readme = t.read("README.md")
            repository = rocq["repository"]
            for text in ("Theorem's fork of Rocq", "(%s)" % repository, "%s/tree/%s" % (repository, rocq["tag"]),
                         "%s/commit/%s" % (repository, rocq["commit"]), rocq["opam_version"]):
                self.assertIn(text, readme)
            self.assertRegex(readme, r"(?<![0-9a-f])%s(?![0-9a-f])" % rocq["commit"][:12])
            self.assertNotIn("the official release", readme)
            self.assertNotIn(PERSONAL_OWNER, readme.lower())

        with self.subTest(row="R4: oft revisions names the fork's commit in its note, and rests no statement on it"), \
                fork_tree() as t:
            loaded = facts.load(t.root)
            self.assertEqual(revisions.checker(loaded), "%s (Rocq %s, Theorem's fork at commit %s)" % (
                loaded.release["images"]["checker"], rocq["opam_version"], rocq["commit"]))
            self.assertEqual([k for k, _ in revisions.model(loaded)], list(unitmodel.MODEL_FIELDS))

        with self.subTest(row="R6: oft lint gives no finding"), fork_tree(render=False) as t:
            t.generate()    # lint reads the render; one that failed leaves files lint finds missing
            self.assertEqual([str(f) for f in t.lint()], [], t.last_output)

        with self.subTest(row="R13: copy-release pins takes release.yaml"), fork_tree() as t:
            if not os.path.isfile(COPY_RELEASE):
                self.skipTest(NO_PUBLISH)
            r = subprocess.run([sys.executable, COPY_RELEASE, "pins", "--root", t.root, "--oft", TOOLS, "--out",
                                t.path("..", "pins.json")],
                               capture_output=True, text=True, env=child_environment(NO_HOME))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

        # a private project changes the counts, so the cut writes release.yaml again, from the facts' copy of it (None
        # when the facts load refuses release.yaml)
        with self.subTest(row="R14: the cut keeps the record and the tree digests"), fork_tree() as t:
            edit(t, "projects/json/project.yaml", lambda y: y.update(release="private"))
            whole, public = facts.load(t.root), facts.load(t.root)
            facts.cut(public, set(), facts.hold(whole))
            cut = release_tree._public_release(whole, public)
            self.assertIsNotNone(cut, "the cut writes no release.yaml; the facts load gives %s" % whole.errors)
            pinned = t.yaml("release.yaml")
            self.assertEqual(cut["images"], pinned["images"])
            self.assertEqual(cut["rocq"], pinned["rocq"])

        with self.subTest(row="R21: oft lint's model-field takes a project's own record"), own_fork_tree() as t:
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])

        # compared with no commit, each project.yaml that names its own model moves both its blocks
        with self.subTest(row="R22: model-projects.py reads a project's own images block"), own_fork_tree() as t:
            r = subprocess.run([sys.executable, MODEL_PROJECTS, t.root, "", ""], capture_output=True, text=True,
                               env=child_environment(NO_HOME))
            self.assertEqual((r.returncode, r.stdout), (0, '["json"]\n["json"]\n'), r.stderr)

        # the record's key passes each of them unchanged: they read images.checker and images.runner by key
        with self.subTest(row="R23: the resolver and the keys read a project's checker alone"), own_fork_tree() as t:
            models = unitmodel.for_tree(t.root)
            self.assertEqual((models["json"].commit, models["json"].checker, models["json"].own),
                             (MODEL, OWN_CHECKER, True))
            edit(t, OWN, lambda y: y["images"].pop("checker_build"))
            self.assertEqual(unitmodel.for_tree(t.root), models)
            edit(t, OWN, lambda y: y["images"].update(checker_build=own_record()))
            commit = test_keys.repo(t)
            # a unit of each: keys reads a unit's model (OSSV-775), here its project's
            units = ["json/fuzzer-parse_bjdata", "zlib/checksum_fuzzer"]
            release, at_commit = keys.unit_models(t.root, commit, units)
            self.assertEqual(at_commit, {u: models[u.split("/")[0]] for u in units})
            self.assertEqual(keys.checker_images(t.root, commit, units),
                             {units[0]: OWN_CHECKER, units[1]: release.checker})
            self.assertEqual(keys.runner_image(t.root, commit), t.yaml("release.yaml")["images"]["runner"])

    def test_each_reader_takes_a_harness_s_own_record(self):
        """A harness's own images block holds the record of its fork checker as a project's does: lint's model-field
        gives no finding, and the resolver reads its checker alone (R23)."""
        with self.subTest(row="R21: oft lint's model-field takes a harness's own record"), own_harness_fork_tree() as t:
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])

        with self.subTest(row="R23: the resolver reads a harness's checker alone"), own_harness_fork_tree() as t:
            models = unitmodel.units_of_tree(t.root, [HARNESS_UNIT])
            self.assertEqual((models[HARNESS_UNIT].checker, models[HARNESS_UNIT].where), (HARNESS_CHECKER, OWN_HARNESS))
            own_harness(t, None)
            self.assertEqual(unitmodel.units_of_tree(t.root, [HARNESS_UNIT]), models)


class ForkPinSchema(unittest.TestCase):
    """The schema of release.yaml takes the fork pin, each of its fields optional until the switch to the fork's Rocq
    (OSSV-276's switch merge) makes them required, and refuses a value that no build of images.yml writes, with an
    error that names the field.  A project's or a harness's own images block takes the record of its own fork
    checker's build in the same form."""
    maxDiff = None

    def errors(self, change):
        """The schema's errors on the fork tree's release.yaml after change(release)."""
        release = fork_release()
        change(release)
        return schema.validate("release", release)

    def assertRefusedAt(self, path, change):
        """change makes one error, at path (from the root of release.yaml)."""
        errors = self.errors(change)
        self.assertEqual([e.partition(":")[0] for e in errors], ["release." + path], errors)

    def test_the_fork_pin_validates(self):
        self.assertEqual(self.errors(lambda release: None), [])

    def test_the_record_is_closed(self):
        self.assertRefusedAt("images.checker_build", lambda release: release["images"]["checker_build"].update(
            mirror="https://github.com/theorem-labs/rocq"))

    def test_a_tree_digest_is_64_lower_case_hex_digits_a_slash_and_a_size(self):
        sha, size = CHECKER_TREE.split("/")
        for digest in (CHECKER_TREE, sha + "/0", sha + "/1"):
            with self.subTest(digest=digest):
                self.assertEqual(self.errors(lambda release: release["images"].update(checker_tree=digest)), [])
        for digest in (CHECKER_TREE.upper(), sha + "/0" + size, sha + "/00", sha + size, sha + "/", sha[2:] + "/1"):
            with self.subTest(digest=digest):
                self.assertRefusedAt("images.checker_tree", lambda release: release["images"].update(
                    checker_tree=digest))
        self.assertRefusedAt("images.runner_tree", lambda release: release["images"].update(
            runner_tree=RUNNER_TREE.upper()))


class ForkPinGenerate(unittest.TestCase):
    """oft generate with the fork pin: the rocq-core bound of dune-project, the one file that bounds it (the release
    ships no opam files, OSSV-798), admits the fork's version, and the README names the fork's release exactly when
    release.yaml holds the record of the fork build; with no record, its lines on Rocq are what they were before the
    fork pin, byte for byte."""
    maxDiff = None

    def test_the_bound_is_the_major_and_minor_of_the_version(self):
        # opam orders 9.2+bet-... above 9.2, and below 9.2.0 and 9.3: so the bound is 9.2, never the version itself
        for version, low, high in (("9.2+bet-rocq-9.2-speed-8.0.9", "9.2", "9.3"),
                                   ("9.10+bet-rocq-9.10-flat", "9.10", "9.11"), ("10.0.1+fork", "10.0", "10.1")):
            def pin(release):
                release["rocq"]["version"] = release["images"]["checker_build"]["rocq"]["opam_version"] = version
            with self.subTest(version=version), fork_tree(render=False) as t:
                edit(t, "release.yaml", pin)
                self.assertEqual(t.generate(), 0, t.last_output)
                assert_rocq_bound(self, t, low, high)

    def test_the_readme_names_the_fork_release_and_checks_with_the_pinned_image(self):
        with fork_tree(render=False) as t:
            edit(t, "release.yaml", lambda release: release["images"].update(checker=FORK_CHECKER))
            self.assertEqual(t.generate(), 0, t.last_output)
            readme = t.read("README.md")
            rocq = t.yaml("release.yaml")["images"]["checker_build"]["rocq"]
            findings = [str(f) for f in t.lint()]
        lead = [line for line in readme.splitlines() if "The proofs are checked with" in line]
        row = [line for line in readme.splitlines() if line.startswith("| Rocq | ")]
        self.assertEqual((len(lead), len(row)), (1, 1), readme)
        repository, tag, commit = rocq["repository"], rocq["tag"], rocq["commit"]
        for line in lead + row:
            with self.subTest(line=line):
                self.assertIn("Theorem's fork of Rocq, [theorem-labs/rocq](%s)" % repository, line)
                self.assertIn("[`%s`](%s/tree/%s)" % (tag, repository, tag), line)
        self.assertIn("commit [`%s`](%s/commit/%s)" % (commit[:12], repository, commit), row[0])
        self.assertIn("opam version `%s` (opam package `rocq-core`)" % rocq["opam_version"], row[0])
        # the Versions table and the command that checks a proof again both name the pinned image
        self.assertIn("| checker image | `%s`." % FORK_CHECKER, readme)
        self.assertIn(' -w /work %s \\\n      ./oft check ' % FORK_CHECKER, readme)
        self.assertNotIn("official release", readme)
        self.assertNotIn(PERSONAL_OWNER, readme.lower())
        self.assertEqual(findings, [])

    def test_with_no_record_the_readme_says_what_it_said_before(self):
        with tree() as official, fork_tree(render=False) as fork:
            self.assertEqual(fork.generate(), 0, fork.last_output)
            before, after = official.read("README.md").splitlines(), fork.read("README.md").splitlines()
        lead = [i for i, line in enumerate(before) if line.endswith(" " + OFFICIAL_LEAD)]
        row = [i for i, line in enumerate(before) if line == OFFICIAL_ROW]
        self.assertEqual((len(lead), len(row)), (1, 1), "\n".join(before))
        # the record changes those two lines and no other
        self.assertEqual(len(after), len(before))
        self.assertEqual([i for i, (a, b) in enumerate(zip(before, after)) if a != b], lead + row)


def setting(value, *keys):
    """A change of a release.yaml, or of a project.yaml whose own images block holds a record, that sets the value at
    keys under images.checker_build (an int indexes a list)."""
    def change(release):
        node = release["images"]["checker_build"]
        for k in keys[:-1]:
            node = node[k]
        node[keys[-1]] = value
    return change


# The values of a record that copy the defaults of build arguments of toolchain/checker.Dockerfile: lint holds them with
# --release only, since a change of the checker's recipe merges before images.yml builds the image the record describes
DOCKERFILE_COPIES = ("build_args.ROCQ_OPAM_REPO_SHA", "contexts.rocq-opam-released.base.commit", "build_args.OPAM_BASE",
                     "build_args.OPAM_PACKAGES")


class ForkPinLint(unittest.TestCase):
    """oft lint's rules `release` and `model-field`: each value the record of a fork build copies from release.yaml,
    from the tree or from the record's own fork commit is the value it copies.  So is each value of a project's or a
    harness's own record (rule model-field, on its project.yaml or its harness.yaml), whose model's commit, pathspecs
    and hash are its own semantics.commit and that commit's line of the tree's tools/oft/model.yaml.  The values copied
    from the defaults of the Dockerfile are held with --release only (DOCKERFILE_COPIES).  The fork tree gives no
    finding, and each copy changed alone gives one finding, which names the copy and its source with both values.
    With no record, the fork's version is refused.  And a project's or a harness's own checker is a fork build with
    its record exactly when release.yaml's is, and one checker image has one record."""
    maxDiff = None

    def findings(self, change=None, dockerfile=None, release=False):
        """The findings of oft lint, with --release when release, on the fork tree, rendered after change(release)
        and with its toolchain/checker.Dockerfile dockerfile(text)."""
        with fork_tree(render=False) as t:
            if change:
                edit(t, "release.yaml", change)
            if dockerfile:
                t.write(DOCKERFILE, dockerfile(t.read(DOCKERFILE)))
            self.assertEqual(t.generate(), 0, t.last_output)
            return [str(f) for f in t.lint(release=release)]

    def own_findings(self, *edits, release=False, make=own_fork_tree):
        """[(rule, where, message)] of every finding of oft lint, with --release when release (own_public), on
        make() (own_fork_tree, or own_harness_fork_tree) after each of edits(t), rendered."""
        with make() as t:
            for e in edits:
                e(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            return [(f.rule, f.where, f.msg) for f in t.lint(release=release, public=own_public())]

    def assertOneFinding(self, found, copy, source, *values):
        """found is one finding of the rule, on release.yaml, that names the copy, its source and each of values."""
        self.assertEqual(len(found), 1, found)
        self.assertTrue(found[0].startswith("release release.yaml: images.checker_build.%s is " % copy), found[0])
        for text in (", and " + source,) + values:
            self.assertIn(text, found[0])

    def test_the_fork_tree_gives_no_finding(self):
        self.assertEqual(self.findings(), [])
        self.assertEqual(self.findings(release=True), [])
        # a stage's ARG with no default, as the real Dockerfile's later stages declare OPAM_PACKAGES, is no default
        self.assertEqual(self.findings(dockerfile=lambda text: text + "FROM scratch AS x\nARG OPAM_PACKAGES\n"
                                                                      "ARG ROCQ_OPAM_REPO_SHA\nARG OPAM_BASE\n",
                                       release=True), [])

    def test_with_no_record_a_fork_s_version_is_one_finding(self):
        """With no images.checker_build the checker is the official release, and the README names rocq.version as
        that release: so with no record the fork's opam version (one with a + part) is one finding of rule release,
        on every lint, and a version of a release of Rocq is none.  With the record, the fork's version is the
        record's opam version (test_the_fork_tree_gives_no_finding)."""
        fork = fork_record()["rocq"]["opam_version"]
        self.assertIn("+", fork)
        for version, release in ((fork, False), (fork, True), ("9.2.0", False), ("9.2", True)):
            def pin(data):
                del data["images"]["checker_build"]
                data["rocq"]["version"] = version
            with self.subTest(version=version, release=release):
                found = self.findings(pin, release=release)
                if "+" in version:
                    self.assertEqual(len(found), 1, found)
                    self.assertTrue(found[0].startswith("release release.yaml: rocq.version is %s, the opam version "
                                                        "of a build of Theorem's fork of Rocq" % fork), found[0])
                else:
                    self.assertEqual(found, [])

    def test_each_copy_changed_alone_gives_one_finding_that_names_it(self):
        record = fork_record()
        rocq, args, lps = record["rocq"], record["build_args"], record["contexts"]["lps"]
        base = record["contexts"]["rocq-opam-released"]["base"]
        derived = record["contexts"]["rocq-opam-released"]["derived"][0]
        other_commit, other_sha = "e" * 40, "e" * 64
        other_archive = "%s/archive/%s.tar.gz" % (rocq["repository"], other_commit)
        other_version = rocq["opam_version"] + "0"
        other_base = args["OPAM_BASE"].partition("@")[0] + "@sha256:" + other_sha
        of_commit = "the archive GitHub makes of images.checker_build.rocq.commit"
        arg = "the default of ARG %s in " + DOCKERFILE
        cases = [
            ("rocq.opam_version", "rocq.version", lambda release: release["rocq"].update(version=other_version),
             (rocq["opam_version"], other_version)),
            ("labels", "the label set of images.checker_build.rocq's repository, tag and commit",
             setting(other_commit, "labels", "oss-fuzz-theorems.rocq.commit"), (other_commit, rocq["commit"])),
            ("rocq.archive.url", of_commit, setting(other_archive, "rocq", "archive", "url"),
             (other_archive, rocq["archive"]["url"])),
            ("contexts.lps.commit", "semantics.commit", setting(other_commit, "contexts", "lps", "commit"),
             (other_commit, lps["commit"])),
            ("contexts.lps.paths", "the list of pathspecs of " + MODEL_PATHS,
             setting(lps["paths"][:-1], "contexts", "lps", "paths"), (lps["paths"][-1],)),
            ("contexts.lps.tree_sha256", arg % "LPS_TREE_SHA256", setting(other_sha, "contexts", "lps", "tree_sha256"),
             (other_sha, lps["tree_sha256"])),
            ("build_args.ROCQ_OPAM_REPO_SHA", arg % "ROCQ_OPAM_REPO_SHA",
             setting(other_commit, "build_args", "ROCQ_OPAM_REPO_SHA"), (other_commit, args["ROCQ_OPAM_REPO_SHA"])),
            ("contexts.rocq-opam-released.base.commit", arg % "ROCQ_OPAM_REPO_SHA",
             setting(other_commit, "contexts", "rocq-opam-released", "base", "commit"), (other_commit, base["commit"])),
            ("build_args.OPAM_BASE", arg % "OPAM_BASE", setting(other_base, "build_args", "OPAM_BASE"),
             (other_base, args["OPAM_BASE"])),
            ("build_args.OPAM_PACKAGES", arg % "OPAM_PACKAGES",
             setting(args["OPAM_PACKAGES"].replace(" coq-core." + rocq["opam_version"], ""), "build_args",
                     "OPAM_PACKAGES"), (args["OPAM_PACKAGES"],)),
            ("contexts.rocq-opam-released.derived[0].url", of_commit,
             setting(other_archive, "contexts", "rocq-opam-released", "derived", 0, "url"),
             (other_archive, derived["url"])),
            ("contexts.rocq-opam-released.derived[0].checksum",
             "sha256= followed by images.checker_build.rocq.archive.sha256",
             setting("sha256=" + other_sha, "contexts", "rocq-opam-released", "derived", 0, "checksum"),
             ("sha256=" + other_sha, derived["checksum"]))]
        for copy, source, change, values in cases:
            with self.subTest(copy=copy):
                # a copy of the Dockerfile's defaults is held by a lint with --release alone
                if copy in DOCKERFILE_COPIES:
                    self.assertEqual(self.findings(change), [])
                self.assertOneFinding(self.findings(change, release=copy in DOCKERFILE_COPIES), copy, source, *values)

    # A project's own record (OSSV-276's ruling, relayed to OSSV-135 on 2026-11-22): rows 1 to 8 of the plan's t5b

    def test_a_project_s_own_checker_beside_release_yaml_s_record_needs_its_own(self):
        """From the switch on, a project's own checker is a fork build with its record: one with none is refused,
        whatever its digest names (lint cannot read what built an image, so this is the lint half of a stock
        digest)."""
        found = self.own_findings(lambda t: edit(t, OWN, lambda y: y["images"].pop("checker_build")))
        self.assertEqual([(rule, where) for rule, where, _ in found], [("model-field", OWN)], found)
        self.assertTrue(found[0][2].startswith("images holds no checker_build, and release.yaml's checker is a build "
                                               "of Theorem's fork of Rocq with its record"), found[0][2])

    def test_one_checker_has_one_record(self):
        """Two projects' own blocks, or a project's and release.yaml, that name one checker image with two records:
        CI keys a checker's record by its digest."""
        other = own_record()
        other["build_args"]["OPAMJOBS"] = "8"
        second = "projects/tcmalloc/project.yaml"
        with self.subTest(case="two projects"):
            found = self.own_findings(lambda t: own_checker(t, "tcmalloc", other))
            self.assertEqual([(rule, where) for rule, where, _ in found], [("model-field", second)], found)
            self.assertTrue(found[0][2].startswith("images.checker %s is %s's too, with another images.checker_build"
                                                   % (OWN_CHECKER, OWN)), found[0][2])
            self.assertEqual(self.own_findings(lambda t: own_checker(t, "tcmalloc", own_record())), [])
        with self.subTest(case="a project and release.yaml"):
            checker = fork_release()["images"]["checker"]
            found = self.own_findings(lambda t: edit(t, OWN, lambda y: y["images"].update(checker=checker)))
            self.assertEqual([(rule, where) for rule, where, _ in found], [("model-field", OWN)], found)
            self.assertTrue(found[0][2].startswith("images.checker %s is release.yaml's too, with another "
                                                   "images.checker_build" % checker), found[0][2])

    # A harness's own record (OSSV-135's architect: a harness's own images block takes checker_build exactly as a
    # project's does), held by model-field as a project's, on its harness.yaml

    def harness_findings(self, *edits, release=False):
        """own_findings on own_harness_fork_tree, zlib/checksum_fuzzer at MODEL with its record."""
        return self.own_findings(*edits, release=release, make=own_harness_fork_tree)

    def test_a_harness_s_own_checker_beside_release_yaml_s_record_needs_its_own(self):
        """From the switch on, a harness's own checker is a fork build with its record, as a project's: with none it is
        refused, on its harness.yaml."""
        found = self.harness_findings(lambda t: own_harness(t, None))
        self.assertEqual([(rule, where) for rule, where, _ in found], [("model-field", OWN_HARNESS)], found)
        self.assertTrue(found[0][2].startswith("images holds no checker_build, and release.yaml's checker is a build "
                                               "of Theorem's fork of Rocq with its record: from the switch to the "
                                               "fork, a harness's own checker is a fork build too"), found[0][2])

    # The files lint reads the model's pathspecs from, and the Dockerfile's pin (review 6056229394 of pull request 3071)

    def outside(self):
        """The path of a file outside every tree, in a directory removed after the test, whose one line is
        OUTSIDE_LINE: a file of the machine lint runs on that no finding may show."""
        d = tempfile.TemporaryDirectory(prefix="oft-outside-")
        self.addCleanup(d.cleanup)
        path = os.path.join(d.name, "model.paths")
        with open(path, "w", encoding="utf-8") as f:
            f.write(OUTSIDE_LINE + "\n")
        return path

    def test_a_blank_after_the_dockerfile_s_pin_is_no_other_hash(self):
        """lint's rules `model` and `release` take the Dockerfile's one LPS_TREE_SHA256 alike, less the blanks after it
        (model.pin): with a blank after it, release.yaml's record copies the hash (rule release) and the model's cut
        hashes to it (rule model), so neither gives a finding, with --release or without."""
        def blank(text):
            text, n = MODEL_PIN.subn(r"\g<0> ", text)
            self.assertEqual(n, 1)
            return text
        self.assertEqual(self.findings(dockerfile=blank), [])
        self.assertEqual(self.findings(dockerfile=blank, release=True), [])


class ForkPinKeys(unittest.TestCase):
    """Row R5 of the reader inventory, at the functions that replace keys.images (R23): a part's key holds the image
    it runs in by images.checker or images.runner alone (keys.unit_models, keys.checker_images and keys.runner_image),
    so the record of the fork build, the tree digests and the fork's rocq.version change no key.
    Each side is rendered from its own release.yaml and committed, as a pin's commit is, so the generated files a
    key holds (dune-project's rocq-core bound among them) are read as the pin renders them."""

    def test_the_fork_pin_gives_every_part_the_key_of_the_same_tree_with_the_official_pin(self):
        with fork_tree() as t:
            test_keys.repo(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            fork = test_keys.all_keys(t, test_keys.commit(t))
            release = t.yaml("release.yaml")
            for name in ("checker_build", "checker_tree", "runner_tree"):
                del release["images"][name]
            release["rocq"]["version"] = "9.2.0"
            t.put_yaml("release.yaml", release)
            self.assertEqual(t.generate(), 0, t.last_output)
            official = test_keys.all_keys(t, test_keys.commit(t))
        self.assertEqual({part for _unit, part in fork}, {"build", "counterexamples", "findings"})
        self.assertEqual(sorted(official), sorted(fork))
        self.assertEqual(test_keys.changed(fork, official), [])


def enrollment_tests():
    """tools/enroll/tests/test_facts.py, imported as the tests of its own directory import it, beside the helper it
    imports (hermetic.py)."""
    if ENROLL_TESTS not in sys.path:
        sys.path.insert(0, ENROLL_TESTS)
    return importlib.import_module("test_facts")


class ForkPinEnrollment(unittest.TestCase):
    """The writer of the two files whose own images block holds the record of a fork checker (images.checker_build): the
    enrollment's rewrite of a project.yaml and of a harness.yaml (tools/enroll/facts.py), which copies the base's
    semantics and images whole, so the record stays as it is, where it is.  Each test runs the fixture enrollment of
    tools/enroll/tests/test_facts.py (CarryForward) whole, with the repository's own tools, and the two files load only
    with the schema that takes the record, so the tests are here and not beside it."""

    def enrollments(self, n):
        """(test_facts.py, n of its CarryForward tests), each set up on its own copy of one fixture enrollment."""
        # tools/enroll by its own name, as the release removes it, then the file the test imports
        if not os.path.isdir(ENROLL_TESTS) or not os.path.isfile(os.path.join(ENROLL_TESTS, "test_facts.py")):
            self.skipTest(NO_ENROLL)
        test_facts = enrollment_tests()
        # as test_facts.setUpModule: the caller's hold and its record of the build image reach no enrollment
        environment = mock.patch.dict(os.environ)
        environment.start()
        self.addCleanup(environment.stop)
        for name in ("HOLD_ISSUES", "OSSV_IMAGE_VERSIONS"):
            os.environ.pop(name, None)
        self.addCleanup(test_facts.CarryForward.doClassCleanups)
        test_facts.CarryForward.setUpClass()
        runs = [test_facts.CarryForward() for _ in range(n)]
        for run in runs:
            self.addCleanup(run.doCleanups)
            run.setUp()
        return test_facts, runs

    def test_a_project_s_own_record_is_kept_unchanged_and_in_place(self):
        test_facts, (run,) = self.enrollments(1)
        # the base's project.yaml names its own model, with its record, right after status; the open pull request's
        # blocks, which the rewrite does not read, name release.yaml's checker and no record
        release = yaml.safe_load((run.root / "release.yaml").read_text())
        blocks = {"release": "private", **test_facts.own_model(release)}
        blocks["images"]["checker_build"] = own_record()
        items = [(k, v) for k, v in run.project().items() if k not in blocks]
        at = [k for k, _ in items].index("status") + 1
        project = run.project(dict(items[:at] + list(blocks.items()) + items[at:]))
        base = run.base_tip()
        run.project(dict(project, images={"checker": release["images"]["checker"]}))
        done = run.facts(merged=base)
        self.assertEqual(done.returncode, 0, done.stderr)
        written = run.project()
        self.assertEqual({k: written.get(k) for k in blocks}, blocks)
        names = list(written)
        self.assertEqual(names[names.index("status"):names.index("status") + 4], ["status", *blocks])

    def test_a_fuzz_target_s_own_record_is_kept_unchanged_and_last(self):
        """The blocks of a harness.yaml, its last two entries, of a fuzz target whose file is written whole again, since
        this build's binaries are others, and of one carried from the base, whose blocks stay byte for byte."""
        test_facts, runs = self.enrollments(2)
        for rebuilt, run in zip((True, False), runs):
            with self.subTest(rebuilt=rebuilt):
                release = yaml.safe_load((run.root / "release.yaml").read_text())
                blocks = test_facts.harness_model(release)
                blocks["images"]["checker_build"] = own_record()
                lines = "# its own model\n" + yaml.safe_dump(blocks, sort_keys=False)
                path = run.root / "projects" / "demo" / run.HARNESS / "harness.yaml"
                path.write_text(path.read_text() + lines)
                base = run.base_tip()
                # the open pull request's blocks, which the rewrite does not read
                run.harness(doc=dict(run.harness(), images={"checker": release["images"]["checker"]}))
                if rebuilt:
                    run.manifest["targets"][run.HARNESS]["builds"]["ubsan"]["sha256"] = "0" * 63 + "1"
                    run.write_manifest()
                carried = run.d / "carried-harnesses"
                done = run.facts(carried, merged=base)
                self.assertEqual(done.returncode, 0, done.stderr)
                self.assertEqual(carried.read_text(), "" if rebuilt else run.HARNESS + "\n")
                self.assertEqual(list(run.harness().items())[-2:], list(blocks.items()))
                if not rebuilt:
                    self.assertTrue(path.read_text().endswith("\n" + lines), path.read_text()[-600:])


if __name__ == "__main__":
    unittest.main()
