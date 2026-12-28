"""The model and the checker each unit is checked at (tools/oft/unitmodel.py, OSSV-769 and OSSV-775): its harness's
own when its harness.yaml names both blocks, else its project's own when its project.yaml names both, else
release.yaml's, and a refusal naming the file for anything between; read from a working tree and, in one `git cat-file
--batch`, from a commit; its command line; the text of a harness.yaml less its two blocks (strip_model); and the
inventory of every reader of a unit's model (Readers).  The finding `ossv-gate publish` gives a file at another model
is tools/oft/model.py's (not_the_default), and test_model.py holds its cases (NotTheDefault)."""
import ast
import collections
import contextlib
import functools
import glob
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import types
import unittest
from unittest import mock

import yaml

from oft import facts, names, proofrule, schema, unitmodel, yamlio
from oft.tests import helpers
from oft.tests.helpers import B_CHECKER, B_COMMIT, FIXTURE, REPO, git_commit, git_repo

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))   # tools/oft/tests -> tools
with open(os.path.join(FIXTURE, "release.yaml"), encoding="utf-8") as _f:
    RELEASE = yaml.safe_load(_f)
DEFAULT_COMMIT = RELEASE["semantics"]["commit"]
DEFAULT_CHECKER = RELEASE["images"]["checker"]
OWN_SEMANTICS = {"name": RELEASE["semantics"]["name"], "version": "unreleased",
                 "repository": "https://github.com/theorem-labs/rocq-linux-process-semantics",
                 "commit": "c0dd863a0f8f307beca7f2ee5cb4d7686a875779", "published": True}
OWN_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "5" * 64
with open(os.path.join(FIXTURE, "projects", "zlib", "checksum_fuzzer", "harness.yaml"), encoding="utf-8") as _f:
    HARNESS_TEXT = _f.read()   # a harness.yaml that names neither block

# The shared fixture of every reader's harness case (plan, "The inventory test"): the public project pub (no `release`)
# names model A (OWN_SEMANTICS, checker OWN_CHECKER) in its project.yaml; its harness pub/own names model B
# (B_SEMANTICS at helpers.B_COMMIT, checker helpers.B_CHECKER) in its harness.yaml; its harness pub/sib names none and
# so is at A; and the project dflt names none, at release.yaml's.
B_SEMANTICS = dict(OWN_SEMANTICS, commit=B_COMMIT)
PUB_YAML = "projects/pub/project.yaml"
OWN_YAML = "projects/pub/own/harness.yaml"
SIB_YAML = "projects/pub/sib/harness.yaml"
AT_A = unitmodel.UnitModel(OWN_SEMANTICS, OWN_CHECKER, True, PUB_YAML)
AT_B = unitmodel.UnitModel(B_SEMANTICS, B_CHECKER, True, OWN_YAML)
AT_DEFAULT = unitmodel.UnitModel(RELEASE["semantics"], DEFAULT_CHECKER, False, "release.yaml")


def own(project="bb", **extra):
    """The project.yaml data of a private project that names its own model and checker."""
    return dict({"project": project, "release": "private", "semantics": dict(OWN_SEMANTICS),
                 "images": {"checker": OWN_CHECKER}}, **extra)


def pub():
    """The project.yaml data of pub: a public project that names model A."""
    return {"project": "pub", "semantics": dict(OWN_SEMANTICS), "images": {"checker": OWN_CHECKER}}


def at_b(**extra):
    """The harness.yaml data of pub/own, which names model B."""
    return dict({"project": "pub", "harness": "own", "semantics": dict(B_SEMANTICS),
                 "images": {"checker": B_CHECKER}}, **extra)


def blocks(semantics=B_SEMANTICS, checker=B_CHECKER):
    """The two blocks in the form docs/checking.md gives them: semantics, then images, each a block mapping."""
    return yaml.safe_dump({"semantics": semantics, "images": {"checker": checker}}, sort_keys=False,
                          default_flow_style=False)


def write_pub(write):
    """Lay the shared fixture into a tree with write(rel, text): pub, its harnesses own and sib, and dflt/h1.  pub/own's
    harness.yaml ends in its blocks, a blank line and a comment line above them."""
    write(PUB_YAML, yaml.safe_dump(pub(), sort_keys=False))
    write(OWN_YAML, "project: pub\nharness: own\nsummary: A harness at its own model.\n\n# its own model (OSSV-775)\n"
          + blocks())
    write(SIB_YAML, "project: pub\nharness: sib\nsummary: A harness at its project's model.\n")
    write("projects/dflt/project.yaml", "project: dflt\n")
    write("projects/dflt/h1/harness.yaml", "project: dflt\nharness: h1\n")


@functools.cache
def core_requires():
    """{file: (theories/<M>.v, ...)} of the repository (REPO): of each projects/<p>/<h>/Statements.v and each
    theories/*.v, the file of each module of the theory of theories/ (names.rocq_core of release.yaml's namespace)
    that it requires.  Each Require is read as lint's model-import reads one (proofrule.require_text, then
    proofrule.requires), its From prefix joined to each library name, so `From OSSVerify.Core Require Import Shapes
    ClassifierShapes.`, `Require Import OSSVerify.Core.Shapes.` and `From OSSVerify Require Core.Shapes.` each name
    theories/Shapes.v."""
    with open(os.path.join(REPO, "release.yaml"), encoding="utf-8") as f:
        theory = names.rocq_core(names.release_names(yaml.safe_load(f))[0]) + "."
    out = {}
    for path in sorted(glob.glob(os.path.join(REPO, "projects", "*", "*", "Statements.v"))
                       + glob.glob(os.path.join(REPO, "theories", "*.v"))):
        with open(path, "rb") as f:
            stripped = proofrule.require_text(f.read().decode("utf-8", "replace"))
        full = [library if m.group(1) is None else m.group(1) + "." + library
                for m, _words, libraries in proofrule.requires(stripped or "") for library in libraries]
        out[os.path.relpath(path, REPO).replace(os.sep, "/")] = tuple(
            "theories/" + name[len(theory):] + ".v" for name in full if name.startswith(theory))
    return out


def required_outside(core):
    """The sorted (file, theories/<M>.v) pairs of the repository in which file, a projects/<p>/<h>/Statements.v or a
    file of core that the tree holds, requires theories/<M>.v, and theories/<M>.v is not in core, a set of paths of
    theories/ as unitmodel.CORE_AT_EVERY_MODEL is (core_requires)."""
    return sorted({(rel, required) for rel, files in core_requires().items()
                   if rel.startswith("projects/") or rel in core for required in files if required not in core})


class Resolve(unittest.TestCase):
    def test_both_blocks_are_the_projects_own(self):
        m = unitmodel.resolve(RELEASE, own())
        self.assertEqual(m, unitmodel.UnitModel(OWN_SEMANTICS, OWN_CHECKER, True, "projects/bb/project.yaml"))
        self.assertEqual(m.commit, OWN_SEMANTICS["commit"])

    def test_neither_is_release_yamls(self):
        for project in (None, {"project": "aa", "release": "private"}, {"project": "aa"}):
            with self.subTest(project=project):
                m = unitmodel.resolve(RELEASE, project)
                self.assertEqual(m, AT_DEFAULT)
                self.assertEqual(m.commit, DEFAULT_COMMIT)

    def test_one_block_alone_is_refused_naming_the_file(self):
        """Fail closed: a project that names one block tried to name its own model, so it never gets release.yaml's
        without a word."""
        for block, missing in (("semantics", "images"), ("images", "semantics")):
            data = own()
            del data[missing]
            with self.subTest(block=block):
                with self.assertRaises(unitmodel.UnitModelError) as e:
                    unitmodel.resolve(RELEASE, data)
                self.assertEqual(e.exception.where, "projects/bb/project.yaml")
                self.assertTrue(str(e.exception).startswith("projects/bb/project.yaml: names %s and no %s"
                                                            % (block, missing)), str(e.exception))
                with self.assertRaises(unitmodel.UnitModelError) as e:
                    unitmodel.resolve(RELEASE, data, where="projects/bb/project.yaml at abc")
                self.assertEqual(e.exception.where, "projects/bb/project.yaml at abc")

    def test_a_block_that_is_no_mapping_is_refused_naming_the_file(self):
        for block, value in (("semantics", OWN_SEMANTICS["commit"]), ("semantics", None), ("images", OWN_CHECKER),
                             ("images", [OWN_CHECKER])):
            with self.subTest(block=block, value=value), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.resolve(RELEASE, own(**{block: value}))
            self.assertIn("projects/bb/project.yaml: %s is %.60r, not a mapping" % (block, value), str(e.exception))
        for data, why in ((own(semantics=dict(OWN_SEMANTICS, commit=None)), "semantics names no commit"),
                          (own(images={"runner": OWN_CHECKER}), "images names no checker")):
            with self.subTest(why=why), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.resolve(RELEASE, data)
            self.assertIn("projects/bb/project.yaml: " + why, str(e.exception))

    def test_a_release_yaml_with_no_model_is_refused_naming_it(self):
        for release, why in ((None, "missing"), ([], "not a mapping"),
                             (dict(RELEASE, images={"runner": DEFAULT_CHECKER}), "images names no checker")):
            with self.subTest(why=why), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.resolve(release, {"project": "aa"})
            self.assertEqual(str(e.exception), "release.yaml: " + why)
        # release.yaml is not read for a project that names its own
        self.assertTrue(unitmodel.resolve(None, own()).own)

    def test_the_model_is_ossv292s_and_the_checker_is_apart(self):
        """R6: a unit's model is OSSV-292's semantic-environment `model`, exactly name, version, repository and
        commit; `published` is kept in .semantics, and the checker is check data, in no field of the model."""
        for m in (unitmodel.resolve(RELEASE, own()), unitmodel.resolve(dict(RELEASE, semantics=dict(
                RELEASE["semantics"], published=True)))):
            with self.subTest(own=m.own):
                self.assertEqual(list(m.model()), ["name", "version", "repository", "commit"])
                self.assertEqual(m.model(), {k: m.semantics[k] for k in unitmodel.MODEL_FIELDS})
                self.assertIs(m.semantics["published"], True)
                self.assertNotIn(m.checker, m.model().values())
        self.assertEqual(unitmodel.resolve(RELEASE, own()).checker, OWN_CHECKER)

    def test_a_unit_is_at_another_model_when_its_model_or_its_checker_is_not_release_yamls(self):
        """at_another_model compares a unit's model() with its checker against release.yaml's, as lint's model-import
        does: a project that names release.yaml's model and checker is not at another model, one that names the same
        commit with another checker is, and so is one that names another commit."""
        release = unitmodel.resolve(RELEASE)
        same = dict(RELEASE["semantics"], published=True)   # published is no field of the model
        cases = ((None, False), (own(semantics=same, images={"checker": DEFAULT_CHECKER}), False),
                 (own(semantics=same), True), (own(images={"checker": DEFAULT_CHECKER}), True), (own(), True))
        for project, another in cases:
            with self.subTest(project=project):
                m = unitmodel.resolve(RELEASE, project)
                self.assertIs(unitmodel.at_another_model(m, release), another)
        self.assertTrue(unitmodel.resolve(RELEASE, cases[1][0]).own, "it names its own blocks, release.yaml's values")

    def test_the_checker_pattern(self):
        self.assertTrue(unitmodel.CHECKER_PATTERN.fullmatch(OWN_CHECKER))
        self.assertTrue(unitmodel.CHECKER_PATTERN.fullmatch(DEFAULT_CHECKER))
        for bad in (RELEASE["images"]["runner"], OWN_CHECKER[:-1], OWN_CHECKER.upper(), OWN_CHECKER + "0",
                    OWN_CHECKER.replace("ghcr.io/theorem-labs", "ghcr.io/other")):
            self.assertIsNone(unitmodel.CHECKER_PATTERN.fullmatch(bad), bad)

    def test_the_image_form(self):
        """IMAGE, the one form of a checker the resolver reads: a name, `@sha256:` and 64 lower-case hex, and nothing
        else, whatever registry the name is of."""
        registry = "us-west1-docker.pkg.dev/example-project/checkers/oss-fuzz-theorems-checker@sha256:" + "a" * 64
        for good in (OWN_CHECKER, DEFAULT_CHECKER, RELEASE["images"]["runner"], registry,
                     "localhost:5000/c@sha256:" + "b" * 64):
            self.assertTrue(unitmodel.IMAGE.fullmatch(good), good)
        for bad in (OWN_CHECKER + "\n", OWN_CHECKER + " ", " " + OWN_CHECKER, OWN_CHECKER + "\r", OWN_CHECKER[:-1],
                    OWN_CHECKER.upper(), "sha256:" + "5" * 64, "ghcr.io/x:latest", '"%s"' % OWN_CHECKER,
                    OWN_CHECKER.replace("@", "\n@"), OWN_CHECKER + "\x0c", OWN_CHECKER + "\u2028",
                    "%s own\naa/h1 %s %s" % (OWN_CHECKER, DEFAULT_COMMIT, OWN_CHECKER)):
            self.assertIsNone(unitmodel.IMAGE.fullmatch(bad), bad)

    def test_a_harness_s_blocks_win_over_its_project_s(self):
        """R1: a harness.yaml that names both blocks gives its unit its own model and checker, whatever its project
        names (pub's own model, none, or no project.yaml at all), and where names that harness.yaml."""
        for project in (pub(), {"project": "pub"}, None):
            with self.subTest(project=project):
                m = unitmodel.resolve(RELEASE, project, at_b())
                self.assertEqual(m, AT_B)
                self.assertEqual((m.commit, m.checker, m.own, m.where), (B_SEMANTICS["commit"], B_CHECKER, True,
                                                                         OWN_YAML))
        # where is the harness.yaml its own `project` and `harness` name, or the one harness_where names
        self.assertEqual(unitmodel.resolve(RELEASE, pub(), at_b(), harness_where="x/harness.yaml").where,
                         "x/harness.yaml")
        # release.yaml is not read for a harness that names its own
        self.assertEqual(unitmodel.resolve(None, None, at_b()), AT_B)

    def test_a_sibling_keeps_its_project_s(self):
        """pub/sib names neither block, so it is at pub's own model and where names pub's project.yaml; a harness of
        dflt, which names none, is at release.yaml's; and a harness.yaml given as None (none read) is the same."""
        for harness in ({"project": "pub", "harness": "sib"}, None):
            with self.subTest(harness=harness):
                self.assertEqual(unitmodel.resolve(RELEASE, pub(), harness), AT_A)
                self.assertEqual(unitmodel.resolve(RELEASE, {"project": "dflt"}, harness), AT_DEFAULT)
                self.assertEqual(unitmodel.resolve(RELEASE, None, harness), AT_DEFAULT)
        # the project's own answer, which for_tree and at_commit give per project (D3)
        self.assertEqual(unitmodel.resolve(RELEASE, pub()), AT_A)

    def test_a_harness_with_one_block_is_refused_naming_its_harness_yaml(self):
        """Fail closed: a harness that names one block tried to name its own model, so it never gets its project's or
        release.yaml's without a word, whatever its project names."""
        for block, missing in (("semantics", "images"), ("images", "semantics")):
            data = at_b()
            del data[missing]
            for project in (pub(), {"project": "pub"}, None):
                with self.subTest(block=block, project=project):
                    with self.assertRaises(unitmodel.UnitModelError) as e:
                        unitmodel.resolve(RELEASE, project, data)
                    self.assertEqual(e.exception.where, OWN_YAML)
                    self.assertTrue(str(e.exception).startswith("%s: names %s and no %s" % (OWN_YAML, block, missing)),
                                    str(e.exception))
            with self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.resolve(RELEASE, pub(), data, harness_where=OWN_YAML + " at abc")
            self.assertEqual(e.exception.where, OWN_YAML + " at abc")
        for data, why in ((at_b(semantics=B_SEMANTICS["commit"]),
                           "semantics is %.60r, not a mapping" % (B_SEMANTICS["commit"],)),
                          (at_b(images=[B_CHECKER]), "images is %.60r, not a mapping" % ([B_CHECKER],)),
                          (at_b(semantics=dict(B_SEMANTICS, commit=None)), "semantics names no commit"),
                          (at_b(images={"runner": B_CHECKER}), "images names no checker")):
            with self.subTest(why=why), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.resolve(RELEASE, pub(), data)
            self.assertTrue(str(e.exception).startswith("%s: %s" % (OWN_YAML, why)), str(e.exception))
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.resolve(RELEASE, pub(), [B_CHECKER], harness_where=OWN_YAML)
        self.assertEqual(str(e.exception), OWN_YAML + ": not a mapping")

    def test_a_refused_project_yaml_is_refused_whatever_its_harness_names(self):
        """A project.yaml the resolver refuses is refused first, so no harness of that project is answered, at its own
        model or not (fail closed): the refusal names the project.yaml."""
        half = at_b()
        del half["images"]
        for project, why in (({"project": "pub", "semantics": dict(OWN_SEMANTICS)}, "names semantics and no images"),
                             (dict(pub(), images=OWN_CHECKER), "images is"), ("pub", "not a mapping")):
            for harness in (at_b(), {"project": "pub", "harness": "sib"}, half, None):
                with self.subTest(project=project, harness=harness), \
                        self.assertRaises(unitmodel.UnitModelError) as e:
                    unitmodel.resolve(RELEASE, project, harness, where=PUB_YAML)
                self.assertEqual(e.exception.where, PUB_YAML)
                self.assertTrue(e.exception.why.startswith(why), e.exception.why)

    @unittest.skipUnless(os.path.isfile(os.path.join(REPO, "release.yaml"))
                         and os.path.isdir(os.path.join(REPO, "projects")),
                         "no release.yaml or projects/ around tools/oft: the runner image holds tools/oft alone")
    def test_each_file_of_theories_a_statement_or_the_core_requires_compiles_at_every_model(self):
        """A unit at its own model builds of theories/ only unitmodel.CORE_AT_EVERY_MODEL's files (at_another_model,
        check.statement_targets), so each file of theories/ that a Statements.v of the repository requires, or that a
        file of the set requires, is in the set: else that unit's statements fail to build at its model, as the 12
        zlib Statements.v, which require OSSVerify.Core.ClassifierShapes, failed at a zlib model of their own (OSSV-775,
        OSSV-551's zlib preflight).  The controls hold the reading to a Require of a Statements.v (the set
        before OSSV-775 misses ClassifierShapes.v) and to one inside the set (with Images.v left out, Shapes.v and
        ClassifierShapes.v require it)."""
        statements = [rel for rel in core_requires() if rel.startswith("projects/")]
        self.assertGreater(len(statements), 2000, "a wrong glob cannot pass empty: there are 2,199")
        outside = required_outside(unitmodel.CORE_AT_EVERY_MODEL)
        if outside:
            self.fail("a unit at its own model builds of theories/ only unitmodel.CORE_AT_EVERY_MODEL's files, and "
                      + str(len(outside)) + " Require(s) name another:\n"
                      + "\n".join(" requires ".join(pair) for pair in outside))
        # the control: with the set before OSSV-775, the reading finds each zlib Statements.v's Require of
        # ClassifierShapes.v (the 12 of 2026-11-25, and any zlib target added since), and no Require of another file
        zlib = ("checksum_fuzzer", "compress_fuzzer", "compress_roundtrip_full_fuzzer", "example_dict_fuzzer",
                "example_flush_fuzzer", "example_large_fuzzer", "example_small_fuzzer", "gzio_fuzzer",
                "minigzip_fuzzer", "zlib_uncompress2_fuzzer", "zlib_uncompress3_fuzzer", "zlib_uncompress_fuzzer")
        before = required_outside(("theories/Shapes.v", "theories/Images.v", "theories/Driver.v"))
        self.assertLessEqual({"projects/zlib/" + h + "/Statements.v" for h in zlib}, {rel for rel, _ in before}, before)
        self.assertEqual({required for _, required in before}, {"theories/ClassifierShapes.v"}, before)
        no_images = tuple(rel for rel in unitmodel.CORE_AT_EVERY_MODEL if rel != "theories/Images.v")
        self.assertEqual(required_outside(no_images), [("theories/ClassifierShapes.v", "theories/Images.v"),
                                                       ("theories/Shapes.v", "theories/Images.v")])


class Own(unittest.TestCase):
    """unitmodel.own: the model and the checker a project's own project.yaml names, read from that file alone (resolve
    is own's answer, or release.yaml's when it names neither)."""
    WHERE = "projects/bb/project.yaml at abc"

    def test_neither_block_is_none(self):
        for project in (None, {}, {"project": "aa"}, {"project": "aa", "release": "private"}):
            with self.subTest(project=project):
                self.assertIsNone(unitmodel.own(project, where=self.WHERE))

    def test_both_blocks_are_its_model(self):
        self.assertEqual(unitmodel.own(own(), where=self.WHERE),
                         unitmodel.UnitModel(OWN_SEMANTICS, OWN_CHECKER, True, self.WHERE))

    def test_one_block_alone_a_block_that_is_no_mapping_and_no_mapping_are_refused_naming_where(self):
        alone = {block: {k: v for k, v in own().items() if k != other}
                 for block, other in (("semantics", "images"), ("images", "semantics"))}
        for name, project, why in (
                ("semantics alone", alone["semantics"], "names semantics and no images: "),
                ("images alone", alone["images"], "names images and no semantics: "),
                ("semantics no mapping", own(semantics=OWN_SEMANTICS["commit"]),
                 "semantics is %.60r, not a mapping: " % OWN_SEMANTICS["commit"]),
                ("images no mapping", own(images=[OWN_CHECKER]), "images is %.60r, not a mapping: " % [OWN_CHECKER]),
                ("no mapping", [own()], "not a mapping")):
            with self.subTest(case=name), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.own(project, where=self.WHERE)
            self.assertEqual(e.exception.where, self.WHERE)
            self.assertTrue(e.exception.why.startswith(why), e.exception.why)

    def test_no_release_yaml_is_read(self):
        """own takes no release.yaml, and facts.Project.own_model, one call to it, answers alike whatever the tree's
        release.yaml is: none, one that is no mapping, one that names no model, or the fixture's.  A project that
        names neither block has no own model, and one that names one block alone is refused naming its project.yaml,
        never release.yaml."""
        alone = {k: v for k, v in own().items() if k != "images"}
        for release in (None, [], {"semantics": "no mapping"}, RELEASE):
            tree = types.SimpleNamespace(release=release)
            with self.subTest(release=release):
                self.assertIsNone(facts.Project(tree, "aa", {"project": "aa"}).own_model())
                self.assertEqual(facts.Project(tree, "bb", own()).own_model(),
                                 unitmodel.UnitModel(OWN_SEMANTICS, OWN_CHECKER, True, "projects/bb/project.yaml"))
                with self.assertRaises(unitmodel.UnitModelError) as e:
                    facts.Project(tree, "bb", alone).own_model()
                self.assertEqual(e.exception.where, "projects/bb/project.yaml")

    def test_the_blocks_of_a_project_yaml_s_text(self):
        """blocks, the two blocks a project.yaml's text names, which own reads as it reads the file's data: none for
        no file, an empty one, or one that names neither; a block named with no value is named (own refuses it)."""
        self.assertEqual(unitmodel.blocks(yaml.safe_dump(own()), self.WHERE),
                         {"semantics": OWN_SEMANTICS, "images": {"checker": OWN_CHECKER}})
        for text in (None, "", "project: aa\nrelease: private\n"):
            with self.subTest(text=text):
                self.assertEqual(unitmodel.blocks(text, self.WHERE), {})
        self.assertEqual(unitmodel.blocks("project: bb\nsemantics:\n", self.WHERE), {"semantics": None})
        for text, why in (("semantics: [\n", "not YAML ("), ("- a list\n", "not a mapping")):
            with self.subTest(text=text), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.blocks(text, self.WHERE)
            self.assertEqual(e.exception.where, self.WHERE)
            self.assertTrue(e.exception.why.startswith(why), e.exception.why)


class Schema(unittest.TestCase):
    def test_each_copied_semantics_is_release_yamls(self):
        """schemas/project.yaml and schemas/harness.yaml copy release.yaml's semantics definition (a schema names no
        definition of another file): the three stay one."""
        release = schema.load_schema("release")["defs"]["release"]["fields"]["semantics"]
        for kind in ("project", "harness"):
            with self.subTest(kind=kind):
                self.assertEqual(schema.load_schema(kind)["defs"]["semantics"], release)

    def test_the_schema_takes_both_blocks_and_no_runner(self):
        data = yamlio.load_file(os.path.join(FIXTURE, "projects", "json", "project.yaml"))
        self.assertEqual(schema.validate("project", dict(data, **own("json"))), [])
        self.assertEqual(schema.validate("project", dict(data, **own("json", images={
            "checker": OWN_CHECKER, "runner": RELEASE["images"]["runner"]}))),
            ["project.images: unknown key 'runner'"])

    def test_the_harness_schema_takes_both_blocks_and_no_runner(self):
        """R1, D1: a harness.yaml may name semantics and images.checker, in project.yaml's form: semantics of
        release.yaml's, and images with the checker alone, since the runner stays release.yaml's.  Each file of the
        shared fixture is valid: pub's project.yaml (a public project), pub/own's harness.yaml and pub/sib's."""
        data = yamlio.load_file(os.path.join(FIXTURE, "projects", "zlib", "checksum_fuzzer", "harness.yaml"))
        named = {"semantics": dict(B_SEMANTICS), "images": {"checker": B_CHECKER}}
        self.assertEqual(schema.validate("harness", data), [])
        self.assertEqual(schema.validate("harness", dict(data, **named)), [])
        self.assertEqual(schema.validate("harness", dict(data, **dict(named, images={
            "checker": B_CHECKER, "runner": RELEASE["images"]["runner"]}))), ["harness.images: unknown key 'runner'"])
        self.assertEqual(schema.validate("harness", dict(data, **dict(named, images={}))),
                         ["harness.images: missing key 'checker'"])
        self.assertEqual(schema.validate("harness", dict(data, **dict(named, semantics=dict(
            B_SEMANTICS, repository="https://example.com/model")))),
            ["harness.semantics.repository: must be %r, got 'https://example.com/model'" % B_SEMANTICS["repository"]])
        project = yamlio.load_file(os.path.join(FIXTURE, "projects", "json", "project.yaml"))
        self.assertNotIn("release", project)
        self.assertEqual(schema.validate("project", dict(project, semantics=pub()["semantics"],
                                                         images=pub()["images"])), [])

    def test_the_held_form_drops_both_blocks(self):
        """The release cut writes a private project OSS-Fuzz has in its held form, which names keys and keeps no
        model of its own."""
        data = yamlio.load_file(os.path.join(FIXTURE, "projects", "json", "project.yaml"))
        held = facts.held_form(dict(data, **own("json")))
        self.assertNotIn("semantics", held)
        self.assertNotIn("images", held)


class Trees(unittest.TestCase):
    """A tree of two projects: aa names no model, bb names its own; aa also has a project's own folder (bin/) and a
    folder with no harness.yaml, which are no fuzz target's.  The harness cases lay the shared fixture beside them
    (write_pub)."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="oft-unitmodel-")
        self.addCleanup(tmp.cleanup)
        self.root = tmp.name
        with open(os.path.join(FIXTURE, "release.yaml"), encoding="utf-8") as f:
            self.write("release.yaml", f.read())
        self.write("projects/aa/project.yaml", yaml.safe_dump({"project": "aa"}))
        self.write("projects/aa/h1/harness.yaml", "{}\n")
        self.write("projects/aa/bin/harness.yaml", "{}\n")
        self.write("projects/aa/notes/x.md", "x\n")
        self.write("projects/bb/project.yaml", yaml.safe_dump(own()))
        self.write("projects/bb/h2/harness.yaml", "{}\n")
        self.write("projects/bb/h3/harness.yaml", "{}\n")

    def write(self, rel, text):
        path = os.path.join(self.root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)

    def cli(self, *argv):
        """(exit code, stdout, stderr) of the command line, run in this process."""
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            try:
                rc = unitmodel.main(list(argv))
            except SystemExit as e:
                rc = e.code
        return rc, out.getvalue(), err.getvalue()

    def line(self, unit, own_model):
        return "%s %s %s %s" % ((unit, OWN_SEMANTICS["commit"], OWN_CHECKER, "own") if own_model
                                else (unit, DEFAULT_COMMIT, DEFAULT_CHECKER, "default"))

    def remove_object(self, commit, rel):
        """Delete the loose object of rel at commit from the repository at root: its tree still lists it."""
        blob = subprocess.run(["git", "-C", self.root, "rev-parse", "%s:%s" % (commit, rel)],
                              check=True, capture_output=True, text=True).stdout.strip()
        os.remove(os.path.join(self.root, ".git", "objects", blob[:2], blob[2:]))

    def test_a_tree(self):
        models = unitmodel.for_tree(self.root)
        self.assertEqual(models, {"aa": AT_DEFAULT,
                                  "bb": unitmodel.UnitModel(OWN_SEMANTICS, OWN_CHECKER, True,
                                                            "projects/bb/project.yaml")})
        # a project with no project.yaml keeps release.yaml's
        self.assertEqual(unitmodel.for_tree(self.root, ["zz"])["zz"], AT_DEFAULT)
        release, models = unitmodel.for_tree(self.root, with_release=True)
        self.assertEqual(release, AT_DEFAULT)
        self.assertEqual(models, unitmodel.for_tree(self.root))

    def test_a_commit_is_read_in_two_gits_whatever_its_projects_and_answers_as_its_checkout(self):
        commit = git_repo(self.root)
        run = subprocess.run
        with mock.patch.object(unitmodel.subprocess, "run", side_effect=run) as spy:
            got = unitmodel.at_commit(self.root, commit, ["aa", "bb", "zz"])
        self.assertEqual([c.args[0][3:5] for c in spy.call_args_list], [["ls-tree", "--full-tree"],
                                                                         ["cat-file", "--batch"]])
        self.assertEqual(got, unitmodel.for_tree(self.root, ["aa", "bb", "zz"]))
        self.assertEqual(sorted(got), ["aa", "bb", "zz"])
        self.assertEqual(unitmodel.at_commit(self.root, commit, ["aa", "bb"], with_release=True),
                         unitmodel.for_tree(self.root, ["aa", "bb"], with_release=True))
        # a later commit where bb names one block is refused naming the file at that commit; the first still reads
        self.write("projects/bb/project.yaml", yaml.safe_dump({"project": "bb", "semantics": OWN_SEMANTICS}))
        later = git_commit(self.root)
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.at_commit(self.root, later, ["bb"])
        self.assertEqual(e.exception.where, "projects/bb/project.yaml at %s" % later)
        self.assertTrue(unitmodel.at_commit(self.root, commit, ["bb"])["bb"].own)
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.at_commit(self.root, "0" * 40, ["aa"])
        self.assertEqual(e.exception.where, "release.yaml at %s" % ("0" * 40))

    def test_a_project_yaml_the_tree_lists_and_git_cannot_read_is_refused(self):
        """cat-file --batch answers `missing`, with exit 0, for an object it cannot read as for a path the commit does
        not have.  A project.yaml the commit's tree lists is refused when its object is gone, naming the file, and never
        read as a project that names no model: here bb names its own, and would read as release.yaml's."""
        commit = git_repo(self.root)
        self.remove_object(commit, "projects/bb/project.yaml")
        with self.assertRaises(unitmodel.GitReadError) as e:
            unitmodel.at_commit(self.root, commit, ["aa", "bb"])
        self.assertEqual(e.exception.where, "projects/bb/project.yaml at %s" % commit)
        self.assertIn("git cannot read its object", e.exception.why)
        # a reading that failed exits 3, never 1, which a reader takes for the tree's own refusal
        rc, out, err = self.cli("--repo", self.root, "--commit", commit, "bb/h2")
        self.assertEqual((rc, out), (3, ""))
        self.assertIn("projects/bb/project.yaml at %s" % commit, err)
        rc, out, err = self.cli("--repo", self.root, "--commit", "0" * 40, "aa/h1")
        self.assertEqual((rc, out), (3, ""))

    def test_texts_at_a_commit_path_by_path(self):
        """texts_at reads paths at a commit in two gits whatever their number: a file's text, None for a path the
        commit lacks, and in its own place, the others read still, a refusal of a path that is no file and of a file
        that is not UTF-8; each path of a commit git cannot list is a reading that failed."""
        self.write("projects/dd/project.yaml/x", "x\n")
        os.makedirs(os.path.join(self.root, "projects", "cc"))
        with open(os.path.join(self.root, "projects", "cc", "project.yaml"), "wb") as f:
            f.write(b"project: cc\xff\n")
        commit = git_repo(self.root)
        paths = ["projects/%s/project.yaml" % p for p in ("aa", "zz", "cc", "dd")]
        run = subprocess.run
        with mock.patch.object(unitmodel.subprocess, "run", side_effect=run) as spy:
            got = unitmodel.texts_at(self.root, commit, paths)
        self.assertEqual([c.args[0][3:5] for c in spy.call_args_list], [["ls-tree", "--full-tree"],
                                                                         ["cat-file", "--batch"]])
        self.assertEqual(got[paths[0]], yaml.safe_dump({"project": "aa"}))
        self.assertIsNone(got[paths[1]])
        for path, why in ((paths[2], "not UTF-8 ("), (paths[3], "a tree at %s, not a file" % commit)):
            with self.subTest(path=path):
                self.assertIs(type(got[path]), unitmodel.UnitModelError)
                self.assertEqual(got[path].where, "%s at %s" % (path, commit))
                self.assertTrue(got[path].why.startswith(why), got[path].why)
        got = unitmodel.texts_at(self.root, "0" * 40, paths[:2])
        for path in paths[:2]:
            with self.subTest(path=path):
                self.assertIs(type(got[path]), unitmodel.GitReadError)
                self.assertEqual(got[path].where, "%s at %s" % (path, "0" * 40))

    def test_texts_of_a_tree_and_a_path_s_text_in_either_answer(self):
        """texts_of_tree reads paths of a tree as texts_at reads them at a commit: a file's text, None for a path the
        tree lacks, and a file that is not UTF-8 refused naming its path.  text_in gives a path's text in either answer,
        None where it has no file, and raises texts_at's refusal of it."""
        os.makedirs(os.path.join(self.root, "projects", "cc"))
        with open(os.path.join(self.root, "projects", "cc", "project.yaml"), "wb") as f:
            f.write(b"project: cc\xff\n")
        aa, zz, cc = ("projects/%s/project.yaml" % p for p in ("aa", "zz", "cc"))
        got = unitmodel.texts_of_tree(self.root, [aa, zz])
        self.assertEqual(got, {aa: yaml.safe_dump({"project": "aa"}), zz: None})
        self.assertEqual((unitmodel.text_in(got, aa), unitmodel.text_in(got, zz)), (got[aa], None))
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.texts_of_tree(self.root, [aa, cc])
        self.assertEqual(e.exception.where, cc)
        self.assertTrue(e.exception.why.startswith("cannot be read ('utf-8' codec"), e.exception.why)
        commit = git_repo(self.root)
        at = unitmodel.texts_at(self.root, commit, [aa, zz, cc])
        self.assertEqual((unitmodel.text_in(at, aa), unitmodel.text_in(at, zz)), (got[aa], None))
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.text_in(at, cc)
        self.assertIs(e.exception, at[cc])

    def test_one_line_per_unit_in_the_order_given(self):
        rc, out, err = self.cli("--root", self.root, "bb/h2", "aa/h1")
        self.assertEqual((rc, err), (0, ""))
        self.assertEqual(out, "%s\n%s\n" % (self.line("bb/h2", True), self.line("aa/h1", False)))

    def test_json(self):
        rc, out, err = self.cli("--root", self.root, "--json", "aa/h1", "bb/h2")
        self.assertEqual((rc, err), (0, ""))
        self.assertEqual([json.loads(line) for line in out.splitlines()], [
            {"unit": "aa/h1", "model": {k: RELEASE["semantics"][k] for k in unitmodel.MODEL_FIELDS},
             "checker": DEFAULT_CHECKER, "own": False, "where": "release.yaml", "from": "release"},
            {"unit": "bb/h2", "model": {k: OWN_SEMANTICS[k] for k in unitmodel.MODEL_FIELDS},
             "checker": OWN_CHECKER, "own": True, "where": "projects/bb/project.yaml", "from": "project"}])

    def test_all_is_every_fuzz_target_folder_sorted_in_a_tree_and_at_a_commit(self):
        want = "".join(l + "\n" for l in (self.line("aa/h1", False), self.line("bb/h2", True),
                                          self.line("bb/h3", True)))
        self.assertEqual(self.cli("--root", self.root, "--all"), (0, want, ""))
        commit = git_repo(self.root)
        self.assertEqual(self.cli("--repo", self.root, "--commit", commit, "--all"), (0, want, ""))
        self.assertEqual(self.cli("--repo", self.root, "--commit", commit, "bb/h3", "aa/h1"),
                         (0, "%s\n%s\n" % (self.line("bb/h3", True), self.line("aa/h1", False)), ""))
        # --repo may name a directory inside the checkout: a commit's paths are read from its root, never from it
        self.assertEqual(self.cli("--repo", os.path.join(self.root, "projects"), "--commit", commit, "--all"),
                         (0, want, ""))

    def test_a_project_with_one_block_exits_1_naming_the_file(self):
        self.write("projects/bb/project.yaml", yaml.safe_dump({"project": "bb", "images": {"checker": OWN_CHECKER}}))
        commit = git_repo(self.root)
        for argv in (("--root", self.root, "bb/h2"), ("--root", self.root, "--all"),
                     ("--repo", self.root, "--commit", commit, "bb/h2")):
            with self.subTest(argv=argv):
                rc, out, err = self.cli(*argv)
                self.assertEqual((rc, out), (1, ""))
                self.assertIn("projects/bb/project.yaml", err)
                self.assertIn("names images and no semantics", err)

    def test_an_unknown_unit_exits_1(self):
        commit = git_repo(self.root)
        for unit in ("aa/nope", "aa/bin", "aa/notes", "zz/h1"):
            for where in (("--root", self.root), ("--repo", self.root, "--commit", commit)):
                with self.subTest(unit=unit, where=where):
                    rc, out, err = self.cli(*where, "aa/h1", unit)
                    self.assertEqual((rc, out), (1, ""))
                    self.assertIn("projects/%s/harness.yaml" % unit, err)

    def test_a_usage_error_exits_2(self):
        for argv in ((), ("--root", self.root), ("--root", self.root, "--all", "aa/h1"), ("--repo", self.root, "--all"),
                     ("--commit", "HEAD", "--all"), ("--root", self.root, "--repo", self.root, "--commit", "HEAD",
                                                     "--all"), ("--root", self.root, "aa/h1/x")):
            with self.subTest(argv=argv):
                self.assertEqual(self.cli(*argv)[0], 2)

    def test_the_command(self):
        """python3 -m oft.unitmodel, as a shell reader runs it from tools/."""
        done = subprocess.run([sys.executable, "-B", "-m", "oft.unitmodel", "--root", self.root, "aa/h1", "bb/h3"],
                              cwd=TOOLS, capture_output=True, text=True)
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.assertEqual(done.stdout, "%s\n%s\n" % (self.line("aa/h1", False), self.line("bb/h3", True)))

    def test_units_of_a_tree_and_at_a_commit_take_each_harness_s_own(self):
        """R1: units_of_tree and units_at_commit give each unit its harness's own model, else its project's, else
        release.yaml's: pub/own at B naming its harness.yaml, pub/sib at A naming pub's project.yaml, and dflt/h1 at
        release.yaml's; at a commit in one ls-tree and one cat-file --batch, with the same answer as the checkout; and
        with with_release, release.yaml's own UnitModel beside it.  for_tree and at_commit keep their answer per project
        (D3)."""
        write_pub(self.write)
        bb = unitmodel.UnitModel(OWN_SEMANTICS, OWN_CHECKER, True, "projects/bb/project.yaml")
        want = {"aa/h1": AT_DEFAULT, "bb/h2": bb, "bb/h3": bb, "dflt/h1": AT_DEFAULT, "pub/own": AT_B, "pub/sib": AT_A}
        got = unitmodel.units_of_tree(self.root)
        self.assertEqual(got, want)
        self.assertEqual(list(got), sorted(want))
        units = ["pub/sib", "dflt/h1", "pub/own"]
        self.assertEqual(unitmodel.units_of_tree(self.root, units), {u: want[u] for u in units})
        # with_release: release.yaml's own UnitModel beside the answer, though no unit asked for is at it
        self.assertEqual(unitmodel.units_of_tree(self.root, ["pub/own"], with_release=True),
                         (AT_DEFAULT, {"pub/own": AT_B}))
        commit = git_repo(self.root)
        run = subprocess.run
        with mock.patch.object(unitmodel.subprocess, "run", side_effect=run) as spy:
            got = unitmodel.units_at_commit(self.root, commit, units)
        self.assertEqual([c.args[0][3:5] for c in spy.call_args_list], [["ls-tree", "--full-tree"],
                                                                         ["cat-file", "--batch"]])
        self.assertEqual(got, {u: want[u] for u in units})
        self.assertEqual(unitmodel.units_at_commit(self.root, commit, sorted(want)), want)
        self.assertEqual(unitmodel.units_at_commit(self.root, commit, ["pub/own"], with_release=True),
                         (AT_DEFAULT, {"pub/own": AT_B}))
        self.assertEqual(unitmodel.for_tree(self.root, ["pub", "dflt"]), {"pub": AT_A, "dflt": AT_DEFAULT})
        self.assertEqual(unitmodel.at_commit(self.root, commit, ["pub", "dflt"]), {"pub": AT_A, "dflt": AT_DEFAULT})
        # a unit that is no fuzz target folder is refused naming its harness.yaml; git read it, so not as exit 3's
        for unit in ("pub/nope", "aa/bin"):
            with self.subTest(unit=unit):
                with self.assertRaises(unitmodel.UnitModelError) as e:
                    unitmodel.units_of_tree(self.root, ["pub/own", unit])
                self.assertEqual(str(e.exception), "projects/%s/harness.yaml: no such fuzz target folder, so %s is no "
                                                   "unit" % (unit, unit))
                with self.assertRaises(unitmodel.UnitModelError) as e:
                    unitmodel.units_at_commit(self.root, commit, ["pub/own", unit])
                self.assertEqual(e.exception.where, "projects/%s/harness.yaml at %s" % (unit, commit))
                self.assertNotIsInstance(e.exception, unitmodel.GitReadError)
        # a later commit where pub/own names one block is refused naming its harness.yaml at that commit
        self.write(OWN_YAML, yaml.safe_dump({k: v for k, v in at_b().items() if k != "images"}))
        later = git_commit(self.root)
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.units_at_commit(self.root, later, ["pub/sib", "pub/own"])
        self.assertEqual(e.exception.where, "%s at %s" % (OWN_YAML, later))

    def test_units_at_a_commit_are_by_default_every_fuzz_target_folder_of_the_commit(self):
        """units_at_commit with no units gives every fuzz target folder of the commit, sorted, as units_of_tree with no
        units gives every one of the tree, and as `oft.unitmodel --all` lists them: the answer that
        tools/publish/plan.py (UNIT_MODELS) reads at a commit.  One more git lists them (an ls-tree -r, _commit_units),
        before the ls-tree and the cat-file --batch that read them.  The commit's tree is read, never the checkout: a
        fuzz target folder the checkout adds after the commit is none of them; aa/bin, a project's own folder, is none
        either.  An empty list of units is no unit, not every one."""
        write_pub(self.write)
        commit = git_repo(self.root)
        want = unitmodel.units_of_tree(self.root)
        self.assertEqual(list(want), ["aa/h1", "bb/h2", "bb/h3", "dflt/h1", "pub/own", "pub/sib"])
        self.write("projects/dflt/h2/harness.yaml", "project: dflt\nharness: h2\n")
        self.assertIn("dflt/h2", unitmodel.units_of_tree(self.root))
        run = subprocess.run
        with mock.patch.object(unitmodel.subprocess, "run", side_effect=run) as spy:
            got = unitmodel.units_at_commit(self.root, commit)
        self.assertEqual([c.args[0][3:5] for c in spy.call_args_list], [["ls-tree", "-r"], ["ls-tree", "--full-tree"],
                                                                         ["cat-file", "--batch"]])
        self.assertEqual(got, want)
        self.assertEqual(list(got), list(want))
        self.assertEqual(unitmodel.units_at_commit(self.root, commit, with_release=True), (AT_DEFAULT, want))
        self.assertEqual(unitmodel.units_at_commit(self.root, commit, []), {})

    def test_a_harness_yaml_without_either_word_is_not_parsed(self):
        """D4: a harness.yaml whose bytes hold neither `semantics` nor `images` is never parsed, in a tree or at a
        commit: it names neither block, so its unit takes its project's.  pub/sib's is no YAML here, and pub/sib still
        reads as pub's model.  A harness.yaml that holds either word is parsed, and refused by name when it is no
        YAML."""
        write_pub(self.write)
        self.write(SIB_YAML, "project: pub\nharness: [sib\n")
        commit = git_repo(self.root)
        units = ["pub/own", "pub/sib", "dflt/h1"]
        parse = unitmodel._parse
        for read in (lambda: unitmodel.units_of_tree(self.root, units),
                     lambda: unitmodel.units_at_commit(self.root, commit, units)):
            with mock.patch.object(unitmodel, "_parse", side_effect=parse) as spy:
                got = read()
            self.assertEqual(got, {"pub/own": AT_B, "pub/sib": AT_A, "dflt/h1": AT_DEFAULT})
            self.assertEqual(sorted(c.args[1].split(" at ")[0] for c in spy.call_args_list),
                             sorted(["release.yaml", PUB_YAML, "projects/dflt/project.yaml", OWN_YAML]))
        self.write(SIB_YAML, "project: pub\nharness: [sib\n# no images here\n")
        later = git_commit(self.root)
        for read, where in ((lambda: unitmodel.units_of_tree(self.root, ["pub/sib"]), SIB_YAML),
                            (lambda: unitmodel.units_at_commit(self.root, later, ["pub/sib"]),
                             "%s at %s" % (SIB_YAML, later))):
            with self.subTest(where=where), self.assertRaises(unitmodel.UnitModelError) as e:
                read()
            self.assertEqual(e.exception.where, where)
            self.assertTrue(e.exception.why.startswith("not YAML"), e.exception.why)

    def test_a_harness_yaml_the_tree_lists_and_git_cannot_read_is_refused(self):
        """As for a project.yaml: cat-file --batch answers `missing`, with exit 0, for an object it cannot read.  A
        harness.yaml the commit's tree lists is refused when its object is gone, naming the file, and never read as one
        that names neither block: pub/own names model B, and would read as pub's.  It exits 3 on the command line, as
        any reading that failed does."""
        write_pub(self.write)
        commit = git_repo(self.root)
        self.remove_object(commit, OWN_YAML)
        with self.assertRaises(unitmodel.GitReadError) as e:
            unitmodel.units_at_commit(self.root, commit, ["pub/sib", "pub/own"])
        self.assertEqual(e.exception.where, "%s at %s" % (OWN_YAML, commit))
        self.assertIn("git cannot read its object", e.exception.why)
        for argv in (("pub/own",), ("--all",), ("--json", "pub/sib", "pub/own")):
            with self.subTest(argv=argv):
                rc, out, err = self.cli("--repo", self.root, "--commit", commit, *argv)
                self.assertEqual((rc, out), (3, ""))
                self.assertIn("%s at %s" % (OWN_YAML, commit), err)
        # a unit whose files git reads still reads
        self.assertEqual(unitmodel.units_at_commit(self.root, commit, ["pub/sib"]), {"pub/sib": AT_A})

    def test_a_harness_line_reads_own_and_its_json_names_its_harness_yaml(self):
        """D2: the line stays `<unit> <commit> <checker> own|default`, four fields, so pub/own's reads `own` in its
        own checker; --json adds "where", the file whose blocks are in force: pub/own's harness.yaml, pub's
        project.yaml for pub/sib, and release.yaml for dflt/h1.  The same in a tree and at a commit."""
        write_pub(self.write)
        commit = git_repo(self.root)
        units = ("pub/own", "pub/sib", "dflt/h1")
        lines = ("pub/own %s %s own\npub/sib %s %s own\ndflt/h1 %s %s default\n"
                 % (B_SEMANTICS["commit"], B_CHECKER, OWN_SEMANTICS["commit"], OWN_CHECKER, DEFAULT_COMMIT,
                    DEFAULT_CHECKER))
        objects = [{"unit": "pub/own", "model": {k: B_SEMANTICS[k] for k in unitmodel.MODEL_FIELDS},
                    "checker": B_CHECKER, "own": True, "where": OWN_YAML, "from": "harness"},
                   {"unit": "pub/sib", "model": {k: OWN_SEMANTICS[k] for k in unitmodel.MODEL_FIELDS},
                    "checker": OWN_CHECKER, "own": True, "where": PUB_YAML, "from": "project"},
                   {"unit": "dflt/h1", "model": {k: RELEASE["semantics"][k] for k in unitmodel.MODEL_FIELDS},
                    "checker": DEFAULT_CHECKER, "own": False, "where": "release.yaml", "from": "release"}]
        for where in (("--root", self.root), ("--repo", self.root, "--commit", commit)):
            with self.subTest(where=where):
                self.assertEqual(self.cli(*where, *units), (0, lines, ""))
                rc, out, err = self.cli(*where, "--json", *units)
                self.assertEqual((rc, err), (0, ""))
                self.assertEqual([json.loads(line) for line in out.splitlines()], objects)
                rc, out, err = self.cli(*where, "--all")
                self.assertEqual((rc, err), (0, ""))
                self.assertIn("pub/own %s %s own\n" % (B_SEMANTICS["commit"], B_CHECKER), out)
                # every line of the command line's own answer, each unit of the tree, is four fields
                self.assertEqual({len(line.split(" ")) for line in out.splitlines()}, {4})


class StripModel(unittest.TestCase):
    """D6: strip_model(text) is the text of a harness.yaml less its two blocks and the comment and blank lines directly
    above the first of them: what keys.py digests for a sibling that names a model, so that no unit's key reads another
    unit's model (R3)."""

    def test_the_documented_form_is_cut_whole(self):
        self.assertEqual(unitmodel.strip_model(HARNESS_TEXT + blocks()), HARNESS_TEXT)
        self.assertEqual(unitmodel.strip_model(HARNESS_TEXT + blocks(OWN_SEMANTICS, OWN_CHECKER)), HARNESS_TEXT)
        # images in flow form, and a text with Windows line ends, likewise
        flow = blocks().replace("images:\n  checker: %s\n" % B_CHECKER, "images: {checker: %s}\n" % B_CHECKER)
        self.assertIn("images: {checker:", flow)
        self.assertEqual(unitmodel.strip_model(HARNESS_TEXT + flow), HARNESS_TEXT)
        self.assertEqual(unitmodel.strip_model((HARNESS_TEXT + blocks()).replace("\n", "\r\n")),
                         HARNESS_TEXT.replace("\n", "\r\n"))
        # the cut text holds the data of the whole one less the two blocks
        whole = yaml.safe_load(HARNESS_TEXT + blocks())
        self.assertEqual(yaml.safe_load(unitmodel.strip_model(HARNESS_TEXT + blocks())),
                         {k: v for k, v in whole.items() if k not in ("semantics", "images")})

    def test_a_comment_line_and_a_blank_line_directly_above_the_blocks_are_cut_with_them(self):
        for above in ("\n# This harness is checked at its own model (OSSV-775).\n", "# its own model\n\n",
                      "\n\n# its own model\n#   and its checker\n\n"):
            with self.subTest(above=above):
                self.assertEqual(unitmodel.strip_model(HARNESS_TEXT + above + blocks()), HARNESS_TEXT)
        # a comment above another key stays, and so does a comment after the blocks
        commented = HARNESS_TEXT.replace("\nstatements:\n", "\n# the statements\nstatements:\n")
        self.assertIn("# the statements\n", commented)
        self.assertEqual(unitmodel.strip_model(commented + "\n# own\n" + blocks() + "# the end\n"),
                         commented + "# the end\n")

    def test_a_harness_yaml_that_names_neither_is_returned_byte_identical(self):
        texts = []
        for p in ("zlib/checksum_fuzzer", "zlib/api-driver", "json/fuzzer-parse_bjdata"):
            with open(os.path.join(FIXTURE, "projects", p, "harness.yaml"), encoding="utf-8") as f:
                texts.append(f.read())
        texts += [HARNESS_TEXT.replace("summary: ", "summary: It reads images and semantics. "),
                  HARNESS_TEXT + "# semantics and images: none\n", "", "- images\n- semantics\n",
                  "project: pub\nextra:\n  semantics: {commit: x}\n  images: {checker: y}\n"]
        for text in texts:
            with self.subTest(text=text[:40]):
                self.assertEqual(unitmodel.strip_model(text), text)

    def test_blocks_it_cannot_cut_by_whole_lines_are_refused(self):
        """Fail closed: a text whose blocks cannot be cut as one run of whole lines that leaves the rest of the file
        as it was is a UnitModelError, never a text that still holds a part of a block or lost a part of another
        entry."""
        sem, images = blocks().split("images:")
        for name, text in (
                ("a flow mapping", "{project: pub, harness: own, semantics: {commit: x}, images: {checker: y}}\n"),
                ("another entry between the blocks", HARNESS_TEXT + sem + "rejects:\n- {where: 'source/a.c:1', what: "
                 "x}\nimages:" + images),
                ("an anchor in a block", HARNESS_TEXT + sem.replace("semantics:", "semantics: &model") + "images:"
                 + images + "again: *model\n"),
                ("a line break the cut does not read as one", HARNESS_TEXT + "# its own model\r" + blocks()),
                ("no YAML", HARNESS_TEXT + "images: [\n")):
            with self.subTest(name=name), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.strip_model(text)
            self.assertEqual(e.exception.where, "harness.yaml")
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.strip_model(HARNESS_TEXT + "images: [\n", where=OWN_YAML)
        self.assertEqual(e.exception.where, OWN_YAML)

    def test_a_top_level_merge_key_is_refused(self):
        """yaml.compose, whose key lines strip_model cuts, keeps a merge key (`<<`) as a key of its own, while the data
        the resolver reads (blocks) holds the merged entries as top-level keys: a block that only the merge gives has
        no key line to cut, and would stay in the text every sibling's key and view hold.  So a text whose data names a
        block that no top-level key line names is refused, and so is a text that names its blocks with a top-level
        merge key beside them."""
        why = "its semantics and images cannot be cut as whole lines: "
        merged = HARNESS_TEXT + "<<:\n" + "".join("  %s\n" % line for line in blocks().splitlines())
        self.assertEqual(sorted(unitmodel.blocks(merged, OWN_YAML, harness=True)), ["images", "semantics"])
        sem = blocks().split("images:")[0]
        for name, text, reason in (
                ("both blocks only from the merge", merged,
                 "no top-level key line of the file names images and semantics, which a merge key (`<<`) puts among "
                 "its data's top-level keys"),
                ("one block only from the merge", HARNESS_TEXT + "<<: {images: {checker: %s}}\n" % B_CHECKER + sem,
                 "no top-level key line of the file names images, which a merge key (`<<`) puts among its data's "
                 "top-level keys"),
                ("a merge key beside the blocks", HARNESS_TEXT + "<<: {owner: x}\n" + blocks(),
                 "the file has a top-level merge key (`<<`), whose entries have no key line of their own")):
            with self.subTest(name=name), self.assertRaises(unitmodel.UnitModelError) as e:
                unitmodel.strip_model(text, where=OWN_YAML)
            self.assertEqual((e.exception.where, e.exception.why), (OWN_YAML, why + reason))
        # a merge key in a text that names neither block, in its lines or in its data, leaves nothing to cut
        text = HARNESS_TEXT + "# no semantics and no images\n<<: {owner: x}\n"
        self.assertEqual(unitmodel.strip_model(text), text)


# Every reader of a unit's model (R1's class, the plan's table "Readers, each with what changes"): the file, and the
# test that runs its case of a harness at its own model beside a sibling at its public project's own model (the shared
# fixture above), as the plan's trace and its table "Each reader's new case" name it.  cls is None for a pytest
# function at the top of its file.  A row of the plan that names several files, or one file with a case for each of
# its parts, has an entry for each.  The plan's rows of a file that only names unitmodel.py in a comment, and reads no
# unit's model (schemas/harness.yaml, schemas/project.yaml, model.yaml's header, tools/enroll/check.sh, which hands
# each unit to check-units.sh), are no reader and no row.  Nor is a file that names unitmodel.py only in a string's
# prose and reads no unit's model: it is an entry of NAMED_ONLY, with why, while its code imports and runs no resolver.
Reader = collections.namedtuple("Reader", "path file cls name")
READERS = tuple(Reader(*row) for row in (
    ("tools/oft/unitmodel.py",
     "tools/oft/tests/test_unitmodel.py", "Trees", "test_units_of_a_tree_and_at_a_commit_take_each_harness_s_own"),
    ("tools/oft/facts.py",
     "tools/oft/tests/test_generate.py", "Fingerprints", "test_a_statement_hashes_the_version_of_its_harness_s_model"),
    ("tools/oft/keys.py",
     "tools/oft/tests/test_keys.py", "KeysModelsAndImages", "test_a_harness_s_own_checker_keys_its_build_parts"),
    ("tools/oft/unitpaths.py",
     "tools/oft/tests/test_fetch_check.py", "Check", "test_a_sibling_at_its_own_model_is_mounted_as_its_filtered_copy"),
    ("tools/oft/contracts.py",
     "tools/oft/tests/test_contracts.py", "ContractKeys", "test_the_image_is_the_checker_its_harness_names"),
    ("tools/oft/revisions.py",
     "tools/oft/tests/test_revisions.py", "Revisions", "test_a_harness_s_own_model_marks_its_statements_alone"),
    ("tools/oft/generate.py",
     "tools/oft/tests/test_generate.py", "OwnModel",
     "test_a_harness_at_its_own_model_is_named_on_its_page_and_in_the_readme_and_proofs_md"),
    ("tools/oft/check.py",
     "tools/oft/tests/test_fetch_check.py", "Check",
     "test_check_units_checks_a_harness_at_its_own_model_in_its_checker_and_its_sibling_in_its_project_s"),
    # lint.py: check_model_field; _unit_models and check_model_import (D5); check_model; check_pins
    ("tools/oft/lint.py",
     "tools/oft/tests/test_lint.py", "ModelField", "test_a_harness_that_names_both_blocks_passes"),
    ("tools/oft/lint.py",
     "tools/oft/tests/test_lint.py", "ModelImport",
     "test_a_harness_at_its_own_model_requires_its_sibling_at_its_project_s"),
    ("tools/oft/lint.py",
     "tools/oft/tests/test_model.py", "ModelRule", "test_a_harness_s_own_model_whose_cut_is_not_its_lines"),
    ("tools/oft/lint.py",
     "tools/oft/tests/test_model.py", "PinsRule", "test_a_harness_s_own_model_on_no_branch_or_tag"),
    # model.py: named_models (lint's model and pins), not_the_default (the words of R2's refusal, which OSSV-798 keeps
    # in ossv-gate publish alone) and own_files (images.yml, the project-models action), there and not in facts.py or
    # unitmodel.py so that a change of them moves no key
    ("tools/oft/model.py",
     "tools/oft/tests/test_model.py", "ModelRule", "test_a_harness_s_own_model_whose_cut_is_not_its_lines"),
    ("tools/oft/model.py",
     "tools/oft/tests/test_workflow_verdicts.py", "ImagesAttestationTest",
     "test_verify_pins_verifies_a_checker_only_a_harness_names"),
    ("tools/oft/ci/check-units.sh",
     "tools/oft/tests/test_fetch_check.py", "Check",
     "test_check_units_checks_a_harness_at_its_own_model_in_its_checker_and_its_sibling_in_its_project_s"),
    ("tools/oft/ci/model-projects.py",
     "tools/oft/tests/test_workflow_verdicts.py", "ModelProjectsTest", "test_a_harness_yaml_the_change_lists"),
    # pr.yml's reach step and its fallback regex
    (".github/workflows/pr.yml",
     "tools/oft/tests/test_fetch_check.py", "ReachStep",
     "test_the_reach_step_runs_the_lps_pin_job_for_a_harness_s_own_model"),
    # release-check.yml's plan step
    (".github/workflows/release-check.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "LpsPinTest",
     "test_the_push_path_reads_a_harness_s_own_model_as_pr_yml_s_reach_step_does"),
    ("tools/oft/ci/project-models/action.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "LpsPinTest",
     "test_a_harness_model_whose_cut_hashes_to_its_line_passes_the_pin_step"),
    # the sparse checkouts of pr.yml, release-check.yml and images.yml
    (".github/workflows/pr.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "SparseCheckoutTest",
     "test_a_checkout_that_lists_project_yaml_for_a_model_lists_harness_yaml_too"),
    (".github/workflows/release-check.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "SparseCheckoutTest",
     "test_a_checkout_that_lists_project_yaml_for_a_model_lists_harness_yaml_too"),
    (".github/workflows/images.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "SparseCheckoutTest",
     "test_a_checkout_that_lists_project_yaml_for_a_model_lists_harness_yaml_too"),
    # images.yml's plan, and its verify-pins
    (".github/workflows/images.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "ImagesModelLegTest",
     "test_the_plan_lists_a_leg_for_a_commit_only_a_harness_names"),
    (".github/workflows/images.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "ImagesAttestationTest",
     "test_verify_pins_verifies_a_checker_only_a_harness_names"),
    (".github/workflows/weekly.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "WeeklySnapshotTest",
     "test_a_harness_at_its_own_model_takes_elf_snapshot_at_its_commit"),
    # enroll.yml's checker step, and its segments step (D10)
    (".github/workflows/enroll.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "EnrollCheckerTest",
     "test_the_step_pulls_each_checker_the_project_s_harnesses_name"),
    (".github/workflows/enroll.yml",
     "tools/oft/tests/test_workflow_verdicts.py", "EnrollCheckerTest",
     "test_the_segments_step_splits_each_harness_in_its_own_checker"),
    # the enrollment: carry and segments.sh (D10), backfill-checks, and facts.py (D10, D11)
    ("tools/enroll/carry",
     "tools/enroll/tests/test_facts.py", "CarrySegments", "test_each_harness_s_binaries_are_split_in_its_own_checker"),
    ("tools/enroll/segments.sh",
     "tools/enroll/tests/test_facts.py", "CarrySegments", "test_each_harness_s_binaries_are_split_in_its_own_checker"),
    ("tools/enroll/backfill-checks",
     "tools/enroll/tests/test_backfill.py", "Backfill",
     "test_a_harness_at_its_own_model_counts_the_checks_made_at_that_model"),
    ("tools/enroll/facts.py",
     "tools/enroll/tests/test_facts.py", "EndToEnd",
     "test_a_harness_at_its_own_model_counts_the_checks_made_at_that_model"),
    ("tools/enroll/facts.py",
     "tools/enroll/tests/test_facts.py", "CarryForward",
     "test_a_rebuilt_harness_keeps_its_own_blocks_as_its_last_entries"),
    # the check of a binary archive, whose CHECK_FILES names unitmodel.py: facts.load, which it runs, reads each unit's
    # model through it
    ("tools/enroll/ci/archive_check.py",
     "tools/enroll/tests/test_ci.py", "ArchiveCheck",
     "test_a_harness_at_its_own_model_beside_its_sibling_at_its_project_s_passes"),
    # the build cluster (D12, D6)
    ("dev/stream/bin/ossv-n6-cluster",
     "dev/stream/bin/test_ossv_n6.py", "ProjectModelImage", "test_stage_records_each_unit_s_checker_and_its_file"),
    ("dev/stream/bin/ossv-n6-pod",
     "dev/stream/bin/test_ossv_n6.py", "ProjectModelImage",
     "test_the_pod_view_holds_the_filtered_copy_of_a_sibling_at_its_own_model"),
    # pr-inputs, which holds each unit of a route entry to the entry's checker image (OSSV-1011)
    ("dev/stream/bin/ossv-verdicts",
     "dev/stream/tests/test_ossv_verdicts.py", "PrInputsTest",
     "test_a_harness_at_its_own_model_is_checked_in_its_checker_and_its_sibling_in_its_project_s"),
    # the stream tools whose messages name the file --json's "where" names (D2); a program whose code is its body (THE
    # BODY of dev/stream/bin/ossv_tools_bootstrap.py) reads a unit's model in that body
    ("dev/stream/bin/ossv_check_of_record_body.py",
     "dev/stream/tests/test_ossv_check_of_record.py", "ClusterRequestProjectChecker",
     "test_a_job_of_a_harness_at_its_own_checker_counts_and_a_refusal_names_its_harness_yaml"),
    ("dev/stream/bin/ossv-cuts",
     "dev/stream/bin/test_ossv_cuts_key.py", "TestCheckerImageOwnModel",
     "test_a_harness_s_own_checker_names_its_harness_yaml"),
    ("dev/stream/bin/ossv_declined_calls_body.py",
     "dev/stream/tests/test_ossv_declined_calls.py", None,
     "test_a_harness_whose_harness_yaml_names_its_own_model_needs_lps"),
    ("dev/stream/bin/ossv-unit-rows",
     "dev/stream/tests/test_ossv_unit_rows.py", None, "test_planted_unit_with_its_own_checker"),
    # the paired run's check step (D9), ship-cluster.sh: it takes each unit's own checker from the line of the checked
    # commit's resolver.  ns.py beside it reads release.yaml's checker alone, names no unitmodel and changes nothing, so
    # it is no row; the rest of the retired VM route went with the lane folder (OSSV-665).
    ("dev/evals/paired-run/check/ship-cluster.sh",
     "dev/evals/paired-run/tests/test_ship_cluster.py", "SubmitLabels",
     "test_a_harness_at_its_own_model_runs_in_its_checker_and_its_sibling_in_release_yaml_s"),
    # R2 (D7, D8), which OSSV-798 keeps in ossv-gate publish alone
    ("dev/stream/bin/ossv_gate_body.py",
     "dev/stream/bin/test_ossv_gate_publish_child.py", "PublishModels",
     "test_a_harness_at_its_own_model_is_refused_before_any_commit"),
    # OSSV-798: the release reads each unit's model through B's resolver, each in a process of its own
    ("tools/publish/plan.py",
     "tools/publish/tests/test_plan.py", "Sweep",
     "test_one_moved_harness_gives_two_legs_the_moved_one_with_its_checker_and_d4_s_targets"),
    ("tools/publish/verify",
     "tools/publish/tests/test_verify.py", "MeaningLines",
     "test_a_move_of_the_model_alone_is_not_refused_and_writes_the_line_with_both_commits"),
    ("tools/publish/overlay.py",
     "tools/publish/tests/test_overlay.py", "KeptUnits",
     "test_a_kept_unit_keeps_ps_form_and_its_sibling_publishes_in_both_modes"),
    # D5's pin: held-precheck leaves WORK's release.yaml as K has it, so P's tools resolve each pinned unit to the
    # model X states it at, and writes that unit's model and checker beside its verdict
    ("tools/publish/held-precheck",
     "tools/publish/tests/test_verify.py", "HeldModelPin",
     "test_held_precheck_leaves_work_as_k_has_it_for_ps_tools_that_resolve_each_unit"),
    # P's resolver checks that it gives each unit the checker the plan names, before the unit is checked
    ("tools/publish/dry-run",
     "tools/publish/tests/test_dry_run.py", "ChecksImages",
     "test_a_fake_run_with_one_moved_unit_records_its_image_and_the_sibling_s"),
    (".github/workflows/publish-gate.yml",
     "tools/publish/tests/test_workflows.py", "Gate",
     "test_a_unit_is_checked_only_in_the_checker_the_plan_names_for_it"),
    # OSSV-892: the gate's own-model pins (release reachable --own-models) and the plan's g2 and j8-pins subjects
    # read each unit's model through S's resolver
    ("tools/publish/release_byhand.py",
     "tools/publish/tests/test_release.py", "Reachable",
     "test_a_harness_s_own_model_commit_is_read_with_own_models"),
    ("tools/publish/release_checks.py",
     "tools/publish/tests/test_release_checks.py", "Route",
     "test_a_change_of_one_harness_s_own_model_commit_routes_j8_pins_and_g2_with_that_commit_among_their_subjects"),
    # outside.py's j1 image readers, with no --checker, read the attestation of each unit's own checker through B's
    # resolver (own_checkers)
    ("tools/publish/outside.py",
     "tools/publish/tests/test_candidate_answers.py", "OutsideRows",
     "test_image_attestations_answers_each_checker_of_the_plan"),
))
# The files that name unitmodel.py only in a string's prose and read no unit's model, each with why: the scan counts
# such a path as a copy's (uses_resolver), and holds each of these to its prose alone (not_named_only), so one that
# comes to import or run the resolver, or no longer names it, fails the scan until its entry is corrected
NAMED_ONLY = {
    "tools/publish/gate-job": (
        "its REVIEWED table's review record of a reviewed oft (pull request 3782) says in prose what that pinned "
        "tools/oft's unitmodel.py does"),
    "dev/stream/bin/ossv-gate-job": (
        "its REVIEWED table's review record of a reviewed oft (pull request 3782) says in prose what that pinned "
        "tools/oft's unitmodel.py does"),
    "tools/oft/lint-exceptions.yaml": (
        "its two cluster-word entries name the two lines of unitmodel.py that keep the build cluster's old word until "
        "the switch pull request of OSSV-276 applies OSSV-665's patch, which drops both entries and this one"),
}
# Where a reader may be: the files there, but tests and pages (.md, which run no code), that use the resolver
# (uses_resolver) are each a row of READERS; dev/evals/paired-run/check/ holds the tools that OSSV-665 moved there out
# of the lane
SCANNED = ("tools", ".github/workflows", ".github/scripts", "dev/stream/bin", "dev/evals/paired-run/check")
# A use of the resolver in a file's code: a Python import of it (`from oft import ..., unitmodel`, `from . import (...,
# unitmodel, ...)`, `from oft.unitmodel import ...`, `from .unitmodel import ...`, `import oft.unitmodel`), a run of
# its command line (`-m oft.unitmodel`, or `"-m", "oft.unitmodel"` in an argument list), or a path to a copy of it,
# one whose last part is unitmodel.py (`tools/oft/unitmodel.py`, `"$root/$check_oft/unitmodel.py"`, a join ending in
# `"unitmodel.py"`, `RESOLVER=(... unitmodel.py)`), and so not test_unitmodel.py.  IMPORT_OR_RUN matches an import or a
# run, COPY_PATH a path, and USES_RESOLVER any of them
IMPORT_OR_RUN = re.compile(r"\bfrom[ \t]+(?:oft|\.)[ \t]+import[ \t]+(?:\([\w\s,]*|[\w \t,]*)\bunitmodel\b"
                           r"|\bfrom[ \t]+(?:oft)?\.unitmodel[ \t]+import\b"
                           r"|\bimport[ \t]+oft\.unitmodel\b"
                           r"|-m[\"',\s]+oft\.unitmodel\b")
COPY_PATH = re.compile(r"(?<![\w.-])unitmodel\.py\b")
USES_RESOLVER = re.compile(IMPORT_OR_RUN.pattern + "|" + COPY_PATH.pattern)


def code(text):
    """text, a file's, less its comment lines (a line whose first character that is not blank is #)."""
    return "\n".join(line for line in text.split("\n") if not line.lstrip().startswith("#"))


def uses_resolver(text):
    """Whether text, a file's, uses the resolver: USES_RESOLVER matches its code, outside its comment lines, so a file
    that names unitmodel only in a comment, or a table's comment and its rows that name test_unitmodel.py, is no reader
    of a unit's model through the resolver.  A path to unitmodel.py in a string (a message's, a docstring's) counts as
    a copy's: the rule cannot tell the two apart, and such a file is listed rather than missed, a row of READERS or,
    when that path is its strings' prose alone, an entry of NAMED_ONLY."""
    return bool(USES_RESOLVER.search(code(text)))


def not_named_only(text):
    """Why text, a file of NAMED_ONLY's, does not name unitmodel.py only in a string's prose, or None: its code (code)
    imports or runs the resolver (IMPORT_OR_RUN), or names no unitmodel.py (COPY_PATH)."""
    text = code(text)
    if IMPORT_OR_RUN.search(text):
        return "it imports or runs the resolver: a reader, a row of READERS with its harness case, not of NAMED_ONLY"
    if not COPY_PATH.search(text):
        return "it names unitmodel.py nowhere outside its comment lines: drop its entry of NAMED_ONLY"
    return None


def is_test(rel):
    """Whether rel is a test: a file of a tests/ folder, test_*.py or *_test.py."""
    parts = rel.split("/")
    return "tests" in parts[:-1] or parts[-1].startswith("test_") or parts[-1].endswith("_test.py")


def parsed(rel):
    """The parsed Python test file rel of the repository, or why it cannot be read."""
    try:
        with open(os.path.join(REPO, rel), encoding="utf-8") as f:
            return ast.parse(f.read(), rel)
    except FileNotFoundError:
        return "no such file"
    except (OSError, UnicodeDecodeError, SyntaxError, ValueError) as e:
        return "cannot be read as Python (%s)" % e


@unittest.skipUnless(os.path.isdir(os.path.join(REPO, "dev", "stream")),
                     "no dev/stream/ beside tools/oft: a release removes it with most readers (release_tree.INTERNAL)")
class Readers(unittest.TestCase):
    """R1's class: every reader of a unit's model takes a harness's own model, each with its test (READERS)."""

    def test_every_file_that_reads_a_unit_s_model_is_a_listed_reader(self):
        """A file that uses the resolver (uses_resolver: imports it, runs its command line, or copies it) reads a unit's
        model through it; a new one fails this until it is a row of READERS, with its harness case.  A file that names
        unitmodel only in a comment or a table uses nothing; the rows of readers that take a unit's model by another
        route (through facts.py, or the blocks read on their own) are rows that this scan does not find.  A file of
        NAMED_ONLY is no row while its code names unitmodel.py and neither imports nor runs the resolver
        (not_named_only); else this fails naming it."""
        listed = {r.path for r in READERS}
        found = {}
        for top in SCANNED:
            for path, dirs, files in os.walk(os.path.join(REPO, *top.split("/"))):
                dirs[:] = sorted(d for d in dirs if d != "__pycache__" and not d.startswith("."))
                for name in sorted(files):
                    rel = os.path.relpath(os.path.join(path, name), REPO).replace(os.sep, "/")
                    if name.endswith(".md") or is_test(rel) or os.path.islink(os.path.join(path, name)):
                        continue
                    with open(os.path.join(path, name), "rb") as f:
                        data = f.read()
                    if b"unitmodel" in data:
                        text = data.decode("utf-8", "replace")
                        if uses_resolver(text):
                            found[rel] = text
        self.assertIn("tools/oft/unitmodel.py", found)   # its command line's prog: the scan finds what it must
        failures = []
        unlisted = [rel for rel in found if rel not in listed and rel not in NAMED_ONLY]
        if unlisted:
            failures.append("each of these uses the resolver and is no row of READERS: list it, with its harness case\n"
                            + "\n".join(unlisted))
        # a file the scan does not find names no unitmodel.py in its code
        for rel in sorted(NAMED_ONLY):
            why = not_named_only(found.get(rel, ""))
            if why:
                failures.append(rel + " (" + NAMED_ONLY[rel] + "): " + why)
        if failures:
            self.fail("\n".join(failures))

    def test_a_use_of_the_resolver_is_an_import_a_run_or_a_copy_and_a_mention_is_none(self):
        """uses_resolver: each form of a use in code, and none of a comment, a docstring's name of the module, or a
        path of its test."""
        for text in ("from oft import layout, unitmodel  # the resolver\n", "    from . import (facts, layout,\n"
                     "                   unitmodel, yamlio)\n", "from oft.unitmodel import resolve\n",
                     "from .unitmodel import BLOCKS\n", "import oft.unitmodel\n",
                     'out="$(python3 -m oft.unitmodel --json "$u")"\n',
                     'cmd = [sys.executable, "-m", "oft.unitmodel", "--json"]\n',
                     "  - /tools/oft/unitmodel.py\n", 'os.path.join(tree, "tools", "oft", "unitmodel.py")\n',
                     'if [ -f "$root/$check_oft/unitmodel.py" ]; then\n',
                     "RESOLVER=(__init__.py layout.py unitmodel.py)\n"):
            with self.subTest(text=text):
                self.assertTrue(uses_resolver(text))
        for text in ("# as tools/oft/unitmodel.py resolves it\n", "  # python3 -m oft.unitmodel --json\n",
                     '"""[(project, its unitmodel.UnitModel)] of each project"""\n',
                     "kind\t^tools/oft/tests/test_unitmodel\\.py$\twhy\n",
                     "from oft.tests.test_unitmodel import AT_A\n", "LABEL = 'tools/oft/tests/test_unitmodel.py'\n",
                     "from oft import layout\n"):
            with self.subTest(text=text):
                self.assertFalse(uses_resolver(text))

    def test_a_file_of_named_only_that_imports_the_resolver_is_reported(self):
        """not_named_only: a string's prose that names unitmodel.py, as a review record's does, is a mention alone; with
        an import of the resolver beside it, the text reads a unit's model and is reported."""
        prose = '            "#3686; shapes.py #3209; unitmodel.py #2907; unitpaths.py #2907 (#3209 is "\n'
        self.assertIsNone(not_named_only(prose))
        self.assertEqual(not_named_only("from oft import unitmodel\n" + prose),
                         "it imports or runs the resolver: a reader, a row of READERS with its harness case, not of "
                         "NAMED_ONLY")

    def test_each_reader_has_its_harness_case(self):
        """Each row's test is in its file: the class, and the def in it (at the top of the file for a pytest
        function)."""
        missing, trees = [], {}
        for r in READERS:
            test = "::".join(x for x in (r.file, r.cls, r.name) if x)
            if not os.path.isfile(os.path.join(REPO, r.path)):
                missing.append("%s: no such file, so no reader: correct its row of READERS" % r.path)
                continue
            if r.file not in trees:
                trees[r.file] = parsed(r.file)
            tree = trees[r.file]
            if isinstance(tree, str):
                missing.append("%s (the case of %s): %s %s" % (test, r.path, r.file, tree))
                continue
            body = tree.body
            if r.cls is not None:
                body = [n for c in tree.body if isinstance(c, ast.ClassDef) and c.name == r.cls for n in c.body]
            if not any(isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name == r.name for n in body):
                missing.append("%s (the case of %s): no such test" % (test, r.path))
        if missing:
            self.fail("%d reader(s) have no harness case yet:\n%s" % (len(missing), "\n".join(missing)))


# A line break in a checker, as found on main: release.yaml's checker of release 2026.11.3, and the image a
# forged line names
DBE = ("ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:"
       "dbe610615b7e22cf20e45ac04c0740b05ce9d1ad4211006abf546f845fc3f12f")
EVIL = "ghcr.io/evil/anything@sha256:" + "e" * 64


class OneValue(unittest.TestCase):
    """Each field the command line prints is one value.  The repro: zzz's images.checker holds a line break
    and then a line for coturn/FuzzStun in another image, and `--all` printed that line after coturn/FuzzStun's own, so
    every reader of the lines (check-units.sh's `read`, the N6 build-cluster driver's awk, the check of record) took
    it for that unit's checker, while unit_models_at_commit, which keys.py keys the unit with, kept release.yaml's.
    The resolver refuses a checker that is not one image by digest and a model commit that is not one commit, naming
    the file, and a unit whose name holds a space or a line break; a plain field reads as before."""
    FORGED = "%s own\ncoturn/FuzzStun %s %s" % (OWN_CHECKER, OWN_SEMANTICS["commit"], EVIL)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="oft-unitmodel-")
        self.addCleanup(tmp.cleanup)
        self.root = tmp.name
        self.write("release.yaml", yaml.safe_dump(dict(RELEASE, images=dict(RELEASE["images"], checker=DBE))))
        self.write("projects/coturn/project.yaml", yaml.safe_dump({"project": "coturn"}))
        self.write("projects/coturn/FuzzStun/harness.yaml", "{}\n")
        self.write("projects/zzz/fuzz_zzz_target/harness.yaml", "{}\n")

    write, cli = Trees.write, Trees.cli

    def zzz(self, checker=OWN_CHECKER, **semantics):
        """projects/zzz/project.yaml naming its own model, OWN_SEMANTICS as SEMANTICS changes it, and CHECKER, written
        by yaml.safe_dump: a value with a line break is a double-quoted scalar, as in the repro's file."""
        self.write("projects/zzz/project.yaml", yaml.safe_dump(own("zzz", semantics=dict(OWN_SEMANTICS, **semantics),
                                                                   images={"checker": checker})))

    def where(self):
        """The two places a reader reads: the tree, and a commit of it."""
        return (("--root", self.root), ("--repo", self.root, "--commit", git_repo(self.root)))

    def coturn(self):
        return "coturn/FuzzStun %s %s default\n" % (DEFAULT_COMMIT, DBE)

    def assert_refused(self, argv, *said):
        rc, out, err = self.cli(*argv)
        self.assertEqual((rc, out), (1, ""), err)
        self.assertEqual(err.count("\n"), 1, "a refusal is one line on stderr: %r" % err)
        for s in said:
            self.assertIn(s, err)

    def test_a_line_break_in_a_checker_prints_no_line_for_another_unit(self):
        """The repro: --all prints nothing and exits 1 naming zzz's project.yaml (before this change: exit 0 and a
        third line, `coturn/FuzzStun ... ghcr.io/evil/anything@sha256:eeee... own`); coturn/FuzzStun alone reads
        release.yaml's checker, as unit_models_at_commit, the key's reading, does; zzz has no model and no key."""
        self.zzz(self.FORGED)
        shown = "images.checker is not one image by digest (%s): %s" % (unitmodel.IMAGE_FORM, repr(self.FORGED)[:100])
        places = self.where()
        for where in places:
            with self.subTest(where=where[0]):
                self.assert_refused(where + ("--all",), "projects/zzz/project.yaml", shown)
                self.assert_refused(where + ("--json", "zzz/fuzz_zzz_target"), "projects/zzz/project.yaml")
                self.assertEqual(self.cli(*where, "coturn/FuzzStun"), (0, self.coturn(), ""))
        commit, unit = places[1][-1], "coturn/FuzzStun"
        self.assertEqual(unitmodel.unit_models_at_commit(self.root, commit, [unit])[1][unit].checker, DBE)
        with self.assertRaises(unitmodel.UnitModelError) as e:
            unitmodel.unit_models_at_commit(self.root, commit, [unit, "zzz/fuzz_zzz_target"])
        self.assertEqual(e.exception.where, "projects/zzz/project.yaml at %s" % commit)
        self.assertTrue(e.exception.why.startswith(shown), e.exception.why)

    def test_a_line_break_in_a_harness_s_checker_prints_no_line_for_another_unit(self):
        """The repro in a harness.yaml that names both blocks: --all prints nothing and exits 1 with one line on stderr
        naming that harness.yaml, at a tree and at a commit."""
        rel = "projects/zzz/fuzz_zzz_target/harness.yaml"
        self.write(rel, blocks(OWN_SEMANTICS, self.FORGED))
        shown = "images.checker is not one image by digest (%s): %s" % (unitmodel.IMAGE_FORM, repr(self.FORGED)[:100])
        for where in self.where():
            with self.subTest(where=where[0]):
                named = rel if where[0] == "--root" else "%s at %s" % (rel, where[-1])
                self.assert_refused(where + ("--all",), "oft.unitmodel: %s: %s" % (named, shown))

    def test_a_plain_checker_reads_whole(self):
        """The control: zzz's checker in the plain form prints one line per unit, coturn/FuzzStun's at release.yaml's
        checker."""
        self.zzz()
        want = self.coturn() + "zzz/fuzz_zzz_target %s %s own\n" % (OWN_SEMANTICS["commit"], OWN_CHECKER)
        for where in self.where():
            with self.subTest(where=where[0]):
                self.assertEqual(self.cli(*where, "--all"), (0, want, ""))

    def test_spaces_and_line_ends_are_the_yaml_s_rule(self):
        """The value is what YAML reads, and it must be one image whole.  Spaces after a plain value and a file whose
        lines end in CR LF are no part of the value (YAML's rule), which reads whole; a quoted value keeps every
        character, so one with a trailing space, a CR LF or a form feed in it is refused, naming the file."""
        plain = yaml.safe_dump(own("zzz"))
        line = "  checker: %s\n" % OWN_CHECKER
        self.assertIn(line, plain)
        for case, text in (("spaces after the plain value", plain.replace(line, line[:-1] + "   \n")),
                           ("CR LF line ends", plain.replace("\n", "\r\n"))):
            with self.subTest(case):
                self.write("projects/zzz/project.yaml", text)
                self.assertEqual(unitmodel.for_tree(self.root, ["zzz"])["zzz"].checker, OWN_CHECKER)
                self.assertEqual(self.cli("--root", self.root, "zzz/fuzz_zzz_target")[:2],
                                 (0, "zzz/fuzz_zzz_target %s %s own\n" % (OWN_SEMANTICS["commit"], OWN_CHECKER)))
        for case, quoted in (("a trailing space", '"%s "' % OWN_CHECKER), ("a CR LF", '"%s\\r\\n"' % OWN_CHECKER),
                             ("a form feed", '"%s\\f"' % OWN_CHECKER)):
            with self.subTest(case):
                self.write("projects/zzz/project.yaml", plain.replace(line, "  checker: %s\n" % quoted))
                with self.assertRaises(unitmodel.UnitModelError) as e:
                    unitmodel.for_tree(self.root, ["zzz"])
                self.assertEqual(e.exception.where, "projects/zzz/project.yaml")
                self.assertTrue(e.exception.why.startswith("images.checker is not one image by digest ("),
                                e.exception.why)
                self.assert_refused(("--root", self.root, "zzz/fuzz_zzz_target"), "projects/zzz/project.yaml: "
                                    "images.checker is not one image by digest")

    def test_a_model_commit_that_is_not_one_commit_is_refused(self):
        """semantics.commit is a field of the line too: one that holds a line break printed a line for coturn/FuzzStun
        in another image before this change.  Any commit but 40 lower-case hex is refused, in a project.yaml and in
        release.yaml, naming the file."""
        c = OWN_SEMANTICS["commit"]
        forged = "%s\ncoturn/FuzzStun %s %s own\nzzz/fuzz_zzz_target %s" % (c, c, EVIL, c)
        for commit in (forged, c + " ", c[:8], c.upper()):
            with self.subTest(commit=commit):
                self.zzz(commit=commit)
                self.assert_refused(("--root", self.root, "--all"), "projects/zzz/project.yaml",
                                    "semantics.commit is not one commit (40 lower-case hex): %.60r" % commit)
        self.zzz()
        self.write("release.yaml", yaml.safe_dump(dict(RELEASE, semantics=dict(RELEASE["semantics"],
                                                                                 commit=DEFAULT_COMMIT + "\n"))))
        self.assert_refused(("--root", self.root, "coturn/FuzzStun"), "release.yaml: semantics.commit is ")

    def test_a_unit_whose_name_holds_a_space_or_a_line_break_is_no_unit(self):
        """A unit's name is a field of its line: a project folder named `zzz own\\ncoturn` printed, for its FuzzStun, a
        second line for coturn/FuzzStun at that project's own checker.  Such a folder is refused, its name shown with
        its line break escaped, at a tree and at a commit."""
        self.write("projects/zzz own\ncoturn/project.yaml", yaml.safe_dump(own("zzz", images={"checker": EVIL})))
        self.write("projects/zzz own\ncoturn/FuzzStun/harness.yaml", "{}\n")
        self.write("projects/coturn/Fuzz Stun/harness.yaml", "{}\n")
        for where in self.where():
            with self.subTest(where=where[0]):
                self.assert_refused(where + ("--all",), "%r" % "projects/coturn/Fuzz Stun/harness.yaml",
                                    "holds a space or a line break, so it is no unit")
                self.assert_refused(where + ("zzz own\ncoturn/FuzzStun",),
                                    "%r" % "projects/zzz own\ncoturn/FuzzStun/harness.yaml")
                self.assertEqual(self.cli(*where, "coturn/FuzzStun"), (0, self.coturn(), ""))


class Contract798(unittest.TestCase):
    """OSSV-798's contract case (its plan, t2 item 3 and section 5, "What this work takes from OSSV-775"), on
    helpers.mixed_models_tree(): alpha names model M in its project.yaml, beta/one names M in its harness.yaml, and
    beta/two, gamma/one and the fixture's own units name none.  The line of each unit stays `<unit> <commit> <checker>
    own|default`, which seven parsers read; --json gives each unit's source in the key `from` (harness, project or
    release) beside unit, model, checker, own and where; a harness's own blocks come before its project's; and
    UnitModel's field `source` agrees with its where."""

    @classmethod
    def setUpClass(cls):
        stack = contextlib.ExitStack()
        cls.addClassCleanup(stack.close)
        cls.root = stack.enter_context(helpers.mixed_models_tree()).root
        cls.commit = helpers.git(cls.root, "rev-parse", "HEAD")
        with open(os.path.join(cls.root, "release.yaml"), encoding="utf-8") as f:
            cls.release = yaml.safe_load(f)
        projects = os.path.join(cls.root, "projects")
        cls.units = sorted("%s/%s" % (p, h) for p in os.listdir(projects) if os.path.isdir(os.path.join(projects, p))
                           for h in os.listdir(os.path.join(projects, p))
                           if os.path.isfile(os.path.join(projects, p, h, "harness.yaml")))

    def expected(self, unit):
        """(semantics, checker, own, where, source) of unit in the fixture: M from alpha's project.yaml or beta/one's
        harness.yaml, else release.yaml's."""
        p, h = unit.split("/")
        moved = helpers.mixed_model_blocks(self.release)
        if unit in helpers.MIXED_PROJECT_UNITS:
            return moved["semantics"], helpers.MIXED_MODEL_CHECKER, True, "projects/%s/project.yaml" % p, "project"
        if unit == helpers.MIXED_HARNESS_UNIT:
            return (moved["semantics"], helpers.MIXED_MODEL_CHECKER, True, "projects/%s/%s/harness.yaml" % (p, h),
                    "harness")
        return self.release["semantics"], self.release["images"]["checker"], False, "release.yaml", "release"

    def fields(self, models):
        """{unit: (commit, checker, own, where)} of models, {unit: UnitModel}."""
        return {u: (m.commit, m.checker, m.own, m.where) for u, m in models.items()}

    cli = Trees.cli

    def line(self, unit):
        sem, checker, own, _where, _source = self.expected(unit)
        return "%s %s %s %s\n" % (unit, sem["commit"], checker, "own" if own else "default")

    def test_each_unit_s_line_is_four_fields_byte_for_byte(self):
        """The text output stays `<unit> <commit> <checker> own|default`, in the order given (--all: sorted), in a
        tree and at a commit: OSSV-798 does not change it."""
        given = list(reversed(helpers.MIXED_UNITS))
        for where in (("--root", self.root), ("--repo", self.root, "--commit", self.commit)):
            with self.subTest(where=where[0]):
                self.assertEqual(self.cli(*where, "--all"), (0, "".join(self.line(u) for u in self.units), ""))
                self.assertEqual(self.cli(*where, *given), (0, "".join(self.line(u) for u in given), ""))
        self.assertEqual({len(self.line(u).split(" ")) for u in self.units}, {4})

    def test_json_gives_each_unit_s_source_in_from(self):
        """--json gives exactly the keys unit, model, checker, own, where and from: from is harness for beta/one,
        project for alpha/one and alpha/two, and release for beta/two, gamma/one and the fixture's own units, and where
        is the matching file.  The same in a tree and at a commit."""
        for where in (("--root", self.root), ("--repo", self.root, "--commit", self.commit)):
            with self.subTest(where=where[0]):
                rc, out, err = self.cli(*where, "--json", "--all")
                self.assertEqual((rc, err), (0, ""))
                got = [json.loads(line) for line in out.splitlines()]
                self.assertEqual([o["unit"] for o in got], self.units)
                for o in got:
                    sem, checker, own, rel, source = self.expected(o["unit"])
                    five = {"unit": o["unit"], "model": {k: sem[k] for k in unitmodel.MODEL_FIELDS},
                            "checker": checker, "own": own, "where": rel}
                    self.assertEqual({k: o.get(k) for k in five}, five)
                    self.assertEqual(sorted(o), sorted(list(five) + ["from"]),
                                     "--json of %s gives the keys %s" % (o["unit"], sorted(o)))
                    self.assertEqual(o["from"], source, "--json of %s (where %s)" % (o["unit"], rel))

    def test_a_harness_s_own_fields_come_before_its_project_s(self):
        """units_of_tree, and units_at_commit at a commit of the tree, give beta/one its harness.yaml's model, alpha's
        units alpha's project.yaml's, and the others release.yaml's; and when alpha/two's harness.yaml also names a
        model (B, as its last two entries), alpha/two takes B and alpha/one keeps alpha's, while the first commit still
        reads as before."""
        want = {u: (sem["commit"], checker, own, rel) for u in self.units
                for sem, checker, own, rel, _source in [self.expected(u)]}
        self.assertEqual(self.fields(unitmodel.units_of_tree(self.root)), want)
        self.assertEqual(self.fields(unitmodel.units_at_commit(self.root, self.commit, self.units)), want)
        with helpers.mixed_models_tree() as t:
            first = helpers.git(t.root, "rev-parse", "HEAD")
            unit = helpers.MIXED_PROJECT_UNITS[1]
            rel = "projects/%s/harness.yaml" % unit
            t.write(rel, blocks(), "a")
            later = git_commit(t.root)
            at_b = dict(want, **{unit: (B_SEMANTICS["commit"], B_CHECKER, True, rel)})
            self.assertEqual(self.fields(unitmodel.units_of_tree(t.root)), at_b)
            self.assertEqual(self.fields(unitmodel.units_at_commit(t.root, later, self.units)), at_b)
            self.assertEqual(self.fields(unitmodel.units_at_commit(t.root, first, self.units)), want)

    def test_a_unit_model_s_source_agrees_with_its_where(self):
        """UnitModel has the field source: harness when where is the unit's harness.yaml, project when it is its
        project.yaml, release when it is release.yaml, in a tree and at a commit."""
        for read in (lambda: unitmodel.units_of_tree(self.root),
                     lambda: unitmodel.units_at_commit(self.root, self.commit, self.units)):
            for unit, m in read().items():
                source = self.expected(unit)[4]
                self.assertEqual("release" if m.where == "release.yaml" else
                                 "harness" if m.where.endswith("/harness.yaml") else "project", source)
                self.assertEqual(getattr(m, "source", None), source,
                                 "UnitModel of %s (where %s) has no source %r" % (unit, m.where, source))
        self.assertEqual(getattr(unitmodel.resolve(self.release), "source", None), "release")


if __name__ == "__main__":
    unittest.main()
