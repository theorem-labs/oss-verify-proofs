"""What a unit's statement theory may require (unit.bzl, ossv_unit): the image's theories and those of the tree that
STATEMENT_REQUIRES names, and nothing of the unit's proofs nor of the shared proof library common/, whether the unit's
build file names it, before its first file exists too, names it by another theory's name or reaches it through another
theory, or its Statements.v alone loads it.

ossv_unit runs here in Python over a planted project folder, and each theory that it declares is analysed by the rules'
own implementations, as test_rule_inputs.py runs them, beside the root's theories: a refusal of ossv_unit is one at the
load of the project's build file, and a refusal of the rule one at the analysis of the statement theory's target."""
import contextlib
import copy
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import types
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from test_rocq_dep import SCRIPT, STUB  # noqa: E402
from test_rule_inputs import CHECKER, RULES, Analysis, Bzl, Failure, source  # noqa: E402
from test_rule_theory_srcs import matches  # noqa: E402

PACKAGE, UNIT = "projects/demo", "one"
CORE, COMMON, MODEL = "OSSVerify.Core", "OSSVerify.Common", "GatewayModel"
STATEMENTS, LIB, PROOF = "Demo.one", "Demo.Proofs.one.lib", "Demo.Proofs.one.s1"
FILES = ["one/Statements.v", "one/Images.v", "one/proofs/lib/L.v", "one/proofs/s1/Proof.v", "one/proofs/s1/proof.yaml"]
ALLOWED = [folder + "/" for folder in Bzl().module(RULES[2])["STATEMENT_REQUIRES"]]


def facts(name, *theories):
    return {"exclude": [], "flags": ["-q"], "generated": {}, "name": name, "package": "p", "subdirs": True,
            "theories": ["Stdlib", CORE, *theories]}


# The words of a unit with proofs, in the form that buck2/gen/projects.py writes, where proofs is what the units of a
# project share, and each file's direct imports.
HONEST = {
    "requires": {CORE: "theories"},
    "theories": {"one": facts(STATEMENTS)},
    "proofs": {
        "<h>/proofs": None,
        "<h>/proofs/*": facts("Demo.Proofs.<h>.*", "Demo.<h>", "Demo.Proofs.<h>.lib"),
        "<h>/proofs/lib": facts("Demo.Proofs.<h>.lib", "Demo.<h>"),
    },
}
IMPORTS = {
    "one-statements": {"Statements": [[STATEMENTS, "Images"], [CORE, "Shapes"]], "Images": []},
    "one-lib": {"L": [[STATEMENTS, "Statements"]]},
    "one-s1": {"Proof": [[LIB, "L"]]},
}


class Unit:
    """The theories that ossv_unit declares over files and a build file's words, each analysed when build asks for it.
    core_requires_common: whether the root's theory of theories/ requires that of common/, in place of the reverse."""

    def __init__(self, words, files=FILES, imports=IMPORTS, core_requires_common=False):
        self.imports, self.targets, self.built, self.a = imports, {}, {}, Analysis()
        self.checker = self.a.toolchain(CHECKER, "checker")
        below = [("theories", CORE, "theories", "Shapes"), ("common", COMMON, "common", "Word")]
        first, second = reversed(below) if core_requires_common else below
        self.root(*second, self.root(*first))
        self.root("GatewayModel", MODEL, "dev/gateway-model/theories", "Life")

        def glob(include, exclude=()):
            return [f for f in files if any(matches(p, f) for p in include) and not any(matches(p, f) for p in exclude)]

        ignored = {rule: lambda **kw: None for rule in ("rocq_statement_code", "rocq_code", "rocq_unit_check", "_unit")}
        with mock.patch.dict(self.a.defs, _rocq_dep=lambda **kw: None,
                             _rocq_theory=lambda **kw: self.targets.update({":" + kw["name"]: kw})), \
                mock.patch.dict(self.a.unit, ignored,
                                native=types.SimpleNamespace(glob=glob, package_name=lambda: PACKAGE)):
            self.a.unit["ossv_unit"](name=UNIT, image=CHECKER, parts={}, **words)

    def root(self, stem, logical, root, rel, *needs):
        """The root's theory of one file, on those of needs, at the label that ossv_unit gives the stem."""
        names = [need[self.a.defs["RocqTheoryInfo"]].logical for need in needs]
        theory = self.a.theory("", stem, logical, root, {rel + ".v": source("", "%s/%s.v" % (root, rel))},
                               {rel: {"imports": [], "extra": []}}, ["Stdlib"] + names, deps=needs,
                               toolchain=self.checker)
        self.built["root//:%s-%s" % (stem, self.a.unit["toolchain_name"](CHECKER))] = theory
        return theory

    def source(self, src):
        return self.a.output("root", PACKAGE, src[1:], src[1:]) if src.startswith(":") else source(PACKAGE, src)

    def build(self, label):
        """The theory at label, analysed once those that it requires are."""
        if label not in self.built:
            kw = self.targets[label]
            self.built[label] = self.a.theory(
                PACKAGE, kw["name"], kw["logical"], kw["root"], {rel: self.source(s) for rel, s in kw["srcs"].items()},
                {rel: {"imports": i, "extra": []} for rel, i in self.imports[kw["name"]].items()}, kw["loadpath"],
                deps=[self.build(dep) for dep in kw["deps"]], toolchain=self.checker,
                requires_only=kw.get("requires_only"))
        return self.built[label]

    def compiles(self):
        """The file of each compile of the unit's theories."""
        for label in self.targets:
            self.build(label)
        return sorted(r.identifier for r in self.a.runs if r.category == "rocq_compile" and r.label.package == PACKAGE)


def words(statements=(), requires=None, proofs=None):
    """HONEST, its statement theory naming statements too, with requires and proofs over its own."""
    out = copy.deepcopy(HONEST)
    out["theories"][UNIT]["theories"] += statements
    out["requires"].update(requires or {})
    out["proofs"].update(proofs or {})
    return out


def written_out(unit):
    """The words unit with its proofs' theories among its own, under its own name, as a build file may also say them."""
    own = {}
    for folder, held in unit["proofs"].items():
        own[folder.replace("<h>", UNIT)] = held and dict(held, name=held["name"].replace("<h>", UNIT), theories=[
            t.replace("<h>", UNIT) for t in held["theories"]])
    return dict(unit, theories={**unit["theories"], **own}, proofs={})


def loads(theory, file):
    """IMPORTS, its Statements.v loading file of theory."""
    return dict(IMPORTS, **{"one-statements": {"Statements": [[theory, file]], "Images": []}})


class StatementRequires(unittest.TestCase):
    def assert_names(self, text, *names):
        for name in names:
            self.assertRegex(text, r"(?<![\w./])%s(?!\w)" % re.escape(name))

    @contextlib.contextmanager
    def refused(self, *names):
        """The planted unit is refused in words that name the unit, its statement theory, each of names and what a
        statement theory may require."""
        with self.assertRaises(Failure) as caught:
            yield
        self.assert_names(str(caught.exception), "projects/demo/one", STATEMENTS, *names, *ALLOWED)

    def test_an_honest_unit_builds_each_of_its_files(self):
        self.assertEqual(Unit(words()).compiles(), sorted("projects/demo/" + f for f in FILES if f.endswith(".v")))

    @unittest.skipUnless("dev/gateway-model/theories/" in ALLOWED, "a release's statement theory may require no model")
    def test_a_statement_theory_may_require_the_model(self):
        unit = Unit(words([MODEL], {MODEL: "GatewayModel"}), imports=loads(MODEL, "Life"))
        self.assertIn("projects/demo/one/Statements.v", unit.compiles())

    def test_a_proof_theory_may_require_common(self):
        unit = Unit(words(requires={COMMON: "common"}, proofs={"<h>/proofs/lib": facts(LIB, STATEMENTS, COMMON)}),
                    imports=dict(IMPORTS, **{"one-lib": {"L": [[COMMON, "Word"]]}}))
        self.assertIn("projects/demo/one/proofs/lib/L.v", unit.compiles())

    def assert_each_form_is_refused(self, unit, *names, files=FILES):
        """The words unit are refused where the project's units share the proofs' theories, and written for the unit."""
        for form in (unit, written_out(unit)):
            with self.subTest(names=names, shared=bool(form["proofs"]), files=files), self.refused(*names):
                Unit(form, files=files)

    def test_a_statement_theory_that_names_the_proof_library_or_a_proof_is_refused(self):
        for theory in (LIB, PROOF):
            self.assert_each_form_is_refused(words([theory]), theory)

    def test_a_statement_theory_that_names_a_proof_theory_is_refused_before_the_unit_holds_a_proof(self):
        """The build file names the proofs' theories from the start, so its words are wrong before their first file, and
        the change that adds that file is not the one that fails."""
        bare = [f for f in FILES if "/proofs/" not in f]
        self.assertEqual(Unit(words(), files=bare).compiles(), sorted("projects/demo/" + f for f in bare))
        for theory in (LIB, PROOF):
            self.assert_each_form_is_refused(words([theory]), theory, files=bare)

    def test_a_proof_library_under_the_name_of_an_allowed_theory_is_refused(self):
        self.assert_each_form_is_refused(words(proofs={"<h>/proofs/lib": facts(CORE)}), CORE)

    def test_facts_among_the_shared_proofs_that_replace_the_statement_theory_s_are_held_to_the_same(self):
        with self.refused(LIB):
            Unit(words(proofs={"<h>": facts(STATEMENTS, LIB)}))

    def test_a_file_of_the_proofs_folder_in_the_statement_theory_is_refused(self):
        """A build file that shuts not all of the proofs folder out of the statement theory, which then takes each
        file of it that no other theory takes as one of its own, so that no theory's name shows it."""
        for kept, file in (((), "one/proofs/lib/L.v"),
                           (("<h>/proofs/lib", "<h>/proofs/*"), "one/proofs/note/N.v")):
            planted = words()
            planted["proofs"] = {folder: planted["proofs"][folder] for folder in kept}
            self.assert_each_form_is_refused(planted, "projects/demo/" + file, files=FILES + [file])

    def test_a_statement_theory_that_requires_common_is_refused(self):
        """By its own name, by the name of an allowed theory, and through an allowed theory."""
        for case, unit in (
                ("its name", Unit(words([COMMON], {COMMON: "common"}), imports=loads(COMMON, "Word"))),
                ("another name", Unit(words([COMMON], {CORE: "common"}), imports=loads(COMMON, "Word"))),
                ("theories/", Unit(words(), core_requires_common=True))):
            with self.subTest(case), self.refused(COMMON, "common/"):
                unit.build(":one-statements")

    def test_a_statements_v_that_loads_what_its_build_file_does_not_name_fails_with_what_it_may_require(self):
        """rocq_dep.py, under a stand-in of `rocq dep` (test_rocq_dep.STUB), finds the library in no folder of the load
        path, and the action's error handler adds the theories that the build file names. Another failure gets none."""
        unit = Unit(words())
        unit.build(":one-statements")
        run, = [r for r in unit.a.runs if r.category == "rocq_dep" and r.identifier == "projects/demo/one"]

        def added(stderr):
            return run.error_handler(types.SimpleNamespace(
                stderr=stderr, new_sub_error=lambda category, message, show_in_stderr: message))

        for library in (LIB + ".L", COMMON + ".Word"):
            with self.subTest(library), tempfile.TemporaryDirectory() as d:
                top = pathlib.Path(d)
                (top / "tree").mkdir()
                (top / "tree" / "Statements.v").write_text("Require %s.\n" % library)
                (top / "list").write_text("Statements.v\n")
                (top / "rocq").write_text(STUB)
                failed = subprocess.run(
                    [sys.executable, "-I", "-B", str(SCRIPT), "deps.json", "--list", "list", "--toolchain", "image",
                     "--theory", STATEMENTS, "tree", "--", sys.executable, "rocq", "dep", "-R", "tree", STATEMENTS],
                    cwd=d, env=dict(os.environ, STUB_WORKER="image/rocqworker"), capture_output=True, text=True)
                self.assertNotEqual(failed.returncode, 0)
                self.assert_names(failed.stderr, library)
                message, = added(failed.stderr)
                self.assert_names(message, "projects/demo/one", STATEMENTS, "Stdlib", CORE)
        self.assertEqual(added("rocq_dep.py: rocq dep exited 2\n"), [])


if __name__ == "__main__":
    unittest.main()
