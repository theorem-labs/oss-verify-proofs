"""The targets that ossv_unit (unit.bzl) makes of a unit over the files that its folder holds, with the facts of the
folders that a change brings as buck2/gen/projects.py writes them for every unit of a project: none for a folder, a
library, a part or a list of lemmas that holds no file.

ossv_unit runs here in Python, as test_rule_inputs.py runs the rules, with test_rule_theory_srcs.py's stand-in of
native.glob over a planted unit, and each rule that it calls keeps the call's keywords."""
import pathlib
import sys
import types
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from test_rule_inputs import CHECKER, RULES, Bzl  # noqa: E402
from test_rule_theory_srcs import matches  # noqa: E402

MEMORY_CLASSES = pathlib.Path(__file__).resolve().parents[3] / "memory_classes.bzl"
RECORDED = ("rocq_theory", "rocq_elf_snapshot", "rocq_code", "rocq_statement_code", "rocq_unit_check", "_written", "_unit")
FLAGS = {"exclude": [], "flags": ["-q"], "generated": {}, "package": "rocq-t-p-proofs"}
THEORIES = {"h-1": dict(FLAGS, name="T.p.h_1", subdirs=True, theories=["Stdlib", "T.Core"], generated={
    "images/Plain.v": {"archive": ":bin", "args": [], "elf": "h-1/h-1.plain", "segments": [1]}})}
PROOFS = {
    "<h>/counterexamples": None,
    "<h>/proofs": None,
    "<h>/proofs/*": dict(FLAGS, name="T.Proofs.p.<h>.*", subdirs=False,
                         theories=["Stdlib", "T.Core", "Ltac2", "T.p.<h>", "T.Proofs.p.<h>.lib"]),
    "<h>/proofs/lib": dict(FLAGS, name="T.Proofs.p.<h>.lib", subdirs=True,
                           theories=["Stdlib", "T.Core", "Ltac2", "T.p.<h>"]),
}
PARTS = {
    "build": {"binaries": [":bin"], "lemmas": "<h>/proofs/lib/top-lemmas.txt",
              "view": {"<h>/**": ["<h>/proofs", "<h>/proofs/**", "<h>/counterexamples", "<h>/counterexamples/**"],
                       "<h>/proofs/**": ["<h>/proofs/provenance/PROVENANCE.md"], "project.yaml": []}},
    "counterexamples": {"binaries": [":bin"], "record": "<h>/counterexamples/*/expect.yaml",
                        "view": {"<h>/counterexamples/**": [], "project.yaml": []}},
}
BARE = ("project.yaml", "h-1/harness.yaml", "h-1/Statements.v", "h-1/Images.v", "h-1/images/dune")
PROOF = ("h-1/proofs/dune", "h-1/proofs/plain/Proof.v", "h-1/proofs/plain/proof.yaml")
LIBRARY = ("h-1/proofs/dune", "h-1/proofs/lib/dune", "h-1/proofs/lib/Sub/A.v")
COUNTEREXAMPLE = ("h-1/counterexamples/dune", "h-1/counterexamples/plain/expect.yaml",
                  "h-1/counterexamples/plain/input.bin")
# The targets of a unit that holds nothing that a change brings.
OF_BARE = {"h-1", "h-1-build", "h-1-code", "h-1-dune-project", "h-1-image-Plain", "h-1-statements",
           "h-1-statements-code"}


def targets(*files, package="projects/p", classes=None):
    """{target: the keywords of its call} of ossv_unit's over files, paths from the project's folder, in package, with
    classes for buck2/memory_classes.bzl's MEMORY_CLASSES where given."""
    held = sorted(set(BARE).union(*files) if files else BARE)
    calls = {}

    def record(kind):
        def call(**kw):
            if kw["name"] in calls:
                raise AssertionError("two targets %s" % kw["name"])
            calls[kw["name"]] = dict(kw, kind=kind)
        return call

    def glob(include, exclude=()):
        return [f for f in held if any(matches(p, f) for p in include) and not any(matches(p, f) for p in exclude)]

    bzl = Bzl()
    module = bzl.module(RULES[2])
    if classes is not None:
        bzl.module(MEMORY_CLASSES)["MEMORY_CLASSES"] = classes
    module["native"] = types.SimpleNamespace(glob=glob, package_name=lambda: package)
    module.update({kind: record(kind) for kind in RECORDED})
    module["ossv_unit"](name="h-1", image=CHECKER, requires={"T.Core": "theories"}, theories=THEORIES, proofs=PROOFS,
                        parts=PARTS)
    return calls


class Targets(unittest.TestCase):
    def test_a_unit_with_no_proof_has_no_target_of_what_it_does_not_hold(self):
        made = targets()
        self.assertEqual(set(made), OF_BARE)
        self.assertEqual(made["h-1"]["checks"], [":h-1-build"])
        self.assertEqual(sorted(made["h-1-statements"]["srcs"]),
                         ["Images.v", "Statements.v", "images/Plain.v", "images/Plain_seg_000.hex"])
        self.assertIs(made["h-1-build"]["lemmas"], False)

    def test_a_proof_loads_the_library_that_the_unit_holds(self):
        made = targets(PROOF, LIBRARY)
        self.assertEqual(set(made), OF_BARE | {"h-1-plain", "h-1-lib"})
        self.assertEqual(made["h-1-plain"]["loadpath"][-1], "T.Proofs.p.h_1.lib")
        self.assertEqual(made["h-1-plain"]["deps"][-1], ":h-1-lib")

    def test_a_unit_has_a_counterexamples_part_once_it_holds_one(self):
        made = targets(COUNTEREXAMPLE)
        self.assertEqual(set(made), OF_BARE | {"h-1-counterexamples"})
        self.assertEqual(made["h-1"]["checks"], [":h-1-build", ":h-1-counterexamples"])
        self.assertEqual(sorted(made["h-1-counterexamples"]["view_srcs"]),
                         ["projects/p/" + f for f in COUNTEREXAMPLE] + ["projects/p/project.yaml"])

    def test_the_build_checks_the_list_of_top_lemmas_that_the_unit_holds(self):
        self.assertIs(targets(LIBRARY, ("h-1/proofs/lib/top-lemmas.txt",))["h-1-build"]["lemmas"], True)
        self.assertIs(targets(LIBRARY)["h-1-build"]["lemmas"], False)

    def test_a_file_that_stands_where_no_theory_is_compiles_nowhere_and_the_check_s_view_holds_it(self):
        """A .v file in the proofs folder itself, one of a folder with no proof.yaml and one of the counterexamples
        folder, in a unit with no proof as in one with a proof: no theory takes one, the statement folder's least."""
        strays = ("h-1/proofs/Stray.v", "h-1/proofs/bare/Proof.v", "h-1/counterexamples/Stray.v")
        for held in ((), PROOF):
            with self.subTest(held=held):
                made = targets(held, strays)
                self.assertEqual(set(made), set(targets(held)))
                compiled = [src for t in made.values() if t["kind"] == "rocq_theory" for src in t["srcs"].values()]
                self.assertEqual([src for src in compiled if src in strays], [])
                for rel in strays[:2]:
                    self.assertIn("projects/p/" + rel, made["h-1-build"]["view_srcs"])


class HeldPaths(unittest.TestCase):
    """One unit in projects/p and, as a release keeps it from public main, in public-held/projects/p."""

    HELD = "public-held/projects/p"
    FILES = (PROOF, LIBRARY, COUNTEREXAMPLE)
    CLASSES = {"projects/p/h-1": "big", "projects/p/h-1:checks": "huge", "projects/p/h-1/proofs/plain/Proof.v": "huge",
               "projects/p/h-1:proof_gib": 42}

    def setUp(self):
        self.ordinary = targets(*self.FILES, classes=self.CLASSES)
        self.held = targets(*self.FILES, package=self.HELD, classes=self.CLASSES)

    def test_the_two_calls_differ_in_the_facts_target_alone(self):
        self.assertEqual(set(self.held), set(self.ordinary))
        differ = {(name, key) for name, call in self.ordinary.items() for key in call if self.held[name][key] != call[key]}
        self.assertEqual(differ, {("h-1-build", "facts"), ("h-1-counterexamples", "facts")})
        self.assertEqual({self.ordinary[n]["facts"] for n, _ in differ}, {"root//buck2/gen:facts"})
        self.assertEqual({self.held[n]["facts"] for n, _ in differ}, {"root//public-held:facts"})


if __name__ == "__main__":
    unittest.main()
