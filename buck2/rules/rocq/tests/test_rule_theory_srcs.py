"""The files of a unit's theories (unit.bzl, _theory_srcs) over a planted unit folder: none of a folder that dune's
(dirs :standard) skips, one whose name starts with `_` or `.`, as dune compiles none of them.

_theory_srcs runs here in Python, as test_rule_inputs.py runs the rules, with a stand-in of native.glob that matches
these patterns as Buck2 matches them, as a uquery of a planted unit showed: `**` is any run of folders, but a trailing
`/**` is what lies under a folder, and no wildcard matches a name that starts with `.`."""
import fnmatch
import pathlib
import sys
import types
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from test_rule_inputs import RULES, Bzl  # noqa: E402

UNIT = "h"
FILES = [
    "h/Statements.v", "h/images/Plain.v", "h/_lead.v", "h/sub/A.v",
    "h/_x/B.v", "h/sub/_x/F.v", "h/.z/D.v",
    "h/proofs/lib/L.v", "h/proofs/lib/Sub/S.v", "h/proofs/lib/_y/C.v", "h/proofs/lib/.w/E.v",
    "h/proofs/p1/Proof.v",
]
FACTS = {"subdirs": True, "exclude": [], "generated": {}}
FOLDERS = {UNIT: FACTS, UNIT + "/proofs/lib": FACTS, UNIT + "/proofs/p1": dict(FACTS, subdirs=False)}


def matches(pattern, path):
    return _match(pattern.split("/"), path.split("/"))


def _match(pattern, parts):
    if not pattern:
        return not parts
    head, rest = pattern[0], pattern[1:]
    if head == "**":
        if not rest:
            return bool(parts) and not any(p.startswith(".") for p in parts)
        return any(_match(rest, parts[i:]) for i in range(len(parts) + 1)
                   if not any(p.startswith(".") for p in parts[:i]))
    if not parts or (parts[0].startswith(".") and not head.startswith(".")):
        return False
    return fnmatch.fnmatchcase(parts[0], head) and _match(rest, parts[1:])


def glob(include, exclude=()):
    return sorted(f for f in FILES if any(matches(p, f) for p in include) and not any(matches(p, f) for p in exclude))


class Glob(unittest.TestCase):
    def test_the_stand_in_matches_as_buck2_did_over_the_planted_unit(self):
        self.assertEqual(glob(["h/**/*.v"], ["h/**/_*/**"]),
                         ["h/Statements.v", "h/_lead.v", "h/images/Plain.v", "h/proofs/lib/L.v", "h/proofs/lib/Sub/S.v",
                          "h/proofs/p1/Proof.v", "h/sub/A.v"])


class DuneSkipped(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        unit = Bzl().module(RULES[2])
        unit["native"] = types.SimpleNamespace(glob=glob, package_name=lambda: "projects/p")
        cls.srcs = {folder: unit["_theory_srcs"](UNIT, folder, facts, FOLDERS, "toolchains//rocq:checker", ["PUBLIC"])
                    for folder, facts in FOLDERS.items()}

    def test_the_statement_theory_takes_no_file_of_a_folder_that_dune_skips(self):
        self.assertEqual(sorted(self.srcs[UNIT]), ["Statements.v", "_lead.v", "images/Plain.v", "sub/A.v"])

    def test_the_proof_library_takes_no_file_of_a_folder_that_dune_skips(self):
        self.assertEqual(sorted(self.srcs[UNIT + "/proofs/lib"]), ["L.v", "Sub/S.v"])

    def test_a_proof_folder_takes_its_own_files(self):
        self.assertEqual(sorted(self.srcs[UNIT + "/proofs/p1"]), ["Proof.v"])


if __name__ == "__main__":
    unittest.main()
