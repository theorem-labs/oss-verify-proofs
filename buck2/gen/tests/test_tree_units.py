"""Each harness.yaml of the tree that has something to build has its unit in its project's build file, with each part that
the unit's files ask for."""

import ast
import os
import re
import subprocess
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.join(ROOT, "tools"))

from oft import claims, facts, yamlio  # noqa: E402

TEST_DATA = ("/tools/oft/phrasebook.yaml",)
TEST_PATHS = {"/projects": "projects.paths"}
TEST_PATTERNS = ("/projects/*/BUCK", "/projects/*/*/harness.yaml")
TEST_NAMED = ("/tools",)

HARNESS = re.compile(r"projects/([^/]+)/([^/]+)/harness\.yaml")
RECORD = re.compile(r"projects/([^/]+)/([^/]+)/(?:(counterexamples)/[^/]+/expect|(findings)/[^/]+/finding)\.yaml")


def tracked():
    """The paths under projects/: git's list in a checkout, TEST_PATHS's list in a test action, which holds no .git."""
    if os.environ.get("OSSV_TEST_ACTION"):
        with open(os.path.join(HERE, TEST_PATHS["/projects"]), encoding="utf-8") as f:
            return f.read().splitlines()
    return subprocess.run(["git", "-C", ROOT, "ls-files", "-z", "projects"], capture_output=True, text=True,
                          check=True).stdout.split("\0")


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def owes_build(data):
    """Whether the unit of a harness.yaml's data owes the part `build`, by the rule of oft.keys.wanted."""
    return bool(claims.builds(data)) and (facts.is_whole_program(data) or any(
        map(claims.rendered, (data.get("statements") or {}).values())))


def units_of(text):
    """{unit: the parts of its check} of a project's build file, whose shared parts are constants of the file."""
    body = ast.parse(text).body
    constants = {n.targets[0].id: n.value for n in body if isinstance(n, ast.Assign)}
    calls = [n.value for n in body if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call)]
    given = [{k.arg: k.value for k in c.keywords} for c in calls if c.func.id == "ossv_unit"]
    return {kw["name"].value: set(ast.literal_eval(constants[kw["parts"].id])) for kw in given}


def missing(paths):
    """Each part of a check that the units of paths, a tree's files, ask for and that their projects' build files do not
    hold. The files say what is asked, and neither the generator of the build files nor its facts, which could both lose
    one."""
    asked, held, out = {}, {}, []
    for record in filter(None, map(RECORD.fullmatch, paths)):
        asked.setdefault(record.group(1, 2), set()).add(record.group(3) or record.group(4))
    paths = set(paths)
    for rel in sorted(filter(HARNESS.fullmatch, paths)):
        p, h = HARNESS.fullmatch(rel).groups()
        parts, build = asked.get((p, h), set()), "projects/%s/BUCK" % p
        if owes_build(yamlio.load(read(rel), rel)):
            parts = parts | {"build"}
        if p not in held:
            held[p] = units_of(read(build)) if build in paths else {}
        out += ["%s: %s has no part %s of this unit" % (rel, build, part)
                for part in sorted(parts - held[p].get(h, set()))]
    return out


class Units(unittest.TestCase):
    def test_each_unit_of_the_tree_stands_in_its_build_file_with_its_parts(self):
        self.assertEqual(missing(tracked()), [])


if __name__ == "__main__":
    unittest.main()
