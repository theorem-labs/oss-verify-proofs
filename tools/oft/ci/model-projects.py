"""model-projects.py ROOT BEFORE LISTED: the projects and the harnesses whose own model or checker moved (OSSV-769,
OSSV-775).

ROOT is the tree to read, BEFORE the commit to compare it with ("" for none), and LISTED the file of changed paths (""
for every project.yaml and every fuzz target folder's harness.yaml of ROOT).  For each listed projects/<p>/project.yaml,
and each listed projects/<p>/<h>/harness.yaml whose <h> is none of layout.NOT_A_HARNESS, it compares the `semantics`
and `images` blocks with BEFORE's, read from git (a file BEFORE lacks is compared with nothing), and prints two JSON
lists, one a line, sorted: model_projects, each file whose blocks differ, a project.yaml by its project's name and a
harness.yaml by its unit's, <p>/<h>; and checker_projects, those of them whose images.checker differs, or whose
images.checker_build does, the record of the checker's build from Theorem's fork of Rocq (OSSV-135), which names the
packages and the labels the lps_pin job holds the checker to.  A harness.yaml whose text holds neither `semantics` nor
`images` names neither block and is not parsed, as tools/oft/unitmodel.py reads it (lint's model-field passes no other
spelling of either key).  A file either side that is no YAML mapping or cannot be read, or a path git quotes, counts
as moved in both.  The resolver of this script's own checkout reads the blocks (tools/oft/unitmodel.py's blocks) and
BEFORE's files (its texts_at); the script parses nothing itself.  pr.yml's reach step runs the base's copy and
release-check.yml's lps_pin step the pushed commit's, and the project-models action takes both forms of a name
(docs/checking.md, "A project or a harness at its own model").
"""
import json
import os
import re
import sys

# the oft of this script's own checkout, two folders up, for its resolver and layout.NOT_A_HARNESS: pr.yml runs the
# base's copy with nothing of the base on PYTHONPATH, and release-check.yml the pushed commit's; no bytecode, so a run
# leaves that tree as it is
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from oft import layout, unitmodel  # noqa: E402

# a project.yaml (group 1 its project) or a harness.yaml (group 2 its folder), as git lists it, quoted or not
FORM = re.compile(r'"?projects/([^/]+)/(?:([^/]+)/harness|project)\.yaml"?')


def owner(rel):
    """(the name model_projects gives rel, whether rel is a harness.yaml): a project.yaml's project, or the unit
    <p>/<h> of a fuzz target folder's harness.yaml; None for any other path, a folder layout.NOT_A_HARNESS names
    among them."""
    m = FORM.fullmatch(rel)
    if m is None or m.group(2) in layout.NOT_A_HARNESS:
        return None
    return (m.group(1), False) if m.group(2) is None else ("%s/%s" % m.group(1, 2), True)


def checker(images):
    """The checker image of an images block, with the record of its build (images.checker_build)."""
    return (images.get("checker"), images.get("checker_build")) if isinstance(images, dict) else images


def every_file(root):
    """Each project.yaml of ROOT, and each harness.yaml of its fuzz target folders: what a run with no list reads."""
    top = os.path.join(root, "projects")
    out = []
    for p in sorted(os.listdir(top)) if os.path.isdir(top) else []:
        rels = ["projects/%s/project.yaml" % p] + ["projects/%s/%s/harness.yaml" % (p, h) for h in sorted(
            os.listdir(os.path.join(top, p)) if os.path.isdir(os.path.join(top, p)) else [])]
        out += [rel for rel in rels if owner(rel) is not None and os.path.isfile(os.path.join(root, rel))]
    return out


def main(root, before, listed):
    if listed:
        with open(listed, encoding="utf-8", errors="surrogateescape") as f:
            rels = sorted({line for line in f.read().splitlines() if owner(line) is not None})
    else:
        rels = every_file(root)
    plain = [rel for rel in rels if not rel.startswith('"')]
    base = unitmodel.texts_at(root, before, plain) if before and plain else {}
    moved, checkers = set(), set()
    for rel in rels:
        name, harness = owner(rel)
        try:
            if rel.startswith('"'):
                raise ValueError("a name git quotes")
            path, here = os.path.join(root, rel), None
            if os.path.isfile(path):
                with open(path, encoding="utf-8") as f:
                    here = f.read()
            there = base.get(rel)
            if isinstance(there, unitmodel.UnitModelError):
                raise there
            here = unitmodel.blocks(here, rel, harness=harness)
            there = unitmodel.blocks(there, "%s at %s" % (rel, before), harness=harness)
        except (OSError, ValueError) as e:   # UnicodeDecodeError and unitmodel.UnitModelError are ValueErrors
            print("%s: not compared (%s): both its blocks count as moved"
                  % (rel, e.why if isinstance(e, unitmodel.UnitModelError) else e), file=sys.stderr)
            moved.add(name)
            checkers.add(name)
            continue
        if here != there:
            moved.add(name)
            if checker(here.get("images")) != checker(there.get("images")):
                checkers.add(name)
    print(json.dumps(sorted(moved)))
    print(json.dumps(sorted(checkers)))


if __name__ == "__main__":
    main(*sys.argv[1:])
