"""The files that the facts are read from: what facts.load, dependencies.of_harness, generate.render_all and
`oft check --facts-to` read of a tree, as paths and as the patterns that the build files glob, beside the generator so
that it imports this module as a sibling.

  root_inputs   the files of no project: the theories whose code every fingerprint hashes, release.yaml and
                approvals.yaml
  unit_inputs   the paths of one unit that no pattern of its project's folder names alone: its shape files, its library's
                list of top lemmas and dependency file, and, for a whole program whose dependency file names the model,
                the model's theories
  tree_inputs   every file whose bytes the tools read: the root inputs, each project's notes, each project's files that
                UNIT_GLOBS match and each unit's unit inputs. A counterexample's input and control are among them, whole
                as they are small: their first bytes say to which half of a split statement each run belongs
                (rules._counterexample)
  stand_ins     the files whose existence alone the tools read: each proof's main file (facts._load_contrib), the
                generated dune files that keep a unit's proofs and counterexamples folders apart, by which the facts
                see that a library or a folder is there, the marker of each unit whose proofs use the shared proof
                library, and that library's .v files (root_stand_ins); the facts' sha256 covers none of them, so an
                empty file at each path gives the same facts

The names that the tools themselves define (facts.THEORIES, facts.SHAPE_DIR, lemmas.LIST, dependencies.FILE and the
model's folder) come from the tools tree that the caller put on sys.path.
"""

import functools
import os
import re

from oft import dependencies, facts, layout, lemmas, yamlio

ROOT_FILES = tuple(facts.THEORIES) + (facts.CLASSIFIER_THEORY, "release.yaml", "approvals.yaml")
# facts.load reads a project's notes, notes/<project>.md, where the tree has them.
NOTES = "notes/*.md"
# The facts files of a project, from its folder.
UNIT_GLOBS = (
    "project.yaml",
    "unpatched.yaml",
    "patches/**",
    "*/harness.yaml",
    "*/Distribution.v",
    "*/source/**",
    "*/symbols/**",
    "*/%s/*.v" % facts.SHAPE_DIR,
    "*/proofs/*/proof.yaml",
    "*/proofs/provenance/PROVENANCE.yaml",
    "*/proofs/provenance/recipe/**",
    "*/proofs/provenance/port/**",
    "*/proofs/provenance/evidence/instances/**",
    "*/proofs/lib/" + lemmas.LIST,
    "*/proofs/lib/" + dependencies.FILE,
    "*/counterexamples/*/expect.yaml",
    "*/counterexamples/*/input.bin",
    "*/counterexamples/*/control.bin",
    "*/findings/**",
)
STAND_IN_GLOBS = (
    "*/proofs/*/Proof.v",
    "*/proofs/*/Refutation.v",
    "*/proofs/dune",
    "*/proofs/lib/dune",
    "*/counterexamples/dune",
    "*/proofs/" + layout.COMMON_MARKER,
)
# The stand-ins of no project, which the root BUCK's facts_common lists: the shared proof library's .v files, whose
# existence alone facts.Tree.has_common reads, as oft generate declares the library's package in dune-project only
# while it holds one. Only the facts action and the golden check of a project that holds a marker take them.
ROOT_STAND_IN_GLOBS = (layout.COMMON_DIR + "/**/*.v",)


def model_glob():
    return dependencies.root(dependencies.MODEL) + "/**/*.v"


def unit_globs():
    return list(UNIT_GLOBS)


def stand_in_globs():
    return list(STAND_IN_GLOBS)


def tree_globs():
    """The patterns, from the root, of every path of root_inputs, tree_inputs and unit_inputs."""
    return list(ROOT_FILES) + [NOTES, model_glob()] + ["projects/*/" + g for g in UNIT_GLOBS]


@functools.lru_cache(maxsize=None)
def _regex(pattern):
    """A glob as Buck2 reads one: `**` any number of folders, `*` and `?` inside one part of a path."""
    parts = pattern.split("/")
    out = ""
    for i, part in enumerate(parts):
        last = i == len(parts) - 1
        if part == "**":
            out += ".*" if last else "(?:[^/]+/)*"
            continue
        out += "".join("[^/]*" if c == "*" else "[^/]" if c == "?" else re.escape(c) for c in part)
        out += "" if last else "/"
    return re.compile(out)


def matches(path, patterns):
    """Whether path, from the folder that the patterns are read from, matches one of them."""
    return any(_regex(p).fullmatch(path) for p in patterns)


def _files(root, top, patterns):
    """The files under root/top that a pattern matches, from top, each as its path from root."""
    regexes = [_regex(p) for p in patterns]
    out = []
    for dp, dns, fns in os.walk(os.path.join(root, top)):
        dns.sort()
        for f in sorted(fns):
            rel = os.path.relpath(os.path.join(dp, f), os.path.join(root, top))
            if any(r.fullmatch(rel) for r in regexes):
                out.append(os.path.normpath(os.path.join(top, rel)))
    return out


def _projects(root):
    top = os.path.join(root, "projects")
    return sorted(p for p in os.listdir(top) if os.path.isdir(os.path.join(top, p))) if os.path.isdir(top) else []


def _units(root, p):
    d = os.path.join(root, "projects", p)
    return sorted("%s/%s" % (p, h) for h in os.listdir(d) if os.path.isfile(os.path.join(d, h, "harness.yaml")))


def root_inputs(root):
    return [rel for rel in ROOT_FILES if os.path.isfile(os.path.join(root, rel))]


def _names_model(root, unit):
    """dependencies.names_model of the unit's own files: a whole program whose dependency file names the model."""
    p, h = unit.split("/")
    try:
        data = yamlio.load_file(os.path.join(root, layout.statement_dir(p, h), "harness.yaml"))
    except (OSError, yamlio.YamlError):
        return False
    if not isinstance(data, dict) or not facts.is_whole_program(data):
        return False
    try:
        return dependencies.MODEL in dependencies.of_unit(root, unit)
    except dependencies.DependencyError:
        return False


def unit_inputs(root, unit):
    p, h = unit.split("/")
    out = _files(root, layout.statement_dir(p, h), ["%s/*.v" % facts.SHAPE_DIR])
    lib = layout.proof_lib_dir(p, h, layout.NEW)
    out += [rel for rel in (lemmas.path(lib), dependencies.path(lib)) if os.path.isfile(os.path.join(root, rel))]
    if _names_model(root, unit):
        out += _files(root, dependencies.root(dependencies.MODEL), ["**/*.v"])
    return out


def project_inputs(root, p):
    """The facts files of project p that UNIT_GLOBS match, as its build file's project_facts globs them."""
    return _files(root, "projects/" + p, UNIT_GLOBS)


def project_stand_ins(root, p):
    """The stand-ins of project p that STAND_IN_GLOBS match, as its build file's project_facts globs them."""
    return _files(root, "projects/" + p, STAND_IN_GLOBS)


def tree_inputs(root):
    out = set(root_inputs(root)) | set(_files(root, "notes", [os.path.basename(NOTES)]))
    for p in _projects(root):
        out |= set(project_inputs(root, p))
        for unit in _units(root, p):
            out |= set(unit_inputs(root, unit))
    return sorted(out)


def root_stand_ins(root):
    """The stand-ins of no project: each file under common/ that ROOT_STAND_IN_GLOBS matches."""
    return [rel for rel in _files(root, layout.COMMON_DIR, ["**"]) if matches(rel, ROOT_STAND_IN_GLOBS)]


def stand_ins(root):
    out = root_stand_ins(root)
    for p in _projects(root):
        out += project_stand_ins(root, p)
    return sorted(out)
