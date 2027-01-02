"""The paths of each part of a unit's check that the part's content key holds (keys.py digests their entries), and
the view of them that CI checks the part in (tools/oft/ci/check-units.sh).  A view holds those paths and nothing else
of the tree, so a check reads no file of another unit, and no change that the key misses can change its result.

    every part      the statement folder projects/<p>/<h>/, but its README.md and the proofs, counterexamples and
                    findings the per-project layout puts in it (drop); projects/<p>/project.yaml and every
                    projects/<p>/*/harness.yaml (a sibling's that may name a model as its filtered text: filtered)
    build           the unit's proofs folder, but the prose, the licence evidence and the evidence index
                    of its build record (PROOFS_DROP), theories/ (for a unit at another model,
                    unitmodel.at_another_model, only its files that compile at every model and theories/dune:
                    theories_drop),
                    toolchain/allowed-axioms.txt; of dune-project, the forms
                    that a build of p's harnesses reads (dune_project_forms); for a unit whose proofs opt in to
                    it (uses_common: the marker layout.COMMON_MARKER in its proofs folder), the shared proof
                    library common/ (COMMON), whole; for a whole program whose dependency
                    file names a dependency (proofs/lib/dependencies.yaml, dependencies.py), that dependency's
                    folder (dev/gateway-model/theories/), and for any other unit nothing of it
    counterexamples the unit's counterexamples folder
    findings        the unit's findings folder, its project's unpatched.yaml

Each in either layout (layout.py): the proofs folder is proofs/<p>/<h>/ in the old one and projects/<p>/<h>/proofs/ in
the per-project one, and so on (own gives each path in a layout; a unit has them in one layout at a time).  The
per-project layout's proofs and counterexamples folders each hold the dune file oft generate writes there, the barrier
that keeps the statement theory out of them: the folder's own component leaves it out (paths.is_gen: lint holds it to
its rendering), the unit's build key holds it as a file of its build path (keys._dune_path), and the view holds it,
since a build reads it.

What a unit's proofs folder holds that neither its build key nor its view does is three parts of its build record, in
either layout (PROOFS_DROP): its prose, provenance/PROVENANCE.md; its licence evidence,
provenance/evidence/licence/; and the index of its evidence directory, provenance/evidence/MANIFEST and
provenance/evidence/MANIFEST.md.  The OSS Verify lead ruled on 2026-11-05 that a change to the first two does not
invalidate a unit's check of record: no rule a check runs and no build opens them (the rules read the record itself,
provenance/PROVENANCE.yaml, which stays keyed, and provenance/recipe/ and provenance/port/; generate.py renders only
a link to the .md; facts.PROOF_HARNESS_DIRS keeps provenance/ out of the unit's proof directories altogether).
The index is left out for the same reason: no rule a check runs and no build opens either file (the whole-tree lint
reads them, as it reads every file of the tree, whatever the keys hold).  And it must go with the licence evidence:
in most units a script (mk_top_manifest.py) writes both files from every file of evidence/ and its sha256, so a
licence-only change rewrites them, and keeping them keyed would move the unit's build key anyway and defeat the drop.
Measured on pull request 2279, licence evidence for libreac/fuzz_scene: its build key moved from a11a2c3154a7 to
9253403c81ff, differing in proofs alone, and its merge group ran a 2-hour hosted check of record.  Before the ruling,
pull request 1846, which changed one unit's licence evidence and four lines of its record's prose, moved that unit's
build key and cost it a 3.9-hour check of record again.  Not every index is generated: in some units a person wrote
it, or wrote the role of each file into it.  Such an index is left out by its path all the same, since no check
opens it.  Every other evidence slice stays keyed by its own files.

A view holds three more groups of files.  The first is the binaries that `oft fetch` put in place:
projects/<p>/bin/<h>/ for build and counterexamples, and projects/<p>/unpatched-bin/<h>/ for findings
(layout.unpatched_bin_dir).  No key holds them by path, since harness.yaml and unpatched.yaml (in the key) pin each
one's SHA-256 and the check verifies them.  The second is a dune-project that holds only the forms dune_project_forms
keeps, so a check can read of it only what the key holds.  The third is the harness.yaml of each other unit of
the project whose bytes hold `semantics` or `images` (D4 of OSSV-775: one that may name a model), as its text less
its two blocks (filtered, unitmodel.strip_model), the text keys._project digests for it, so that no unit's view, as no
unit's key, holds another harness's model (OSSV-775 plan, D6); the unit's own harness.yaml is in its statement folder,
whole, as its key holds it.  The checker (tools/), whose id is in every key, is mounted beside the view.  The facts
come from `oft check --facts-to` on the whole tree, in a file of the unit's own.

    python3 -m oft.unitpaths --root ROOT --part PART [--dune-project-to FILE] [--siblings-to DIR] PROJECT/HARNESS

prints each path of the view of that part that exists under ROOT, one per line, with dune-project left out.  For
build, the unit's model and checker are read from ROOT's release.yaml, its project.yaml and its harness.yaml
(unitmodel.unit_models_of_tree: a unit ROOT holds no harness.yaml of takes its project's), as keys.py reads them at
the commit it keys, and --dune-project-to writes the view's dune-project to FILE, its package stanzas named by the
opam stem ROOT's release.yaml names (facts.read_release_names).  For any part, --siblings-to writes the
filtered copy of each sibling harness.yaml of the view whose bytes hold either word to DIR/<its path>: the path stays
in the list, and the file to mount there is DIR's copy, never ROOT's.  Without --siblings-to a view with such a
sibling is refused, naming the file, so that no caller mounts ROOT's copy, which holds a model no key of this unit
holds; a view with none needs no DIR, and a caller that finds none (unitmodel.may_name) may run this as before
OSSV-775.  This module imports nothing of oft but names, layout, unitmodel and dependencies, with what they import
(shapes, render and yamlio, which import nothing of oft), and facts for that stem, so check-units.sh can run it as it
runs the checker (keys.NOT_THE_CHECKER)."""
import argparse
import os
import re
import sys

from . import dependencies, layout, names, unitmodel

PARTS = ("build", "counterexamples", "findings")
# What the statement folder's component leaves out: its README.md (generated, and no check reads it) and the folders
# of each part that the per-project layout puts in it, each another component.
HARNESS_DROP = ("README.md",) + layout.CHANGE_NAMES
# The shared proof library (layout.COMMON_DIR), whose theory the proof theories and the proof library of a unit that
# opts in depend on (generate.theory_deps; the marker layout.COMMON_MARKER in its proofs folder, uses_common): the
# component `common` of that unit's build, in either layout, which keys.keys reads at the change (layout.is_change) and
# the view holds whole.  A build of any other unit compiles nothing that requires it and lists no theory of it, so
# neither its key nor its view holds it, and a change to common/ re-keys no such unit.  The same path in both layouts.
COMMON = layout.COMMON_DIR


def own(unit, part, unit_layout=layout.NEW, deps=(), common=True):
    """{component: path} of the paths of unit's part that its key holds, by component name, with the unit's proofs,
    counterexamples and findings in unit_layout (layout.OLD or layout.NEW).  A build's theories component is theories/
    at every model; what a unit at another model leaves out of it is theories_drop's, which keys.keys and view apply.
    A build of a unit whose dependency file names deps (dependencies.of_unit, a whole program's) holds each one's
    folder too, as the component `dependency:<path>` (dependencies.root), the same in both layouts; a unit that names
    none holds nothing of any.
    common: whether the unit's proofs opt in to the shared proof library (uses_common): a build of such a unit holds
    it too, as the component `common` (COMMON).  True by default, the safe side: a caller that cannot say keys more,
    never less."""
    p, h = unit.split("/", 1)
    out = {"harness": layout.statement_dir(p, h)}
    if part == "build":
        out.update({"proofs": layout.proofs_dir(p, h, unit_layout), "theories": "theories",
                    "allowed-axioms": "toolchain/allowed-axioms.txt"})
        if common:
            out["common"] = COMMON
        out.update({"dependency:" + dep: dependencies.root(dep) for dep in deps})
    elif part == "counterexamples":
        out["counterexamples"] = layout.counterexamples_dir(p, h, unit_layout)
    elif part == "findings":
        out.update({"findings": layout.findings_dir(p, h, unit_layout),
                    "unpatched": layout.unpatched_path(p, unit_layout)})
    else:
        raise ValueError("no part %r" % part)
    return out


# What the proofs folder's component leaves out, in either layout: three parts of the build record that no rule a
# check runs and no build opens, its prose (PROVENANCE.md), its licence evidence with the tooling that makes it
# (made-from.tsv, made_from.py, its tests, left-bare.tsv), and the index of its evidence directory (MANIFEST and
# MANIFEST.md).  The index goes with the licence evidence it indexes: where a script such as mk_top_manifest.py
# writes it from every file of evidence/, a licence-only change rewrites it, so keeping it keyed would move the build
# key anyway and defeat the drop; where a person wrote it, no check opens it either.  Every other evidence slice
# stays keyed by its own files.  The record itself, PROVENANCE.yaml, which the rules read, stays keyed, and so does
# everything else under provenance/: recipe/, port/, LICENSES/ and
# every other kind of evidence.  A name with no "/" is an entry of the component's own folder; one with a "/" is a
# path under it (keys.Attributes.entries reads the folders it leads through again, so what is beside a dropped path
# is still keyed).
PROOFS_DROP = ("provenance/PROVENANCE.md", "provenance/evidence/licence", "provenance/evidence/MANIFEST",
               "provenance/evidence/MANIFEST.md")


def drop(name, unit_layout):
    """The paths that component name of own(..., unit_layout) leaves out of what the key holds of it: the statement
    folder's HARNESS_DROP, the proofs folder's PROOFS_DROP in either layout, and the barrier dune file of a
    per-project proofs or counterexamples folder."""
    if name == "harness":
        return HARNESS_DROP
    barrier = ("dune",) if unit_layout == layout.NEW else ()
    if name == "proofs":
        return PROOFS_DROP + barrier
    if name == "counterexamples":
        return barrier
    return ()


def view_drop(name):
    """The paths that component name leaves out of the view CI checks the part in: the proofs folder's PROOFS_DROP,
    which no check reads.  Not the barrier dune file of a per-project proofs or counterexamples folder, which the
    component leaves out and the view holds, since a build reads it; the statement folder's HARNESS_DROP is left out
    by view() itself, which mounts that folder's entries one by one."""
    return PROOFS_DROP if name == "proofs" else ()


# What the build part of a unit at another model (unitmodel.at_another_model) reads of theories/, and what its key and
# its view hold of it: the files that compile at every model (unitmodel.CORE_AT_EVERY_MODEL) and theories/dune, the
# theory's stanza, which they need to build.  Every other file of theories/, theories/Premises.v among them, is checked
# at release.yaml's model alone, so a change to it re-keys no unit at another model.  A unit at release.yaml's model
# reads, keys and views all of theories/.
THEORIES_AT_ANOTHER_MODEL = unitmodel.CORE_AT_EVERY_MODEL + ("theories/dune",)


def theories_drop(entries):
    """The entries of theories/ that the theories component of a unit at another model leaves out of its key
    (keys.keys) and of its view (view): of entries, the names theories/ holds, every one but those of
    THEORIES_AT_ANOTHER_MODEL."""
    keep = {rel.split("/", 1)[1] for rel in THEORIES_AT_ANOTHER_MODEL}
    return tuple(sorted(e for e in entries if e not in keep))


def under(root, rel, drop):
    """[path] of what the view holds of rel, a path under root, when drop names paths inside it that the view leaves
    out: rel itself when it has none of them, so a folder with nothing left out is mounted whole; else its entries,
    the first segment of each drop path it has left out, and that segment's own folder read again by this rule for
    what lies beside the dropped path."""
    base = os.path.join(root, rel)
    here = [d for d in drop if os.path.lexists(os.path.join(base, d))]
    if not here or not os.path.isdir(base):
        return [rel]
    out = []
    for e in sorted(os.listdir(base)):
        if e in here:
            continue
        out += under(root, "%s/%s" % (rel, e), tuple(d[len(e) + 1:] for d in here if d.startswith(e + "/")))
    return out


def project_files(p, subdirs):
    """The files of project p that every part's key holds: projects/<p>/project.yaml and the harness.yaml of each of
    subdirs, the directories in projects/<p>/, but those that are no fuzz target's (layout.NOT_A_HARNESS: bin/,
    patches/, unpatched-bin/).  Its README.md, directly in projects/<p>/, is generated, and no check reads it."""
    return ["projects/%s/project.yaml" % p] + ["projects/%s/%s/harness.yaml" % (p, d) for d in subdirs
                                               if d not in layout.NOT_A_HARNESS]


def filtered(data, where):
    """What a key digests (keys._project) and a view holds of a sibling harness.yaml whose bytes are data: data when
    they hold neither `semantics` nor `images` (unitmodel.may_name), else its text less its two blocks and the comment
    and blank lines directly above the first of them (unitmodel.strip_model), as UTF-8 bytes, so that no other unit's
    key or view holds the model it names (D6 of OSSV-775).  ValueError, a unitmodel.UnitModelError naming where, for
    bytes that hold either word and are not UTF-8, or whose blocks strip_model cannot cut."""
    if not unitmodel.may_name(data):
        return data
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as e:
        raise unitmodel.UnitModelError(where, "not UTF-8 (%s)" % e) from None
    return unitmodel.strip_model(text, where).encode("utf-8")


def siblings(root, unit):
    """{path: its filtered bytes} of each harness.yaml of unit's project under root but unit's own (project_files)
    whose bytes hold `semantics` or `images` (unitmodel.may_name): the files every view of unit holds as the text that
    filtered gives, which keys._project digests for them.  Empty when no sibling holds either word, every view of a
    tree in which no harness names a model.  ValueError as filtered says, and naming a file that cannot be read."""
    p, h = unit.split("/", 1)
    project = os.path.join(root, "projects", p)
    own_yaml = "projects/%s/%s/harness.yaml" % (p, h)
    subdirs = sorted(d for d in os.listdir(project) if os.path.isdir(os.path.join(project, d))) \
        if os.path.isdir(project) else []
    out = {}
    for rel in project_files(p, subdirs)[1:]:
        path = os.path.join(root, rel)
        if rel == own_yaml or not os.path.isfile(path):
            continue
        try:
            with open(path, "rb") as f:
                data = f.read()
        except OSError as e:
            raise ValueError("%s cannot be read (%s)" % (rel, e)) from None
        if unitmodel.may_name(data):
            out[rel] = filtered(data, rel)
    return out


def binaries(unit, part):
    """The directory that `oft fetch` puts the binaries of unit's part in (with --findings for findings)."""
    p, h = unit.split("/", 1)
    if part == "findings":
        return "%s/%s" % (layout.unpatched_bin_dir(p), h)
    return "projects/%s/bin/%s" % (p, h)


def forms(text, name="dune-project"):
    """The top-level forms of the dune file name, each as its text, read as dune's lexer reads them
    (otherlibs/stdune/src/dune_sexp/lexer.mll): a comment runs from ';' to the end of its line, '#' and '|' are atom
    characters, a string that opens with "\\| or "\\> is a block string that runs to the end of its line, and any other
    string runs to its closing quote, past backslash escapes.  Raises ValueError for a file it cannot read."""
    out, depth, start, i, n = [], 0, None, 0, len(text)
    while i < n:
        c = text[i]
        if c == ";" or text.startswith(('"\\|', '"\\>'), i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            if i >= n:
                raise ValueError("%s: a string with no closing quote" % name)
        elif c == "(":
            if depth == 0:
                start = i
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                out.append(text[start:i + 1])
            elif depth < 0:
                raise ValueError("%s: a ')' with no '('" % name)
        i += 1
    if depth:
        raise ValueError("%s: a '(' with no ')'" % name)
    return out


PACKAGE = re.compile(r"\(package\s+\(name\s+([^\s()]+)\)")


def dune_packages(p, opam_stem, common=False):
    """The packages of dune-project whose stanzas a build of project p's harnesses reads, named by the release's opam
    stem (facts.Tree.opam_stem), in dune-project's order: the core's, with common the shared proof library's (common/dune
    names it, and dune refuses a theory whose package dune-project lacks), the meta package's (whose name is the prefix
    of every project's), and p's own two, its statements' and its proofs'.  common is whether p's proofs package
    depends on the shared proof library's (proofs_use_common): oft generate writes that depend, and the library's
    stanza, only while common/ holds a .v file and a fuzz target of p opts in (generate.dune_project), so the
    library's stanza is in the builds of those projects' units alone, and its first files re-key no other project's
    units.  A unit of such a project that does not opt in reads it as one of a package with no stanza (allow_empty),
    which builds nothing in a view without common/ (dune 3.23 in the checker image, 2026-12-03)."""
    return ([names.opam_package(opam_stem, "core")] + ([names.opam_package(opam_stem, COMMON)] if common else [])
            + [names.opam_package(opam_stem, "")[:-1],
               names.opam_package(opam_stem, p), names.opam_package(opam_stem, p) + "-proofs"])


def proofs_use_common(parsed, p, opam_stem):
    """Whether, among parsed, dune-project's forms as forms() reads them, the stanza of p's proofs package (the last,
    as dune would refuse a second) has a (depends ...) field that names the shared proof library's package as an atom:
    the common of dune_packages.  The answer is read from dune-project's text alone, so the key (keys.dune_project) and
    the view (main's --dune-project-to) read the same one from the same file; a comment in that field that names the
    package can only make both read more."""
    proofs = names.opam_package(opam_stem, p) + "-proofs"
    want = names.opam_package(opam_stem, COMMON)
    stanza = None
    for form in parsed:
        m = PACKAGE.match(form)
        if m is not None and m.group(1) == proofs:
            stanza = form
    if stanza is None:
        return False
    for field in forms(stanza[1:-1]):
        if re.match(r"\(\s*depends(?![^\s()])", field) and want in re.split(r"[\s()]+", field):
            return True
    return False


def dune_project_forms(parsed, p, opam_stem):
    """(the forms of parsed, dune-project's forms as forms() reads them, that are not package stanzas, {package: its
    stanza} of dune_packages(p, opam_stem, proofs_use_common(...)) that it has, those two together in dune-project's
    order).  oft generate writes a stanza per project, so a project added to the tree changes none of this for another
    project."""
    shared, package, ordered = [], {}, []
    wanted = set(dune_packages(p, opam_stem, proofs_use_common(parsed, p, opam_stem)))
    for form in parsed:
        m = PACKAGE.match(form)
        if m is None:
            shared.append(form)
        elif m.group(1) in wanted:
            package[m.group(1)] = form
        else:
            continue
        ordered.append(form)
    return shared, package, ordered


def uses_common(unit, part, exists):
    """Whether unit's part reads the shared proof library (own's common): a build of a unit whose proofs folder holds
    the marker layout.COMMON_MARKER in either layout, as exists(path) says of a path of the tree the part is read from
    (keys.keys: the change's listing; view: the files under root).  Either layout, so that a unit with the marker in
    one layout and its proofs in the other keys more, never less (facts.load refuses such a unit)."""
    p, h = unit.split("/", 1)
    return part == "build" and any(exists(layout.common_marker(p, h, lay)) for lay in layout.LAYOUTS)


def view(root, unit, part):
    """The paths, relative to root, of the view of unit's part that exist under root, sorted, dune-project left out:
    own(unit, part) in the layout the unit has under root (each path a change brings in the layout root has it in, as
    keys.py takes it at the change; ValueError for one in both layouts), the statement folder as its entries but
    HARNESS_DROP, as the key holds it, the proofs folder without what view_drop leaves out of it (under), and for a
    build of a unit at another model, as root's release.yaml, its project.yaml and its harness.yaml say
    (unitmodel.unit_models_of_tree: for a unit whose harness.yaml root does not hold, its project's answer, as
    keys.unit_models reads them at a commit; unitmodel.at_another_model; a unitmodel.UnitModelError, a ValueError, for
    a file the resolver refuses), theories/ without what theories_drop leaves out of it; for a build, the folder of each
    dependency the unit's dependency file names (dependencies.of_unit: a dependencies.DependencyError, a ValueError, for
    one that does not read), and of no other; project_files, of which each
    sibling's harness.yaml that may name a model is mounted as its filtered copy (siblings); and binaries(unit, part);
    less any path under another of them.  For a build of a unit whose proofs folder under root holds the marker
    layout.COMMON_MARKER, in either layout (uses_common), the shared proof library common/ (COMMON), whole, as
    keys.keys reads it at the change; no other view holds it.  dune reads common/dune in any view that holds it, and
    only an opted-in unit's key holds common/, so no other view may hold it."""
    p, _h = unit.split("/", 1)
    project = os.path.join(root, "projects", p)
    subdirs = sorted(d for d in os.listdir(project) if os.path.isdir(os.path.join(project, d))) \
        if os.path.isdir(project) else []
    deps = dependencies.of_unit(root, unit) if part == "build" else ()
    common = uses_common(unit, part, lambda rel: os.path.lexists(os.path.join(root, rel)))
    new, old = own(unit, part, layout.NEW, deps, common), own(unit, part, layout.OLD, deps, common)
    another = False
    if part == "build":
        release, models = unitmodel.unit_models_of_tree(root, [unit])
        another = unitmodel.at_another_model(models[unit], release)
    wanted = []
    for name, rel in new.items():
        if rel != old[name]:
            here = [r for r in (rel, old[name]) if os.path.lexists(os.path.join(root, r))]
            if len(here) == 2:
                raise ValueError("in both layouts: %s and %s" % tuple(here))
            rel = here[0] if here else rel
        if name == "harness":
            d = os.path.join(root, rel)
            wanted += ["%s/%s" % (rel, e) for e in (sorted(os.listdir(d)) if os.path.isdir(d) else [])
                       if e not in HARNESS_DROP]
        elif name == "theories" and another:
            d = os.path.join(root, rel)
            wanted += under(root, rel, theories_drop(os.listdir(d) if os.path.isdir(d) else []))
        else:
            wanted += under(root, rel, view_drop(name))
    rels = {rel for rel in wanted + project_files(p, subdirs) + [binaries(unit, part)]
            if os.path.lexists(os.path.join(root, rel))}
    real = os.path.realpath(root)
    for rel in rels:
        if os.path.realpath(os.path.join(root, rel)) != os.path.join(real, rel):
            # a mount follows a symbolic link to wherever it points
            raise ValueError("%s is or is under a symbolic link" % rel)
    return sorted(rel for rel in rels if not any(rel.startswith(o + "/") for o in rels))


def main(argv=None):
    a = argparse.ArgumentParser(prog="python3 -m oft.unitpaths", description=__doc__.split("\n\n")[0])
    a.add_argument("--root", required=True)
    a.add_argument("--part", required=True, choices=PARTS)
    a.add_argument("--dune-project-to", metavar="FILE",
                   help="build only: write the view's dune-project, the forms dune_project_forms keeps, to FILE")
    a.add_argument("--siblings-to", metavar="DIR",
                   help="write the filtered copy of each sibling harness.yaml that may name a model (siblings) to "
                        "DIR/<its path>, which the view mounts in place of ROOT's")
    a.add_argument("unit", metavar="PROJECT/HARNESS")
    args = a.parse_args(argv)
    if not re.fullmatch(r"[^./\s:,][^/\s:,]*/[^./\s:,][^/\s:,]*", args.unit):
        a.error("%r is not PROJECT/HARNESS" % args.unit)
    if (args.dune_project_to is not None) != (args.part == "build"):
        a.error("--dune-project-to goes with --part build, and build needs it")
    try:
        rels = view(args.root, args.unit, args.part)
        copies = siblings(args.root, args.unit)
        if copies and args.siblings_to is None:
            raise ValueError("%s may name a model, and the view holds its filtered copy, which ROOT does not: give "
                             "--siblings-to DIR" % ", ".join(sorted(copies)))
        if args.dune_project_to is not None:
            from . import facts   # the tree's opam stem, by facts.Tree's rule: only a build's view needs it
            with open(os.path.join(args.root, "dune-project"), encoding="utf-8") as f:
                ordered = dune_project_forms(forms(f.read()), args.unit.split("/", 1)[0],
                                             facts.read_release_names(args.root)[1])[2]
            with open(args.dune_project_to, "w", encoding="utf-8") as f:
                f.write("\n\n".join(ordered) + "\n")
        for rel, data in sorted(copies.items()):
            path = os.path.join(args.siblings_to, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "wb") as f:
                f.write(data)
    except (ValueError, OSError) as e:
        sys.exit("%s: %s" % (args.unit, e))
    for rel in rels:
        if re.search(r"[\s:,]", rel):
            sys.exit("%s: a path a mount cannot name" % rel)
    print("".join(rel + "\n" for rel in rels), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
