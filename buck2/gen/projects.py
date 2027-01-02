#!/usr/bin/env python3
"""The generator of each project's build file, projects/<p>/BUCK, from the tree's facts alone.

    python3 -I buck2/gen/projects.py [--root .] [--tools ROOT/tools] [--check] [--project P] [--compare]

writes the build file of each project that has a unit that builds, held units included, or a binary archive that a user
can fetch, and removes each build file that has no text; with --project, that project's alone, from a tree that may hold
only that project's folder and the files of no project (facts_inputs.root_inputs). With --check it writes nothing,
prints `<path>: differs`, `missing`
or `not rendered` for each file that is not its text, then the command that writes them again (golden.bzl's
WRITE_AGAIN), and exits 1 where one is. With --compare it writes nothing and prints each project whose text over its
own facts files, their stand-ins, the files of no project and, where it holds a marker of the shared proof library,
that library's .v files as stand-ins differs from its text over the whole tree, exiting 1 where one does: the golden
check of one project reads only those files.
In a whole tree, one that holds buck2/gen/BUCK, buck2/gen/projects.bzl is one more text (list_text): the list of the
project packages that have a build file, since buck2/gen/BUCK's targets take each project by its label, and an
attribute takes no target pattern. There buck2/gen/checker.bzl is one more: release.yaml's checker, in whose toolchain
the facts action and the golden checks run, so that they run on the image of the release; a checker that is no checker
entry of buck2/toolchains/rocq/images.bzl stops the generator, naming it. There buck2/gen/common_units.bzl is one more
(common_units): each unit that builds whose proofs use the shared proof library common/, as unitpaths.uses_common
answers for its build, while common/ holds a .v file, with its checker and model, the one list of where the root BUCK
compiles common/, since main compiles it only in such a unit's view. There buck2/gen/release_files.bzl is one more
(release_text): the release files that no project has, and the upstream files of each table of
tools/publish/upstream-sources/, which //buck2/rules/release:assets scans, since a rule takes a stored file by its
SHA-256 and size, and a Starlark file reads neither release.yaml nor a table. The project list, common_units.bzl and
release_files.bzl are no checker files (buck2/checker_files.bzl): each follows the facts, so that a proof change that
opts a unit in or adds or removes a project changes no checker file, and the comparison of the generated files in CI
(buck2/internal/ci/compare.py) holds each to its render, as the second build writes each again
(buck2/internal/ci/second_render.py); checker.bzl, which picks the image that checks the core, is one, and the
comparison holds it to release.yaml too.
project_files(tree) is the texts of the files that follow from the projects of a whole tree: render_all's build files,
LIST and COMMON_UNITS. The cut of a release takes them out.
With --project, a run in a whole tree writes or checks, beside the project's build file, the project's own entries of
buck2/gen/projects.bzl, buck2/gen/common_units.bzl and buck2/gen/release_files.bzl. It leaves every other project's
build file and entry, and checker.bzl, as the tree has them, stale ones too, so that a change of one project's facts
writes that project's files alone. A P that is no project of the tree is refused.

    python3 -I buck2/gen/projects.py --retained [UNIT...] [--rebuilds UNIT...] --out FILE [--root .] [--tools ROOT/tools]

writes into FILE, as JSON, the texts of the generated files of the UNITs' projects, units that a release keeps as public
main has them (retained_texts), from a tree that may hold only those projects and the files of no project, and nothing
else. A unit of --rebuilds has the call of its rebuild there, of the row that the release's own generator gives it
(REBUILD_ROWS), which a tree without the release's rules lacks.

render_all(tree) is the texts, {projects/<p>/BUCK: text}, of a tree that the tools tree on sys.path loaded (its
`oft`), and writes nothing. Each unit's theories come from the dune texts that the same tools' generate renders, in
memory, read by dune.py, as is the rendered dune-project: so a build file follows the tools that render the dune files,
and a dune form that dune.py's allowlist refuses stops the generator, naming the file. Each unit's files are globs of
its folders in the per-project layout, with unitpaths' drops as excludes, so a unit's file in the old layout stops the
generator too, naming where it is (_no_old_layout); and its text names its proof folders, its proof library, its
counterexamples and, where its project's unpatched.yaml pins their binaries, its findings before the first of them
exists, for unit.bzl to make a target of each only where a glob finds a file: so a new proof changes no build file, a
unit's first one included, unless it names a dependency of its own (dependencies.yaml) or adds the marker of the shared
proof library, which the text follows. A fuzz target that has withdrawn each of its statements gets no check of its
build (_checks_build). What the units of a project have alike of these is written once, with UNIT for the unit's name
(_unit). A unit's part that holds the shared proof library (unitpaths.uses_common) mounts the root's
view of common/, and a unit whose theories name it requires the root's theory of it; no other unit holds either.
golden.bzl's SPLIT chooses whether each text holds its project's golden target, which, in the text of a project that
holds the marker of a unit whose proofs use the library (_holds_common), takes the library's .v files as stand-ins
(`common = True`), as only such a text reads whether common/ holds one, so that a new .v file there runs no other
project's golden check. Each text holds the filegroup dune_files of the project's files that dune.py's scan reads
(dune.FILES), which //buck2/gen:dune_check takes, since a glob of the root package reaches no file of a project's.
Each text also holds the filegroup export of every file of the project's package but those that git does not track
(EXPORT_GLOBS, EXPORT_EXCLUDES), from which a tool test's target takes the project's files that it reads, so that a new
read there changes no build file.

The generator puts its own folder first on sys.path, since it imports the modules beside it by their bare names.
"""

import argparse
import ast
import json
import os
import re
import shutil
import sys
import tempfile
import types

HERE = os.path.dirname(os.path.abspath(__file__))
if sys.path[:1] != [HERE]:
    sys.path.insert(0, HERE)

import dune  # noqa: E402

GOLDEN = os.path.join(HERE, "golden.bzl")
# The root BUCK of the generator's own tree, which each golden check's generator holds among the checker's files.
ROOT_BUCK = os.path.join(os.path.dirname(os.path.dirname(HERE)), "BUCK")
# The project's own targets: its facts, its golden check, its dune files, its export, its two archives and what the
# first holds. A fuzz target's names start with its own name (unit.bzl), and no fuzz target is named bin or
# unpatched-bin (layout.NOT_A_HARNESS).
FACTS, GOLDEN_TARGET, DUNE_FILES, EXPORT, BIN, UNPATCHED_BIN, ARCHIVE_RESULT, RELEASED = (
    "facts", "golden", "dune_files", "export", "bin", "unpatched-bin", "archive_result", "release_files")
# The kinds of assets of project.yaml, each a target asset-<kind> of scan.bzl's release_files.
ASSETS = ("bin", "src", "src_manifest", "port")
# The export's globs, every file of the project's package: Buck2's glob `**` matches no file or folder whose name starts
# with `.`, which only a pattern that spells the `.` matches.
EXPORT_GLOBS = ("**", "**/.*", "**/.*/**")
# The patterns of the root .gitignore, of its block of the shared generated files, and of tools/oft/paths.py's
# IGNORED_DIRS and IGNORED_PATTERNS that can match inside a project's package, relative to it, so that the export takes
# no file that git does not track. A literal, since the render reads no file.
EXPORT_EXCLUDES = ("**/*.pyc", "**/.git/**", "**/.pytest_cache/**", "**/.ruff_cache/**", "**/.venv/**",
                   "**/__pycache__/**", "**/_build/**", "README.md", "bin/**", "unpatched-bin/**")
# What stands for a unit's name in what the units of a project share, as unit.bzl's UNIT.
UNIT = "<h>"
# The fuzz target and its statement for which oft renders the dune texts of what the units share (_proofs), since a
# theory's name can hold neither UNIT nor `*`.
ANY_UNIT, ANY_STATEMENT = "any_fuzz_target", "any_statement"
WIDTH = 120
# The file whose presence marks the whole tree, as no tree of one project's golden check holds it.
GEN_BUCK = "buck2/gen/BUCK"
# The list of the project packages, which buck2/gen/BUCK loads, and the marker lines of its block.
LIST = "buck2/gen/projects.bzl"
LIST_HEAD = (
    "# The project packages that have a build file, as buck2/gen/projects.py writes them from the facts:\n"
    "# buck2/gen/BUCK's targets take each project by its label, since an attribute takes labels alone and never\n"
    "# the pattern //projects/..., and the generator's --check fails on any other text. Each entry is one line\n"
    "# inside a marked block, which the release cut empties.\n")
BEGIN, END = "BEGIN-" + "INTERNAL", "END-" + "INTERNAL"
CHECKER, IMAGES = "buck2/gen/checker.bzl", "buck2/toolchains/rocq/images.bzl"
CHECKER_TEXT = (
    "# release.yaml's checker, as buck2/gen/projects.py writes it: the facts action and the golden checks run\n"
    "# oft's Python in its toolchain, and the generator's --check fails on any other text.\n"
    'RELEASE_CHECKER = "%s"\n')
COMMON_UNITS = "buck2/gen/common_units.bzl"
COMMON_HEAD = (
    "# The units that build whose proofs use the shared proof library common/ (tools/oft/unitpaths.py,\n"
    "# uses_common), while common/ holds a .v file, each with its checker and the infix of the names of the root's\n"
    "# targets that it builds against (-every-model at another model than release.yaml's), as\n"
    "# buck2/gen/projects.py writes them: the root BUCK compiles common/ under these alone, as only the view of such\n"
    "# a unit compiles it, and the generator's --check fails on any other text. Each entry is one line inside a\n"
    "# marked block, which the release cut empties.\n")
# From the folder above this file's, whose own copy runs.
REBUILD_ROWS = ("rules", "release", "rebuild_units.py")
RELEASE_FILES, UPSTREAM_ROWS = "buck2/gen/release_files.bzl", "tools/publish/upstream-sources"
RELEASE_HEAD = (
    "# The release files that no project has, [file, sha256, bytes], and the upstream files of each source archive that\n"
    "# has a table of them, as buck2/gen/projects.py writes them from release.yaml and the tables: the generator's\n"
    "# --check fails on any other text. Each entry is one line inside a marked block, which the release cut removes, as\n"
    "# a release holds no scan of its files.\n")


class GeneratorError(ValueError):
    """Facts that this generator writes no build file of, naming where."""


def _assigned(path, name):
    """The literal that the Starlark file at path assigns to name at its top level, read from its syntax tree; None
    where it assigns none."""
    with open(path, encoding="utf-8") as f:
        tree = ast.parse(f.read(), path)
    for node in tree.body:
        if isinstance(node, ast.Assign) and [t.id for t in node.targets if isinstance(t, ast.Name)] == [name]:
            return ast.literal_eval(node.value)
    return None


def golden_split():
    """golden.bzl's SPLIT."""
    value = _assigned(GOLDEN, "SPLIT")
    if isinstance(value, bool):
        return value
    raise GeneratorError("%s: no SPLIT = True or False" % GOLDEN)


def write_again():
    """golden.bzl's WRITE_AGAIN, the command that ends the message of each check that a stale file fails."""
    value = _assigned(GOLDEN, "WRITE_AGAIN")
    if isinstance(value, str):
        return value
    raise GeneratorError("%s: no WRITE_AGAIN, the command that writes the build files again" % GOLDEN)


def root_core():
    """The root BUCK's CORE: the logical name of the root's theory of theories/, which a unit's theories require."""
    value = _assigned(ROOT_BUCK, "CORE") if os.path.isfile(ROOT_BUCK) else None
    if not isinstance(value, str):
        raise GeneratorError("%s: no CORE, the logical name of the root's theory of theories/" % ROOT_BUCK)
    return value


def _images_of(root):
    """IMAGES of the tree at root, None where it has none."""
    path = os.path.join(root, IMAGES)
    return _assigned(path, "IMAGES") if os.path.isfile(path) else None


def _is_checker(images, checker):
    """Whether images, _images_of's answer, holds a checker entry of the image checker."""
    entry = images.get(checker) if isinstance(images, dict) else None
    return isinstance(entry, dict) and entry.get("role") == "checker"


# A checker change is judged with the base's images.bzl too, which lacks an entry that came with the image's first use.
ENTRY_FIRST = "first add it in a change of its own, and name the image once that change is merged"


def checker_text(root, release):
    """The text of buck2/gen/checker.bzl of the tree at root, whose parsed release.yaml is release."""
    from oft import unitmodel
    checker = unitmodel.resolve(release).checker
    images = _images_of(root)
    if not isinstance(images, dict):
        raise GeneratorError("%s: no IMAGES, which must hold release.yaml's checker %s" % (IMAGES, checker))
    if not _is_checker(images, checker):
        raise GeneratorError("%s: no checker entry of release.yaml's checker %s: %s" % (IMAGES, checker, ENTRY_FIRST))
    return CHECKER_TEXT % checker


def common_text(units):
    """The text of buck2/gen/common_units.bzl from units, {unit: (its checker, the infix of the names of the root's
    targets that it builds against)}, as common_units gives them."""
    lines = ["%s: [%s, %s]" % (_star(u), _star(units[u][0]), _star(units[u][1])) for u in sorted(units)]
    return COMMON_HEAD + "COMMON_UNITS = %s" % _marked("{", lines, "}\n")


def list_text(projects):
    """The text of buck2/gen/projects.bzl from projects, the names of the project packages that have a build file."""
    return LIST_HEAD + "PROJECTS = %s" % _marked("[", [_star(p) for p in sorted(projects)], "]\n")


def release_pins(tree):
    """{name: [file, sha256, bytes]} of the release files that no project of tree has: its recipes and the source
    archives of its toolchain and its system libraries."""
    from oft import facts
    sources = (tree.release or {}).get("sources") or {}
    pins = {"recipe-%d" % n if n > 1 else "recipe": pin for n, pin in enumerate(facts.release_recipes(tree), 1)}
    pins.update((kind + "-src", sources[kind]) for kind in ("toolchain", "sysroot") if kind in sources)
    return {name: _pinned(pin) for name, pin in pins.items()}


def upstream_files(root):
    """{table: ["<sha256>:<bytes>"]} of the tables of tools/publish/upstream-sources/ of the tree at root. A rebuild
    reads the rows git-blobs, and no scan does. A source that is not public has no file, and a table of such sources
    alone is still one that a scan reads."""
    out, folder = {}, os.path.join(root, UPSTREAM_ROWS)
    for name in sorted(os.listdir(folder)) if os.path.isdir(folder) else ():
        with open(os.path.join(folder, name), encoding="utf-8") as f:
            rows = [line.rstrip("\n").split("\t") for line in f if not line.startswith(("#", "kind\t"))]
        scanned = [row for row in rows if row[0] != "git-blobs"]
        if scanned:
            out[name.removesuffix(".tsv")] = sorted({"%s:%s" % (sha256, size) for kind, _source, _commit, sha256, size
                                                     in scanned if kind != "not-public"})
    return out


def release_text(pins, upstream):
    """The text of buck2/gen/release_files.bzl from pins and upstream, as release_pins and upstream_files give them."""
    return RELEASE_HEAD + "\n".join("%s = %s" % (name, _marked("{", [
        "%s: %s" % (_star(key), json.dumps(rows[key])) for key in sorted(rows)], "}\n"))
        for name, rows in (("RELEASE_FILES", pins), ("UPSTREAM", upstream)))


def _own_entries(root, tree, p, built):
    """{path: text} of the lists of the whole tree at root whose entries of project p are not those of tree, where p has
    a build file or not as built says: the text keeps every other project's entries as the file has them."""
    held = {}
    for rel, name, kind in ((LIST, "PROJECTS", list), (COMMON_UNITS, "COMMON_UNITS", dict),
                            (RELEASE_FILES, "RELEASE_FILES", dict), (RELEASE_FILES, "UPSTREAM", dict)):
        path = os.path.join(root, rel)
        held[name] = _assigned(path, name) if os.path.isfile(path) else None
        if not isinstance(held[name], kind):
            raise GeneratorError("%s: no %s, whose entries of other projects --project keeps" % (rel, name))
    out = {}
    listed, own = set(held["PROJECTS"]), {p} if built else set()
    if listed & {p} != own:
        out[LIST] = list_text(listed - {p} | own)
    units = {u: tuple(v) for u, v in held["COMMON_UNITS"].items()}
    others = {u: v for u, v in units.items() if u.split("/")[0] != p}
    want = others | {u: v for u, v in common_units(tree).items() if u.split("/")[0] == p}
    if units != want:
        out[COMMON_UNITS] = common_text(want)
    upstream, files = held["UPSTREAM"], upstream_files(root)
    want = {table: rows for table, rows in upstream.items() if table != p} | ({p: files[p]} if p in files else {})
    if upstream != want:
        out[RELEASE_FILES] = release_text(held["RELEASE_FILES"], want)
    return out


def _marked(opener, lines, closer):
    """A Starlark literal of lines, one item a line, inside one marked block, an empty block where lines is empty, so
    that the release cut leaves opener and closer alone, each on its line, whatever lines hold."""
    return "%s\n    # %s\n%s    # %s\n%s" % (opener, BEGIN, "".join("    %s,\n" % line for line in lines), END, closer)


def _star(value, indent=""):
    """value as a Starlark literal, laid out over lines at indent."""
    inner = indent + "    "
    if value is None or isinstance(value, bool):
        return repr(value)
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        if "\n" in value and len(value) > WIDTH // 2:
            return '"\\n".join(%s)' % _star(value.split("\n"), indent)
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, Glob):
        if value.exclude:
            return "glob(%s, exclude = %s)" % (_star(value.patterns), _star(value.exclude, indent))
        return "glob(%s)" % _star(value.patterns, indent)
    if isinstance(value, Name):
        return value.name
    if isinstance(value, (list, tuple)):
        if not value:
            return "[]"
        flat = "[%s]" % ", ".join(_star(v) for v in value)
        if all(not isinstance(v, (list, tuple, dict)) for v in value) and len(indent) + len(flat) <= WIDTH - 20:
            return flat
        return "[\n%s%s]" % ("".join("%s%s,\n" % (inner, _star(v, inner)) for v in value), indent)
    if isinstance(value, dict):
        if not value:
            return "{}"
        return "{\n%s%s}" % ("".join("%s%s: %s,\n" % (inner, _star(k), _star(value[k], inner))
                                     for k in sorted(value)), indent)
    raise TypeError(value)


class Glob:
    def __init__(self, patterns, exclude=()):
        self.patterns = list(patterns)
        self.exclude = list(exclude)


class Name:
    def __init__(self, name):
        self.name = name


def _call(function, **kwargs):
    return "%s(\n%s)\n" % (function, "".join("    %s = %s,\n" % (k, _star(v, "    ")) for k, v in kwargs.items()))


def hex_files(module, segments):
    """The .hex files that elf-snapshot writes for module, from the number of chunks of each segment, as
    buck2/rules/rocq/defs.bzl's hex_files names them."""
    out = []
    for i, chunks in enumerate(segments):
        if chunks == 1:
            out.append("%s_seg_%03d.hex" % (module, i))
        else:
            out += ["%s_seg_%03d_chunk_%03d.hex" % (module, i, j) for j in range(chunks)]
    return out


def _segments(module, targets, path):
    counts = {}
    for t in targets[1:]:
        m = re.fullmatch(re.escape(module) + r"_seg_([0-9]{3})(?:_chunk_[0-9]{3})?\.hex", t)
        if m is None:
            raise dune.DuneError(path, "%s is no file of elf-snapshot's module %s" % (t, module))
        counts[int(m.group(1))] = counts.get(int(m.group(1)), 0) + 1
    segments = [counts.get(i, 0) for i in range(max(counts) + 1)] if counts else []
    if hex_files(module, segments) != targets[1:]:
        raise dune.DuneError(path, "the targets of %s are not the files that elf-snapshot writes" % module)
    return segments


def _images(dunes, p, h):
    """{path in the statement theory: the image module's snapshot} of each rule of the unit's images/dune."""
    path = "projects/%s/%s/images/dune" % (p, h)
    out = {}
    bindir = "projects/%s/bin/" % p
    for module, elf, args, targets in dune.images(dunes[path], path):
        if not elf.startswith(bindir + h + "/"):
            raise dune.DuneError(path, "%s's ELF %s is not in %s%s/" % (module, elf, bindir, h))
        out["images/%s.v" % module] = {"archive": ":" + BIN, "elf": elf[len(bindir):], "args": args,
                                       "segments": _segments(module, targets, path)}
    return out


def _statement_theory(dunes, p, h, images):
    """The theory of the unit's statement folder, in the shape of linux-process-semantics' DUNE_THEORIES with
    `generated` the image modules."""
    path = "projects/%s/%s/dune" % (p, h)
    stanza = dune.theory(dunes[path], path)
    if stanza is None:
        raise GeneratorError("%s: the statement folder holds no theory" % path)
    return dict(stanza, generated=images)


def _proofs(tree, p, deps, common):
    """{folder from the project's folder: facts, as _statement_theory's} of the folders of a unit of project p that a
    change brings, with UNIT for the unit: the proof library's, one pattern UNIT/proofs/* for every proof folder, whose
    stanzas differ in the folder's name alone, and None for the proofs and the counterexamples folder, whose dune files
    shut them out of the statement folder's theory. Each comes from the text that oft generate renders once the folder
    holds a file, for a unit whose dependency file names deps and that uses the shared proof library where common; a
    proof folder's names the proof library, as it does once the library holds a file."""
    from oft import generate, layout
    unit = "%s/%s" % (p, ANY_UNIT)
    lib = layout.proof_lib_dir(p, ANY_UNIT, layout.NEW)
    holding = types.SimpleNamespace(namespace=tree.namespace, opam_stem=tree.opam_stem, proof_libs={unit: lib},
                                    uses_common=lambda _unit: common)
    texts = {d: generate.barrier_dune() for d in layout.barrier_dirs(p, ANY_UNIT)}
    texts[lib] = generate.proof_lib_dune(tree.namespace, tree.opam_stem, p, ANY_UNIT, deps, common=common)
    texts[layout.proof_dir(p, ANY_UNIT, ANY_STATEMENT, layout.NEW)] = generate.proof_dune(
        holding, "%s/%s" % (unit, ANY_STATEMENT), deps)

    def shared(name):
        return name.replace(ANY_UNIT, UNIT).replace(ANY_STATEMENT, "*")

    out = {}
    for folder, text in ((shared(folder), text) for folder, text in texts.items()):
        stanza = dune.theory(text, folder + "/dune")
        if stanza is not None:
            stanza.update(name=shared(stanza["name"]), theories=[shared(t) for t in stanza["theories"]], generated={})
        out[folder.removeprefix("projects/%s/" % p)] = stanza
    return out


def _hold_dunes(tree, dunes, p, h, own, proofs):
    """Refuse one of dunes, the unit's own dune texts, in a folder that a change brings where it is not the one that
    proofs (_proofs) gives the folder, which unit.bzl reads for it: under the unit's name, the last part of own, its
    statement theory's name, and with no proof library where the unit has none."""
    from oft import facts
    top = "projects/%s/%s/" % (p, h)
    ident = own.rpartition(".")[2]
    lib = proofs[UNIT + "/proofs/lib"]["name"]
    for path in sorted(dunes):
        if path in (top + "dune", top + "images/dune"):
            continue
        folder = path[len(top):-len("/dune")]
        above, _, s = folder.rpartition("/")
        pattern = above == "proofs" and s not in facts.PROOF_HARNESS_DIRS
        key = "%s/%s" % (UNIT, "proofs/*" if pattern else folder)
        if key not in proofs:
            raise dune.DuneError(path, "a dune file in a folder of which the build file names no theory")
        want, stanza = proofs[key], dune.theory(dunes[path], path)
        if want is not None:
            want = dict(want, name=want["name"].replace(UNIT, ident).replace("*", s), theories=[
                t.replace(UNIT, ident) for t in want["theories"] if t != lib or "%s/%s" % (p, h) in tree.proof_libs])
        if (stanza and dict(stanza, generated={})) != want:
            raise dune.DuneError(path, "a stanza that differs from the one that the build file gives its folder")


def _view(unit, part, deps, infix, common):
    """The view of the unit's part (unitpaths.view): {glob from the project's folder: its excludes} of the unit's
    folders, and {path from the root: the stem of the root target that holds it} of the rest. infix is the unit's
    (_infix), and common whether the part holds the shared proof library (_uses_common)."""
    from oft import dependencies, layout, unitpaths
    p = unit.split("/")[0]
    top = "projects/%s/" % p
    globs = {"project.yaml": [], "*/harness.yaml": []}
    root = {}
    for name, rel in unitpaths.own(unit, part, layout.NEW, deps, common).items():
        drop = unitpaths.HARNESS_DROP if name == "harness" else unitpaths.view_drop(name)
        if rel.startswith(top):
            rel = rel[len(top):]
            if name == "unpatched":
                globs[rel] = []
            else:
                globs[rel + "/**"] = sorted(x for d in drop for x in (rel + "/" + d, rel + "/" + d + "/**"))
        elif name == "theories":
            root[rel] = "theories%s-view" % infix
        elif name == "allowed-axioms":
            root[rel] = "allowed-axioms"
        elif name.startswith("dependency:"):
            root[rel] = dependencies.REGISTRY[name[len("dependency:"):]]["theory"] + "-view"
        elif name == "common":
            root[rel] = "common-view"
        else:
            raise GeneratorError("%s: the view's component %s at %s is in no folder of the generator" % (unit, name, rel))
    return globs, root


def _uses_common(tree, unit, part="build"):
    """unitpaths.uses_common of unit's part, as the files of tree say: whether its key and its view hold the shared
    proof library."""
    from oft import unitpaths
    return unitpaths.uses_common(unit, part, lambda rel: os.path.lexists(tree.path(rel)))


def _holds_common(tree, proj):
    """Whether a unit of proj, one that builds or not, uses the shared proof library (_uses_common): only then does
    proj's text read whether common/ holds a .v file (generate.dune_project), so only then does its golden check take
    common/'s .v files as stand-ins."""
    return any(_uses_common(tree, "%s/%s" % (proj.name, h)) for h in proj.harnesses)


def _checker(tree, h):
    from oft import unitmodel
    return (h.own_model() or unitmodel.resolve(tree.release)).checker


def _infix(h):
    """The infix of the names of the root's targets that unit h builds against: -every-model at another model than
    release.yaml's, whose theory of theories/ holds only the files that compile at every model."""
    return "-every-model" if h.at_another_model() else ""


def common_units(tree):
    """{unit: (its checker, the infix of the names of the root's targets that it builds against)} of each unit that
    builds and whose proofs use the shared proof library (_uses_common), while common/ holds a .v file
    (facts.Tree.has_common), else {}: the units under whose checker and model the root BUCK compiles common/, as their
    requires name its theory (_unit), since main compiles common/ only in the view of such a unit."""
    if not tree.has_common():
        return {}
    out = {}
    for proj in tree.projects.values():
        for h in proj.harnesses.values():
            unit = "%s/%s" % (proj.name, h.name)
            if h.builds() and _uses_common(tree, unit):
                out[unit] = (_checker(tree, h), _infix(h))
    return out


def _checks_build(h):
    """Whether the build of h, a unit that builds, has a check, as keys.wanted asks for it: Statements.v carries a
    statement, or h is a whole program, whose check compiles its images and its symbols. A fuzz target that has
    withdrawn each statement leaves the check nothing, which it fails on."""
    return h.whole_program() or any(st.rendered() for st in h.statements.values())


def _parts(tree, p, deps, infix, common, whole_program, checks_build):
    """The parts of the check of a unit of project p, as unit.bzl's `parts`, with UNIT for the unit: the build where
    checks_build (_checks_build), the counterexamples and, where the project's unpatched.yaml pins the binaries that
    they run on, the findings. A part with a `record`, the glob of the files that each say one counterexample or
    finding, is a part of a unit that holds one; `lemmas`, of a whole program's build alone, is the path of its list of
    top lemmas, which the build checks where the unit holds it."""
    from oft import layout, lemmas
    unit = "%s/%s" % (p, UNIT)
    records = {"build": None} if checks_build else {}
    records["counterexamples"] = UNIT + "/counterexamples/*/expect.yaml"
    if p in tree.unpatched:
        records["findings"] = UNIT + "/findings/*/finding.yaml"
    out = {}
    for part, record in records.items():
        globs, root = _view(unit, part, deps, infix, common and part == "build")
        entry = {"view": globs, "binaries": [":" + (UNPATCHED_BIN if part == "findings" else BIN)]}
        if root:
            entry["root"] = root
        if record:
            entry["record"] = record
        if part == "build" and whole_program:
            entry["lemmas"] = lemmas.path(layout.proof_lib_dir(p, UNIT, layout.NEW)).removeprefix("projects/%s/" % p)
        out[part] = entry
    return out


def _unit(tree, h, dunes, shared):
    """The keywords of the ossv_unit call of h. dunes are the unit's own dune texts by their paths. shared is {what
    decides them: (the unit's _proofs, its _parts)} of the project's units so far, to which this adds h's, and the call
    names each by its place there (_constant)."""
    from oft import dependencies, names
    p = h.project.name
    unit = "%s/%s" % (p, h.name)
    if p not in tree.unpatched and any(f.unit == unit for f in tree.findings.values()):
        raise GeneratorError("%s: findings, and no unpatched.yaml of %s pins their binaries" % (unit, p))
    own = _statement_theory(dunes, p, h.name, _images(dunes, p, h.name))
    deps, infix, uses_common = dependencies.of_harness(h), _infix(h), _uses_common(tree, unit)
    key = (deps, infix, uses_common, h.whole_program(), _checks_build(h))
    if key not in shared:
        shared[key] = _proofs(tree, p, deps, uses_common), _parts(tree, p, *key)
    proofs = shared[key][0]
    _hold_dunes(tree, dunes, p, h.name, own["name"], proofs)
    core, common = names.rocq_core(tree.namespace), names.rocq_common(tree.namespace)
    by_theory = {e["theory"]: e["theory"] for e in dependencies.REGISTRY.values()}
    requires = {}
    for stanza in [own, *proofs.values()]:
        for name in (stanza or {}).get("theories", ()):
            if name == core:
                requires[name] = "theories" + infix
            elif name == common:
                requires[name] = "common" + infix
            elif name in by_theory:
                requires[name] = by_theory[name]
    at = list(shared).index(key)
    return dict(name=h.name, image=_checker(tree, h), requires=requires, theories={h.name: own},
                proofs=Name(_constant("PROOFS", at)), parts=Name(_constant("PARTS", at)))


def _constant(name, at):
    """The name of the build file's constant name of the units at place at of _unit's shared."""
    return name if at == 0 else "%s_%d" % (name, at + 1)


def _siblings(tree, proj):
    """{<h>/harness.yaml: its text as a view holds it} of each harness.yaml of the project that may name a model
    (unitpaths.siblings), which every other unit's view holds as that text."""
    from oft import unitpaths
    out = {}
    top = tree.path("projects", proj.name)
    for d in sorted(os.listdir(top)):
        rel = "projects/%s/%s/harness.yaml" % (proj.name, d)
        if not os.path.isfile(tree.path(rel)):
            continue
        with open(tree.path(rel), "rb") as f:
            data = f.read()
        if unitpaths.unitmodel.may_name(data):
            out["%s/harness.yaml" % d] = unitpaths.filtered(data, rel).decode("utf-8")
    return out


def _archive(name, pin):
    return _call("ossv_archive", name=name, file=pin["file"], sha256=pin["sha256"], size=pin["bytes"])


def _pinned(pin):
    return [pin["file"], pin["sha256"], pin["bytes"]]


def _rebuild_row(tree, unit):
    """The row of the unit's rebuild, by the generator of the release's rows."""
    import importlib.util
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), *REBUILD_ROWS)
    if not os.path.isfile(path):
        raise GeneratorError("%s: this generator's tree has no %s, which gives a rebuild its row" % (unit, path))
    spec = importlib.util.spec_from_file_location("_rebuild_units", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    try:
        row = module.row(tree, unit)
    except ValueError as e:
        raise GeneratorError(str(e)) from None
    if row is None:
        raise GeneratorError("%s: its record names no archive to build again from" % unit)
    return row


def _project(tree, proj, units, project_forms, unit_dunes, split, rebuilds=()):
    """The text of proj's build file. project_forms are the forms of the rendered dune-project (unitpaths.forms), and
    unit_dunes the dune texts of each unit (_unit_dunes)."""
    import facts_inputs
    from oft import unitpaths
    p = proj.name
    for h in units:
        if h.name in (FACTS, GOLDEN_TARGET, DUNE_FILES, EXPORT, "checks", ARCHIVE_RESULT, RELEASED,
                      *("asset-" + kind for kind in ASSETS)):
            raise GeneratorError("projects/%s/%s: a fuzz target named as the project's own target %s"
                                 % (p, h.name, h.name))
    assets = proj.data.get("assets") or {}
    pin = assets.get("bin")
    if pin is None:
        raise GeneratorError("projects/%s/project.yaml: units that build or release files, and no assets.bin" % p)
    loads = [("//buck2/rules:check.bzl", ["checks"])]
    if split:
        loads.append(("//buck2/gen:golden.bzl", ["golden"]))
    loads.append(("//buck2/rules/base:defs.bzl", ["archive_result"]))
    if rebuilds:
        loads.append(("//buck2/rules/release:rebuilds.bzl", ["retained_rebuild"]))
    loads += [("//buck2/rules/release:scan.bzl", ["release_files"]),
              ("//buck2/rules/rocq:defs.bzl", ["ossv_archive"]),
              ("//buck2/rules/rocq:unit.bzl", ["ossv_unit", "project_facts"])]
    out = ["# Written by buck2/gen/projects.py from the tree's facts: `python3 -I buck2/gen/projects.py --project %s`\n"
           "# writes it again, and the check of the build files fails while it differs.\n" % p]
    out += ["".join('load("%s", %s)\n' % (path, ", ".join('"%s"' % n for n in names)) for path, names in loads)]
    out.append(_call("project_facts", name=FACTS, units=["%s/%s" % (p, h.name) for h in units],
                     srcs=Glob(facts_inputs.unit_globs()), stand_ins=Glob(facts_inputs.stand_in_globs()),
                     build_file="BUCK", visibility=["PUBLIC"]))
    if split:
        out.append('golden(name = "%s"%s)\n' % (GOLDEN_TARGET, ", common = True" if _holds_common(tree, proj) else ""))
    out.append(_call("filegroup", name=DUNE_FILES, srcs=Glob(["**/" + n for n in dune.FILES]), visibility=["PUBLIC"]))
    out.append(_call("filegroup", name=EXPORT, srcs=Glob(EXPORT_GLOBS, EXPORT_EXCLUDES), visibility=["PUBLIC"]))
    out.append(_archive(BIN, pin))
    out.append(_call("archive_result", name=ARCHIVE_RESULT, project=p,
                     srcs=Glob(["project.yaml", "*/harness.yaml"]), archive=":%s[archive]" % BIN))
    out.append(_call("release_files", name=RELEASED, archives={kind: _pinned(assets[kind]) for kind in assets}))
    if p in tree.unpatched:
        out.append(_archive(UNPATCHED_BIN, tree.unpatched[p]["asset"]))
    forms = unitpaths.dune_project_forms(project_forms, p, tree.opam_stem)[2]
    out.append("DUNE_PROJECT = %s\n" % _star("\n\n".join(forms) + "\n"))
    siblings = _siblings(tree, proj)
    if siblings:
        out.append("SIBLINGS = %s\n" % _star(siblings))
    shared, calls = {}, []
    for h in units:
        kwargs = _unit(tree, h, unit_dunes["%s/%s" % (p, h.name)], shared)
        kwargs["dune_project"] = Name("DUNE_PROJECT")
        if siblings:
            kwargs["siblings"] = Name("SIBLINGS")
        calls.append(_call("ossv_unit", **kwargs))
    calls.append(_call("checks", name="checks", srcs=[":" + h.name for h in units], visibility=["PUBLIC"]))
    calls += [_call("retained_rebuild", row=_rebuild_row(tree, unit)) for unit in rebuilds]
    for at, (proofs, parts) in enumerate(shared.values()):
        out.append("%s = %s\n" % (_constant("PROOFS", at), _star(proofs)))
        out.append("%s = %s\n" % (_constant("PARTS", at), _star(parts)))
    return "\n".join(out + calls)


def _rendered(tree, rendered=None):
    """generate.render_all(tree), rendered where the caller holds it, of a tree whose build files this generator can write. A release.yaml whose namespace
    gives a core theory other than the root BUCK's CORE stops it: each unit would require a theory that no root target
    compiles. So does a file in the old layout (_no_old_layout) and a finding of a unit that builds nothing
    (_no_unbuilt_finding)."""
    from oft import generate, names
    _no_old_layout(tree)
    _no_unbuilt_finding(tree)
    core, root = names.rocq_core(tree.namespace), root_core()
    if core != root:
        raise GeneratorError("release.yaml: its namespace %s gives the core theory %s, not the root BUCK's CORE %s"
                             % (tree.namespace, core, root))
    if rendered is None:
        rendered = generate.render_all(tree)
    dune.project(rendered["dune-project"], "dune-project")
    return rendered


def _no_old_layout(tree):
    """Refuse a unit's proofs, counterexamples or findings and a project's unpatched.yaml in the old layout, naming
    each: facts.load reads both layouts, and the globs of a build file the per-project one alone, so that no action
    would take the file and no check would say so."""
    from oft import layout
    folders = {"proofs": layout.proofs_dir, "counterexamples": layout.counterexamples_dir,
               "findings": layout.findings_dir}
    old = [folders[kind](*unit.split("/"), layout.OLD) + "/" for unit, kinds in tree.unit_kinds.items()
           if tree.unit_layout(unit) == layout.OLD for kind in kinds]
    old += [rel for p, rel in tree.unpatched_paths.items() if rel == layout.unpatched_path(p, layout.OLD)]
    if old:
        raise GeneratorError("%s: in the old layout, which no build file reads: run ./oft port-layout"
                             % ", ".join(sorted(old)))


def _no_unbuilt_finding(tree):
    """Refuse a finding of a unit whose builds are all withheld, naming the unit and where the finding is: keys.wanted
    asks for the check of its findings, which run on the unpatched binaries, and a build file holds the units that
    build alone, so that no action would run the finding and no check would say so. The facts refuse a counterexample
    of such a unit themselves: its statement is withheld too, and a withheld statement carries none (facts._derive)."""
    built = {"%s/%s" % (h.project.name, h.name) for h in tree.harnesses() if h.builds()}
    lost = ["%s: every build is withheld, so no build file checks its finding %s" % (f.unit, f.path)
            for f in tree.findings.values() if f.unit not in built]
    if lost:
        raise GeneratorError("; ".join(sorted(lost)))


def _unit_dunes(rendered):
    """{<project>/<harness>: {path: text}} of the dune texts of rendered in each unit's folder, at any depth."""
    out = {}
    for path, text in rendered.items():
        parts = path.split("/")
        if parts[0] == "projects" and len(parts) > 3 and parts[-1] == "dune":
            out.setdefault("/".join(parts[1:3]), {})[path] = text
    return out


def _forms_and_dunes(rendered):
    """_project's project_forms and unit_dunes, from the texts of oft's generate.render_all."""
    from oft import unitpaths
    return unitpaths.forms(rendered["dune-project"]), _unit_dunes(rendered)


def render_all(tree, rendered=None):
    """{projects/<p>/BUCK: text} of each project of tree that has a unit that builds, or a binary archive that a user
    can fetch, whose members //buck2/rules/base:archives checks, from rendered, the texts of oft's
    generate.render_all(tree), which this makes where the caller holds none. _rendered says which trees it refuses."""
    project_forms, unit_dunes = _forms_and_dunes(_rendered(tree, rendered))
    split = golden_split()
    out = {}
    for name in sorted(tree.projects):
        proj = tree.projects[name]
        units = [proj.harnesses[h] for h in sorted(proj.harnesses) if proj.harnesses[h].builds()]
        if units or proj.data["status"] == "available" and proj.data.get("assets"):
            out["projects/%s/BUCK" % name] = _project(tree, proj, units, project_forms, unit_dunes, split)
    return out


def retained_texts(tree, units, rebuilds=()):
    """{path: text} of each generated file of the projects of units and rebuilds, `<project>/<harness>` each, but
    README.md, which no action of a unit reads, and of each project's build file with the calls of units, the rebuilds
    of rebuilds and no golden check; None for a file of the tree that the tables of paths.py call generated and that no
    render gives. A unit whose checker buck2/toolchains/rocq/images.bzl has no entry of stops it: a unit that public
    main keeps at an older checker needs that checker's entry for as long."""
    from oft import paths
    images = _images_of(tree.root)
    wanted = {}
    for unit in units:
        p, _, name = unit.partition("/")
        h = tree.projects[p].harnesses.get(name) if p in tree.projects else None
        if h is None or not h.builds():
            raise GeneratorError("%s: no unit of the tree that builds" % unit)
        if not _is_checker(images, _checker(tree, h)):
            raise GeneratorError("%s: %s holds no entry of its checker %s: %s"
                                 % (unit, IMAGES, _checker(tree, h), ENTRY_FIRST))
        wanted.setdefault(p, {})[name] = h
    for unit in rebuilds:
        p, _, name = unit.partition("/")
        if p not in tree.projects or name not in tree.projects[p].harnesses:
            raise GeneratorError("%s: no unit of the tree" % unit)
        wanted.setdefault(p, {})
    rendered = _rendered(tree)
    project_forms, unit_dunes = _forms_and_dunes(rendered)
    out = {}
    for p in sorted(wanted):
        top = "projects/%s/" % p
        held = [os.path.relpath(os.path.join(folder, name), tree.root)
                for folder, _, names in os.walk(os.path.join(tree.root, top)) for name in names]
        found = {rel for rel in rendered if rel.startswith(top)} | {rel for rel in held if paths.is_gen(rel)}
        out.update({rel: rendered.get(rel) for rel in sorted(found) if os.path.basename(rel) != "README.md"})
        out[top + "BUCK"] = _project(tree, tree.projects[p], [wanted[p][h] for h in sorted(wanted[p])],
                                     project_forms, unit_dunes, split=False, rebuilds=[u for u in sorted(rebuilds) if u.startswith(p + "/")])
    return out


def project_files(tree):
    """{path: text} of each file that follows from the projects of the whole tree tree."""
    out = render_all(tree)
    return out | {LIST: list_text(rel.split("/")[1] for rel in out), COMMON_UNITS: common_text(common_units(tree))}


def unit_images(tree):
    """{unit: its checker} of each unit that builds, whose build file loads only where IMAGES holds that checker."""
    return {"%s/%s" % (h.project.name, h.name): _checker(tree, h) for h in tree.harnesses() if h.builds()}


def _on_disk(root, projects):
    return sorted("projects/%s/BUCK" % p for p in projects if os.path.lexists(os.path.join(root, "projects", p, "BUCK")))


def _lay(root, dest, rels, empty):
    for rel in rels:
        os.makedirs(os.path.dirname(os.path.join(dest, rel)), exist_ok=True)
        shutil.copyfile(os.path.join(root, rel), os.path.join(dest, rel))
    for rel in empty:
        os.makedirs(os.path.dirname(os.path.join(dest, rel)), exist_ok=True)
        open(os.path.join(dest, rel), "w").close()


def lay_golden(root, p, dest, common):
    """Lay at dest, from the tree at root, the tree that project p's golden check reads (golden.bzl, golden_check): p's
    facts files and an empty file for each of its stand-ins, as its build file's project_facts globs them, the files of
    no project that the facts read, and, with common, an empty file for each .v file of the shared proof library
    (root//:facts_common)."""
    import facts_inputs
    _lay(root, dest, facts_inputs.project_inputs(root, p) + facts_inputs.root_inputs(root),
         facts_inputs.project_stand_ins(root, p) + (facts_inputs.root_stand_ins(root) if common else []))


def compare(root, out):
    """Print each project whose text over its golden check's tree (lay_golden, with the library's stand-ins where the
    project holds a marker, _holds_common) differs from its text over the whole tree at root: 1 where one does, else
    0."""
    from oft import facts
    tree = facts.load(root, jobs=1)
    whole = render_all(tree)
    bad = 0
    for rel, text in sorted(whole.items()):
        p = rel.split("/")[1]
        with tempfile.TemporaryDirectory(prefix="projects-compare-") as own:
            lay_golden(root, p, own, _holds_common(tree, tree.projects[p]))
            if render_all(facts.load(own, jobs=1)).get(rel) != text:
                print(rel, file=out)
                bad += 1
    return 1 if bad else 0


def main(argv=None):
    a = argparse.ArgumentParser(prog="buck2/gen/projects.py", description=__doc__.split("\n\n")[0])
    a.add_argument("--root", default=".")
    a.add_argument("--tools", help="the tools tree whose oft loads and renders the facts (default ROOT/tools)")
    a.add_argument("--check", action="store_true", help="write nothing; print each build file that differs")
    a.add_argument("--project", metavar="P", help="the build file of project P alone, and in a whole tree P's entries "
                   "of the lists of buck2/gen")
    a.add_argument("--compare", action="store_true",
                   help="write nothing; print each project whose text over its own files differs")
    a.add_argument("--retained", nargs="*", metavar="UNIT", help="write into --out alone the texts of the projects of "
                   "units that a release keeps as public main has them")
    a.add_argument("--rebuilds", nargs="*", default=[], metavar="UNIT", help="with --retained: the units whose archives a "
                   "release builds again from the kept facts")
    a.add_argument("--out", metavar="FILE", help="with --retained: the JSON file {path: text, or null}")
    args = a.parse_args(argv)
    if (args.retained is None) != (args.out is None):
        a.error("--retained and --out go together")
    if args.rebuilds and args.retained is None:
        a.error("--rebuilds needs --retained")
    root = os.path.abspath(args.root)
    whole = not args.compare and os.path.isfile(os.path.join(root, GEN_BUCK))
    sys.path.insert(1, os.path.abspath(args.tools or os.path.join(root, "tools")))
    from oft import facts
    try:
        if args.compare:
            return compare(root, sys.stdout)
        # In this process alone: //buck2/gen:generators_audit and CI's own renders run this generator under audit.py,
        # which refuses a new process; the golden checks run it alone.
        tree = facts.load(root, jobs=1)
        # A tree of one project's golden check or of the files of no project lacks files that the facts name.
        if (whole or args.retained is not None) and tree.errors:
            sys.exit("\n".join("projects.py: the facts do not load: %s" % e for e in tree.errors))
        if args.project is not None and args.project not in tree.projects:
            raise GeneratorError("--project %s: no such project in %s" % (args.project, root))
        if args.retained is not None:
            retained = retained_texts(tree, args.retained, args.rebuilds)
            with open(args.out, "w", encoding="utf-8") as f:
                json.dump(retained, f, indent=1, sort_keys=True)
            return 0
        texts = project_files(tree) if whole else render_all(tree)
        if args.project:
            texts = {rel: t for rel, t in texts.items() if rel == "projects/%s/BUCK" % args.project}
            scope = [args.project]
            if whole:
                texts.update(_own_entries(root, tree, args.project, bool(texts)))
        else:
            top = os.path.join(root, "projects")
            scope = sorted(os.listdir(top)) if os.path.isdir(top) else []
            if whole:
                texts[CHECKER] = checker_text(root, tree.release)
                texts[RELEASE_FILES] = release_text(release_pins(tree), upstream_files(root))
        command = write_again()
    except (GeneratorError, dune.DuneError) as e:
        sys.exit("projects.py: %s" % e)
    bad = written = removed = 0
    for rel in sorted(set(texts) | set(_on_disk(root, scope))):
        path = os.path.join(root, rel)
        old = None
        if os.path.isfile(path) and not os.path.islink(path):
            with open(path, encoding="utf-8", newline="") as f:
                old = f.read()
        text = texts.get(rel)
        if old == text:
            continue
        if args.check:
            print("%s: %s" % (rel, "not rendered" if text is None else "missing" if old is None else "differs"))
            bad += 1
        elif text is None:
            os.remove(path)
            removed += 1
        else:
            if os.path.lexists(path):
                os.remove(path)
            with open(path, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
            written += 1
    if not args.check:
        print("projects.py: %d build file(s) written, %d removed, %d as they were"
              % (written, removed, len(texts) - written))
    elif bad:
        print("To write each of them again, run: %s" % command)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
