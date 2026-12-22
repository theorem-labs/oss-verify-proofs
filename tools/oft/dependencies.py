"""The dependencies a whole program's proofs may read (OSSV-980, R5): the file dependencies.yaml in the unit's proof
library, lib/ of its proofs folder (layout.proof_lib_dir), which names each by its path in the repository:

    schema: oss-fuzz-theorems/dependencies/1
    dependencies: [dev/gateway-model]

The paths a file may name are REGISTRY's, a closed table in code and not data of the file, so that a proof pull request
cannot name any other directory of the tree.  Each entry gives the dependency's folder of Rocq files (dir, under its
path: the one part of the dependency that any key, view or build holds, so a change to its tests or its CI moves no
key), the theory's logical name, the theories its modules require, the flags its own build script compiles them with,
and the modules no check builds (exclude: each module that writes a file, such as Extract.v, which runs Extraction;
lint's rule dependencies scans every module of the folder but those exclude names as a proof file is scanned:
lint.check_dependency_modules).

A unit whose file names a dependency gets the dependency's folder in its build key (keys.keys: the component
`dependency:<path>`, the folder's id at the commit the unit's proofs are read at), in its view (unitpaths.view), in the
theories of each dune file of its proofs (generate), and on the load path of each wrapper oft check compiles
(check._loadpath); oft check writes the folder's dune stanza before it builds the unit (check.render_dependencies), and
the N6 pod and check-units.sh write it before they make a view (stanza, generate.dependency_dune), as an untracked
file, dune_path (write_dune), which .gitignore names: the dependency keeps no dune file of its own, and
keys.check_hand_dune still refuses a tracked one that declares its theory.  For every unit
that names none, the folder stays one that no check opens.  The statement theory's dune file lists the model's theory
for a unit whose statement folder needs it (generate.harness_dune), read from that folder and harness.yaml, never from
this file, which is a file of the proofs folder.

This module reads no file but a dependency file (of_lib, of_unit), writes none but a dependency's dune file
(write_dune) and the file a caller names (write_if_changed: check-units.sh's lib/dune), and imports nothing of oft but
layout, names and yamlio, so that unitpaths, which check-units.sh runs as it runs the checker, keeps its import
discipline."""
import os
import reprlib
import stat

from . import layout, names, yamlio

FILE = "dependencies.yaml"
SCHEMA = "oss-fuzz-theorems/dependencies/1"
# The dependencies a file may name, by path.  dev/gateway-model, the model gateway's formal model (OSSV-498), as
# dev/gateway-model/build.sh builds it: `rocq compile -w -register-all,+comment-terminator-in-string -Q theories
# GatewayModel`, with JsonFloat.v requiring Flocq, and Extract.v running Extraction.
REGISTRY = {
    "dev/gateway-model": {"theory": "GatewayModel", "dir": "theories", "theories": ("Stdlib", "Flocq"),
                          "flags": "-w -register-all,+comment-terminator-in-string", "exclude": ("Extract",)},
}
# The dependency that is a model of the program: an until-stopped statement states a property of it, a definition of
# its theory, and only a whole program whose dependency file names it holds shape files (shape/*.v of its statement
# folder) and until-stopped statements (rules._until_stopped; lint's paths rule).
MODEL = "dev/gateway-model"


class DependencyError(ValueError):
    """A dependency file that does not read as SCHEMA, or that names a path REGISTRY does not hold: `where` names it,
    `why` says what is wrong, and the text is the two."""

    def __init__(self, where, why):
        super().__init__("%s: %s" % (where, why))
        self.where, self.why = where, why


def path(lib):
    """The dependency file of the proof library lib (a path of the library's folder)."""
    return lib + "/" + FILE


def root(dep):
    """The folder of the dependency dep's Rocq files, from the repository root: its path and REGISTRY's dir."""
    return "%s/%s" % (dep, REGISTRY[dep]["dir"])


# every dependency's folder, which keys.keys lists at the commit a change's proofs are read at
ROOTS = tuple(root(dep) for dep in REGISTRY)


def is_dependency_path(rel):
    """Whether rel, a path from the repository root, is a dependency's folder (ROOTS) or lies under one: what a key
    reads at the commit a change's proofs are read at, as it reads those proofs (layout.is_change)."""
    return any(rel == r or rel.startswith(r + "/") for r in ROOTS)


def dune_path(dep):
    """The dune file oft check writes, untracked, in the dependency dep's folder (stanza)."""
    return root(dep) + "/dune"


# The most characters of the file's own text that a refusal shows, a value of it or the reader's words: the file is a
# pull request's, and each refusal is printed, logged and kept (_SHOWN, _cut).
SHOWN = 120
_SHOWN = reprlib.Repr()
_SHOWN.maxstring = _SHOWN.maxother = SHOWN


def _cut(text):
    """text, cut to SHOWN characters, the last three of them `...`."""
    return text if len(text) <= SHOWN else text[:SHOWN - 3] + "..."


def parse(text, where):
    """The paths the dependency file whose text is text names, in its order: DependencyError, naming where, for text
    that is not a mapping of exactly `schema: SCHEMA` and `dependencies:`, a list of paths, each of REGISTRY and none
    twice.  The text is read as the facts files are (yamlio.load, which refuses an alias, so that a few bytes do not
    stand for a document far larger than the file), and a refusal shows at most SHOWN characters of what it read."""
    try:
        data = yamlio.load(text, where)
    except yamlio.YamlError as e:
        raise DependencyError(where, "not YAML (%s)" % _cut(str(e)[len(where) + 2:].replace("\n", " "))) from None
    if not isinstance(data, dict) or set(data) != {"schema", "dependencies"}:
        raise DependencyError(where, "a dependency file is the mapping `schema: %s` and `dependencies: [<path>, ...]`, "
                                     "and nothing else" % SCHEMA)
    if data["schema"] != SCHEMA:
        raise DependencyError(where, "schema is %s, not %s" % (_SHOWN.repr(data["schema"]), SCHEMA))
    deps = data["dependencies"]
    if not isinstance(deps, list) or not all(isinstance(d, str) for d in deps):
        raise DependencyError(where, "dependencies is a list of paths, not %s" % _SHOWN.repr(deps))
    for d in deps:
        if d not in REGISTRY:
            raise DependencyError(where, "names %s, which is no dependency a proof may read: the dependencies are %s "
                                         "(tools/oft/dependencies.py REGISTRY)"
                                  % (_SHOWN.repr(d), ", ".join(sorted(REGISTRY))))
    twice = sorted({d for d in deps if deps.count(d) > 1})
    if twice:
        raise DependencyError(where, "names %s twice" % ", ".join(twice))
    return tuple(deps)


def of_lib(root_dir, lib):
    """The dependencies that the dependency file of the proof library lib (relative to root_dir) names (parse), or ()
    when the library has none.  DependencyError for one parse refuses, or that is not a plain file or cannot be read."""
    rel = path(lib)
    full = os.path.join(root_dir, rel)
    if not os.path.lexists(full):
        return ()
    if os.path.islink(full) or not os.path.isfile(full):
        raise DependencyError(rel, "a dependency file is a plain file")
    try:
        with open(full, encoding="utf-8") as f:
            text = f.read()
    except (OSError, UnicodeDecodeError) as e:
        raise DependencyError(rel, "cannot be read (%s)" % e) from None
    return parse(text, rel)


def held_lib(unit, holds):
    """The proof library of the unit <project>/<harness> whose dependency file holds(path) says is there, in either
    layout, or None when neither layout's is.  DependencyError, naming the unit, for one in both layouts: of_unit asks
    a folder, keys.unit_dependencies a commit's listing."""
    p, h = layout.split_unit(unit)
    held = [lib for lib in (layout.proof_lib_dir(p, h, lay) for lay in layout.LAYOUTS) if holds(path(lib))]
    if len(held) > 1:
        raise DependencyError(unit, "in both layouts: %s" % " and ".join(path(lib) for lib in held))
    return held[0] if held else None


def of_unit(root_dir, unit):
    """The dependencies the unit <project>/<harness> names under root_dir: of_lib of its proof library in the layout
    that holds its dependency file (held_lib); () when neither does.  DependencyError for a file in both layouts, and
    as of_lib says."""
    lib = held_lib(unit, lambda rel: os.path.lexists(os.path.join(root_dir, rel)))
    return of_lib(root_dir, lib) if lib else ()


def of_harness(h):
    """The dependencies the unit h (a facts.Harness) names: of_lib of its proof library as the facts keep it
    (Tree.proof_libs), or () for a unit with none."""
    lib = h.tree.proof_libs.get("%s/%s" % (h.project.name, h.name))
    return of_lib(h.tree.root, lib) if lib else ()


def names_model(h):
    """Whether the unit h (a facts.Harness) is a whole program whose dependency file names the model (MODEL): the units
    that may hold shape files and until-stopped statements (lint's paths rule, rules._until_stopped).  A dependency
    file that does not read names nothing here, and lint's rule dependencies reports it."""
    if not h.whole_program():
        return False
    try:
        return MODEL in of_harness(h)
    except DependencyError:
        return False


def stanza(dep, opam_stem):
    """The values of the dune stanza of the dependency dep's folder (templates/proof-dune.tmpl, block model), under the
    release's opam stem: its theory, the core's package (dune refuses a public theory that lists a private one, so the
    theory names a package, the one every view's dune-project holds: unitpaths.dune_packages), its flags, the theories
    it requires, and the modules it leaves out (exclude), so that dune builds of it only the modules a unit's files
    require, and none that writes a file."""
    entry = REGISTRY[dep]
    exclude = entry["exclude"]
    return {"theory": entry["theory"], "package": names.opam_package(opam_stem, "core"), "flags": entry["flags"],
            "theories": " ".join(entry["theories"]),
            "exclude": exclude[0] if len(exclude) == 1 else "(%s)" % " ".join(exclude)}


def write_if_changed(full, data):
    """Write the bytes data to the file full unless it already holds them, following no symbolic link (O_NOFOLLOW):
    True when it wrote, False when the file held them, and None, writing nothing, when full is there and is not a plain
    file.  write_dune writes a dependency's dune file with it, and check-units.sh (step 1b) each proof library's
    lib/dune."""
    try:
        st = os.lstat(full)
    except FileNotFoundError:
        st = None
    if st is not None:
        if not stat.S_ISREG(st.st_mode):
            return None
        if st.st_size == len(data):
            with open(full, "rb") as f:
                if f.read() == data:
                    return False
    fd = os.open(full, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o644)
    with os.fdopen(fd, "wb") as f:
        f.write(data)
    return True


def write_dune(root_dir, dep, text):
    """Write text, the dune file of the dependency dep's folder (generate.dependency_dune renders it), at dune_path
    under root_dir, unless the file already holds it: whether it wrote.  oft check calls it before it builds a unit
    that names dep (check.render_dependencies), and so do check-units.sh and the build cluster's unit driver before
    they make the unit's view.  DependencyError, naming the path, for a folder that is not a plain directory reached
    through no symbolic link, and for a dune path that is not a plain file; the write follows no link
    (write_if_changed)."""
    folder = root(dep)
    full = os.path.join(root_dir, folder)
    if os.path.realpath(full) != os.path.join(os.path.realpath(root_dir), folder) or not os.path.isdir(full):
        raise DependencyError(folder, "a dependency's folder is a plain directory, reached through no symbolic link")
    wrote = write_if_changed(os.path.join(full, "dune"), text.encode("utf-8"))
    if wrote is None:
        raise DependencyError(dune_path(dep), "not a plain file")
    return wrote
