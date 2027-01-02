"""Public names: Rocq identifiers, statement names, file names.

Every name is computed from typed fields; nothing parses an old name to
recover a fact (statement_builds looks a name up among the names
statement_name computes).  `ident` must be injective over each population it
is used on (projects; the harnesses of one project), which `oft lint` checks;
and the identifiers Symbols.v defines for a build (symbol_idents) must be
distinct, which `oft generate` checks (rules.symbol_facts).
"""
import collections
import re

from .render import join_words
from .shapes import (BUILD_IDENT, BUILD_MODULE, UNTIL_STOPPED, classifier_ident, classifier_module, ident,
                     original_ident, original_module)

# The Rocq namespace of the theories and the stem of the opam packages of a release that names neither in its
# release.yaml (`namespace`, `opam_stem`: facts.Tree.namespace, facts.Tree.opam_stem).  Every name below takes the
# namespace or the stem from its caller, which reads it from the tree: nothing here knows which release it names.
NAMESPACE_DEFAULT = "OssFuzzTheorems"
OPAM_STEM_DEFAULT = "oss-fuzz-theorems"
# plus api-driver, the API driver's alone (API_DRIVER); patches and unpatched-bin are a project's own folders
# (tools/oft/layout.py)
RESERVED_HARNESS_NAMES = {"images", "source", "bin", "proofs", "patches", "unpatched-bin"}
# No project may be called so: opam_package(stem, "common") is the package of the shared proof library, common/
# (rocq_common), which dune-project declares beside the core's
RESERVED_PROJECT_NAMES = {"common"}
# The API driver: a driver whose input is a script of calls into the library's API, which OSS Verify builds as a DSL
# fuzz target (origin oss-verify, entry DSL_ENTRY). Origin this-repository is left only on its held placeholder in
# project.yaml (status not-included, reason held); no harness.yaml has it (rules.py).
API_DRIVER = "api-driver"
# A DSL fuzz target's entry (oss-verify's docs/build-contract.md, "DSL fuzz targets"): the function the driver calls,
# which the target's own driver objects define. Its pages describe it as an API driver (generate.py).
DSL_ENTRY = "target_run"

BUILD_WORDS = {"plain": "plain", "ubsan": "UBSan", "asan": "ASan", "asan-ubsan": "ASan+UBSan"}


def rocq_ident(name):
    """The Rocq identifier Symbols.v gives a function or data object of a build's symbol fact: s_ and its name, with
    each character outside [A-Za-z0-9_] written _ (symbol_idents refuses two names that give one identifier)."""
    return "s_" + re.sub(r"[^A-Za-z0-9_]", "_", name)


def section_ident(name):
    """The Rocq identifier Symbols.v gives an allocated section of a build in the build's module Sec: rocq_ident of its
    name less one leading . (.got gives s_got)."""
    return rocq_ident(name[1:] if name.startswith(".") else name)


def object_ident(name, object_):
    """The Rocq identifier Symbols.v gives a function of a whole program whose name other functions of the build share:
    rocq_ident of its name, then __ and its object file (symbols.object_name) with each character outside
    [A-Za-z0-9_] written _: mem_free of libcrypto.a(libcrypto-lib-bss_mem.o) is
    s_mem_free__libcrypto_a_libcrypto_lib_bss_mem_o_."""
    return rocq_ident(name) + "__" + re.sub(r"[^A-Za-z0-9_]", "_", object_)


def _distinct(named):
    """named, [(the words of a row, the identifier Symbols.v gives it)] of one namespace of a build's module, or
    ValueError naming the rows that give one identifier."""
    given = collections.defaultdict(list)
    for words, ident_ in named:
        given[ident_].append(words)
    clashes = [(rows, ident_) for ident_, rows in sorted(given.items()) if len(rows) > 1]
    if clashes:
        raise ValueError("two names give one identifier of Symbols.v, which names each s_<name> with each character "
                         "outside [A-Za-z0-9_] written _ (a section's name less its leading .): " + "; ".join(
                             "%s %s give %s" % (join_words(rows), "both" if len(rows) == 2 else "all", ident_)
                             for rows, ident_ in clashes))


def _told_apart(name, functions):
    """ValueError, naming them, when the functions of a whole program's fact that share the name name are not told
    apart by their object files: one names none (`-`), or two name one."""
    bare = [f for f in functions if not f.names_object()]
    if bare:
        raise ValueError("%d functions are named %r, so each names its object file, which tells them apart in "
                         "Symbols.v, but %s at %s name%s none (-): %r at %s" % (
                             len(functions), name, "the one" if len(bare) == 1 else "those",
                             join_words(["0x%x" % f.address for f in bare]), "s" if len(bare) == 1 else "", name,
                             " and at ".join("0x%x (%s)" % (f.address, f.object or "-") for f in functions)))
    at = collections.defaultdict(list)
    for f in functions:
        at[f.object].append("0x%x" % f.address)
    for object_, addresses in at.items():
        if len(addresses) > 1:
            raise ValueError("%d functions named %r are of one object file, %s, so their name and object do not "
                             "tell them apart: at %s" % (len(addresses), name, object_, join_words(addresses)))


def symbol_idents(rows):
    """The identifier Symbols.v gives each of rows, one build's symbol fact (symbols.Sym), in their order, or None for a
    row it gives none.  In the build's module, a function or a data object has rocq_ident of its name when no other
    function or data object of the build has that name, and none when one does (musl's static dummy, which several of
    its files define); in the module's Sec, a namespace of its own, a section has section_ident of its name when no
    other section has that name.  In a whole program's fact, whose rows name their object files (revision 4,
    symbols.Sym.in_object_fact), each function of a name other functions share has object_ident of its name and its
    object file instead, and the one function of a name has rocq_ident of it though a data object has that name too,
    so that a proof can name each function; a data object and a section keep the rule of a name rows share.
    ValueError, naming them, for such functions that their object files do not tell apart (_told_apart), and for two
    rows of one namespace that give one identifier (_distinct)."""
    functions = collections.defaultdict(list)
    for r in rows:
        if r.kind == "func":
            functions[r.name].append(r)
    told = {name: fs for name, fs in functions.items() if len(fs) > 1 and any(f.in_object_fact() for f in fs)}
    for name, fs in told.items():
        _told_apart(name, fs)
    count = collections.Counter((r.kind == "section", r.name) for r in rows)
    idents = []
    for r in rows:
        section = r.kind == "section"
        if r.kind == "func" and r.name in told:
            idents.append(object_ident(r.name, r.object))
        elif count[section, r.name] == 1 or r.kind == "func" and r.in_object_fact():
            idents.append(section_ident(r.name) if section else rocq_ident(r.name))
        else:
            idents.append(None)
    for section in (False, True):
        _distinct([("%r of %s" % (r.name, r.object) if r.kind == "func" and r.name in told else repr(r.name), i)
                   for r, i in zip(rows, idents) if i is not None and (r.kind == "section") == section])
    return idents


def release_names(release):
    """(namespace, opam stem) that release.yaml's data `release` names (`namespace`, `opam_stem`), each the default when
    it names none: the one rule of facts.Tree, facts.read_release_names and keys.release_names."""
    release = release if isinstance(release, dict) else {}
    ns, stem = release.get("namespace"), release.get("opam_stem")
    return (ns if isinstance(ns, str) and ns else NAMESPACE_DEFAULT,
            stem if isinstance(stem, str) and stem else OPAM_STEM_DEFAULT)


def rocq_core(namespace):
    """The theory of theories/: the shapes and image definitions every harness requires."""
    return "%s.Core" % namespace


def rocq_common(namespace):
    """The theory of common/ (layout.COMMON_DIR): the proof library any fuzz target's proofs may use.  Only the proof
    theories and the proof library of a fuzz target that opts in (layout.COMMON_MARKER) depend on it
    (generate.theory_deps), never a statement's."""
    return "%s.Common" % namespace


def rocq_tests(namespace):
    """The theory of tests/: the one a hand-written dune file may declare (keys.check_hand_dune)."""
    return "%s.Tests" % namespace


def rocq_harness(namespace, project, harness):
    return "%s.%s.%s" % (namespace, ident(project), ident(harness))


def rocq_proof(namespace, project, harness, statement):
    return "%s.Proofs.%s.%s.%s" % (namespace, ident(project), ident(harness), statement)


def opam_package(opam_stem, project):
    return "rocq-%s-%s" % (opam_stem, project)


def build_file(harness, build):
    return "%s.%s" % (harness, build)


def classifier_file(harness, role, build):
    """The file name of classifier `role` (a or b) of the pair whose sanitizer build is `build`."""
    return "%s.classifier-%s-%s" % (harness, role, build)


def original_file(harness, build):
    """The file name of `build` built without the harness's patches."""
    return "%s.original-%s" % (harness, build)


# The name of each classifier statement, after the pair's sanitizer build: (kind, classifier) -> suffix, the names the
# yes / no / maybe form gives them.  A is the classifier of the inputs on which the originals agree ("good"), B the
# classifier of the inputs on which each build agrees with its original ("diff").
CLASSIFIER_SUFFIX = {("classifier-total", "a"): "_ca_total", ("classifier-total", "b"): "_cb_total",
                     ("classifier-sound", "a"): "_ca_sound", ("classifier-sound", "b"): "_cb_sound",
                     ("classifier-maybe", "a"): "_maybe_good", ("classifier-maybe", "b"): "_maybe_diff",
                     ("classifier-bound", "a"): "_bound_good", ("classifier-bound", "b"): "_bound_diff"}


# A twin is a second statement of a harness beside its first: the statement the same kind, builds and reading name
# without a twin.  It differs from its first in the one way its `twin` field names, and its name is its first's name
# with that difference after it.  any-exit: a halts statement that allows any exit status, beside one that allows a
# finite set; alloc-forced-only: an agreement statement read alloc-forced-only, beside one read may-fail
# (docs/statements.md, "Twins").
# counting: a scripted driver's halts statement about the inputs that ask for its counting mode (exits: count), beside
# the one about the inputs that do not (exits [0, 2, 3]; shapes.SPLIT_SHAPES).
TWIN_SUFFIX = {"any-exit": "_any_exit", "alloc-forced-only": "_alloc_forced_only", "counting": "_counting"}
TWIN_KIND = {"any-exit": "halts", "alloc-forced-only": "agreement", "counting": "halts"}


def statement_name(kind, builds, reading, classifier=None, twin=None, property=None):
    """The one name a statement with these fields may have.  An until-stopped statement's (shapes.UNTIL_STOPPED) is
    <build>_until_stopped_<p>, <p> the last segment of its property less a leading P_, in lower case (OSSV-976's kind
    doc, section 3(g)): GatewayModel.TraceProps.P_request_monitor names plain_until_stopped_request_monitor."""
    if twin is not None:
        return statement_name(kind, builds, reading, classifier, property=property) + TWIN_SUFFIX[twin]
    san = BUILD_IDENT[builds[-1]]
    if kind == "halts":
        return san + ("_halts_may_fail" if reading == "may-fail" else "_halts")
    if kind == "agreement":
        return san + "_agrees"
    if kind == "bound":
        return san + "_disagrees_at_most"
    if kind == "decidability":
        return san + "_agreement_decidable"
    if (kind, classifier) in CLASSIFIER_SUFFIX:
        return san + CLASSIFIER_SUFFIX[(kind, classifier)]
    if kind == UNTIL_STOPPED and property is not None:
        prop = property.rsplit(".", 1)[-1]
        return "%s_until_stopped_%s" % (san, (prop[len("P_"):] if prop.startswith("P_") else prop).lower())
    raise ValueError(kind)


_STATEMENT_BUILDS = dict(
    [(statement_name("agreement", ("plain", b), None), ("plain", b)) for b in BUILD_IDENT if b != "plain"] +
    [(statement_name("halts", (b,), r), (b,)) for b in BUILD_IDENT for r in ("budget", "may-fail")] +
    [(statement_name("agreement", ("plain", b), None, twin="alloc-forced-only"), ("plain", b))
     for b in BUILD_IDENT if b != "plain"] +
    [(statement_name("halts", (b,), r, twin="any-exit"), (b,)) for b in BUILD_IDENT for r in ("budget", "may-fail")] +
    [(statement_name("halts", (b,), "budget", twin="counting"), (b,)) for b in BUILD_IDENT])


def statement_builds(name):
    """The builds of the agreement or halts statement that statement_name gives this name, or None for any other
    name.  `oft ledger` and lint's base comparison read a finding's own files only, so they take its statements'
    builds from their names."""
    return _STATEMENT_BUILDS.get(name)


def statement_id(project, harness, statement):
    return "%s/%s/%s" % (project, harness, statement)
