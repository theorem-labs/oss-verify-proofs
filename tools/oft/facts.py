"""Load the facts of a tree and derive what follows from them.

The facts are release.yaml, projects/*/project.yaml, the public patch text of
each project (patches/<project>/ or projects/<project>/patches/), projects/*/*/harness.yaml,
each fuzz target's proof directories, its counterexamples, and the recipe that
its build record (provenance/PROVENANCE.yaml in its proofs folder) cites.
Everything `oft generate` writes is a function of these (plus the code of
theories/Shapes.v and theories/Images.v, which enters each statement's
fingerprint, and, for an until-stopped statement, the code of its unit's shape
files, shape/*.v, and of the model's theories, which enters its fingerprint:
until_stopped_lines).  The findings, the library bugs found while proving, are loaded
beside them: no rendered file reads them.

A fuzz target's proofs, counterexamples and findings are read in either layout
(tools/oft/layout.py): proofs/<p>/<h>/ and the like, or projects/<p>/<h>/proofs/
and the like.  A fuzz target that has them in both is refused.

`load(root)` never raises on bad data: it records problems in `tree.errors`
so that `oft lint` can report all of them at once.
"""
import collections
import hashlib
import os
import re
import stat

from . import claims, dependencies, layout, lemmas, names, render, rocq, schema, shapes, unitmodel, yamlio

PHRASEBOOK = yamlio.load_file(os.path.join(os.path.dirname(os.path.abspath(__file__)), "phrasebook.yaml"))
# The version of the fingerprint.  Version 2 hashes the code of theories/Shapes.v and theories/Images.v (rocq.code),
# not their bytes; `oft revisions` compares two trees under one version (docs/versioning.md).
FINGERPRINT_TAG = "oss-fuzz-theorems/statement/2"
THEORIES = ("theories/Shapes.v", "theories/Images.v")
# The theory of the classifier statements' own shapes.  Its code enters their fingerprints alone, beside Shapes.v's and
# Images.v's, so a change to it moves no other statement's fingerprint.
CLASSIFIER_THEORY = "theories/ClassifierShapes.v"
# Every fingerprint hashes theories/Shapes.v and theories/Images.v with the release's Rocq namespace (release.yaml's
# `namespace`) read as this name wherever it starts a dotted path, whatever the release names: so a release that renames
# the namespace states the same statements, and every revision and proof pin holds (docs/versioning.md).
FINGERPRINT_NAMESPACE = "OssFuzzTheorems"
# The folder of a unit's shape files, in its statement folder (Harness.shape_files): the Rocq definitions of its
# until-stopped statements' shape, whose code enters their fingerprints, beside the code of the model's theories.
SHAPE_DIR = "shape"
# a Definition of a Rocq file whose comments and strings are blanked (rocq.strip): the name it defines
_DEFINITION = re.compile(r"(?<![\w.'])Definition\s+([A-Za-z_][A-Za-z0-9_']*)")


# the origins of the fuzz targets OSS-Fuzz runs, in a project OSS-Fuzz has: its own files, and the project's own
# targets it builds; in a project OSS-Fuzz does not have (no oss_fuzz), an upstream target is the project's own, which
# OSS-Fuzz does not run
OSS_FUZZ_ORIGINS = ("oss-fuzz", "upstream")
# the builds without UBSan: a fuzz target with a live: code check commits the line fact of each one it publishes
# (layout.line_fact), which the tool check of the check's binary evidence reads (binary_code.py).  A build with UBSan
# is left out, since UBSan's own checks branch to the same trap instructions.  The builds of other names (ubsan,
# asan-ubsan) have UBSan, and so does a build of these names when harness.yaml's deviation.sanitizer says so
# (_WITH_UBSAN): the recipe gives -fsanitize-trap=all only with -fsanitize=undefined (docs/building.md, "The
# builds"), so such a build traps for UBSan too.
WITHOUT_UBSAN = ("plain", "asan")
# The values of deviation.sanitizer that give a build UBSan (schemas/harness.yaml fixes the values: none, address,
# undefined, address+undefined)
_WITH_UBSAN = ("undefined", "address+undefined")


def builds_without_ubsan(data):
    """[(build, its record)] of each build without UBSan (WITHOUT_UBSAN) that a harness.yaml's data publishes (a
    build that is not withheld), plain first, but a build whose value in deviation.sanitizer gives it UBSan: the
    builds a live: code check has a line fact of.  Each reader of that set (binary_code.check_harness, lint's paths
    rule, Harness.line_facts, symbols.run_lines, and tools/enroll/facts.py for the line facts of a carried fuzz
    target) takes it from here."""
    b = data.get("builds") or {}
    deviation = data.get("deviation")
    sanitizer = deviation.get("sanitizer") if isinstance(deviation, dict) else None
    if not isinstance(sanitizer, dict):
        sanitizer = {}
    return [(k, b[k]) for k in WITHOUT_UBSAN
            if k in b and not b[k].get("withheld") and sanitizer.get(k) not in _WITH_UBSAN]


def live_code_checks(data):
    """[(index, check)] of each live: code check of a harness.yaml's data that stops with a trap (stops_with: trap),
    in the order of its checks: the checks whose binary evidence the tool check reads (binary_code.check_harness),
    and whose line facts a carried fuzz target keeps (tools/enroll/facts.py).  A live: code check that stops
    otherwise is rules.py's finding."""
    return [(i, c) for i, c in enumerate(data.get("checks") or [])
            if isinstance(c, dict) and c.get("live") == "code" and c.get("stops_with") == "trap"]


# A check's or reject's where as where_range reads it: the file, the text before the last colon that a range follows,
# then the range's first line and its last
_WHERE = re.compile(r"(.+):([0-9]+)(?:-([0-9]+))?")


class NoLine(ValueError):
    """where_range's refusal of a where whose range starts at line 0 or after its last line, so it names no line;
    range is the range as the where writes it, the text after its last colon (rules.py's finding names it)."""

    def __init__(self, where, rng):
        super().__init__("the where %r names no line range: it starts at line 0 or after its last line" % where)
        self.range = rng


def where_range(where):
    """(file, first, last) of a check's or reject's where, <file>:<first> or <file>:<first>-<last>, with last first
    in the first form; tools/oft/schemas/harness.yaml holds a where to source/<file name>:<first>[-<last>].  A where
    of another form, or one with a line number int() cannot read (one of more digits than
    sys.get_int_max_str_digits(), 4,300), is a ValueError, in one sentence, and a range that starts at line 0 or after
    its last line, which names no line, is NoLine, a ValueError too.  Every reader that judges a where parses it here:
    rules.py, which reports each NoLine, binary_code.py and lint.py (generate.py only writes out the text of a where
    rules.py took).  tools/enroll/ci/judge_out.py refuses the same wheres of a check with a copy of the rule
    (where_fault), since the job that runs it checks out no module of tools/oft."""
    m = _WHERE.fullmatch(where) if isinstance(where, str) else None
    if m is not None:
        try:
            first, last = int(m[2]), int(m[3] or m[2])
        except ValueError:  # more digits than int() reads: no line range either, not int()'s own sentence
            m = None
    if m is None:
        raise ValueError("the where %r names no line range" % (where,))
    if not 1 <= first <= last:
        raise NoLine(where, where[m.start(2):])
    return m[1], first, last


class Tree:
    def __init__(self, root):
        self.root = os.path.abspath(root)
        self.release = None
        self.projects = {}
        self.proofs = {}           # statement id -> ProofDir
        self.proof_libs = {}       # "<project>/<harness>" -> its proof library folder (lib/ in its proofs folder)
        self.counterexamples = {}  # statement id -> CounterexampleDir
        self.records = {}          # (project, harness) -> the recipe its build record cites, recipe.asset
        self.record_proofs = {}    # (project, harness) -> its build record's proofs.origin and proofs.written_here
        self.records_at = {}       # (project, harness) -> the path of its build record, PROVENANCE.yaml
        self.approvals = None      # approvals.yaml, if this checkout has one
        self.findings = {}         # "<project>/<harness>/<slug>" -> FindingDir
        self.unpatched = {}        # project -> its unpatched.yaml
        self.unpatched_paths = {}  # project -> the path of its unpatched.yaml
        self.finding_series = {}   # "<project>/<harness>" -> bounded text of its findings series
        self.unit_layouts = {}     # "<project>/<harness>" -> the layout of its proofs, counterexamples and findings
        self.unit_kinds = {}       # "<project>/<harness>" -> the kinds (layout.CHANGE_NAMES) it has a folder of
        self.errors = []

    def unit_layout(self, unit):
        """The layout a fuzz target's proofs, counterexamples and findings are in: NEW when it has none."""
        return self.unit_layouts.get(unit, layout.NEW)

    def uses_common(self, unit):
        """Whether the proofs of fuzz target unit ("<project>/<harness>") use the shared proof library, common/: whether
        its proofs folder, in the layout it is in (unit_layout), holds the marker layout.COMMON_MARKER."""
        p, _, h = unit.partition("/")
        return os.path.lexists(self.path(layout.common_marker(p, h, self.unit_layout(unit))))

    def has_common(self):
        """Whether the shared proof library, common/ (layout.COMMON_DIR), holds a .v file at any depth: a directory,
        not a symbolic link, with a file whose name ends in .v below it, symbolic links to folders not followed.  Only
        then does oft generate render common/dune and the library's package stanza in dune-project
        (generate.render_all, generate.dune_project), so a tree with no file of the library has neither."""
        top = self.path(layout.COMMON_DIR)
        if os.path.islink(top) or not os.path.isdir(top):
            return False
        return any(f.endswith(".v") for _dp, _dn, fn in os.walk(top) for f in fn)

    @property
    def layout(self):
        """OLD while any fuzz target's proofs, counterexamples or findings, or any project's unpatched.yaml, is in the
        old layout; else NEW."""
        old = (layout.OLD in self.unit_layouts.values()
               or any(layout.of_path(rel) == layout.OLD for rel in self.unpatched_paths.values()))
        return layout.OLD if old else layout.NEW

    def path(self, *parts):
        return os.path.join(self.root, *parts)

    @property
    def namespace(self):
        """The Rocq namespace of this release's theories: release.yaml's `namespace`, else names.NAMESPACE_DEFAULT."""
        return names.release_names(self.release)[0]

    @property
    def opam_stem(self):
        """The stem of this release's opam packages, rocq-<stem>-<project>: release.yaml's `opam_stem`, else
        names.OPAM_STEM_DEFAULT."""
        return names.release_names(self.release)[1]

    def err(self, where, msg):
        self.errors.append("%s: %s" % (where, msg))

    def available(self):
        return [p for p in self.projects.values() if p.data.get("status") == "available"]

    def not_in_oss_fuzz(self):
        """The projects OSS-Fuzz does not have (no oss_fuzz), as a sorted list of names."""
        return sorted(n for n, p in self.projects.items() if "oss_fuzz" not in p.data)

    def oss_fuzz_project_count(self):
        """The number of projects whose project.yaml has oss_fuzz."""
        return len(self.projects) - len(self.not_in_oss_fuzz())

    def harnesses(self):
        for p in sorted(self.projects.values(), key=lambda p: p.name):
            for h in sorted(p.harnesses.values(), key=lambda h: h.name):
                yield h

    def statements(self):
        for h in self.harnesses():
            for s in h.statements.values():
                yield s


class Project:
    def __init__(self, tree, name, data, notes=None):
        self.tree, self.name, self.data, self.notes = tree, name, data, notes
        self.harnesses = {}

    @property
    def dir(self):
        return os.path.join("projects", self.name)

    def own_model(self):
        """The model and the checker this project's own project.yaml names (unitmodel.own: a UnitModel, own), or None
        when it names neither block, so that its units are checked at release.yaml's, but a unit whose own harness.yaml
        names a model (Harness.own_model).  unitmodel.UnitModelError, naming its project.yaml, for one block without
        the other or a block that is not a mapping: load records it once, and no statement of the project gets a
        fingerprint built on release.yaml's model in its place.  release.yaml is never read here, so a unit's facts
        (load_unit), which hold of the release its names, its model and its checker alone, answer it too."""
        return unitmodel.own(self.data, where=os.path.join(self.dir, "project.yaml"))

    def patch_path(self, name):
        """Where the public patch a patches entry names (its `file`, a bare file name) lies: in the project's patches
        folder, patches/<p>/ in the old layout and projects/<p>/patches/ in the per-project one (layout.patches_dir):
        the old one when the file is there, else the one of the tree's layout.  So `oft port-layout` moves the file
        and leaves project.yaml, and every key, as it was."""
        old = "%s/%s" % (layout.patches_dir(self.name, layout.OLD), name)
        if os.path.lexists(self.tree.path(old)):
            return old
        return "%s/%s" % (layout.patches_dir(self.name, self.tree.layout), name)

    def entries(self):
        return self.data.get("harnesses") or []

    def targets(self, origins=None):
        """The harness entries with one of these origins; an entry that names no origin is OSS-Fuzz's file. By default
        the fuzz targets OSS-Fuzz runs: none in a project OSS-Fuzz does not have."""
        if origins is None:
            if "oss_fuzz" not in self.data:
                return []
            origins = OSS_FUZZ_ORIGINS
        return [e for e in self.entries() if e.get("origin", "oss-fuzz") in origins]


class Harness:
    def __init__(self, project, name, data):
        self.project, self.name, self.data = project, name, data
        self.statements = {}

    @property
    def tree(self):
        return self.project.tree

    @property
    def dir(self):
        return os.path.join("projects", self.project.name, self.name)

    def whole_program(self):
        """Whether this unit is a whole program (is_whole_program): no fuzz driver, one build, plain, and maybe no
        statement."""
        return is_whole_program(self.data)

    def has_statements_v(self):
        """Whether oft generate renders this unit a Statements.v (when it builds): a fuzz target always, and a whole
        program only with a statement, since a whole program may hold none (keys.wanted still checks its images)."""
        return bool(self.statements) or not self.whole_program()

    def proof_lib(self):
        """The folder of this unit's proof library, lib/ of its proofs folder: the one the facts keep
        (Tree.proof_libs), else where the unit's layout puts it."""
        unit = "%s/%s" % (self.project.name, self.name)
        return self.tree.proof_libs.get(unit) or layout.proof_lib_dir(self.project.name, self.name,
                                                                       self.tree.unit_layout(unit))

    def top_lemmas_path(self):
        """The path of this whole program's list of top lemmas, lemmas.LIST in its proof library (Tree.proof_libs), or
        None when it has none, and for a fuzz target, which has none (lint's rule top-lemmas refuses one); `oft check
        --parts lemmas` audits it."""
        rel = self.tree.proof_libs.get("%s/%s" % (self.project.name, self.name))
        if not self.whole_program() or rel is None or not os.path.isfile(self.tree.path(lemmas.path(rel))):
            return None
        return lemmas.path(rel)

    def own_model(self):
        """The model and the checker this unit is checked at when they are not release.yaml's (unitmodel.UnitModel,
        own): its own harness.yaml's (own_harness_model, where: its harness.yaml), else its project's own
        (Project.own_model, where: its project.yaml), else None, so that it is checked at release.yaml's (OSSV-775).
        unitmodel.UnitModelError as own_harness_model says: naming its project.yaml for one the resolver refuses,
        whatever this harness names, and naming its harness.yaml for one block without the other or a block that is
        not a mapping: load records each once, and no statement of the unit gets a fingerprint built on another file's
        model in its place.  release.yaml is never read here, so a unit's facts (load_unit), which hold of the release
        its names, its model and its checker alone, answer it too."""
        return self.own_harness_model() or self.project.own_model()

    def own_harness_model(self):
        """The model and the checker this unit's own harness.yaml names (unitmodel.own: a UnitModel, own, where: its
        harness.yaml), or None when it names neither block: a unit at its project's own model or at release.yaml's.
        unitmodel.UnitModelError naming its project.yaml for one the resolver refuses, whatever this harness names
        (fail closed: the project's is read first, Project.own_model), and naming its harness.yaml for one block
        without the other or a block that is not a mapping.  release.yaml is never read here."""
        self.project.own_model()   # fail closed: a project.yaml the resolver refuses is refused whatever this names
        return unitmodel.own(self.data, where=os.path.join(self.dir, "harness.yaml"), harness=True)

    def at_another_model(self):
        """Whether this unit is at another model than release.yaml's (unitmodel.at_another_model): it is at a model of
        its own (own_model, its harness's or its project's), and that model and checker are not release.yaml's.  It
        then builds of theories/ only the files that compile at every model (check.statement_targets): a harness at
        its own model is at another model when its project is not, and a sibling of it at its project's model is not.
        unitmodel.UnitModelError as own_model says, or naming release.yaml when the unit is at a model of its own and
        release.yaml names none.  A unit's facts (load_unit) hold release.yaml's model and checker, so it answers the
        same in a unit's view as in the whole tree."""
        m = self.own_model()
        return m is not None and unitmodel.at_another_model(m, unitmodel.resolve(self.tree.release))

    def builds(self, published_only=True):
        """[(build, record)] in the fixed order plain, ubsan, asan, asan-ubsan."""
        if published_only:
            return claims.builds(self.data)
        b = self.data.get("builds") or {}
        return [(k, b[k]) for k in schema.BUILDS if k in b]

    def bin_path(self, rec):
        """Where the binary of harness.yaml record `rec`, a build's, an original's or a classifier's, lies:
        projects/<project>/bin/<harness>/<its file> (claims.elf_path)."""
        return claims.elf_path(self.project.name, self.name, rec)

    def elf_path(self, build):
        return self.bin_path(self.data["builds"][build])

    def classifier_builds(self, published_only=True):
        """[(role, sanitizer build, record)] of the classifiers harness.yaml lists, in the fixed build order, a before
        b."""
        if published_only:
            return claims.classifiers(self.data)
        c = self.data.get("classifiers") or {}
        return [(role, k, c[k][role]) for k in schema.SANITIZER_BUILDS if k in c for role in ("a", "b") if role in c[k]]

    def original_builds(self, published_only=True):
        """[(build, record)] of the originals harness.yaml lists, in the fixed build order."""
        if published_only:
            return claims.originals(self.data)
        o = self.data.get("originals") or {}
        return [(k, o[k]) for k in schema.BUILDS if k in o]

    def image(self, what, build, role=None):
        """The record harness.yaml lists for an image a classifier statement names besides its builds
        (shapes.classifier_images): classifier role of the build pair (what "classifier", harness.yaml `classifiers`)
        or the original of build (what "original", `originals`); None when harness.yaml does not list it.  Any other
        what is a ValueError."""
        if what == "classifier":
            return ((self.data.get("classifiers") or {}).get(build) or {}).get(role)
        if what == "original":
            return (self.data.get("originals") or {}).get(build)
        raise ValueError("%r is no image a classifier statement names: those are a classifier and an original"
                         % (what,))

    def published_images(self):
        """[(identifier, module, record, path)] of every binary this harness publishes: its published builds, then its
        originals, then its classifiers (harness.yaml `builds`, `originals`, `classifiers`), each in the fixed build
        order and pinned by bytes and SHA-256, with its Images.v identifier, its images/ module and its path
        (bin_path).  `oft fetch` stages and checks exactly these, and Images.v and the images dune file define exactly
        these (claims.images, claims.images_v, claims.images_dune)."""
        return [(ident, module, rec, self.bin_path(rec)) for ident, module, rec in claims.images(self.data)]

    def unpatched_elf_path(self, build):
        """Where `oft fetch --findings` puts the unpatched binary of this build, which the findings run on."""
        rec = self.tree.unpatched[self.project.name]["harnesses"][self.name][build]
        return os.path.join(layout.unpatched_bin_dir(self.project.name), self.name, rec["file"])

    def _facts(self, fact, builds):
        """[(build, its harness.yaml record, path)] of each of builds ([(build, record)]) that has the fact of path
        fact(project, harness, build) beside harness.yaml; a symbolic link counts."""
        rels = ((b, rec, fact(self.project.name, self.name, b)) for b, rec in builds)
        return [(b, rec, rel) for b, rec, rel in rels if os.path.lexists(self.tree.path(rel))]

    def symbol_facts(self):
        """[(build, its harness.yaml record, path)] of each build harness.yaml publishes that has a symbol fact beside
        harness.yaml (layout.symbol_fact; a symbolic link counts, which symbols.load refuses): the facts that
        symbols(), rules.symbol_facts and lint's contract-literals and schema rules read, each with its own refusals."""
        return self._facts(layout.symbol_fact, self.builds())

    def line_facts(self):
        """[(build, its harness.yaml record, path)] of each build without UBSan that harness.yaml publishes
        (builds_without_ubsan) and that has a line fact beside harness.yaml (layout.line_fact; a symbolic link counts,
        which lint refuses): the facts lint's schema rule (check_binary_facts) reads, with its own refusals.  It reads
        none of them."""
        return self._facts(layout.line_fact, builds_without_ubsan(self.data))

    def symbols(self):
        """{build: (stripped sha256, [symbols.Sym])} of each of symbol_facts; symbols.load raises ValueError for a fact
        it cannot read, and BoundedFileError for one that is a symbolic link, a special file or over its cap, which it
        does not read.  symbols is imported here, not with this module: no check reads a symbol fact, and symbols.py is
        not the checker (keys.NOT_THE_CHECKER), so `oft check`, which loads the facts, must never open it."""
        from . import symbols
        return {b: symbols.load(self.tree.path(rel)) for b, _rec, rel in self.symbol_facts()}

    def distribution_body(self):
        """The definitions of Distribution.v, read with no newline translation: a carriage return in a string literal
        is part of what a bound's fingerprint hashes."""
        p = self.tree.path(self.dir, "Distribution.v")
        if not os.path.isfile(p):
            return None
        return split_distribution(read_raw(p))[1]

    def shape_files(self):
        """The paths of this unit's shape files, shape/*.v of its statement folder (SHAPE_DIR; paths.TABLE's facts row),
        sorted: the Rocq definitions of its until-stopped statements' shape (shapes.UNTIL_STOPPED), which only a whole
        program whose proof library names the model holds (lint's paths rule).  An until-stopped statement's
        fingerprint hashes their code (fingerprint)."""
        d = self.tree.path(self.dir, SHAPE_DIR)
        if not os.path.isdir(d):
            return []
        return sorted("%s/%s/%s" % (self.dir, SHAPE_DIR, f) for f in os.listdir(d)
                      if f.endswith(".v") and os.path.isfile(os.path.join(d, f)))

    def shape_path(self, module):
        """The path of this unit's shape file of the module module (Shape, TrustBase, Events)."""
        return "%s/%s/%s.v" % (self.dir, SHAPE_DIR, module)

    def shape_definitions(self, module):
        """The names each `Definition <name>` of this unit's shape file of module (shape_path) defines, its comments
        and strings left out, or None when the unit has no such file: an until-stopped statement's assumes name
        Definitions of TrustBase, its also of Shape (rules._until_stopped)."""
        p = self.tree.path(self.shape_path(module))
        if not os.path.isfile(p):
            return None
        return set(_DEFINITION.findall(rocq.strip(read(p))))


class Statement:
    def __init__(self, harness, name, data):
        self.harness, self.name, self.data = harness, name, data
        self.status = data.get("status")
        self.proof = None
        self.counterexample = None
        self.derived_counterexample = False   # refuted by another statement's counterexample run
        self.fingerprint = None

    @property
    def id(self):
        return names.statement_id(self.harness.project.name, self.harness.name, self.name)

    @property
    def kind(self):
        return self.data.get("kind")

    @property
    def revision(self):
        return self.data.get("revision", 1)

    def rendered(self):
        """True if Statements.v carries this statement's Definition."""
        return self.data.get("status") not in ("withheld", "withdrawn")

    @property
    def _distribution(self):
        """Whether the statement's harness has an input distribution (harness.yaml `distribution`), which chooses a
        classifier-maybe statement's shape and whether it takes a bound (shapes.term, shapes.takes_bound)."""
        return "distribution" in self.harness.data

    def term(self):
        """(parameters, body) of this statement's Definition (shapes.term), with its project's budgets and its
        harness's distribution."""
        return shapes.term(self.data, project=self.harness.project.data, distribution=self._distribution)

    def shape_name(self):
        """The shape this statement's Definition uses (shapes.shape_name), with its harness's distribution."""
        return shapes.shape_name(self.data, distribution=self._distribution)

    def takes_bound(self):
        """Whether this statement takes a bound (b : Q) first (shapes.takes_bound), with its harness's distribution."""
        return shapes.takes_bound(self.kind, self._distribution)

    def instance_lemma(self):
        """The path, from the tree's root, of the lemma of this statement's instance: <s>_instance in Instances/<s>.v
        of the fuzz target's proof library (check.check_instance checks it; the harness README lists it)."""
        return os.path.join(self.harness.proof_lib(), "Instances", self.name + ".v")


class ProofDir:
    def __init__(self, path, data, refutes):
        self.path, self.data, self.refutes = path, data, refutes


class CounterexampleDir:
    def __init__(self, path, data):
        self.path, self.data = path, data


class FindingDir:
    def __init__(self, path, data):
        self.path, self.data = path, data
        _, self.project, self.harness, _, self.slug = layout.canonical(path).split("/")

    @property
    def unit(self):
        return "%s/%s" % (self.project, self.harness)


def split_distribution(text):
    """(header, body) of a Distribution.v: the header is its first comment."""
    if not text.startswith("(** "):
        return None, text
    end = text.find("*)")
    if end < 0:
        return None, text
    end += 2
    body = text[end:]
    for nl in ("\r\n", "\n"):
        if body.startswith(nl):
            return text[:end], body[len(nl):]
    return text[:end], body


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def read_raw(path):
    """The file's text with no newline translation: a carriage return stays as it is."""
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


def read_bytes(path):
    """The file's bytes."""
    with open(path, "rb") as f:
        return f.read()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_release_names(root):
    """(namespace, opam stem) of the tree at root, read from its release.yaml alone, by Tree.namespace's and
    Tree.opam_stem's rule: names.release_names, the defaults when the file is absent or names neither.  A release.yaml
    that is neither a regular file nor a symbolic link to one reads as absent, as load's does (os.path.isfile); any
    other is read as load reads it (read_tree_file): BoundedFileError, naming release.yaml and why and holding none of
    its text, for a symbolic link or a file over its cap."""
    if not os.path.isfile(os.path.join(root, "release.yaml")):
        return names.release_names(None)
    try:
        data = read_tree_file(root, "release.yaml")
    except BoundedFileError as e:
        raise BoundedFileError("release.yaml: %s" % e) from None
    return names.release_names(yamlio.load(text_mode(data), where=os.path.join(root, "release.yaml")))


def text_mode(data):
    """The bytes of a facts file as a text-mode open reads them: decoded as UTF-8 (UnicodeDecodeError), each \\r\\n and
    each lone \\r read as \\n."""
    return data.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")


def in_fingerprint_namespace(text, namespace):
    """`text` with the release's Rocq namespace read as FINGERPRINT_NAMESPACE wherever it starts a dotted path
    (`<namespace>.` after no identifier character or dot), and nowhere else."""
    if namespace == FINGERPRINT_NAMESPACE:
        return text
    return re.sub(r"(?<![A-Za-z0-9_'.])%s(?=\.)" % re.escape(namespace), FINGERPRINT_NAMESPACE, text)


def code_sha256(path, namespace):
    """SHA-256 of a theory's code (rocq.code): its comments and layout are not hashed.  Read with no newline
    translation, so a carriage return in a string literal stays in the code, and with the release's namespace read as
    FINGERPRINT_NAMESPACE (in_fingerprint_namespace), so renaming the namespace moves no fingerprint."""
    return hashlib.sha256(rocq.code(in_fingerprint_namespace(read_raw(path), namespace)).encode()).hexdigest()


# The kinds of facts file read from under a unit's proofs/ or counterexamples/ folder, in either layout: a proof.yaml,
# an expect.yaml and a build record (provenance/ of the proofs folder).  A symbolic link on a folder of their path is
# check's library guard's (VOID, not a verdict) and lint's rule `paths`'s to refuse, so load reads them by read_bounded.
_IN_UNIT_FOLDER = ("proof", "counterexample", "record")


def _parse(item):
    """(data or None, errors) of one facts file: item is (root, rel, kind).  A build record (kind "record") is not a
    facts file: of it only the recipe it cites, recipe.asset, and where its proofs came from (proofs.origin, and
    proofs.written_here, the statements of a ported fuzz target whose proofs were written here) are read and
    returned as data, {"asset": ..., "origin": ..., "written_here": ...} (origin None unless a string; written_here
    as written, for the rules to judge).  A fallback record (one with `fallback`, whose binaries the unpublished
    internal recipe built) may cite none: it gives (data with asset None, []).  Any other record that is a mapping
    without a `recipe` key gives (data with asset None, None), which load() judges once it knows the project: a
    port-built project's records cite none, since the OSS Verify port built its binaries.  A record with a `recipe`
    key, or one that is not a mapping, is judged on recipe.asset whatever its project: asset is None when that has
    errors.  A record that cannot be read gives (None, errors).
    rel is a file of the tree at root.  Every file read from under a unit's proofs/ or counterexamples/ folder (the
    kinds of _IN_UNIT_FOLDER: proof, counterexample and record, in either layout) gets read_bounded alone: no symbolic
    link on the file itself, a regular file of at most its cap (file_cap).  release.yaml, approvals.yaml, project.yaml
    and harness.yaml get the folder check as well (read_tree_file): no symbolic link on any part of the path.  Each is
    decoded as UTF-8, with its line breaks read as text mode reads them (text_mode): a file refused, or that is not
    UTF-8, gives (None, [why]), which holds none of the file's text."""
    root, rel, kind = item
    try:
        raw = (read_bounded(os.path.join(root, rel), file_cap(rel)) if kind in _IN_UNIT_FOLDER
               else read_tree_file(root, rel))
        data = yamlio.load(text_mode(raw), where=os.path.join(root, rel))
    except (OSError, BoundedFileError, UnicodeDecodeError, yamlio.YamlError) as e:
        return None, [str(e)]
    if kind == "record":
        rec = data.get("recipe") if isinstance(data, dict) else None
        asset = rec.get("asset") if isinstance(rec, dict) else None
        pr = data.get("proofs") if isinstance(data, dict) else None
        origin = pr.get("origin") if isinstance(pr, dict) else None
        here = pr.get("written_here") if isinstance(pr, dict) else None
        # the shape of written_here is judged by the rules, with the approvals it must agree with
        info = {"asset": asset, "origin": origin if isinstance(origin, str) else None, "written_here": here}
        if asset is None and isinstance(data, dict) and data.get("fallback"):
            return info, []
        if isinstance(data, dict) and "recipe" not in data:
            return info, None
        problems = schema.validate_def("release", "recipe", asset, "recipe.asset")
        data = dict(info, asset=None if problems else asset)
    else:
        problems = _problems(kind, data, os.path.basename(os.path.dirname(os.path.join(root, rel))))
    return (None if problems else data), problems


def is_whole_program(data):
    """Whether harness.yaml data is a whole program's (`whole_program: true`, OSSV-980): a unit with no fuzz driver
    and one build, plain (WHOLE_PROGRAM_FIELDS).  Absent, it is a fuzz target's."""
    return isinstance(data, dict) and data.get("whole_program") is True


REQUIRED, OPTIONAL, REFUSED = "required", "optional", "refused"
_SAME_REQUIRED, _SAME_OPTIONAL, _DRIVER = (REQUIRED, REQUIRED), (OPTIONAL, OPTIONAL), (REQUIRED, REFUSED)
# What a fuzz target and what a whole program (harness.yaml `whole_program: true`, OSSV-980) do with each field of
# harness.yaml: {field: (fuzz target, whole program)}, each REQUIRED, OPTIONAL or REFUSED.  A field of the harness
# definition is named by its name, a field of another definition of schemas/harness.yaml as <definition>.<field>, a
# field of an object written inline as <its field's name>.<field>; nothing below a field REFUSED on a whole program is
# read of one.  The schema takes as optional each field one of the two requires and the other does not, since it has
# no field that goes with another, and harness_fields holds each to the table, with the schema's own words for a
# missing one, so that a fuzz target gets the finding it always had.  test_program's inventory holds the table to the
# schema, field for field.
WHOLE_PROGRAM_FIELDS = {
    **{f: _SAME_REQUIRED for f in ("schema", "project", "harness", "rocq", "summary", "library", "builds", "licence")},
    "origin": _SAME_REQUIRED,                  # a whole program's is oss-verify (harness_fields)
    # the fuzz driver's, and what the driver calls: a whole program has none of them.  Its own code is its library;
    # a check anchors in source/, and a reject is a return value of the code the driver calls
    "entry": _DRIVER, "source": _DRIVER, "modifications": _DRIVER, "checks": _DRIVER,
    **{f: (OPTIONAL, REFUSED) for f in ("rejects", "failure_handlers", "distribution", "classifiers", "originals",
                                        "excluded_scenarios", "debug_additions")},
    "model_gap": _SAME_OPTIONAL, "deviation": _SAME_OPTIONAL, "semantics": _SAME_OPTIONAL, "images": _SAME_OPTIONAL,
    "statements": (REQUIRED, OPTIONAL),        # a whole program may hold none; non-empty when given (the schema)
    "whole_program": (REFUSED, REQUIRED),      # the mark itself: absent on a fuzz target, true on a whole program
    "images.checker": _SAME_REQUIRED,
    "images.checker_build": _SAME_OPTIONAL,    # the record of its checker's fork build (OSSV-135), for either kind
    **{"checker_build." + f: _SAME_REQUIRED for f in (
        "schema", "dockerfile", "rocq", "rocq.repository", "rocq.tag", "rocq.branch", "rocq.commit", "rocq.archive",
        "rocq.archive.url", "rocq.archive.sha256", "rocq.opam_version", "build_args", "build_args.OPAM_PACKAGES",
        "build_args.OPAMJOBS", "build_args.OPAM_BASE", "build_args.ROCQ_OPAM_REPO_SHA", "contexts", "contexts.lps",
        "contexts.lps.repository", "contexts.lps.commit", "contexts.lps.paths", "contexts.lps.tree_sha256",
        "contexts.rocq-opam-released", "contexts.rocq-opam-released.base",
        "contexts.rocq-opam-released.base.repository", "contexts.rocq-opam-released.base.commit",
        "contexts.rocq-opam-released.base.path", "contexts.rocq-opam-released.derived",
        "contexts.rocq-opam-released.derived.path", "contexts.rocq-opam-released.derived.from",
        "contexts.rocq-opam-released.derived.from.repository", "contexts.rocq-opam-released.derived.from.commit",
        "contexts.rocq-opam-released.derived.from.path", "contexts.rocq-opam-released.derived.url",
        "contexts.rocq-opam-released.derived.checksum", "contexts.rocq-opam-released.derived.sha256",
        "contexts.rocq-opam-released.tree_sha256", "labels", "labels.oss-fuzz-theorems.rocq.repository",
        "labels.oss-fuzz-theorems.rocq.tag", "labels.oss-fuzz-theorems.rocq.commit")},
    **{"semantics." + f: _SAME_REQUIRED for f in ("name", "version", "repository", "commit")},
    "semantics.published": _SAME_OPTIONAL,
    **{"library." + f: _SAME_REQUIRED for f in ("repository", "licence")},
    **{"library." + f: _SAME_OPTIONAL for f in ("commit", "archive_sha256", "version")},
    **{"deviation." + f: _SAME_REQUIRED for f in ("library_commit", "tls_backend", "enable_debug", "unittests",
                                                  "sanitizer", "architecture")},
    "deviation.harness_origin": _DRIVER,       # what the harness source is
    "build.file": _SAME_REQUIRED,              # <harness>.<build> for a fuzz target, any name for a whole program
    **{"build." + f: _SAME_OPTIONAL for f in ("bytes", "sha256", "segments", "withheld", "uninstrumented")},
    **{"uninstrumented." + f: _SAME_REQUIRED for f in ("name", "kind")},
    **{"uninstrumented." + f: _SAME_OPTIONAL for f in ("sha256", "source")},
    **{"statement." + f: _SAME_REQUIRED for f in ("kind", "builds", "status")},
    **{"statement." + f: _SAME_OPTIONAL for f in ("classifier", "originals", "shape", "env", "reading", "exits",
                                                  "budgets", "abort", "machine", "twin", "basis", "reason", "witness",
                                                  "gap", "withheld", "revision")},
    # until-stopped only: rules._until_stopped refuses the kind on a fuzz target, with the reason
    **{"statement." + f: _SAME_OPTIONAL for f in shapes.UNTIL_STOPPED_FIELDS},
    # an instance is an input the driver reads, and binds_checks is about the checks
    "statement.instance": (OPTIONAL, REFUSED), "statement.binds_checks": (OPTIONAL, REFUSED),
    **{"witness." + f: _SAME_REQUIRED for f in ("build", "outcome", "runner", "input.bytes", "input.sha256",
                                                "refused.call", "refused.position", "refused.bytes")},
    **{"witness." + f: _SAME_OPTIONAL for f in ("input_hex", "input", "refused", "exit", "after")},
    "check.exit_reaches_guard": (OPTIONAL, REFUSED),   # R1 names it; a whole program has no checks at all
}
# the origin of every whole program: OSS Verify's port builds it
WHOLE_PROGRAM_ORIGIN = "oss-verify"


def harness_fields(data, name):
    """The problems of harness.yaml data, which the schema took, of the harness named name (its folder), against
    WHOLE_PROGRAM_FIELDS, in the schema's form (`harness.<path>: ...`): for a whole program (is_whole_program) a field
    the table refuses, and one it requires that is missing; for a fuzz target the same.  Then the rules that go with
    the mark: a whole program's origin is oss-verify and it has one build, plain, whose uninstrumented code holds no
    fuzz driver.  load and load_unit run it after the schema (_problems), so that a harness.yaml these refuse is not
    loaded, as one the schema refuses: every reader of a fuzz target's facts reads entry, source, modifications, checks
    and statements as they always were.  A fuzz target's build file is <harness>.<build> (build_file_problems):
    rules._harness says so of one that loads, and this of one that these problems keep from loading (a whole program's
    file is any name, so a harness whose mark is taken away is told of its file too)."""
    whole = is_whole_program(data)
    defs = schema.load_schema("harness")["defs"]
    out = []
    _fields(defs, {"type": "ref", "name": "harness"}, data, "harness", "", whole, out)
    if whole:
        if data["origin"] != WHOLE_PROGRAM_ORIGIN:
            out.append("harness.origin: OSS Verify builds every whole program, so its origin is %s, not %s"
                       % (WHOLE_PROGRAM_ORIGIN, data["origin"]))
        if "plain" not in data["builds"]:
            out.append("harness.builds: a whole program has one build, plain, and this one has none")
        for b, rec in data["builds"].items():
            if b != "plain":
                out.append("harness.builds.%s: a whole program has one build, plain" % b)
            for i, u in enumerate(rec.get("uninstrumented") or []):
                if u["kind"] == "driver":
                    out.append("harness.builds.%s.uninstrumented[%d].kind: a whole program has no fuzz driver, so "
                               "it links none" % (b, i))
    elif out:
        out += build_file_problems(name, data["builds"])
    return out


def build_file_problems(name, builds):
    """The problems of the build files of the fuzz target named name, whose builds are builds (harness.yaml's): each
    build's file is <harness>.<build> (names.build_file)."""
    return ["builds.%s.file must be %s" % (b, names.build_file(name, b)) for b, rec in builds.items()
            if rec["file"] != names.build_file(name, b)]


def _fields(defs, spec, value, path, prefix, whole, out):
    """harness_fields' walk of value, at path, along spec of the harness schema: prefix is the table's name of the
    definition or inline object the fields of spec belong to."""
    t = spec["type"]
    if t == "ref":
        name = spec["name"]
        return _fields(defs, defs[name], value, path, "" if name == "harness" else name + ".", whole, out)
    if t == "map":
        for k, v in value.items():
            _fields(defs, spec["values"], v, "%s.%s" % (path, k), prefix, whole, out)
    elif t == "list":
        for i, item in enumerate(value):
            _fields(defs, spec["items"], item, "%s[%d]" % (path, i), prefix, whole, out)
    elif t == "object":
        for field, sub in spec["fields"].items():
            dispositions = WHOLE_PROGRAM_FIELDS[prefix + field]
            disposition = dispositions[1 if whole else 0]
            at = "%s.%s" % (path, field)
            if field not in value:
                if disposition == REQUIRED and sub.get("optional"):
                    out.append("%s: missing key %r" % (path, field))
            elif disposition == REFUSED and whole:
                out.append("%s: a whole program (whole_program: true) has no fuzz driver, so it takes no %s"
                           % (at, field))
            elif dispositions[1] != REFUSED:
                # below a field a whole program refuses, the table names nothing: of a fuzz target the schema alone
                # holds it
                _fields(defs, sub, value[field], at, prefix + field + ".", whole, out)
    # a union of the harness schema holds no object: nothing below it is in the table


def _problems(kind, data, name):
    """The problems of the data of a facts file of this kind: its schema's, then for a harness.yaml of the harness
    name those of harness_fields, which hold each field to what a fuzz target or a whole program does with it."""
    problems = schema.validate(kind, data)
    if kind == "harness" and not problems:
        problems = harness_fields(data, name)
    return problems


def _yaml(tree, rel, kind, parsed=None):
    data, problems = parsed if parsed is not None else _parse((tree.root, rel, kind))
    for p in problems:
        tree.err(rel, p)
    return data


def cpus():
    """The CPUs this process may run on: its affinity set where the OS has one (Linux; `taskset` narrows it), else
    every CPU. The default number of workers of a pool."""
    return len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1


# Below this many facts files they are parsed in this process: a pool costs more than it saves.
POOL_MIN_FILES = 256


def _parse_all(items, jobs=None):
    """[_parse(item) for item in items], over a process pool when there are many."""
    jobs = jobs or cpus()
    if jobs == 1 or len(items) < POOL_MIN_FILES:
        return [_parse(i) for i in items]
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(_parse, items, chunksize=max(1, len(items) // (jobs * 8))))


def load(root, record=False, jobs=None):
    """The facts at root.  record: for `oft check --parts findings --record`, which runs a finding whose runs are not
    recorded yet, so a finding may have none.  jobs: processes that parse the facts files (default: every CPU this
    process may run on, when there are POOL_MIN_FILES or more)."""
    tree = Tree(root)
    tree.record = record
    pdir = tree.path("projects")
    found = []   # (project, its harnesses with a harness.yaml), or (project, None) when it has no project.yaml
    for name in sorted(os.listdir(pdir)) if os.path.isdir(pdir) else []:
        if not os.path.isdir(os.path.join(pdir, name)):
            continue
        if not os.path.isfile(os.path.join(pdir, name, "project.yaml")):
            found.append((name, None))
            continue
        found.append((name, [h for h in sorted(os.listdir(os.path.join(pdir, name)))
                             if h != "bin" and os.path.isfile(os.path.join(pdir, name, h, "harness.yaml"))]))
    items = [("release.yaml", "release")] if os.path.isfile(tree.path("release.yaml")) else []
    for name, hs in found:
        if hs is not None:
            items.append((os.path.join("projects", name, "project.yaml"), "project"))
            items += [(os.path.join("projects", name, h, "harness.yaml"), "harness") for h in hs]
    units = _scan_units(tree)
    records = _record_paths(tree, units)
    items += [(rel, "record") for rel in records]
    parsed = dict(zip((rel for rel, _ in items), _parse_all([(tree.root, rel, kind) for rel, kind in items], jobs)))
    # assembled in the order the files were always read, so the errors and the objects are those of a serial load
    if "release.yaml" in parsed:
        tree.release = _yaml(tree, "release.yaml", "release", parsed["release.yaml"])
    else:
        tree.err("release.yaml", "missing")
    for name, hs in found:
        if hs is None:
            tree.err(os.path.join("projects", name), "a project directory without project.yaml")
            continue
        rel = os.path.join("projects", name, "project.yaml")
        data = _yaml(tree, rel, "project", parsed[rel])
        if data is None:
            continue
        notes = tree.path("notes", name + ".md")
        proj = Project(tree, name, data, read(notes).strip() if os.path.isfile(notes) else None)
        tree.projects[name] = proj
        for key in ((data.get("budgets") or {}).get("agrees") or {}):
            try:                    # once here; the statements the pair reaches skip it (shapes.PairError)
                shapes.project_pair(data, key)
            except shapes.ShapeError as e:
                tree.err(rel, str(e))
        project_model = True
        try:                        # once here; its statements get no fingerprint (_derive)
            proj.own_model()
        except unitmodel.UnitModelError as e:
            tree.err(e.where, e.why)
            project_model = False
        for h in hs:
            hrel = os.path.join("projects", name, h, "harness.yaml")
            hdata = _yaml(tree, hrel, "harness", parsed[hrel])
            if hdata is None:
                continue
            har = Harness(proj, h, hdata)
            proj.harnesses[h] = har
            for sname, sdata in (hdata.get("statements") or {}).items():
                if isinstance(sdata, dict):
                    har.statements[sname] = Statement(har, sname, sdata)
            if project_model:
                try:                # once here, as the project's above; its statements get no fingerprint (_derive)
                    har.own_model()
                except unitmodel.UnitModelError as e:
                    tree.err(e.where, e.why)
    _load_contrib(tree, units)
    for rel in records:
        key = tuple(layout.unit_of(rel).split("/"))
        data, problems = parsed[rel]
        if problems is None:
            # it cites no recipe: a port-built project's record need not, and every other one must
            proj = tree.projects.get(key[0])
            no_recipe = proj is not None and port(proj)
            problems = [] if no_recipe else schema.validate_def("release", "recipe", None, "recipe.asset")
        rec = _yaml(tree, rel, "record", (data, problems))
        if rec is not None:
            tree.record_proofs[key] = rec
            if rec["asset"] is not None:
                tree.records[key] = rec["asset"]
    if os.path.isfile(tree.path("approvals.yaml")):
        tree.approvals = _yaml(tree, "approvals.yaml", "approvals")
    _load_findings(tree, units)
    _derive(tree)
    return tree


# The version of the file in which `oft check --facts-to` writes one unit's facts and `--facts-from` reads them
# (unit_facts, load_unit).  Raised when what the file holds changes.  2: the release's names (OSSV-162).  3: the
# release's model and checker, which say whether the unit is at another model (Harness.at_another_model, OSSV-769).
UNIT_FACTS_VERSION = 3
# The groups of a unit's files that its facts come from, beside project.yaml and harness.yaml (which every part reads),
# and the parts of `oft check` that read each: the unit's proofs folder the statements, the proofs and the top lemmas
# (one part of a key, keys.py's build), its counterexamples folder the counterexamples, and its findings folder with its
# project's unpatched.yaml the findings.  Each in the layout the unit is in (layout.py).
UNIT_GROUPS = {"proofs": ("statements", "proofs", "lemmas"), "counterexamples": ("counterexamples",),
               "findings": ("findings",)}


class UnitFactsError(ValueError):
    """A unit's facts that load_unit cannot use for the tree at hand."""


def _unit_dirs(tree, p, h):
    """{group of UNIT_GROUPS: the directories of unit p/h that load reads as its proofs, counterexamples or findings
    (_walk_units)}, in the layout tree.unit_layout gives the unit: each directory of its proofs folder but lib/ and
    provenance/, of its counterexamples folder and of its findings folder."""
    lay = tree.unit_layout("%s/%s" % (p, h))
    out = {}
    for group in UNIT_GROUPS:
        folder = _KIND_DIR[group](p, h, lay)
        d = tree.path(folder)
        out[group] = [os.path.join(folder, s) for s in (sorted(os.listdir(d)) if os.path.isdir(d) else [])
                      if os.path.isdir(os.path.join(d, s)) and not (group == "proofs" and s in PROOF_HARNESS_DIRS)]
    return out


def _release_model(release):
    """What a unit's facts hold of release.yaml's data release beside its names, in release.yaml's form: its model
    (unitmodel.MODEL_FIELDS of its semantics) and its checker, {"semantics": {...}, "images": {"checker": ...}}, which
    say whether a unit is at another model (Harness.at_another_model).  unitmodel.UnitModelError, naming
    release.yaml, for data that names no model and checker."""
    m = unitmodel.resolve(release)
    return {"semantics": m.model(), "images": {"checker": m.checker}}


def unit_facts(tree, h):
    """What `oft check` reads of the facts of harness h, of a tree loaded whole that the rules passed, as data for
    yamlio: its project's data and its own, each statement's data with its proof and its counterexample (one that
    another statement's run gives too), the unit's findings and its project's unpatched.yaml, and the release's names
    (Tree.namespace, Tree.opam_stem), which name the unit's theories and packages, and its model and checker
    (_release_model), which say whether the unit is at another model.  With them, for each group of the unit's files
    (UNIT_GROUPS, and "unit" for project.yaml and harness.yaml), the SHA-256 of each file these came from and the list
    of the unit's directories (_unit_dirs), which load_unit compares.  A unit with a list of top lemmas
    (Harness.top_lemmas_path) has the list among its proofs' files and the names that read of it (lemmas.parse), in
    list order, as top_lemmas (the unit driver sizes its job by them; a line the parse refuses is the lemmas part's to
    refuse, check.check_lemmas); the facts of any other unit hold neither.  Nothing of another unit and nothing else of
    the whole tree: those only decide whether the rules pass, and they did."""
    proj = h.project
    unit = "%s/%s" % (proj.name, h.name)
    sources = {"unit": [os.path.join(proj.dir, "project.yaml"), os.path.join(h.dir, "harness.yaml")],
               "proofs": [], "counterexamples": [], "findings": []}
    statements = []
    for st in h.statements.values():
        pd, cx = st.proof, st.counterexample
        statements.append({"name": st.name, "data": st.data,
                           "proof": None if pd is None else {"path": pd.path, "data": pd.data, "refutes": pd.refutes},
                           "counterexample": None if cx is None else {"path": cx.path, "data": cx.data}})
        sources["proofs"] += [os.path.join(pd.path, "proof.yaml")] if pd else []
        sources["counterexamples"] += [os.path.join(cx.path, "expect.yaml")] if cx else []
    findings = sorted((f for f in tree.findings.values() if f.unit == unit), key=lambda f: f.path)
    sources["findings"] += [os.path.join(f.path, "finding.yaml") for f in findings]
    unpatched = tree.unpatched.get(proj.name)
    if unpatched is not None:
        sources["findings"].append(tree.unpatched_paths.get(proj.name)
                                   or layout.unpatched_path(proj.name, tree.unit_layout(unit)))
    listed = h.top_lemmas_path()
    sources["proofs"] += [listed] if listed else []
    out = {"version": UNIT_FACTS_VERSION, "unit": unit,
           "names": {"namespace": tree.namespace, "opam_stem": tree.opam_stem},
           "release": _release_model(tree.release),
           "project": {"name": proj.name, "data": proj.data},
           "harness": {"name": h.name, "data": h.data},
           "statements": statements,
           "findings": [{"path": f.path, "data": f.data} for f in findings],
           "unpatched": unpatched,
           "sha256": {g: {rel: sha256_file(tree.path(rel)) for rel in sorted(set(rels))}
                      for g, rels in sources.items()},
           "dirs": _unit_dirs(tree, proj.name, h.name)}
    if listed:
        out["top_lemmas"] = [name for _n, name in lemmas.parse(read_bytes(tree.path(listed)))[0]]
    return out


def _valid(kind, value, where, name=None):
    """value, the data of a file of this kind (schema.py; of the harness name, for a harness.yaml), or
    UnitFactsError."""
    problems = _problems(kind, value, name)
    if problems:
        raise UnitFactsError("%s does not have the form of %s facts: %s" % (where, kind, "; ".join(problems)))
    return value


def load_unit(root, data, unit, parts):
    """The Harness of unit (<project>/<harness>) from data, what unit_facts wrote, in a Tree at root that holds this
    unit alone, for a check of parts (statements, proofs, counterexamples, findings).  Reads no fact from root.  It
    compares the unit's files at root with the ones the facts came from, project.yaml and harness.yaml and each group
    of UNIT_GROUPS that parts read: the SHA-256 of each file the facts were read from, and the list of the unit's
    directories, so that no proof, counterexample or finding the facts do not have passes unexamined.  The unit's
    layout is root's (layout.of_tree: a view holds this unit's files alone), and the release's names, model and
    checker are the facts' (Tree.release holds them alone, so Harness.at_another_model answers in the view as in the
    whole tree).  Raises UnitFactsError when data is of another version (one of version 2 holds no model or checker of
    the release) or of another unit, when its data does not have the form of the facts (schema.py, and _release_model
    for the release's), when harness.yaml's rocq is not the name the facts' namespace gives the unit, or when one of
    those files or lists differs at root.

    It compares nothing else.  The rules read more, in the unit (source/, Distribution.v, the build record under
    provenance/) and in the rest of the tree (theories/Shapes.v, which every fingerprint hashes), so it cannot show
    that the facts and the view come from one tree.  So the facts must be written from the checkout the view is
    made from, and must be read-only to the check."""
    version = data.get("version") if isinstance(data, dict) else None
    if version != UNIT_FACTS_VERSION:
        raise UnitFactsError("format version %s, not %d (write it again with this oft's --facts-to)"
                             % (version, UNIT_FACTS_VERSION))
    if data["unit"] != unit:
        raise UnitFactsError("the facts of %s, not of %s" % (data["unit"], unit))
    p, _, hn = unit.partition("/")
    tree = Tree(root)
    tree.record = False
    tree.unit_layouts[unit] = layout.of_tree(root)
    # its proof library, as load keeps it (Tree.proof_libs), which the check builds and its proofs load
    lib = layout.proof_lib_dir(p, hn, tree.unit_layouts[unit])
    if os.path.isdir(tree.path(lib)):
        tree.proof_libs[unit] = lib
    groups = ["unit"] + [g for g, readers in UNIT_GROUPS.items() if set(readers) & set(parts)]
    dirs = _unit_dirs(tree, p, hn)
    for g in groups:
        for rel, digest in data["sha256"][g].items():
            if not os.path.isfile(tree.path(rel)):
                raise UnitFactsError("%s, which the facts were written from, is missing at %s (write them again with "
                                     "--facts-to, from the checkout the view is made from)" % (rel, tree.root))
            if sha256_file(tree.path(rel)) != digest:
                raise UnitFactsError("%s differs from the file the facts were written from (write them again with "
                                     "--facts-to, from the checkout the view is made from)" % rel)
        if g in dirs and set(dirs[g]) != set(data["dirs"][g]):
            extra, gone = sorted(set(dirs[g]) - set(data["dirs"][g])), sorted(set(data["dirs"][g]) - set(dirs[g]))
            raise UnitFactsError("the unit's %s directories at %s differ from those the facts were written from: %s "
                                 "(write them again with --facts-to, from the checkout the view is made from)"
                                 % (g, tree.root, "; ".join((["here only: " + ", ".join(extra)] if extra else []) +
                                                            (["there only: " + ", ".join(gone)] if gone else []))))
    proj = Project(tree, data["project"]["name"], _valid("project", data["project"]["data"], "project"))
    tree.projects[proj.name] = proj
    h = Harness(proj, data["harness"]["name"], _valid("harness", data["harness"]["data"], "harness",
                                                      data["harness"]["name"]))
    proj.harnesses[h.name] = h
    release_names = data["names"]
    if not (isinstance(release_names, dict) and set(release_names) == {"namespace", "opam_stem"}
            and all(isinstance(v, str) and v for v in release_names.values())):
        raise UnitFactsError("names: not a namespace and an opam stem (write them again with this oft's --facts-to)")
    release = data["release"]
    try:
        whole = _release_model(release) == release   # its model and checker, and nothing else
    except unitmodel.UnitModelError:
        whole = False
    if not whole:
        raise UnitFactsError("release: not release.yaml's model (semantics: %s) and checker (images: checker) "
                             "(write them again with this oft's --facts-to)" % ", ".join(unitmodel.MODEL_FIELDS))
    tree.release = dict(release_names, **release)
    if h.data["rocq"] != names.rocq_harness(tree.namespace, p, hn):
        raise UnitFactsError("harness.yaml's rocq %s is not %s, the name the namespace %s gives %s"
                             % (h.data["rocq"], names.rocq_harness(tree.namespace, p, hn), tree.namespace, unit))
    for s in data["statements"]:
        if s["data"] != (h.data.get("statements") or {}).get(s["name"]):
            raise UnitFactsError("statement %s: its data is not the one of harness.yaml" % s["name"])
        st = Statement(h, s["name"], s["data"])
        if s["proof"] is not None:
            if not isinstance(s["proof"]["refutes"], bool):
                raise UnitFactsError("statement %s: refutes is not true or false" % st.name)
            st.proof = ProofDir(s["proof"]["path"], _valid("proof", s["proof"]["data"], s["proof"]["path"]),
                                s["proof"]["refutes"])
        if s["counterexample"] is not None:
            cx = s["counterexample"]
            st.counterexample = CounterexampleDir(cx["path"], _valid("counterexample", cx["data"], cx["path"]))
        h.statements[st.name] = st
    for f in data["findings"]:
        fd = FindingDir(f["path"], _valid("finding", f["data"], f["path"]))
        tree.findings["%s/%s/%s" % (fd.project, fd.harness, fd.slug)] = fd
    if data["unpatched"] is not None:
        tree.unpatched[proj.name] = _valid("unpatched", data["unpatched"], "unpatched")
        tree.unpatched_paths[proj.name] = layout.unpatched_path(proj.name, tree.unit_layout(unit))
    listed = h.top_lemmas_path()
    if listed and "top_lemmas" not in data and "proofs" in groups:
        # a list the facts were written without: the sha256 check above holds each file the facts name
        raise UnitFactsError("%s is not among the files the facts were written from (write them again with "
                             "--facts-to, from the checkout the view is made from)" % listed)
    return h


# Directories beside the statement directories of a fuzz target's proofs folder: its proof library and its build record.
PROOF_HARNESS_DIRS = ("lib", "provenance")
# The folder of each kind of a fuzz target's change, in a given layout.
_KIND_DIR = {"proofs": layout.proofs_dir, "counterexamples": layout.counterexamples_dir,
             "findings": layout.findings_dir}


def _entries(tree, rel):
    """The sorted names in the folder rel, or [] when it is not a folder."""
    p = tree.path(rel)
    return sorted(os.listdir(p)) if os.path.isdir(p) else []


def _scan_units(tree):
    """{(project, harness): (layout, {kind})} of every fuzz target with a proofs, counterexamples or findings folder
    (each kind one of layout.CHANGE_NAMES), and the layout they are in.  An empty folder does not count, nor does a
    per-project proofs or counterexamples folder that holds only its generated dune file.  A fuzz target with such
    folders in both layouts is an error and is left out: none of its proofs, counterexamples, findings or build record
    is loaded."""
    kinds = {}   # (project, harness) -> {kind: {layout}}
    for kind in layout.CHANGE_NAMES:
        for p in _entries(tree, kind):
            if "%s/%s" % (kind, p) in layout.NO_PLACE:
                continue   # proofs/lib/, proofs/lib-lean/: no fuzz target's
            for h in _entries(tree, os.path.join(kind, p)):
                if h in layout.NOT_A_HARNESS:
                    # no fuzz target's (lint refuses their files); findings/<p>/bin/ is what `oft fetch --findings`
                    # unpacked before the per-project layout
                    continue
                if _entries(tree, os.path.join(kind, p, h)):
                    kinds.setdefault((p, h), {}).setdefault(kind, set()).add(layout.OLD)
    for p in _entries(tree, "projects"):
        for h in [h for h in _entries(tree, os.path.join("projects", p)) if h not in layout.NOT_A_HARNESS]:
            for kind in layout.CHANGE_NAMES:
                held = _entries(tree, os.path.join("projects", p, h, kind))
                if [e for e in held if kind == "findings" or e != "dune"]:
                    kinds.setdefault((p, h), {}).setdefault(kind, set()).add(layout.NEW)
    units = {}
    for (p, h), by_kind in sorted(kinds.items()):
        unit = "%s/%s" % (p, h)
        layouts = set().union(*by_kind.values())
        if len(layouts) > 1:
            old = next(_KIND_DIR[k](p, h, layout.OLD) for k in layout.CHANGE_NAMES if layout.OLD in by_kind.get(k, ()))
            new = next(_KIND_DIR[k](p, h, layout.NEW) for k in layout.CHANGE_NAMES if layout.NEW in by_kind.get(k, ()))
            tree.err(new, "%s is in both layouts (%s and %s): run ./oft port-layout" % (unit, old, new))
            continue
        (lay,) = layouts
        units[(p, h)] = (lay, set(by_kind))
        tree.unit_layouts[unit] = lay
        tree.unit_kinds[unit] = set(by_kind)
    return units


def _walk_units(tree, units, kind):
    """(project, harness, name, rel) of every directory in each fuzz target's `kind` folder, in the layout it is in:
    its statement proofs (not its proof library or build record), counterexamples or findings."""
    for (p, h), (lay, kinds) in sorted(units.items()):
        if kind not in kinds:
            continue
        base = _KIND_DIR[kind](p, h, lay)
        for s in _entries(tree, base):
            if kind == "proofs" and s in PROOF_HARNESS_DIRS:
                continue
            if os.path.isdir(tree.path(base, s)):
                yield p, h, s, os.path.join(base, s)


def _load_contrib(tree, units):
    for p, h, s, rel in _walk_units(tree, units, "proofs"):
        y = os.path.join(rel, "proof.yaml")
        if not os.path.isfile(tree.path(y)):
            tree.err(rel, "a proof directory without proof.yaml")
            continue
        data = _yaml(tree, y, "proof")
        if data is None:
            continue
        sid = names.statement_id(p, h, s)
        if ("proves" in data) == ("refutes" in data):
            tree.err(y, "exactly one of proves and refutes")
            continue
        refutes = "refutes" in data
        if data.get("refutes", data.get("proves")) != sid:
            tree.err(y, "names %r but lives under %s" % (data.get("refutes", data.get("proves")), sid))
        main = "Refutation.v" if refutes else "Proof.v"
        if not os.path.isfile(tree.path(rel, main)):
            tree.err(rel, "missing %s" % main)
        tree.proofs[sid] = ProofDir(rel, data, refutes)
    for p, h, s, rel in _walk_units(tree, units, "counterexamples"):
        y = os.path.join(rel, "expect.yaml")
        if not os.path.isfile(tree.path(y)):
            tree.err(rel, "a counterexample directory without expect.yaml")
            continue
        data = _yaml(tree, y, "counterexample")
        if data is None:
            continue
        sid = names.statement_id(p, h, s)
        if data.get("statement") != sid:
            tree.err(y, "names %r but lives under %s" % (data.get("statement"), sid))
        for f in ("input.bin", "control.bin"):
            if not os.path.isfile(tree.path(rel, f)):
                tree.err(rel, "missing " + f)
        tree.counterexamples[sid] = CounterexampleDir(rel, data)
    for (p, h), (lay, kinds) in sorted(units.items()):
        lib = layout.proof_lib_dir(p, h, lay)
        if "proofs" in kinds and os.path.isdir(tree.path(lib)):
            tree.proof_libs["%s/%s" % (p, h)] = lib


def _record_paths(tree, units):
    """The build record, PROVENANCE.yaml in provenance/ of its proofs folder, of every fuzz target that has one; each
    is also kept in tree.records_at."""
    out = []
    for (p, h), (lay, kinds) in sorted(units.items()):
        rel = layout.record_path(p, h, lay)
        if "proofs" in kinds and os.path.isfile(tree.path(rel)):
            tree.records_at[(p, h)] = rel
            out.append(rel)
    return out


def release_recipes(tree):
    """The recipes release.yaml lists: `recipes`, or, in the shape before it, its one `recipe` as a one-entry list."""
    r = tree.release or {}
    return r.get("recipes") or ([r["recipe"]] if "recipe" in r else [])


def bin_recipe(tree, proj):
    """The recipe a project's binary archive was built with: assets.bin.recipe, or, in the shape before it, where no
    archive names one, release.yaml's one `recipe`. None without a binary archive, when neither names one, or for a
    port-built project (build.oss_verify), whose binaries the OSS Verify port built and no recipe."""
    b = (proj.data.get("assets") or {}).get("bin")
    if b is None or port(proj):
        return None
    return b["recipe"] if "recipe" in b else (tree.release or {}).get("recipe")


FINDING_FILE_CAP = 64 << 10
FINDING_INPUT_CAP = 1 << 20
# An instance file (harness.yaml statements.<s>.instance) is an input the driver reads, and the driver refuses one of
# max_input_bytes or more (theories/Driver.v): lint and check read one of fewer bytes than this.
INSTANCE_MAX_BYTES = 64 << 20
# The size cap of a file of the tree: the first entry of CAPS whose pattern matches its whole path, else MAX_BYTES.
# The patterns are regular expressions, not paths.py's globs: the checker runs rules.check, which reads files within
# these caps, and it never reads paths.py (keys.NOT_THE_CHECKER).  Each is the glob it replaces, part for part: a
# glob's `*` is `[^/]*`, and its final `/**`, which matches no part as well, is `(?:/.*)?`, so a file named like a cap's
# directory has that cap (test_lint compares the two tables).
MAX_BYTES = 5 << 20
CAPS = [(re.compile(pattern, re.DOTALL), cap) for pattern, cap in (
    (r"index/[^/]*\.tsv", 64 << 20),
    (r"projects/[^/]*/[^/]*/source(?:/.*)?", 256 << 10),
    (r"counterexamples(?:/.*)?", 64 << 10),
    (r"projects/[^/]*/[^/]*/counterexamples(?:/.*)?", 64 << 10),
    (r"findings/[^/]*/[^/]*/[^/]*/(?:input|control)\.bin", FINDING_INPUT_CAP),
    (r"projects/[^/]*/[^/]*/findings/[^/]*/(?:input|control)\.bin", FINDING_INPUT_CAP),
    (r"findings(?:/.*)?", FINDING_FILE_CAP),
    (r"projects/[^/]*/[^/]*/findings(?:/.*)?", FINDING_FILE_CAP),
    (r"projects/[^/]*/unpatched\.yaml", FINDING_FILE_CAP),
    (r"proofs/[^/]*/[^/]*/[^/]*/classifier(?:/.*)?", 1 << 20),
    (r"projects/[^/]*/[^/]*/proofs/[^/]*/classifier(?:/.*)?", 1 << 20),
    (r"projects/[^/]*/[^/]*/proofs/provenance/evidence/instances/[^/]*", INSTANCE_MAX_BYTES),
)]


def file_cap(rel):
    """The size cap of the file at rel."""
    return next((cap for pattern, cap in CAPS if pattern.fullmatch(rel)), MAX_BYTES)


class BoundedFileError(Exception):
    """A file that is not a regular file of at most its cap."""


def open_bounded(path, cap=FINDING_FILE_CAP):
    """A no-follow read descriptor for a regular file of at most cap bytes.
    lstat first gives a clear symlink error; fstat after O_NOFOLLOW closes the
    lstat-to-open race, and O_NONBLOCK keeps a FIFO swapped in by that race
    from blocking the open."""
    try:
        listed = os.lstat(path)
    except OSError as e:
        raise BoundedFileError(str(e))
    if stat.S_ISLNK(listed.st_mode):
        raise BoundedFileError("a symbolic link")
    if not stat.S_ISREG(listed.st_mode):
        raise BoundedFileError("not a regular file")
    if listed.st_size > cap:
        raise BoundedFileError("over the %d-byte cap" % cap)
    try:
        fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0))
    except OSError as e:
        raise BoundedFileError(str(e))
    opened = os.fstat(fd)
    if not stat.S_ISREG(opened.st_mode):
        os.close(fd)
        raise BoundedFileError("not a regular file")
    if opened.st_size > cap:
        os.close(fd)
        raise BoundedFileError("over the %d-byte cap" % cap)
    return fd


def read_bounded(path, cap=FINDING_FILE_CAP):
    """The whole regular file of at most cap bytes, never following a symlink.  It reads one byte past the size
    fstat gives, and on to cap + 1 bytes in all only for a file that grew after the open."""
    fd = open_bounded(path, cap)
    with os.fdopen(fd, "rb") as f:
        size = min(os.fstat(fd).st_size, cap)
        data = f.read(size + 1)
        if size < cap and len(data) > size:
            data += f.read(cap - size)
    if len(data) > cap:
        raise BoundedFileError("over the %d-byte cap" % cap)
    return data


def link_on_path(root, rel):
    """Whether a folder on the path of rel, a relative path inside the tree at root, is a symbolic link, which a read
    of rel would follow out of the tree; read_bounded refuses a link on the file itself.  model.link_on_path is the
    same rule, for the project-models action, which runs model.py from a checkout that holds no facts.py."""
    parts = rel.split("/")
    return any(os.path.islink(os.path.join(root, *parts[:n])) for n in range(1, len(parts)))


def read_tree_file(root, rel):
    """The bytes of the file at rel, a relative path inside the tree at root, read as a file of the tree and never one
    a link leads out of it: no symbolic link on any part of its path, on a folder before the file (link_on_path) as on
    the file itself, and a regular file of at most its cap (file_cap, read by read_bounded).  BoundedFileError for any
    other, naming why and holding none of its bytes.  load reads each facts file with it but those under a unit's
    proofs/ or counterexamples/ folder (_parse), and lint's _text and _facts_text read with it; lint's text rules read
    each file with lint.read_text, which calls read_bounded with no check of the folders on its path."""
    if link_on_path(root, rel):
        raise BoundedFileError("a symbolic link on its path")
    return read_bounded(os.path.join(root, rel), file_cap(rel))


def _finding_fd(tree, rel, cap=FINDING_FILE_CAP):
    """open_bounded, or None after recording the loader error."""
    try:
        return open_bounded(tree.path(rel), cap)
    except BoundedFileError as e:
        tree.err(rel, str(e))
        return None


def _finding_bytes(tree, rel):
    """read_bounded, or None after recording the loader error."""
    try:
        return read_bounded(tree.path(rel))
    except BoundedFileError as e:
        tree.err(rel, str(e))
        return None


def _finding_yaml(tree, rel, kind):
    """A schema-valid YAML finding file after the bounded no-follow preflight."""
    data = _finding_bytes(tree, rel)
    if data is None:
        return None
    try:
        text = data.decode()
        value = yamlio.load(text, where=tree.path(rel))
    except (UnicodeDecodeError, yamlio.YamlError) as e:
        tree.err(rel, str(e))
        return None
    problems = schema.validate(kind, value)
    for p in problems:
        tree.err(rel, p)
    return None if problems else value


# The longest driver header: its length word, a config of at most 0x7fff bytes, and the allocation mask.
DRIVER_HEADER_MAX = 2 + 0x7fff + 4
# The shortest: the length word and the allocation mask, with no config byte.
DRIVER_HEADER_MIN = 2 + 4


def driver_header_bytes(data):
    """The length of the driver header that begins data (theories/Driver.v): its length word, the config bytes the
    word asks for (its low 15 bits) and the allocation mask; None when data does not hold the length word."""
    if len(data) < 2:
        return None
    return DRIVER_HEADER_MIN + (int.from_bytes(data[:2], "little") & 0x7fff)


def driver_calls(data):
    """The driver calls a harness 1 to 4 times according to the bounded header
    that begins data, or None when that header is incomplete."""
    n = driver_header_bytes(data)
    if n is None or len(data) < n:
        return None
    return (data[2] & 3) + 1 if n > DRIVER_HEADER_MIN else 1


InstanceFile = collections.namedtuple("InstanceFile", "data bytes sha256")


def read_instance(path):
    """The InstanceFile (its bytes, their number and their SHA-256) of the instance file at path (harness.yaml
    statements.<s>.instance.file): a regular file of fewer than INSTANCE_MAX_BYTES bytes, read without following a
    symbolic link.  Lint and oft check both read an instance file with it.  Raises BoundedFileError."""
    data = read_bounded(path, INSTANCE_MAX_BYTES - 1)
    return InstanceFile(data, len(data), hashlib.sha256(data).hexdigest())


def _driver_calls(fd):
    """driver_calls of the file at fd, which came from _finding_fd, so its
    path is regular, small and opened without following a symlink."""
    with os.fdopen(fd, "rb") as f:
        return driver_calls(f.read(DRIVER_HEADER_MAX))


# The states in which a finding holds its project back: it is not public, not
# pruned and not a library defect.
HOLDING_STATES = ("open", "patched", "reported")


def holding(tree):
    """{project: [each finding of it that holds it back, in path order]}."""
    out = {}
    for f in sorted(tree.findings.values(), key=lambda f: f.path):
        if f.data["state"] in HOLDING_STATES:
            out.setdefault(f.project, []).append(f)
    return out


class Hold(collections.namedtuple("Hold", "held private statements harnesses", defaults=({},))):
    """What a public release leaves out (hold): held, the projects a finding holds back whole; private, those whose
    project.yaml says `release: private`; statements, {project: {"<harness>/<statement>"}} that open findings of an
    enrolled project hold back, for a project in neither; harnesses, {project: (each name of its private_harnesses,
    sorted, once)} for each project whose project.yaml lists a name there: the fuzz targets that no public repository
    may hold while the rest of the project publishes.  A project in held or private (whole) ships only as held.
    harnesses has a default, {}, so that a Hold made from the first three values alone (tools/publish/verify makes one
    so for its needles) holds no fuzz target."""
    __slots__ = ()

    @property
    def whole(self):
        return self.held | self.private

    @property
    def ids(self):
        """The id (<project>/<harness>/<statement>, the key of tree.proofs) of every statement held back: the one place
        statements' keys are read."""
        return frozenset("%s/%s" % (p, s) for p, sts in self.statements.items() for s in sts)

    @property
    def entries(self):
        """Each held fuzz target of harnesses as a held entry, <project>/<harness>: the one place harnesses' keys and
        names are read together."""
        return frozenset("%s/%s" % (p, h) for p, hs in self.harnesses.items() for h in hs)


def hold(tree):
    """The tree's Hold.  A project with a finding that is open, patched or reported is held whole, unless the finding
    hold of an enrolled project stays per statement (_held_statements); a private project is held whole either way, so
    its findings hold it whole too (it is in held when one holds it back).  The held fuzz targets are the names of
    each project's private_harnesses, whatever else holds the project."""
    private = {n for n, p in tree.projects.items() if p.data.get("release") == "private"}
    statements = {p: s for p, s in _held_statements(tree).items() if p not in private}
    harnesses = {n: tuple(sorted(set(p.data["private_harnesses"])))
                 for n, p in tree.projects.items() if p.data.get("private_harnesses")}
    return Hold(set(holding(tree)) - set(statements), private, statements, harnesses)


def written_here(tree, project, harness):
    """The statements a harness's build record says were written in this repository (proofs.written_here, read by
    load), as far as it is a list of names; the rules judge any other shape."""
    names = (tree.record_proofs.get((project, harness)) or {}).get("written_here")
    return [s for s in names if isinstance(s, str)] if isinstance(names, list) else []


def _held_statements(tree):
    """{project: {"<harness>/<statement>"}}: for an enrolled project (`enrolled: true`) whose findings that hold it back
    are all open, the statements they name and every agreement or halts statement of the harness their recorded input
    shows false (_recorded_false), with the bound, decidability and classifier statements of each held agreement's
    pair and each twin of a held statement (which go with it, rules.py).  Only those are held back: its binaries carry
    no patch yet.  Once one of the findings is
    patched or reported, its binaries carry the fix, so the whole project is held (hold); so it is when the
    hold would leave a harness with no statement, since the project's archive still holds that harness's binaries
    (oft fetch refuses a member the facts do not list) and a project with no build left cannot be available, or would
    leave a harness that publishes a build only withheld statements (rules.py refuses a published build no statement
    of Statements.v covers, unless every statement is withdrawn); when the project has a proof library
    (lib/ in a fuzz target's proofs folder, which ships unchecked); when a harness's build record names a held
    statement in its proofs.written_here (that record ships whole, so the name would stay in the release); and when a
    build it publishes is not the one its findings run on (the project's unpatched.yaml), since that build may carry
    a fix that a reader could compare with the source; and when it publishes a classifier or an original (harness.yaml
    classifiers, originals), since a classifier of a held pair rejects the finding's input whatever its statements
    say.  A held agreement holds the bound, decidability and classifier statements of its pair with it, and a held
    statement holds each twin of it, which goes with its first statement (rules._twin); a held counting twin holds its
    first statement too, which goes with it (rules._scripted), and that statement's other twins."""
    out = {}
    for p, fs in holding(tree).items():
        proj = tree.projects.get(p)
        if proj is None or not proj.data.get("enrolled") or any(f.data["state"] != "open" for f in fs):
            continue
        held = set()
        for f in fs:
            h = proj.harnesses.get(f.harness)
            if h is None:
                continue
            runs = f.data.get("input") or {}
            head = input_head(tree.path(f.path, "input.bin"))
            agreements = set(f.data["statements"])
            agreements |= {st.name for st in h.statements.values()
                           if st.kind in ("agreement", "halts") and _recorded_false(st, runs, head)}
            for name in agreements:
                held.add("%s/%s" % (f.harness, name))
                st = h.statements.get(name)
                if st is not None and st.kind == "agreement":
                    # a bound, a decidability or a classifier statement of the pair says where its builds agree
                    held.update("%s/%s" % (f.harness, s.name) for s in h.statements.values()
                                if s.kind in ("bound", "decidability") + shapes.CLASSIFIER_KINDS
                                and s.data["builds"] == st.data["builds"])
            # a twin goes with its first statement, the one its kind, builds and reading name without the twin
            # (rules._twin), so the cut must not keep it alone: each twin of a held statement is held with it
            held.update("%s/%s" % (f.harness, s.name) for s in h.statements.values()
                        if "twin" in s.data and s.kind in ("agreement", "halts")
                        and names.statement_name(s.kind, s.data["builds"], s.data.get("reading")) in agreements)
            # and the other way for a counting twin: its first, exits [0, 2, 3], leaves counting mode out and goes with
            # it (rules._scripted), and an input of the counting half can show the twin false and not its first
            # (in_half), so a held counting twin holds its first statement and that statement's other twins
            for s in list(h.statements.values()):
                if s.data.get("twin") != "counting" or "%s/%s" % (f.harness, s.name) not in held:
                    continue
                first = names.statement_name(s.kind, s.data["builds"], s.data.get("reading"))
                held.add("%s/%s" % (f.harness, first))
                held.update("%s/%s" % (f.harness, t.name) for t in h.statements.values()
                            if "twin" in t.data and t.kind == s.kind
                            and names.statement_name(t.kind, t.data["builds"], t.data.get("reading")) == first)
        if any(_emptied(n, h, held) for n, h in proj.harnesses.items()):
            continue
        # a fuzz target's proof library ships unchecked and may hold anything, a held statement's proof or the finding's
        # evidence among them: a project with one is held whole
        if any(lib.split("/")[0] == p for lib in tree.proof_libs):
            continue
        # every binary the project publishes must be the one its findings run on: a build with no pin, or another
        # pin, may carry the fix, which a reader could find by comparing it with the published source.  A withheld
        # build is not published, so it is not compared.
        pins = (tree.unpatched.get(p) or {}).get("harnesses") or {}
        if any((pins.get(n) or {}).get(b, {}).get("sha256") != rec.get("sha256")
               for n, h in proj.harnesses.items() for b, rec in h.builds()):
            continue
        # a published classifier or original is a binary the hold cannot cut by statement: a classifier of a held pair
        # rejects the finding's input whatever its statements say, and an original is a build without the patches, so
        # a reader could compare it with the published build.  A project that publishes one is held whole
        if any(h.classifier_builds() or h.original_builds() for h in proj.harnesses.values()):
            continue
        # a build record ships whole, so a held statement its proofs.written_here names would stay in the release
        # while the cut's facts no longer carry that statement (rules._written_here refuses that)
        if any("%s/%s" % (n, s) in held for n in proj.harnesses for s in written_here(tree, p, n)):
            continue
        out[p] = held
    return out


def _emptied(name, h, held):
    """Whether the hold (held: {"<harness>/<statement>"}) leaves harness h, named name, no statement, or, when it
    publishes a build, no statement Statements.v carries while one of those left is not withdrawn (rules.py's rule for
    a harness that publishes a build)."""
    rest = [s for s in h.statements.values() if "%s/%s" % (name, s.name) not in held]
    return not rest or (bool(h.builds()) and not any(s.rendered() for s in rest)
                        and {s.data.get("status") for s in rest} != {"withdrawn"})


def _recorded_false(st, runs, data=None):
    """Whether one input's recorded runs (build -> run), which may lack a build st names, show st false; data is the
    input file's bytes, or None when they cannot be read.  A death by a signal of any build st names does: it is false
    for a halts statement of that build, and for every agreement that names it, whatever the other build does
    (_refute_agreements).  Otherwise the runs decide (shows_false), when every build st names has a run.  A split
    halts statement (shapes.scripted) is false only on an input of its half (in_half); when the bytes are not known
    the runs alone decide, so that the hold keeps back a statement it cannot clear."""
    half = in_half(st.data, data)
    if half is False:
        return False
    ran = [runs[b] for b in st.data["builds"] if b in runs]
    return any("signal" in r for r in ran) or (len(ran) == len(st.data["builds"]) and _false_by_runs(st, runs))


def held_form(data):
    """The project.yaml a public release carries for a project it holds whole that OSS-Fuzz has: its name, homepage,
    language and oss_fuzz, and status held, reason held (the shape of a project held from this release)."""
    out = {k: data[k] for k in ("schema", "project", "homepage", "language", "oss_fuzz") if k in data}
    out.update(status="held", reason="held")
    return out


# A run's outcome, as `oft check --parts findings` compares it: two runs agree when all of these are equal.
RUN_FIELDS = ("exit", "signal", "stdout_sha256", "stderr_sha256")


def counting_requested(data):
    """Whether an input file whose bytes are `data` asks a scripted driver for counting mode, as the fuzz target's
    ScriptedShapes.v reads it (counting_requested) when the run's argument vector names that file: the file has at
    least 2 bytes and bit 7 of its second byte is set, which is bit 15 of the driver header's little-endian config
    word (driver_header_bytes reads its low 15 bits)."""
    return len(data) >= 2 and bool(data[1] & 0x80)


def in_half(fields, data):
    """Whether a run on the input file whose bytes are `data` is one the statement with these fields speaks about.
    A halts statement split at the counting bit (shapes.scripted) speaks about one half of the inputs only: its
    counting twin (exits: count) about those that ask for counting mode, [0, 2, 3] about the others; a run on an input
    of the other half neither shows it false nor shows it true.  None for a split statement when data is None (its
    bytes are not known); True for every other statement, which speaks about every input."""
    if not shapes.scripted(fields):
        return True
    if data is None:
        return None
    return counting_requested(data) == (fields.get("exits") == "count")


def half_problem(fields, data, what):
    """The sentence that says the input `what` (whose bytes are `data`) is about the other half of the split statement
    with these fields, or None when it is about this half, the bytes are not known, or the statement is not split."""
    if in_half(fields, data) is not False:
        return None
    if counting_requested(data):
        return ("%s asks for counting mode (bit 7 of its second byte is set), which this statement leaves out: a run "
                "on it is about the counting twin" % what)
    return ("%s does not ask for counting mode (it has fewer than 2 bytes, or bit 7 of its second byte is clear), and "
            "this counting twin speaks only about inputs that do: a run on it is about the twin's first, exits "
            "[0, 2, 3]" % what)


def input_head(path, n=2, cap=1 << 40):
    """The first n bytes of the regular file at path, read without following a symbolic link (open_bounded), or None
    when it cannot be read; a caller that judges a split statement needs only the counting bit (counting_requested).
    The loader reports a missing or unreadable input itself."""
    try:
        fd = open_bounded(path, cap)
    except (BoundedFileError, OSError):
        return None
    with os.fdopen(fd, "rb") as f:
        return f.read(n)


def _false_by_runs(st, runs):
    if st.kind == "agreement":
        a, b = (runs[x] for x in st.data["builds"])
        return "signal" in a or "signal" in b or any(a.get(k) != b.get(k) for k in RUN_FIELDS)
    r = runs[st.data["builds"][0]]
    codes = shapes.exit_codes(st.data.get("exits", "any"))
    return "signal" in r or (codes is not None and r["exit"] not in codes)


def shows_false(st, runs, data=None):
    """Whether the runs of one input (build -> run) show the statement false; data is the input file's bytes (a
    prefix of them is enough: in_half reads the counting bit).  An agreement is false when its two builds differ in
    exit, signal, stdout or stderr, or when either dies by a signal: it requires both runs to be error-free
    (_refute_agreements).  A halts statement is false when its build dies by a signal or exits with a status the
    statement does not allow; a split one (shapes.scripted) only when the input is of its half (in_half), so a run
    whose input bytes are not given shows it nothing."""
    if st.kind != "agreement" and in_half(st.data, data) is not True:
        return False
    return _false_by_runs(st, runs)


def cut(tree, shipped, held):
    """Turn loaded facts into the public release's, as oft release-tree's cut leaves them: without what held (the
    Hold oft release-tree computed, hold of the same checkout) holds back.  Returns the projects held whole that it
    keeps as a held page, sorted: the one place that decides a held page or a removal.

    A project held whole that OSS-Fuzz has keeps only its held form (no harnesses, notes, proofs or counterexamples);
    one OSS-Fuzz does not have is gone, since a held page for a project never released would tell the reader that a
    finding exists.  A held statement leaves its harness with its counterexample.  shipped: the statement ids whose
    proofs the release carries; every other proof goes, and a proof library with no proof left of its fuzz target goes
    with it.  Findings and approvals.yaml never ship, so the cut has neither, and each statement's status is derived
    again from what is left.

    A held fuzz target (held.harnesses, from the project's private_harnesses) goes whole from a project that publishes:
    its harness, its entry in the project's `harnesses`, its proofs and proof library, its build record and its
    counterexamples.  The field private_harnesses goes from every project.  The port repository of a project with a
    held fuzz target whose port is this repository's internal copy (schema.INTERNAL_PORT_REPOSITORY) becomes `none`
    (schema.NO_PORT_REPOSITORY), and the port's commit and path stay: no public file names the internal copy.  The
    loaded facts hold no port of a build record, so oft release-tree writes `none` into each build record that the
    release keeps, as it writes the other changes into the project.yaml files."""
    whole, ids, pages, gone = held.whole, held.ids, [], held.entries
    for n in sorted(whole):
        proj = tree.projects[n]
        if "oss_fuzz" in proj.data:
            proj.data, proj.harnesses, proj.notes = held_form(proj.data), {}, None
            pages.append(n)
        else:
            del tree.projects[n]
    for sid in sorted(ids):
        p, unit, name = sid.split("/")
        h = tree.projects[p].harnesses[unit]
        del h.statements[name]
        h.data = dict(h.data, statements={k: v for k, v in h.data["statements"].items() if k != name})
    for n, proj in sorted(tree.projects.items()):
        names = () if n in whole else held.harnesses.get(n, ())
        if "private_harnesses" not in proj.data and not names:
            continue
        data = {k: v for k, v in proj.data.items() if k != "private_harnesses"}
        if names and isinstance(data.get("harnesses"), list):
            data["harnesses"] = [e for e in data["harnesses"] if not (isinstance(e, dict) and e.get("name") in names)]
        own = port(proj)
        if names and own and own.get("repository") == schema.INTERNAL_PORT_REPOSITORY:
            data["build"] = dict(data["build"], oss_verify=dict(own, repository=schema.NO_PORT_REPOSITORY))
        proj.data = data
        proj.harnesses = {h: x for h, x in proj.harnesses.items() if h not in names}
    tree.proofs = {k: v for k, v in tree.proofs.items() if k in shipped and k.rsplit("/", 1)[0] not in gone}
    tree.proof_libs = {k: v for k, v in tree.proof_libs.items()
                       if k not in gone and any(s.startswith(k + "/") for s in shipped)}

    def ships_record(p, h):
        """Whether the build record of fuzz target p/h ships: it goes with its fuzz target's proof directory, so it
        ships only beside a proof the release carries."""
        return p not in whole and "%s/%s" % (p, h) not in gone and any(s.startswith("%s/%s/" % (p, h)) for s in shipped)
    tree.records = {k: v for k, v in tree.records.items() if ships_record(*k)}
    tree.record_proofs = {k: v for k, v in tree.record_proofs.items() if ships_record(*k)}
    tree.records_at = {k: v for k, v in tree.records_at.items() if ships_record(*k)}
    tree.counterexamples = {k: v for k, v in tree.counterexamples.items()
                            if k.split("/")[0] not in whole and k not in ids and k.rsplit("/", 1)[0] not in gone}
    tree.findings, tree.unpatched, tree.finding_series, tree.approvals = {}, {}, {}, None
    tree.unpatched_paths = {}
    # a fuzz target keeps a proofs folder while the cut keeps a proof, its library or its build record in it, and a
    # counterexamples folder while it keeps a counterexample; findings never ship, and a held fuzz target has none
    kept = {"proofs": ({s.rsplit("/", 1)[0] for s in tree.proofs} | set(tree.proof_libs)
                       | {"%s/%s" % k for k in tree.records_at}),
            "counterexamples": {s.rsplit("/", 1)[0] for s in tree.counterexamples}}
    tree.unit_kinds = {u: {k for k in kinds if u in kept.get(k, ())} for u, kinds in tree.unit_kinds.items()
                       if u not in gone}
    tree.unit_layouts = {u: lay for u, lay in tree.unit_layouts.items() if u not in gone}
    _derive(tree)
    return pages


def _load_findings(tree, units):
    """Each project's unpatched.yaml and each fuzz target's findings (its series and each <slug>/ of its findings
    folder), in either layout: the record, its files, and what it runs on.  A project whose unpatched.yaml is in both
    layouts is an error, and neither is loaded."""
    at = {}
    for top, lay in (("findings", layout.OLD), ("projects", layout.NEW)):
        for p in _entries(tree, top):
            if os.path.lexists(tree.path(layout.unpatched_path(p, lay))):
                at.setdefault(p, []).append(layout.unpatched_path(p, lay))
    for p in sorted(at):
        if len(at[p]) > 1:
            old, new = at[p]
            tree.err(new, "%s is in both layouts (%s and %s): run ./oft port-layout" % (p, old, new))
            continue
        (rel,) = at[p]
        tree.unpatched_paths[p] = rel
        data = _finding_yaml(tree, rel, "unpatched")
        if data is None:
            continue
        tree.unpatched[p] = data
        proj = tree.projects.get(p)
        if proj is None:
            tree.err(rel, "no project %s in this tree" % p)
            continue
        if data["asset"]["file"] != p + "-unpatched-bin.tar.zst":
            tree.err(rel, "asset.file must be %s-unpatched-bin.tar.zst" % p)
        if data["asset"]["release"] != "findings-" + p:
            tree.err(rel, "asset.release must be findings-%s, the release that holds %s's assets while a finding "
                          "holds it back" % (p, p))
        for h, builds in data["harnesses"].items():
            if h not in proj.harnesses:
                tree.err(rel, "harnesses.%s: %s has no harness %s in this tree" % (h, p, h))
            for b, rec in builds.items():
                if rec["file"] != names.build_file(h, b):
                    tree.err(rel, "harnesses.%s.%s.file must be %s" % (h, b, names.build_file(h, b)))
    for (p, h), (lay, kinds) in sorted(units.items()):
        series = layout.series_path(p, h, lay)
        if "findings" not in kinds or not os.path.lexists(tree.path(series)):
            continue
        raw = _finding_bytes(tree, series)
        if raw is None:
            continue
        try:
            tree.finding_series["%s/%s" % (p, h)] = raw.decode()
        except UnicodeDecodeError as e:
            tree.err(series, str(e))
    for p, h, s, rel in _walk_units(tree, units, "findings"):
        y = os.path.join(rel, "finding.yaml")
        if not os.path.lexists(tree.path(y)):
            tree.err(rel, "a finding directory without finding.yaml")
            continue
        data = _finding_yaml(tree, y, "finding")
        if data is None:
            continue
        f = FindingDir(rel, data)
        tree.findings["%s/%s/%s" % (p, h, s)] = f
        _finding_record(tree, f, y)
    _asset_names(tree)


def _finding_record(tree, f, y):
    """A finding names its harness's statements and runs every build they name, its files are present, and its
    project's unpatched.yaml pins those builds."""
    d, rel = f.data, f.path
    for name in ("input.bin", "control.bin"):
        finding_file = os.path.join(rel, name)
        if not os.path.lexists(tree.path(finding_file)):
            tree.err(rel, "missing " + name)
            continue
        fd = _finding_fd(tree, finding_file, FINDING_INPUT_CAP)
        if fd is None:
            continue
        calls = _driver_calls(fd)
        if calls is None:
            tree.err(y, "%s is shorter than its driver header" % name)
        elif calls != d["calls"]:
            tree.err(y, "calls is %d, but the driver header of %s gives %d" % (d["calls"], name, calls))
    state, patch = d["state"], d.get("patch")
    if state not in ("open", "not-a-defect") and not patch:
        tree.err(y, "a %s finding names its patch" % state)
    if patch:
        patch_file = os.path.join(rel, patch)
        if not os.path.lexists(tree.path(patch_file)):
            tree.err(y, "its patch %s is not in %s" % (patch, rel))
        else:
            fd = _finding_fd(tree, patch_file)
            if fd is not None:
                os.close(fd)
    if state in ("reported", "public") and "upstream" not in d:
        tree.err(y, "a %s finding names its report (upstream)" % state)
    if ("input" in d) != ("control" in d):
        tree.err(y, "input and control go together: the runs of one input and of its control")
    elif "input" not in d and not tree.record:
        tree.err(y, "no runs recorded: run `oft check %s --parts findings --record` and commit the input and control "
                    "it prints" % f.unit)
    proj = tree.projects.get(f.project)
    h = proj and proj.harnesses.get(f.harness)
    if h is None:
        tree.err(y, "%s has no harness %s in this tree" % (f.project, f.harness))
        return
    if len(set(d["statements"])) != len(d["statements"]):
        tree.err(y, "a statement is listed twice")
    builds = set()
    for sname in d["statements"]:
        st = h.statements.get(sname)
        if st is None:
            tree.err(y, "names statement %s, which %s does not have" % (sname, f.unit))
        elif st.kind not in ("agreement", "halts"):
            tree.err(y, "names %s, a %s statement: a run shows only an agreement or halts statement false"
                     % (sname, st.kind))
        else:
            builds.update(st.data["builds"])
            for which in ("input", "control"):
                for b in st.data["builds"]:
                    if which in d and b not in d[which]:
                        tree.err(y, "%s has no run of build %s, which %s names" % (which, b, sname))
    unpatched = tree.unpatched.get(f.project)
    if unpatched is None:
        where = tree.unpatched_paths.get(f.project) or layout.unpatched_path(f.project, tree.unit_layout(f.unit))
        tree.err(y, "%s is missing: it pins the binaries this finding runs on" % where)
        return
    for b in sorted(builds, key=schema.BUILDS.index):
        if b not in unpatched["harnesses"].get(f.harness, {}):
            tree.err(y, "%s has no %s build of %s" % (tree.unpatched_paths[f.project], b, f.harness))


def _asset_names(tree):
    """Every release asset the tree pins, in a project.yaml or an unpatched.yaml, has a file name of its own: CI's
    asset directory and `oft fetch --source` keep assets by file name alone."""
    pins = [(os.path.join(p.dir, "project.yaml"), a["file"]) for p in tree.projects.values()
            for a in (p.data.get("assets") or {}).values()]
    pins += [(tree.unpatched_paths[p], u["asset"]["file"]) for p, u in tree.unpatched.items()]
    seen = {}
    for where, name in pins:
        if name in seen:
            tree.err(where, "pins %s, which %s pins too: CI and `oft fetch --source` keep assets by file name"
                     % (name, seen[name]))
        seen.setdefault(name, where)


def _derive(tree):
    """Derived statuses and fingerprints."""
    for st in tree.statements():
        st.proof, st.counterexample, st.derived_counterexample, st.status = None, None, False, st.data.get("status")
    by_id = {s.id: s for s in tree.statements()}
    for sid, pd in tree.proofs.items():
        st = by_id.get(sid)
        if st is None:
            tree.err(pd.path, "no statement %s in this release" % sid)
            continue
        st.proof = pd
    for sid, cx in tree.counterexamples.items():
        st = by_id.get(sid)
        if st is None:
            tree.err(cx.path, "no statement %s in this release" % sid)
            continue
        st.counterexample = cx
    digests, memo = {}, {}   # memo: until_stopped_lines', across the tree's statements
    for f in THEORIES + (CLASSIFIER_THEORY,):
        digests[f] = code_sha256(tree.path(f), tree.namespace) if os.path.isfile(tree.path(f)) else None
    # A statement is stated in its unit's model: the one its harness.yaml names, else the one its project.yaml names
    # (Harness.own_model), else release.yaml's, read as it always was, so a unit at none of its own hashes the same
    # line as before.  A unit whose harness.yaml or project.yaml the resolver refuses has no version here, and its
    # statements no fingerprint (load said why).
    lps = ((tree.release or {}).get("semantics") or {}).get("version")
    versions = {}   # harness: the version of the model its statements are stated in
    for h in tree.harnesses():
        try:
            m = h.own_model()
        except unitmodel.UnitModelError:
            continue
        versions[h] = lps if m is None else m.semantics["version"]
    _refute_agreements(tree)
    for st in by_id.values():
        exported = st.data.get("status")
        if st.proof and st.counterexample:
            tree.err(st.id, "has both a proof and a counterexample: the model and the runner disagree")
        if st.proof or (st.counterexample and not st.derived_counterexample):
            if exported in ("withheld", "withdrawn", "model-gap"):
                tree.err(st.id, "a %s statement cannot carry a proof or a counterexample" % exported)
        if st.proof:
            st.status = "refuted" if st.proof.refutes else "proved"
        elif st.counterexample:
            st.status = "counterexample"
        if exported == "withheld":
            continue                # no fingerprint: it would let anyone test a guess at a withheld binary
        if st.harness not in versions:
            continue                # no fingerprint: no model it is stated in can be read; reported at load
        try:
            st.fingerprint = fingerprint(st, digests, versions[st.harness], memo)
        except shapes.PairError:
            pass                    # no fingerprint; reported once, against project.yaml, above
        except UnpinnedImage:
            pass                    # no fingerprint; rules._classifier_statement or rules._published_image reports it
        except (ValueError, KeyError, TypeError) as e:
            tree.err(st.id, "cannot be stated: %s" % e)


def _refute_agreements(tree):
    """A counterexample to a halts statement in which the build is killed by a
    signal (an abort, a fault, a trap) is an execution that reaches an error,
    with nothing refused.  Every agreement statement of the same harness that
    names that build forbids exactly that (both builds error-free on every
    input it covers), so the same run refutes it: its status is derived as a
    counterexample too, pointing at the same directory."""
    for h in tree.harnesses():
        deaths = [s.counterexample for s in sorted(h.statements.values(), key=lambda s: s.name)
                  if s.counterexample and not s.derived_counterexample
                  and "signal" in s.counterexample.data["observed"]]
        if not deaths:
            continue
        for st in sorted(h.statements.values(), key=lambda s: s.name):
            if st.kind != "agreement" or st.counterexample or st.data.get("status") in ("withheld", "withdrawn",
                                                                                     "model-gap"):
                continue
            for b in st.data["builds"]:
                cx = next((c for c in deaths if c.data["observed"]["build"] == b), None)
                if cx is not None:
                    st.counterexample, st.derived_counterexample = cx, True
                    break


class UnpinnedImage(Exception):
    """A classifier or an original that a classifier statement names and harness.yaml does not pin: it does not list
    it (rules._classifier_statement reports that), or lists it with no sha256 and no withheld, a published image with a
    field missing (rules._published_image reports that).  The statement has no fingerprint, and adds no finding of its
    own."""


def fingerprint(st, digests, lps, memo=None):
    """SHA-256 over what fixes the statement's meaning, and nothing else:
    no docstring, no image, .hex or .vo digest.  digests: the SHA-256 of the
    code of each of THEORIES.  lps: the version of the model the statement is
    stated in, its unit's own (its harness's, else its project's) or release.yaml's (_derive).  memo:
    until_stopped_lines' memo, which _derive keeps across the statements of one tree."""
    if digests["theories/Shapes.v"] is None or digests["theories/Images.v"] is None:
        raise KeyError("theories/Shapes.v and theories/Images.v")
    params, body = st.term()
    builds = st.harness.data["builds"]
    lines = [FINGERPRINT_TAG, st.id, "Definition %s%s : Prop := %s." % (st.name, params, body)]
    for b in sorted(set(st.data["builds"])):
        lines.append("build %s %s" % (b, builds[b]["sha256"]))
    classifier = st.kind in shapes.CLASSIFIER_KINDS
    if classifier:
        # the classifier, and the originals it compares with, are images the statement names besides its builds
        for what, b, role in shapes.classifier_images(st.data):
            rec = st.harness.image(what, b, role)
            if rec is None or ("sha256" not in rec and "withheld" not in rec):
                raise UnpinnedImage(what, b)
            if "sha256" not in rec:
                raise shapes.ShapeError("the %s of the %s build is withheld, so only a withheld statement names it"
                                        % (what, b))
            lines.append("%s %s %s" % (what, b, rec["sha256"]))
    lines += ["shapes %s" % digests["theories/Shapes.v"], "images %s" % digests["theories/Images.v"],
              "semantics %s" % lps]
    if classifier:
        if digests.get(CLASSIFIER_THEORY) is None:
            raise shapes.ShapeError("%s is missing, which a classifier statement's fingerprint reads"
                                    % CLASSIFIER_THEORY)
        lines.append("classifier-shapes %s" % digests[CLASSIFIER_THEORY])
    if shapes.scripted(st.data):
        code = rocq.code(claims.scripted_shapes_v(FINGERPRINT_NAMESPACE, st.harness.project.name, st.harness.name))
        lines.append("scripted-shapes %s" % hashlib.sha256(code.encode()).hexdigest())
    if st.takes_bound():
        dist = st.harness.distribution_body()
        if dist is None:
            raise KeyError("Distribution.v")
        lines.append("distribution %s" % hashlib.sha256(dist.encode()).hexdigest())
    if st.kind == shapes.UNTIL_STOPPED:
        lines += until_stopped_lines(st.harness, memo)
    return hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()


def until_stopped_lines(h, memo=None):
    """The lines an until-stopped statement of unit h adds to its fingerprint, and no other kind's does (OSSV-976's
    kind doc, section 3(i) item 5): `unit-shape <file> <SHA-256>` of the code of each shape file of h (shape/*.v,
    Harness.shape_files), and `model <file> <SHA-256>` of the code of each .v of the model's theories
    (dependencies.MODEL's folder), each by its path in its folder and in the fingerprint's namespace (code_sha256), so
    that an edit of either moves the fingerprint, as an edit of theories/Shapes.v moves every one.  ShapeError, naming
    the path, for a unit with no shape file or a tree with no model (a tree cut without dev/), never another
    fingerprint.  memo: a dict a caller keeps across the statements of one tree (_derive), in which the model's files
    and lines are kept once for the tree and each unit's shape lines once for the unit; each statement is still refused
    on its own."""
    memo = {} if memo is None else memo
    shape = h.shape_files()
    if not shape:
        raise shapes.ShapeError("%s/%s holds no shape file, which an until-stopped statement's fingerprint reads"
                                % (h.dir, SHAPE_DIR))
    model = dependencies.root(dependencies.MODEL)
    full = h.tree.path(model)
    if "model files" not in memo:
        memo["model files"] = sorted(os.path.relpath(os.path.join(dp, f), full).replace(os.sep, "/")
                                     for dp, _, fs in os.walk(full) for f in fs if f.endswith(".v"))
    if not memo["model files"]:
        raise shapes.ShapeError("%s is missing, which an until-stopped statement's fingerprint reads" % model)
    ns = h.tree.namespace
    if ("unit-shape", h) not in memo:
        memo["unit-shape", h] = ["unit-shape %s %s" % (rel[len(h.dir) + 1:], code_sha256(h.tree.path(rel), ns))
                                 for rel in shape]
    if "model lines" not in memo:
        memo["model lines"] = ["model %s %s" % (f, code_sha256(os.path.join(full, f), ns))
                               for f in memo["model files"]]
    return memo["unit-shape", h] + memo["model lines"]


# ---------------------------------------------------------------- licences

_SPDX_TOKEN = re.compile(r"\(|\)|[A-Za-z0-9.+-]+")
_GPL_ID = re.compile(r"(A|L)?GPL-[0-9]")


def gpl_binds(expr):
    """True if every way to comply with the SPDX expression takes a GPL-family licence: AND binds when one operand
    does, OR only when every alternative does (a licensee may pick any), and `X WITH exception` binds as X does.  An
    expression this cannot parse binds if it names a GPL at all."""
    toks = _SPDX_TOKEN.findall(expr or "")
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def take():
        nonlocal pos
        if pos >= len(toks):
            raise ValueError("unexpected end")
        pos += 1
        return toks[pos - 1]

    def primary():
        t = take()
        if t == "(":
            v = disjunction()
            if take() != ")":
                raise ValueError("unbalanced")
            return v
        if t in ("AND", "OR", "WITH", ")"):
            raise ValueError("operator where a licence belongs")
        if peek() == "WITH":
            take()
            take()
        return bool(_GPL_ID.match(t))

    def conjunction():
        v = primary()
        while peek() == "AND":
            take()
            w = primary()
            v = v or w
        return v

    def disjunction():
        v = conjunction()
        while peek() == "OR":
            take()
            w = conjunction()
            v = v and w
        return v

    try:
        v = disjunction()
        if pos != len(toks):
            raise ValueError("trailing tokens")
        return v
    except ValueError:
        return bool(_GPL_ID.search(expr or ""))


def image_libraries(h):
    """The archives from the build image that any build of the harness links, by file name."""
    return sorted({u["name"] for _b, r in h.builds(published_only=False) for u in r.get("uninstrumented") or []
                   if u["kind"] == "image-library"})


def copyleft(tree, h):
    """True if the harness's binaries are bound by a GPL-family licence: by their own expression, the harness source's
    (a whole program has none), the library's (the harness's view of it or project.yaml's), or a library they link
    from the build image that release.yaml's image_libraries marks copyleft."""
    lib = h.project.data["library"]
    if any(gpl_binds(x) for x in (h.data["licence"], h.data["library"]["licence"],
                                  (h.data.get("source") or {}).get("licence", ""), lib.get("licence", ""))):
        return True
    known = (tree.release or {}).get("image_libraries") or {}
    return any((known.get(n) or {}).get("copyleft") for n in image_libraries(h))


def port(proj):
    """The project's build.oss_verify value (the OSS Verify port that built its binaries: repository, commit, path),
    or None when a build recipe built them."""
    return (proj.data.get("build") or {}).get("oss_verify")


# ---------------------------------------------------------------- sentences

def feature_words(codes):
    return render.join_words(PHRASEBOOK["features"][c] for c in codes)


def _args(project, args):
    a = dict(args or {})
    a["project"] = project
    if "features" in a:
        a["features"] = feature_words(a["features"])
    if "commit" in a:
        a["commit8"] = a["commit"][:8]
    return a


def project_sentence(proj):
    """The reason sentence for a project that is not available."""
    status, reason = proj.data.get("status"), proj.data.get("reason")
    shape = PHRASEBOOK["projects"][status]["reasons"][reason]
    args = _args(proj.name, proj.data.get("reason_args"))
    if status == "no-harness" and "commit8" not in args and "oss_fuzz" in proj.data:
        args["commit8"] = proj.data["oss_fuzz"]["commit"][:8]
    return shape.format_map(args)


def harness_reason(proj, entry):
    shape = PHRASEBOOK["harnesses"][entry["reason"]]
    return shape.format_map(_args(proj.name, entry.get("reason_args")))


def repo_label(url):
    """'https://github.com/madler/zlib' -> 'madler/zlib'."""
    m = re.match(r"https://(?:www\.)?github\.com/([^/]+/[^/.]+)", url)
    if m:
        return m.group(1)
    return re.sub(r"^https://(www\.)?", "", url).rstrip("/")
