"""oft lint: the rules that keep this repository what it says it is.

    paths         every path has exactly one owner (tools/oft/paths.py), a pull
                  request changes only what its kind of pull request may change,
                  no derived file, binary, NUL byte, LFS pointer or link is
                  stored, but where binary data belongs (BINARY_OK, and a
                  classifier program its proof.yaml pins), no old-layout path
                  lies beside a per-project one (layout.py), a symbol fact
                  is named for a build its harness.yaml publishes, a line
                  fact for one without UBSan, and a shape file (shape/*.v of
                  a statement folder) is a whole program's whose proof
                  library names the model (dependencies.names_model)
    schema        closed schemas and the rules between facts (schema.py, rules.py),
                  each symbol fact reads whole, is of the binary harness.yaml
                  pins and gives Symbols.v, each line fact reads as
                  binary_code.load reads it and is of the binary harness.yaml
                  pins (check_binary_facts), a deviation record says
                  what its build record and the TLS scans of its builds say
                  (check_deviation), and each statement's instance is the
                  file its record names, of fewer than 64 MiB, on the path
                  the driver takes with it (check_instances); a fuzz target
                  of a project of shapes.REQUIRED must carry both; a live:
                  code trap check's source copy is a .c file, and the file
                  and the range pass trap_source_problem's A to E; a live:
                  true trap check's range calls no bare trap macro, which
                  prints no text
                  (check_trap_checks); each name of a
                  project's private_harnesses is one that every reader of the
                  held entries can hold and that neither the cut nor the
                  scanners find in the name, path or Rocq module of a kept
                  fuzz target or in a project's name, in any case, and the
                  field leaves its project a fuzz
                  target that publishes a build when it has one, unless the
                  project is `release: private` (check_private_harnesses);
                  and the internal tree (with tools/publish/) names no port
                  repository `none` (check_port_none)
    private-data  no host paths (but in the change ledgers, changes/, which
                  the release removes), private network addresses, private host
                  names, private theorem-labs repositories named in a path,
                  as owner/name or owner:name, or in a path whose steps (..)
                  resolve to one, e-mail addresses, private keys or access
                  tokens in what this repository wrote (the lines of the
                  upstream author's notice in a third-party proof file whose
                  row pins its bytes are not read), and no build host in a port
                  build record
    links         links point only where they may: never to a machine on a
                  private network or to a private theorem-labs repository
    release       the record of a build of the checker image from Theorem's
                  fork of Rocq (release.yaml's images.checker_build) holds
                  each value it copies as release.yaml and the tree hold it:
                  rocq.version, the fork's labels and archive, the model's
                  commit, pathspecs and hash, and, with --release, the build
                  arguments of toolchain/checker.Dockerfile (check_fork_build)
    free-text     every free-text field has a place in the rendering
    proofs        no axioms, admits, plugins or file effects in a fuzz target's
                  proofs folder or in a whole program's shape files
                  (shape/*.v, scanned as a proof is), no file reads (Load, Cd,
                  Extra Dependency) in the generated Rocq files of projects/,
                  no wall-clock limits in a Rocq file, and nothing but a
                  theory's name, package and theories and an include_subdirs
                  mode in a build file oft check builds from: a statement
                  folder's dune, the proofs folder's barrier dune and a proof
                  library's lib/dune (scan_build_file)
    licence       a proof file's licence lines agree with NOTICE, or, in a
                  third-party proof file, with its row of
                  tools/oft/third-party-proofs.yaml, which pins its bytes,
                  and its licence's text is in LICENSES/; a licence text
                  lint pins, and each copy of the notice in a LICENSES/
                  folder, is its pinned bytes; and while a harness
                  publishes a classifier or an original, NOTICE holds its
                  sentence on them (scan_licence, load_third_party,
                  scan_third_party_text, scan_pinned, check_notice)
    contract-literals
                  a contract file (lib/[UAB/]Prog/**/<fn>_c.v) of a unit
                  with a symbol fact writes no numeral, hexadecimal
                  or decimal, inside an allocated section of one of its
                  builds, and
                  names only what its build's Symbols.v defines
                  (scan_contract)
    read-from     a proof file's `(* Read from: ... *)` comment names a
                  binary its own fuzz target's harness.yaml records, and
                  every SHA-256 it holds is that build's pin; the unstripped
                  twin, which harness.yaml does not pin, and a withheld
                  build, which shows none, are left alone.  A relocated
                  file's donor line, which names another fuzz target's
                  binary, is exempt only where the same file names the
                  pinned build of its own fuzz target too, and is then
                  counted and reported rather than passed in silence
                  (scan_read_from, split_donors)
    withheld      a withheld item shows no detail anywhere
    held          (with --changed, in the internal tree) no file a change
                  touches names what the release holds back where the
                  release keeps it, read as `oft release-tree`'s search
                  reads it, with the cut's own needles and plan (check_held)
    build-files   (with no change list, in a run that holds the cross-project
                  rules, in the internal tree) no file of the Buck2 build
                  that the release keeps fails a guard of the cut's text, by
                  the cut's own function (check_build_files)
    whole-program-private
                  a whole program (whole_program: true) is a unit of a
                  `release: private` project (check_whole_program_private)
    top-lemmas    a whole program's proof library lists its top lemmas in
                  lib/top-lemmas.txt, UTF-8 text, one <module>.<lemma> a
                  line, none twice (lemmas.py), and only a whole program's
                  does: judged by the tracked names, so in a sparse checkout
                  too (check_top_lemmas)
    dependencies  a proof library's dependency file (lib/dependencies.yaml)
                  names only the dependencies of dependencies.REGISTRY, and
                  only a whole program's library has one (check_dependencies);
                  each module of a dependency's folder that a check can
                  build, every one but those its exclude names, passes the
                  proof rules as a proof file does (scan_proof): it declares
                  no axiom, loads no ML module, reads or writes no file
                  (an extraction command, Redirect, Print Universes or Print
                  Sorted Universes or Profile with a file name among them)
                  and changes no load path (check_dependency_modules)
    cluster-word  in a tree with tools/publish/: no line of a text file (an
                  internal path's among them) and no path says the old name
                  of the build cluster (f-a-r-m as a part of a name or of
                  text), but a run id of the old form, under projects/ a run
                  of 512 characters or more with no whitespace, and what
                  lint-exceptions.yaml allows (scan_cluster_word,
                  cluster_word_name)
    model-field   a project or a harness names its own model and checker
                  (unitmodel.py) in its project.yaml or harness.yaml with
                  both semantics and images.checker or neither, the package
                  release.yaml names at another commit, a checker images.yml
                  pushes, each block's key a line `semantics:` or `images:`
                  and nothing else, and a harness.yaml's two blocks its last
                  top-level entries; the record of its checker's fork build
                  (its own images.checker_build) holds each value it copies
                  as release.yaml's does, its model's commit, pathspecs and
                  hash being its semantics.commit and that commit's line of
                  the tree's tools/oft/model.yaml; an own checker holds such
                  a record exactly when release.yaml's checker does; and
                  files that name one checker give it one record
    model-import  a Rocq file at one model requires no file checked at
                  another: a fuzz target's file no file of another fuzz
                  target at another model, of its own project or another,
                  nor, at a model other than release.yaml's, a file of
                  theories/ but Shapes.v, Images.v, Driver.v and
                  ClassifierShapes.v, or of tests/ (check_model_import)
    sources       a proof file names another fuzz target when its first 10
                  lines hold Anthropic's copyright line and a path that
                  begins with proofs/<project>/<harness>/ or
                  projects/<project>/<harness>/proofs/; then proofs.sources of
                  the build record of the file's own fuzz target is a list of
                  strings, and one entry holds the whole name
                  <project>/<harness>.  The rule does not read the build
                  record in a contributor's pull request: the maintainer
                  writes it before the merge (check_sources)
    provenance-path
                  a proof file's lines that say `copied`, `relocated`,
                  `ported` or `made from` a path, in its first 10 lines, name
                  a file or a folder that git's index holds (and that is on
                  disk, or that a sparse checkout leaves out); a line that
                  holds a commit or a digest is left alone.  A line that
                  holds `by derive_y.py` is judged wherever it is in the file,
                  and a commit on it does not exempt it.  The rule runs in
                  every kind of run, a contributor's pull request among them.
                  Ordinary source words lose trailing punctuation before
                  their paths are parsed.  The parsed path is normalized
                  lexically after its written proofs-folder prefix is read
                  in the file's layout.
                  A tree that has no tools/publish/ is a cut.  There a path
                  gets a cut exemption only inside the proofs folder, in the
                  file's layout, of a fuzz target that lint-exceptions.yaml
                  names under removed_by_cut or taken_from_public.
                  Rule (i) also passes a line read in such a source when each
                  named path resolves inside a listed proofs folder in that
                  source's layout (not a derive_y line).  Other missing
                  paths are judged without that exemption, even if the
                  destination's fuzz target has no proofs folder.  The rule
                  judges each file of a fuzz target under removed_by_cut.  It
                  judges a file of one under taken_from_public only in a
                  --changed-only run whose change adds or edits it, and
                  only the lines that the change adds or alters.  For such
                  a file, a path in its own proofs folder is not exempt, and
                  its lines do not pass by their source.  An entry of
                  tools/oft/lint-exceptions.yaml of rule
                  provenance-path clears a line that fails on main (its file
                  and its line); the rule refuses an entry whose line is gone,
                  one whose line now names only paths the tree holds, and, in
                  a tree that has tools/publish/, one that is new against the
                  base unless a source line that the base lists carries its
                  line.  An entry that stands for an entry of the base for
                  its file that the tree no longer holds is not new: each
                  line with its text names the paths that each line with the
                  base entry's text names at the base, wherever the lines
                  stand, and no later change outside those lines (one that
                  removes a pin or makes <p>/<h> words fuzz targets) makes
                  them name a path that the base's lines would not, and a
                  base entry stands for one new entry at most.
                  A change that deletes or renames a proof file, or
                  that edits, in one that the --changed-only commit holds, a
                  line that a verdict on another file can read, makes the
                  rule read every proof file, and a change that adds a
                  proof file makes it judge every entry
                  (check_provenance_paths)
    records       each build record names its project.yaml's binary archive
                  and source archives, a port record (no fallback) its port
                  and port archive, and a port-built project with a binary
                  archive has a port archive; each port patch of a project
                  that ships (one facts.hold does not hold whole) has the
                  bytes of a patches entry of its project.yaml that is a fix
                  disclosed upstream (reported or fixed-upstream, with a url)
                  or build glue (not-a-defect), and port.patches follows the
                  record's copy of the port's series (every lint, with or
                  without --release: check_records_every_lint); (--release)
                  every proof's build record is complete and says what the
                  facts say of its binaries and what built them
                  (check_records, check_static_asan)
    model         (--release) the checker image pins the hash of the model's
                  files at release.yaml's commit, which model.yaml requires,
                  and each model commit a project or a harness names is a
                  line of model.yaml whose hash its files have
    pins          (--release) each commit the release pins in another
                  repository, each model commit a project or a harness names
                  among them, is on a branch or tag there

The per-file text rules (private-data, links, proofs) read an internal path
(is_internal: INTERNAL in paths.py, a row of the internal class or one of
INTERNAL_FILES, and LINT_ONLY_INTERNAL here), which no release carries, for a
private key or an access token alone; cluster-word reads it as it reads every
other text file (scan_internal_secrets).
private-data and links say what a release may publish, so in a directory a
release never carries whose files keep their own rows (internal_only:
dev/stream/, which `oft release-tree` cuts whole) they read only what a cut
cannot make safe: a private key, an access token, or a URL carrying user
information.

Every rule fails when it examined nothing, but `records` in a tree with no
proof and no build record, and `release` in a tree whose release.yaml holds no
record of a fork build (the stock checker's).  `run` returns the findings; the
command exits 1 if there is any.

`oft lint` runs whole, or in one of two modes (Dispatch issue OSSV-887), each
with or without --release.  The per-project mode (--project P, --inputs DIR)
runs the rules whose findings read one project's files, for the projects it
names, and gives only their findings; what those rules read of the rest of the
tree and of the flags comes from each project's input file, which
`oft lint-inputs` writes from the whole tree (write_inputs), and none of them
reads the clock.  The cross-project mode (--cross-project) runs every other
rule, as the whole run does, among them the two rules of a licence-pending
entry that read the date (_settle_late), for every project's entries, and the
per-project rules of each project that facts.load loads, or that a proof folder
or a build record names, and that is no subject (a projects/<p> that is a
symbolic link, or that git's exclude files leave out of walk).  The
findings of the per-project mode for every project, with those of the
cross-project mode, are the findings of the whole run, each one time.
mode_files gives the files that each mode reads, and rule_files the paths whose
change can change its findings (W4's path rule).

A whole-tree run also prints, on stderr, how many proof files carry no licence
line at all, in total and per fuzz target (bare_licence, bare_report).  That is
a count and no rule: requirement 7 of docs/adding-a-proof.md says a file with no
licence lines was written here under MIT, so none of these is a finding (none
outside a project that is `release: private` with a NOTICE, where no proof file
is under MIT: private_projects), but a
file whose Anthropic header was dropped is the same bytes as one written here,
and within lint only a count makes the second visible.  The strip check of
pr.yml's lint job sees the drop in the change itself: it compares each proof
file with that file at the base, and fails the change in a fuzz target whose
proofs/provenance/evidence/licence/made-from.tsv is in the tree at the base
or at the head (today curl/fuzz_bufq, curl/fuzz_fnmatch and
libreac/fuzz_scene).  In other fuzz targets it prints a notice.  The count
fails nothing.
"""
import bisect
import collections
import concurrent.futures
import concurrent.futures.process
import contextlib
import datetime
import functools
import hashlib
import ipaddress
import json
import multiprocessing
import os
import posixpath
import re
import socket
import stat
import subprocess
import sys
import threading
import time
import urllib.parse

from . import (binary_code, dependencies, deviation, facts, generate, layout, lemmas, model, names, nsrename, paths,
               render, rocq, rules, schema, shapes, symbols, unitmodel, urls, yamlio)
# paths.py's INTERNAL, under a name of its own: the module's name, a dot and the list's name read as a private host
# name (PRIVATE_HOST_NAME, its suffix `internal`), and a release carries this file
from .paths import INTERNAL as PATHS_INTERNAL

HERE = os.path.dirname(os.path.abspath(__file__))


PROOF_DIR_CAP = 5 << 20
PARALLEL_FILES = 256  # at least this many files to read run their text rules on every CPU by default (run's jobs)
# the paths a worker of check_paths takes at a time (forked_map's chunksize).  The name checks of a path take some 15
# microseconds, so the pool's cost of a chunk outweighs 16 of them: on 4 processes, 4,057 paths' name checks took 0.19 s
# in chunks of 16 and 0.12 s in chunks of 64 or 256, and 256 sends a whole tree's paths in a quarter of the chunks of 64
PATHS_CHUNK = 256
DERIVED_SUFFIXES = (".vo", ".vos", ".vok", ".glob", ".aux", ".hex", ".cache", ".pyc", ".pyo")
QUOTED_NAME = re.compile(r'["\\\x00-\x1f\x7f]')  # what git quotes in a path whatever core.quotePath says
LFS_POINTER = b"version https://git-lfs.github.com/spec/v1"
# the path patterns (paths.TABLE) of a project's public patch text, in each layout: each must be named by an entry
PATCH_PATTERNS = ("patches/{project}/*.patch", "projects/{project}/patches/*.patch")


class Finding:
    def __init__(self, rule, where, msg, key=None):
        self.rule, self.where, self.msg, self.key = rule, where, msg, key

    def __str__(self):
        return "%s %s: %s%s" % (self.rule, self.where, self.msg, " (key %s)" % self.key if self.key else "")


# ---------------------------------------------------------------- the files

class IndexUnreadable(Exception):
    """git is here and would not list the checkout's files, so this lint knows nothing about the tree."""


def walk(root):
    """Every file that could be committed, as relative paths: in a git
    checkout, the tracked files and the untracked ones .gitignore does not
    exclude; elsewhere, every file outside _build/, projects/*/bin/ and
    projects/*/unpatched-bin/.  Elsewhere a symbolic link to a directory is listed as a file and not entered, as git
    lists it (os.walk lists it among the directories), so check_paths refuses it in a copy of a tree as it does in a
    checkout (Dispatch issue OSSV-887, plan D13).

    A git that will not answer raises IndexUnreadable, and `run` turns that into a finding naming the tree.  It
    used to be `check=True`, which ended the whole lint with git's exit 128 and no message of this tool's: a
    linter that dies tells a reader nothing (the review of 673)."""
    if os.path.exists(os.path.join(root, ".git")):   # a directory in a clone, a file in a worktree
        r = subprocess.run(["git", "-C", root, "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                           capture_output=True)
        if r.returncode != 0:
            raise IndexUnreadable(r.stderr.decode("utf-8", "replace").strip())
        return sorted(p for p in r.stdout.decode().split("\0")
                      if p and not paths.ignored(p) and os.path.lexists(os.path.join(root, p)))
    out = []
    for dp, dns, fns in os.walk(root):
        rel_dir = os.path.relpath(dp, root)
        keep, linked = [], []
        for d in sorted(dns):
            rel = os.path.normpath(os.path.join(rel_dir, d))
            if os.path.islink(os.path.join(dp, d)):
                linked.append(d)
            elif not paths.ignored(rel):
                keep.append(d)
        dns[:] = keep
        for f in sorted(fns + linked):
            rel = os.path.normpath(os.path.join(rel_dir, f))
            if not paths.ignored(rel):
                out.append(rel)
    return out


def left_out(root):
    """The tracked files a sparse checkout leaves off disk (git's skip-worktree bit), as relative paths.  walk lists
    none of them, so only the rules held and provenance-path read their bytes, from git's objects (check_held,
    check_provenance_paths); check_paths still judges their names.  Lint draws no conclusion from their absence: an
    exception that names one is not called unused, and a licence-pending entry whose unit has one is not called stale
    (apply_exceptions, apply_pending).  A lint of the whole tree judges those entries and those bytes: pr.yml's
    merge-queue and push lints check the tree out whole.  Empty outside a git checkout."""
    if not os.path.exists(os.path.join(root, ".git")):
        return set()
    r = subprocess.run(["git", "-C", root, "ls-files", "-z", "-t", "--cached"], capture_output=True)
    if r.returncode != 0:
        raise IndexUnreadable(r.stderr.decode("utf-8", "replace").strip())
    return {rec[2:] for rec in r.stdout.decode().split("\0")
            if rec.startswith("S ") and not os.path.lexists(os.path.join(root, rec[2:]))}


def read_text(path, cap=facts.MAX_BYTES):
    """The file's text, or None if it is binary, or is not a regular file of at most cap bytes: check_paths reports a
    link, a special file or a file over its cap, so none is followed, opened or read whole here."""
    try:
        data = facts.read_bounded(path, cap)
    except facts.BoundedFileError:
        return None
    if _binary(data):
        return None
    return data.decode("utf-8", errors="replace")


def _binary(data):
    """Whether data, a file's bytes, are binary: they hold a NUL byte in their first 8 KiB (read_text)."""
    return b"\0" in data[:8192]


# Verbatim copies of files from elsewhere, pinned by content: the licence texts and the notice that came with the proofs
# made from a bundle under Apache-2.0 OR MIT, and the licence file of coq-community/huffman, whose proof files some
# fuzz targets carry under LGPL-2.1-or-later (THIRD_PARTY).  Each is held to its bytes: a file of them that the tree
# holds with other bytes is a licence finding (scan_pinned), and is ordinary text, held to every other rule too.  A file
# named anthropic-proofs-NOTICE in a LICENSES/ folder at any depth (a build record's copy of the notice, _notice_copy)
# is held to the pin of LICENSES/anthropic-proofs-NOTICE in the same way.  A row's file of THIRD_PARTY needs its
# licence's text to be one of them, not one of Anthropic's own (ANTHROPIC_TEXTS), and in the tree
# (scan_third_party_text).
PINNED_VERBATIM = {
    "LICENSES/anthropic-proofs-LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "LICENSES/anthropic-proofs-LICENSE-MIT": "2e6105c36a95f04adbc36000b7b1ce65544385e27f8febb1b2f53b61fdb62bca",
    "LICENSES/anthropic-proofs-NOTICE": "f4cbf47ffed57359084432af1ca4b22347ecb995fcf7a2e4e346f180d2e5001d",
    "LICENSES/coq-community-huffman-LICENSE": "3f5037854d29f6b9621925b165e18ea223d8f81de4ed29ca0da5860d55f14701",
}


# a fuzz target's proofs folder in either layout (layout.PROOF_HARNESS_RE), and two parts of the build record in it:
# the copies it carries (licence texts, the slice of the recipe) and the port's files of a port-built one
PROOFS_FOLDER = re.compile(layout.PROOF_HARNESS_RE + "/")
RECORD_COPY = re.compile(layout.PROOF_HARNESS_RE + "/provenance/(?:LICENSES|recipe)/")
PORT_RECORD = re.compile(layout.PROOF_HARNESS_RE + "/provenance/port/")


def verbatim(rel, text=None):
    """Bytes that ship as they are: the jargon and link rules do not apply.  Upstream copies (a harness's source/, the
    licence texts of a build record), the slice of its recipe a build record carries, and the files of
    PINNED_VERBATIM when text is their pinned content.  The source of a fuzz target OSS Verify builds (the API
    driver's among them) is the port's own text: the callers hold it to those rules (oss_verify_source)."""
    if rel in PINNED_VERBATIM:
        return text is not None and hashlib.sha256(text.encode()).hexdigest() == PINNED_VERBATIM[rel]
    return bool(re.match(r"projects/[^/]+/[^/]+/source/", rel) or RECORD_COPY.match(rel))


# The directories this repository keeps to itself, whose text no release carries: `oft release-tree` removes each of
# them whole (release_tree.INTERNAL), and tools/oft/tests/test_lint.py holds this list to that one, so the exemption
# below stands only while the cut does.  Only dev/stream/ is here: the other files release_tree.INTERNAL names
# (approvals.yaml, review.md, the workflows) are this repository's own facts and prose, and every rule still reads
# them.
INTERNAL_ONLY = ("dev/stream/",)


def internal_only(rel):
    """Whether rel is text that runs this stream rather than describes a proof: the OSS Verify stream's operational
    tools (dev/stream/README.md).  The private-data shapes that name a place and the link rule
    do not read it.

    Those tools name the machines they run on, the buckets they copy to and the absolute paths they live at, and
    their uv.lock pins every package by its URL.  Both rules exist so that such a name does not reach a reader of the
    release: `oft release-tree` removes this directory whole before a release is cut (release_tree.INTERNAL), so here
    there is no reader to protect, and the two rules would only refuse the tools the words they must use to work.
    What this accepts: a machine name, an address, an internal repository's name, a person's address or a link to a
    private network under dev/stream/ is nobody's finding, so the tree keeps them and only the cut stops them.
    Every other rule still reads these files: `paths` owns each of them (paths.py), and a private key, an access
    token or a URL carrying user information is still a finding here (scan_shapes), since a committed credential
    is a live credential whether or not it ships.
    """
    return rel.startswith(INTERNAL_ONLY)


def oss_verify_sources(tree):
    """The source/ directories of the fuzz targets OSS Verify builds (origin oss-verify), as
    projects/<p>/<h>/source/: what oss_verify_source reads."""
    return frozenset("projects/%s/%s/source/" % (h.project.name, h.name) for h in tree.harnesses()
                     if h.data["origin"] == "oss-verify")


def oss_verify_source(own, rel):
    """Whether rel is source text copied from the OSS Verify port: a file under one of `own`
    (oss_verify_sources)."""
    m = re.match(r"projects/[^/]+/[^/]+/source/", rel)
    return m is not None and m.group() in own


def port_record(rel):
    """Whether rel is one of the port's files in a port-built build record (provenance/port/ of a fuzz target's proofs
    folder).  They ship as they are, and are the port's own text: the private-data rules, the private-host rule and
    the rule against links to a private repository apply.  The allowlist of other links does not: the port's sources
    file pins every upstream tree by its URL."""
    return bool(PORT_RECORD.match(rel))


def proof_rocq(rel):
    """Whether rel is a Rocq file of a fuzz target's proofs folder, in either layout (a proof, or a file of its proof
    library): what the proofs rule reads as a proof."""
    return rel.endswith(".v") and PROOFS_FOLDER.match(rel) is not None


def deleted_proof_files(changed, held):
    """The paths of `changed` that are proof files (proof_rocq) and that `held` does not hold: sorted, each once, and
    never an empty line.  changed: any iterable of repository paths, such as the lines of a `git diff --no-renames
    --name-only`; held: any container that answers `in`, such as a set of the paths of the head commit's tree.  A
    rename reaches this function as two paths, its old one (given, since the head does not hold it) and its new one,
    only from a diff with --no-renames: with renames, git lists the new path alone.  pr.yml's lint_gate step gives a
    pull request for which this is not empty the whole-tree checkout (check_paths), and the provenance-path rule reads
    every proof file of such a change (check_provenance_paths)."""
    return sorted({rel for rel in changed if rel and proof_rocq(rel) and rel not in held})


def head_altered_proof_files(root, changed, base):
    """The paths of `changed` that are proof files (proof_rocq) of commit `base` in which the checkout root does not
    hold, as base holds them, the lines of provenance_lines that a verdict on another file can read (_compared_lines):
    sorted, each once.
    changed: any iterable of repository paths, such as the lines of a `git diff --no-renames --name-only` from base.
    The bytes at base come from git's objects.  Those of the checkout come from disk, or from git's index for a file
    that is not on disk, such as one that a sparse checkout leaves out.  _blob_bytes reads the blobs of both sides at
    once.  The rule reads no line of a symbolic link, on either side (mode LINK_MODE in git, and read_bounded refuses
    one on disk).  A path that base does not hold (a file that the change adds) is not given: _head_proof_changes gives
    those from the same listing of base's tree, for _run.  Neither is a path that root holds neither on disk nor in its
    index: that is a deletion, which deleted_proof_files gives.  A path whose bytes git cannot give on one side is
    given.  When git cannot list the tree of base, every proof file of changed is given, an added one and a deleted one
    among them.  The rule then reads every proof file, which costs time and misses nothing.

    The rule reads a line that a copy carries from a source in that source, and reads the source's own provenance
    lines for the sources of the source (_carried).  So a run with a scope reads every proof file when this is not
    empty (check_provenance_paths), and pr.yml's lint_gate step gives such a pull request the whole-tree checkout.  The
    two sides are compared by _compared_lines: lines 1 to HEADER_LINES + 1 by their numbers, and the later lines that
    hold DERIVE_Y or that are source statements of the leading comment block by their texts in order, since no verdict
    on another file reads the number of such a line.  So a change of another line gives no path: an edit of line
    HEADER_LINES + 2 of a file, say, or an edit, an added line or a removed line, past line HEADER_LINES + 1, that holds
    no DERIVE_Y and is no source statement of the block, such as a line of the prose of a licence header."""
    return _head_proof_changes(root, changed, base)[0]


def _head_proof_changes(root, changed, base):
    """(head_altered_proof_files, the proof files of changed that commit base does not hold), each sorted and each path
    once, from one listing of the tree of base.  When git cannot list that tree, both are every proof file of changed.
    The second holds the files that the change adds: _run gives check_provenance_paths those of them that git's index
    holds."""
    proofs = sorted({rel for rel in changed if rel and proof_rocq(rel)})
    if not proofs:
        return [], []
    at_base = _tree_blobs(root, base, proofs)
    if at_base is None:
        return proofs, proofs   # which of them base holds is not known
    edited, now, left = set(), {}, set()   # now: provenance_lines of each path in the checkout
    for rel in at_base:
        full = os.path.join(root, rel)
        if os.path.lexists(full):
            now[rel] = provenance_lines_on_disk(rel, full)
        else:
            left.add(rel)
    indexed = {}   # the blob id of each path of left that git's index holds as a file
    if left:
        try:
            listed = subprocess.run(["git", "-C", root, "ls-files", "-s", "-z"], check=True, capture_output=True,
                                    env=dict(os.environ, GIT_NO_LAZY_FETCH="1")).stdout
        except (OSError, subprocess.CalledProcessError):
            listed = b""
            edited |= left
        for rec in listed.split(b"\0"):
            meta, _, path = rec.partition(b"\t")
            rel = path.decode("utf-8", "surrogateescape")
            fields = meta.split(b" ")
            if rel in left and len(fields) == 3:
                if fields[2] != b"0":
                    edited.add(rel)   # a path with a merge conflict
                elif fields[0] == LINK_MODE:
                    now[rel] = None
                else:
                    indexed[rel] = fields[1]
    got = _blob_bytes(root, [oid for mode, oid in at_base.values() if mode != LINK_MODE] + list(indexed.values()))
    for rel, oid in indexed.items():
        if oid in got:
            now[rel] = provenance_lines(rel, got[oid])
        else:
            edited.add(rel)
    for rel, read in now.items():
        mode, oid = at_base[rel]
        link = mode == LINK_MODE
        if (not link and oid not in got   # git cannot give the bytes at base
                or _compared_lines(rel, read)
                != _compared_lines(rel, None if link else provenance_lines(rel, got[oid]))):
            edited.add(rel)
    return sorted(edited), [rel for rel in proofs if rel not in at_base]


def _base_provenance(root, base, rels):
    """{path: provenance_lines of the path at commit base, or None} for each of rels, read with _head_blobs at base.
    None where base does not hold the path, or holds it as a symbolic link (LINK_MODE), where git cannot give its bytes,
    and for each path when git cannot list the tree of base.  {} for no rels, with no call of git.  _run gives
    check_provenance_paths this for the files of taken fuzz targets that differ from the commit that --changed-only
    names (taken_base)."""
    if not rels:
        return {}
    blobs, _ = _head_blobs(root, rels, links=False, rev=base)
    return {rel: provenance_lines(rel, blobs.get(rel)) for rel in rels}


PORT_MANIFEST = re.compile(layout.PROOF_HARNESS_RE + r"/provenance/port/manifest\.yaml$")
# a build record's copy of the port's own files for its project: the record's project (group 1 in the old layout, 2 in
# the new), never proofs/lib/
PORT_PROJECT_FILE = re.compile(layout.PROOF_HARNESS_PROJECT_RE + r"/provenance/port/projects/(?:\1|\2)/")
PORT_PROJECT_YAML = re.compile(layout.PROOF_HARNESS_PROJECT_RE + r"/provenance/port/projects/(?:\1|\2)/project\.yaml$")



def scan_port_manifest(text, where):
    """private-data.  The manifest the port's tools/check writes names the machine of a --twice rebuild
    (rebuild.host); a build record's copy leaves every host out."""
    try:
        data = yamlio.load(text, where)
    except yamlio.YamlError as e:
        return [Finding("private-data", where, "not YAML: %s" % e)]
    out = []

    def visit(v, at):
        if isinstance(v, dict):
            for k, x in v.items():
                if k == "host":
                    out.append(Finding("private-data", where, "%shost names the build machine: leave it out"
                                       % (at + "." if at else ""), key=_key(str(x))))
                visit(x, (at + "." if at else "") + str(k))
        elif isinstance(v, list):
            for x in v:
                visit(x, at)

    visit(data, "")
    return out


# ------------------------------------------------------------- private-data

# /home/opam/ is the home of the user of the official OCaml/opam container
# images that toolchain/*.Dockerfile builds on; it names no host.  /mnt/disks/
# and /mnt/nvme/ are the data disks of our machines.
# /legion is the volume of our agent pods (workspaces, scratch files, repository caches);
# a path under it names a machine.
# Unlike the paths before it, /legion has no slash after it. Do not add one. The release scanner
# dev/stream/bin/ossv-binscan flags /legion with a slash on each side here, in the release tree and the checker image.
HOST_PATH = re.compile(r"(?<![\w.~-])/(?:data|home(?!/opam\b)|srv|Users|legion|root|mnt/disks|mnt/nvme)/[\w.@+-]+")
# The change ledgers (oft change-ledger): each records the paths of the logs and inputs it was summed from, on the
# machine that summed it, so that it can be summed again there; `oft release-tree` removes changes/, so no host path
# there reaches a release.  The other private-data shapes still count there.
CHANGE_LEDGERS = "changes/"
# Addresses on a private network, including the shared address space Tailscale assigns to its nodes.
PRIVATE_IP = re.compile(r"(?<![\d.])(?:10\.\d{1,3}|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])|172\.(?:1[6-9]|2\d|3[01])|192\.168|169\.254)\.\d{1,3}\.\d{1,3}(?![\d.])")
# Host names that resolve only on a private network: one label (a bare machine name), localhost and its names
# (RFC 6761), or one of these suffixes (ts.net is a Tailscale network's own names; internal.cloudapp.net is Azure's).
PRIVATE_SUFFIXES = ("localhost", "internal", "local", "corp", "lan", "home.arpa", "ts.net",
                    "internal.cloudapp.net")
# static-asan is asan-static's former name; GitHub redirects it there, so it names a public repository.
# rocq is the public fork that Theorem's Rocq releases publish to.
PUBLIC_REPOS = ("oss-verify", "oss-verify-proofs", "rocq-linux-process-semantics", "rocq-read-file", "asan-static",
                "static-asan", "rocq")
INTERNAL_PORT_REPO = schema.INTERNAL_PORT_REPOSITORY.split("/", 1)[1]
# Private names, refused in any text whether or not it is a link (the link rule judges links by what they open):
# a host name under a private suffix, in any case; and a theorem-labs repository named as a path (after a /,
# backslash or the : of an ssh remote), as owner/name or as owner:name (GitHub's form of a fork's branch, as in a
# compare link's `main...theorem-labs:<name>:main`; then a branch can read as a repository, the safe side), also with
# %2F or a character reference (a line with % or & is read decoded too), in a path whose steps (`..`, `.`, `//`)
# resolve to it (urls.resolved: `theorem-labs/rocq/../<name>`) and, in a file GitHub renders as Markdown, split by a
# backslash escape or an HTML comment (a line of it is read as GitHub shows its text too, urls.unescape_markdown).  An
# image on ghcr.io, also as a regular expression writes it, is the GHCR rule's.  A host name starts after anything but
# a name character or a name and a dot, so a proof's qualified names (`AW_Init.internal`, `Mod_X.Sub.internal`) are
# not read as one.
PRIVATE_HOST_NAME = re.compile(r"(?i)(?<![\w-])(?<![\w-]\.)(?:[a-z0-9-]+\.)+(?:%s)(?![\w-]|\.[a-z0-9])"
                               % "|".join(re.escape(s) for s in PRIVATE_SUFFIXES))
REPOSITORY_PATH = re.compile(r"(?i)(?:(?<![\w.@/\\:%-])|(?<!ghcr\.io)(?<!ghcr\\\.io)[/\\:])theorem-labs[/\\]+([a-z0-9._-]+)"
                             r"|(?<![\w.-])theorem-labs" r"\.github\.io\.?[/\\]+([a-z0-9._-]+)"
                             r"|(?<![\w@/\\%-])theorem-labs:([a-z0-9._-]+)")
# a character of an address's user part, and its host part, after its `@`: EMAIL's, which _ADDRESS_AT reads too
_EMAIL_USER = r"[A-Za-z0-9._%+-]"
_EMAIL_HOST = r"[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}\b"
EMAIL = re.compile(r"\b" + _EMAIL_USER + "+@" + _EMAIL_HOST)
# The user `git` at `github.com` is GitHub's one SSH account, the fixed user half of an SSH clone URL of GitHub, which
# every tool that clones over SSH writes.  It is nobody's address and carries no secret -- the secret in that shape is
# a password or a token, which is matched in place of `git` and is still read as a URL's user information.  Any other
# user before `@github.com` (a person, `x-access-token`, a token) is left to the rules below.
EMAIL_OK = re.compile(r"@users\.noreply\.github\.com$|^noreply@github\.com$|^git@github\.com$")
# what comes just before an EMAIL match that is really a URL's user information: "//" then an optional "user:"
URL_USERINFO_BEFORE = re.compile(r"//[^\s/@]*:?$")
PRIVATE_KEY = re.compile(r"-----BEGIN (?:[A-Z]+ )*PRIVATE KEY-----")
TOKEN = re.compile(r"\b(?:gh[pousr]_[A-Za-z0-9]{36,}|github_pat_[A-Za-z0-9_]{22,}|AKIA[0-9A-Z]{16}"
                   r"|xox[abprs]-[A-Za-z0-9-]{10,}|AIza[0-9A-Za-z_-]{35}|ya29\.[0-9A-Za-z_-]{20,})")
GITHUB_ORG_PACKAGES = re.compile(r"(?i)(?<![\w.-])(?:https?://)?(?:www\.)?github\.com/orgs\Z")
ROCQ_QUALIFIED_LINE = re.compile(r"(?i)^\s*(?:Lemma\s+\w+\s*:\s+|Require\s+Import\s+)[A-Za-z_][\w.]*\.\s*$")
# A key of a symbol table that a proof library's symbol-table generator writes is an ELF symbol of the compiled
# program, not a machine.  The generator writes a table as one line, `  <tree>.`, a tree being SLeaf or
# `(SNode <left> "<key>" <value> <right>)`, a key holding no `"` and a symbol's value being its address, `0x<hex>`.  So
# a key stands after `(SNode SLeaf ` (an empty left subtree) or after ` SLeaf` and the `)`s that close its left subtree
# and a space, and its address, a space and its right subtree follow it.  One such key, `mbrlen` + `.internal`, has a
# private host's shape: it is a function-local static of musl's mbrlen (STB_LOCAL STT_OBJECT, in .bss).  A key is read
# as a symbol only when it is two C identifiers joined by a dot, in that place of a line of that shape in a proof's
# Rocq file, as the file writes the line (not a decoded reading of it), and with no comment on the line or around it.
SYMTAB_KEY = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_]*")
SYMTAB_BEFORE_KEY = re.compile(r'(?:\(SNode SLeaf| SLeaf\)+) "\Z')
SYMTAB_AFTER_KEY = re.compile(r'" 0x[0-9a-f]+ (?:SLeaf\)|\(SNode )')


# gh-aw's compiled review workflow starts its MCP gateway's container with the option GH_AW_DOCKER_HOST, which maps
# Docker's own name for the host machine to the host's gateway.  gh-aw writes that text, so lint admits the name in
# that file alone, in that text alone and as the file writes the line, not in a decoded reading of it: the same text in
# any other file, any other private host name in that file and the name encoded there are still findings.  The name is
# written in parts: every rule reads this file.
GH_AW_LOCK = ".github/workflows/review.lock.yml"
GH_AW_DOCKER_HOST = ("--add-host ", "host.docker" + ".internal", ":host-gateway")


def _gh_aw_docker_host(where, line, match):
    """Whether a private-host shape is Docker's name for the host machine in the option gh-aw writes in GH_AW_LOCK
    (GH_AW_DOCKER_HOST)."""
    before, host, after = GH_AW_DOCKER_HOST
    return (where == GH_AW_LOCK and match.group() == host and line.endswith(before, 0, match.start())
            and line.startswith(after, match.end()))


def _ordinary_code_name(where, line, match):
    """Whether a private-host shape is an ordinary code name, not a machine name."""
    name = match.group().lower()
    if name == "threading" + ".local" and line[match.end():].startswith("("):
        return True
    if name == "env" + ".local" and match.start() and line[match.start() - 1] == ".":
        return True
    # a Python object's attribute `local`, read through `self` as a whole word in a Python file: PRIVATE_HOST_NAME lets
    # no name character stand before a match, and no `.` may stand there either
    if (match.group() == "self" + ".local" and where.endswith(".py")
            and (not match.start() or line[match.start() - 1] != ".")):
        return True
    if (name.startswith(("com.", "org.", "net.", "io.", "edu.", "gov."))
            and re.search(r"(?i)(?:^|[`\s])(?:import|package)\s+$", line[:match.start()])
            and line[match.end():].startswith(";")):
        return True
    return proof_rocq(where) and ROCQ_QUALIFIED_LINE.fullmatch(line) is not None


def _symbol_table_lines(text, where):
    """The 1-based numbers of TEXT's lines that are a symbol table's line, with no comment on or around them."""
    if not proof_rocq(where) or "  (SNode " not in text:
        return frozenset()
    lines = text.split("\n")
    shaped = [no for no, line in enumerate(lines, 1) if line.startswith("  (SNode ") and line.endswith(").")]
    if not shaped:
        return frozenset()
    stripped = rocq.strip(text, strings=False).split("\n")
    return frozenset(no for no in shaped if stripped[no - 1] == lines[no - 1])


def _symbol_table_key(line, match):
    """Whether a private-host shape on a symbol table's line (_symbol_table_lines) is in the place of a key of the table
    as the symbol-table generator writes one, and has a key's shape (SYMTAB_KEY)."""
    return (SYMTAB_KEY.fullmatch(match.group()) is not None and SYMTAB_AFTER_KEY.match(line, match.end()) is not None
            and SYMTAB_BEFORE_KEY.search(line, 0, match.start()) is not None)


def _github_org_page(line, match):
    """Whether a theorem-labs path is GitHub's organisation packages page, not a repository."""
    return ((match.group(1) or match.group(2) or match.group(3)).lower().rstrip(".").removesuffix(".git") == "packages"
            and GITHUB_ORG_PACKAGES.search(line[:match.start()]) is not None)


# a build record (provenance/PROVENANCE.yaml of a fuzz target's proofs folder), in either layout, with its project
# captured: group 1 in the old layout, group 2 in the new
_BUILD_RECORD = re.compile(layout.PROOF_HARNESS_PROJECT_RE + r"/provenance/PROVENANCE\.yaml$")
# A record's port and project.yaml's build.oss_verify: the two fields that name where the recipe was read from, one in
# project.yaml and one in each build record (tools/enroll/facts.py writes them equal)
PORT_FIELD = {("project.yaml",): ("build", "oss_verify", "repository"),
              ("proofs", "provenance", "PROVENANCE.yaml"): ("port", "repository")}
# The organisation whose repositories a private project's library may be (_library_name)
ORG = schema.OSS_VERIFY_REPOSITORY.split("/", 1)[0]
# The table facts.py writes a row of for every fuzz target it enrolls, a private project's among them: its first
# column names the row's project
HANDLER_ROWS = "analyses/failure-handlers/failure_handlers.tsv"


def _project_of(tree, where):
    """(the project a file of projects/<p>/ belongs to, in either layout, or None; the file's new-layout parts)."""
    parts = layout.canonical(where).split("/")
    if len(parts) < 3 or parts[0] != "projects":
        return None, parts
    return tree.projects.get(parts[1]), parts


def _internal_port_projects(tree):
    """rules.internal_port_projects(facts.hold(tree)), computed once for each tree a lint reads: _internal_port_lines
    asks for it for every project.yaml and every build record that names the port's internal copy, and the hold reads
    every finding of the tree."""
    projects = getattr(tree, "_lint_internal_port_projects", None)
    if projects is None:
        projects = tree._lint_internal_port_projects = frozenset(rules.internal_port_projects(facts.hold(tree)))
    return projects


def _internal_port_lines(tree, where, text):
    """The lines of the one field of where that may name the port's internal copy (PORT_FIELD):
    build.oss_verify.repository of projects/<p>/project.yaml, and port.repository of a build record of p
    (provenance/PROVENANCE.yaml of a fuzz target's proofs folder, in either layout).  Only a project that may build
    from that copy has such lines (rules.internal_port_projects: a project that a finding holds back whole, a project
    whose project.yaml says `release: private`, or a project with a held fuzz target).  No other field of these files,
    and no other file, may name it."""
    project, parts = _project_of(tree, where)
    if project is None or schema.INTERNAL_PORT_REPOSITORY not in text:
        return frozenset()
    keys = PORT_FIELD.get(tuple(parts[2:])) or (PORT_FIELD.get(tuple(parts[3:])) if len(parts) == 6 else None)
    if keys is None or project.name not in _internal_port_projects(tree):
        return frozenset()
    node = yamlio.compose(text)
    for key in keys:
        node = yamlio.mapping_value(node, key)
        if node is None:
            return frozenset()
    if getattr(node, "value", None) != schema.INTERNAL_PORT_REPOSITORY:
        return frozenset()
    return frozenset(range(node.start_mark.line + 1, node.end_mark.line + 2))


def _private_internal(project):
    """Whether project's project.yaml says `release: private` and the project builds from the port's internal copy
    (build.oss_verify.repository): a library that is not public, which builds in the internal mode alone (OSSV-618).
    Only such a project's files may name its own library (_library_name), and only its fuzz targets' source copies may
    name the port's internal copy as free text (_internal_port_source)."""
    port = facts.port(project) if project is not None else None
    return (project is not None and project.data.get("release") == "private" and isinstance(port, dict)
            and port.get("repository") == schema.INTERNAL_PORT_REPOSITORY)


def _library_name(project):
    """{the name of the project's library repository} for a project that is `release: private` and builds from the
    port's internal copy (_private_internal), and whose library.repository is the https URL of an ORG repository on
    GitHub, owner and name alone.  Empty for every other project.  The name is read as scan_shapes reads one (lower
    case, trailing dots and one .git off), and there is none when what is left still ends in . or .git, or is the
    port's internal copy, which names only its own fields (_internal_port_lines) and its fuzz targets' source copies
    (_internal_port_source)."""
    if not _private_internal(project):
        return frozenset()
    library = project.data.get("library")
    repo = library.get("repository") if isinstance(library, dict) else None
    if not isinstance(repo, str):
        return frozenset()
    u = urllib.parse.urlsplit(repo)
    parts = u.path.split("/")
    if (u.scheme, u.netloc, u.query, u.fragment) != ("https", "github.com", "", "") or len(parts) != 3 \
            or parts[0] or parts[1].lower() != ORG:
        return frozenset()
    name = parts[2].lower().rstrip(".").removesuffix(".git")
    if not name or name.endswith((".", ".git")) or name == INTERNAL_PORT_REPO:
        return frozenset()
    return frozenset({name})


def _no_library(no):
    """No line names a library of its own (_own_library)."""
    return frozenset()


def _own_library(tree, where, text):
    """The repository names a line of the file may name as its project's own library (_library_name), as a function
    of the line's number: every line of a file of projects/<p>/, in either layout, gets that project's, and each row
    of failure_handlers.tsv, which facts.py writes for a private project too, its project column's when its harness
    column is a fuzz target of that project.  Every other line gets none, so the name stays refused anywhere else: no
    release carries those files or rows (release_tree cuts the rows of the tree's fuzz targets it does not carry, and
    keeps a row of a fuzz target the tree no longer has, which therefore gets no name)."""
    if where == HANDLER_ROWS:
        rows = {}
        for no, line in enumerate(text.split("\n"), 1):
            project, harness = (line.split("\t") + [""])[:2]
            p = tree.projects.get(project)
            rows[no] = _library_name(p) if p is not None and harness in p.harnesses else frozenset()
        return lambda no: rows.get(no, frozenset())
    own = _library_name(_project_of(tree, where)[0])
    return lambda no: own


def _internal_port_source(tree, where):
    """Whether where is a file of a fuzz target's source copy, projects/<p>/<h>/source/ (one place in either layout),
    of a project that is `release: private` and builds from the port's internal copy (_private_internal): the
    condition under which its files may name its own library (_own_library).  That copy is the harness's own bytes,
    and the harness may name the port's internal copy, which builds it (as the repository it reads a default corpus
    from, say), so each line of the file may name that copy as owner/name (scan_shapes).  No other file may, but the
    two fields of _internal_port_lines: no release carries the project's files."""
    project, parts = _project_of(tree, where)
    return (project is not None and len(parts) > 4 and parts[2] in project.harnesses and parts[3] == "source"
            and _private_internal(project))


def _repository_value(line, match):
    """Whether match is the YAML value of a repository key, in block or flow
    form, rather than a comment or another free-text use."""
    before, after = line[:match.start()], line[match.end():]
    return ("#" not in before
            and re.search(r"(?<![\w-])repository\s*:\s*(?:['\"])?$", before) is not None
            and re.match(r"(?:['\"])?\s*(?:[,}]|#|$)", after) is not None)


# What the text rules read in an internal path (is_internal: INTERNAL of paths.py, and LINT_ONLY_INTERNAL): a private
# key or an access token, which is as bad there as in a shipped file.  The rest of private-data, and links and proofs,
# judge the published text: no release carries an internal path, and dev/stream/bin/ holds the publishing scanner's
# needles, host paths and addresses on purpose.
SECRETS = (("a private key", PRIVATE_KEY), ("an access token", TOKEN))


def scan_internal_secrets(root, rels, *, jobs=1, internal_tree=False):
    """private-data's secret scan over the internal paths rels: each regular file on disk (a sparse checkout reads
    only what it holds; check_paths reports a link and a file over its cap), read as UTF-8 with errors replaced, on up
    to jobs processes (forked_map), the findings in the order of rels.  In the same pass cluster-word reads each of
    them that is text (_binary, as read_text reads every other file), in a tree that is the internal one
    (internal_tree: it has PUBLISH_DIR; scan_cluster_word)."""
    def one(rel):
        out = []
        full = os.path.join(root, rel)
        if os.path.islink(full) or not os.path.isfile(full):
            return out
        try:
            data = facts.read_bounded(full, facts.file_cap(rel))
        except facts.BoundedFileError:
            return out
        text = data.decode("utf-8", "replace")
        for no, line in enumerate(text.split("\n"), 1):
            for what, r in SECRETS:
                for m in r.finditer(line):
                    out.append(Finding("private-data", "%s:%d" % (rel, no), what, key=_key(m.group())))
        if internal_tree and not _binary(data):
            out += scan_cluster_word(text, rel)
        return out
    return [f for found in forked_map(one, rels, jobs) for f in found]


def _key(text):
    return hashlib.sha256(text.encode()).hexdigest()[:16]


# For each private-data pattern of scan_shapes, the texts one of which each of its matches holds, searched with the
# pattern's own IGNORECASE (whose folding is not str.lower's: it matches `ı` and `ſ` with i and s): a host path holds
# one of its directories between two `/`, a key its BEGIN line, a token its prefix, a private address its first
# octet (192.168 and 169.254 their first two), a theorem-labs path the organisation's name, a private host name `.`
# and its suffix; an e-mail address holds `@`, which scan_shapes asks for itself.  scan_shapes searches a text with a
# pattern only when the text holds one: searching each line of a proof's .v file with every pattern took 17 s of the
# 33 s that lint's per-file rules took on 1,500 of them, more than half of a whole-tree lint, while almost no .v file
# holds any of these texts (Dispatch issue INFRA-5358).  test_lint.py's PrivateDataGates plants every form of each
# pattern.
_SHAPE_TEXTS = {
    # each directory between its two `/` written apart, so that this file holds no host path the release scan reads
    HOST_PATH: tuple("/%s/" % d for d in ("data", "home", "srv", "Users", "legion", "root", "mnt/disks", "mnt/nvme")),
    PRIVATE_KEY: ("-----BEGIN ",),
    TOKEN: ("ghp_", "gho_", "ghu_", "ghs_", "ghr_", "github_pat_", "AKIA", "xoxa-", "xoxb-", "xoxp-", "xoxr-", "xoxs-",
            "AIza", "ya29."),
    PRIVATE_IP: ("10.", "100.", "172.", "192.168.", "169.254."),
    REPOSITORY_PATH: ("theorem-labs",),
    PRIVATE_HOST_NAME: tuple("." + s for s in PRIVATE_SUFFIXES),
}


def _gate(texts, flags):
    """A pattern that matches where one of texts stands, in any case when flags holds IGNORECASE.  re's search skips to
    a pattern's first characters only when they have no case, so in any case each text is led by its first character
    that is no ASCII letter, with what stands before it read behind; a match then starts there, on the same line."""
    def one(t):
        k = next((i for i, c in enumerate(t) if not (c.isascii() and c.isalpha())), 0)
        return re.escape(t[k]) + ("(?<=%s)" % re.escape(t[:k + 1]) if k else "") + re.escape(t[k + 1:])
    return re.compile("|".join(one(t) if flags & re.IGNORECASE else re.escape(t) for t in texts), flags)


_SHAPE_GATES = {r: _gate(texts, r.flags & re.IGNORECASE) for r, texts in _SHAPE_TEXTS.items()}

# For each pattern of _SHAPE_TEXTS, whether a text holds one of its texts, as its gate's search answers (_SHAPE_HELD,
# which _shapes_in asks): that search, or for three patterns a test that gives its answer on every text in less time.
# scan_shapes still reads the gates for the places of the texts (_lines_at).  re's search reads a character at a time
# up to one that can start the pattern, testing each against a set where the pattern can start with several (TOKEN's
# gate: g, A, x or y), then tries the pattern there; str's `in` skips through the text in C.  On a 1-in-100 sample of
# this repository's files (4,545 texts, 161 MB) in a gVisor pod, the gates of TOKEN, PRIVATE_KEY and PRIVATE_HOST_NAME
# took 0.86, 0.12 and 0.20 s, these tests 0.29, 0.06 and 0.10 s:
# - TOKEN (one case): its six GitHub texts as one pattern, which starts with one letter, g; `in` for AKIA, AIza and
#   ya29.; and its five Slack texts as one pattern, searched only in a text that holds xox, which each of them starts
#   with (_token_held).
# - PRIVATE_KEY: `in` for its texts.
# - PRIVATE_HOST_NAME (any case): `.` and PRIVATE_SUFFIXES, but for each suffix that starts with another one
#   (.localhost, .internal.cloudapp.net), since a text that holds it holds the other.  re tries each alternative of a
#   pattern read in any case in turn, so the set of their first letters is asked first, at each `.` (the lookahead):
#   read in any case, it matches a character exactly where one of those letters does, since re folds a character the
#   same way for a set as for a letter (`ı` with i, say).  Built from PRIVATE_SUFFIXES, as the pattern and its gate
#   are, so that a suffix added there is held here too.
_GITHUB_TOKEN_TEXT = re.compile(r"g(?:h[pousr]_|ithub_pat_)")
_SLACK_TOKEN_TEXT = re.compile(r"xox[abprs]-")


def _token_held(text):
    """Whether text holds one of _SHAPE_TEXTS[TOKEN] (_SHAPE_HELD)."""
    return (_GITHUB_TOKEN_TEXT.search(text) is not None or "AKIA" in text or "AIza" in text or "ya29." in text
            or "xox" in text and _SLACK_TOKEN_TEXT.search(text) is not None)


def _private_key_held(text):
    """Whether text holds one of _SHAPE_TEXTS[PRIVATE_KEY] (_SHAPE_HELD)."""
    return any(t in text for t in _SHAPE_TEXTS[PRIVATE_KEY])


_HELD_SUFFIXES = tuple(s for s in PRIVATE_SUFFIXES if not any(s != o and s.startswith(o) for o in PRIVATE_SUFFIXES))
_SHAPE_HELD = {**{r: gate.search for r, gate in _SHAPE_GATES.items()}, TOKEN: _token_held,
               PRIVATE_KEY: _private_key_held,
               PRIVATE_HOST_NAME: re.compile(r"\.(?=[%s])(?:%s)" % (
                   "".join(re.escape(c) for c in sorted({s[0] for s in _HELD_SUFFIXES})),
                   "|".join(re.escape(s) for s in _HELD_SUFFIXES)), re.IGNORECASE).search}


def _shapes_in(text, patterns):
    """The (what, pattern) of PATTERNS that can match in TEXT: those whose _SHAPE_TEXTS it holds (_SHAPE_HELD)."""
    return [(what, r) for what, r in patterns if _SHAPE_HELD[r](text)]


def _lines_at(text, positions):
    """(number, line) of each line of text.split("\\n") that holds one of positions (offsets into text), numbered from
    1, each once and in order: the lines a rule reads of a text, found without splitting the whole of it."""
    out, no, end = [], 0, -1
    for pos in sorted(positions):
        if pos > end:
            no += 1 + text.count("\n", end + 1, pos)
            end = text.find("\n", pos)
            end = len(text) if end < 0 else end
            out.append((no, text[text.rfind("\n", 0, pos) + 1:end]))
    return out


# an `@` as every EMAIL match holds it: after a character of an address's user part, before the address's host part
# (_EMAIL_USER, _EMAIL_HOST); the `@` first, so that re's search skips from one to the next
_ADDRESS_AT = re.compile("@(?<=" + _EMAIL_USER + "@)(?=" + _EMAIL_HOST + ")")


def _address_ats(text):
    """The offset of each `@` of text that an address can hold (_ADDRESS_AT).  A proof writes many an `@name`, and its
    encoded data many an `@` between letters, which no address holds."""
    return [m.start() for m in _ADDRESS_AT.finditer(text)]


def _email_in(text):
    """Whether EMAIL.search(text) finds an address, searched on each line that holds an `@` an address can hold
    (_address_ats) alone: a match holds no line end, and its `\\b`s read the end of a line as the end of the text."""
    return any(EMAIL.search(line) for _no, line in _lines_at(text, _address_ats(text)))


# What urls.unescape or urllib.parse.unquote can change in a line: a %XX escape (two hexadecimal digits: unquote
# keeps any other `%`), and a character reference that stands for another text, which is an `&` before `#` or an
# ASCII letter.  urls.unescape replaces a match of urls.CHARREF, whose set is wider (an `&` before a digit or a
# punctuation mark is one there), by html.unescape's reading of it; and html.unescape replaces a named reference by
# an entity name's text, or by that text and the rest of the name, where every entity name starts with an ASCII
# letter, so a named reference that is no `&` before an ASCII letter stands for itself.  A numeric reference starts
# with `#`.  A line with neither is its own decoded variant (scan_shapes).  Two patterns, each led by its one
# character, which re's search skips to, where it tries every character for a pattern led by either.
_DECODES = (re.compile(r"%[0-9A-Fa-f]{2}"), re.compile(r"&[#A-Za-z]"))


def scan_shapes(text, where, source=False, internal=False, email_text=None, internal_port_lines=frozenset(),
                host_paths=True, own_library=_no_library, internal_port_source=False):
    """private-data.  Upstream copies (source=True) keep their authors'
    addresses and their own example addresses, so there only paths, keys,
    tokens and private repository names count.  In a directory no release
    carries (internal=True, internal_only) only a credential counts -- a key,
    a token and a URL's user information: the shapes that name a place are
    what the rule keeps out of a release, and these files are cut before one.
    email_text, when given, is the
    text the e-mail check reads instead: a proof's .v file with its string
    literals blanked, because an encoded payload holds random runs of an
    address's shape.  Everything else is still searched inside those strings.
    host_paths=False leaves host paths out for a change ledger, which records
    where its inputs live and is removed by release-tree; every other shape
    still counts.  own_library: a function of a line's number, the repository
    names that line may name as its private project's own library's
    (_own_library).  internal_port_source: every line may name the port's
    internal copy as owner/name, as a private project's source copy may
    (_internal_port_source); else only the lines of internal_port_lines may,
    as a repository key's value."""
    out = []
    # a key and a token are literal credential material: they count wherever they are written
    rx = [("a private key", PRIVATE_KEY), ("an access token", TOKEN)]
    repository, names = [], []
    if not internal:
        rx = ([("a host path", HOST_PATH)] if host_paths else []) + rx
        # the one shape a resolved path run is read for (below)
        repository = [("a private repository's name", REPOSITORY_PATH)]
        names = list(repository)
        if not source:
            rx += [("a private address", PRIVATE_IP)]
            names += [("a private host name", PRIVATE_HOST_NAME)]
    markdown = urls.MARKDOWN.search(where) is not None
    # the patterns this text can match in; an unescaped variant of a line, which may hold a name the text does not,
    # is asked again below
    rx_here, names_here = _shapes_in(text, rx), _shapes_in(text, names)
    table_lines = _symbol_table_lines(text, where)
    # Outside Markdown, a line gives nothing unless it holds a text of a pattern here (no such text holds a line end,
    # so its gate finds each such line in the whole text) or, where a name pattern is read (names), a variant of it
    # differs from it (_DECODES), since a variant is read for names alone: only those lines are read, each with its
    # own number.
    lines = (enumerate(text.split("\n"), 1) if markdown else _lines_at(
        text, [m.start() for _what, r in rx_here + names_here for m in _SHAPE_GATES[r].finditer(text)]
        + [m.start() for decodes in (_DECODES if names else ()) for m in decodes.finditer(text)]))
    for no, line in lines:
        # A pattern is read on a line only where its gate finds one of its texts, which it holds wherever it
        # matches: a gate is led by a character, which re's search skips to in C, where each pattern below is led
        # by a `\b` or a lookaround and re tries it at every character of the line.  A proof's data lines are long,
        # and most of them hold no text of any pattern.
        for what, r in _shapes_in(line, rx_here):
            for m in r.finditer(line):
                out.append(Finding("private-data", "%s:%d" % (where, no), what, key=_key(m.group())))
        seen, named, variants = set(), set(), [line]
        if markdown:
            variants.append(urls.unescape_markdown(line))
        variants += [urllib.parse.unquote(urls.unescape(v)) for v in variants if "%" in v or "&" in v]
        variants = list(dict.fromkeys(variants))
        # A path names where its steps lead: theorem-labs/rocq/../<name> names <name>.  Each step holds a / and each
        # segment of a resolved run is a segment of the run as written (urls.resolved), so a run without a / or without
        # the organisation's name (in any case, as REPOSITORY_PATH reads it) resolves to no repository name, and a
        # resolved run adds only the repository names this line does not name already.
        stepped = [s for v in variants if "/" in v and "theorem-labs" in v.casefold() for s in urls.resolved(v)] \
            if not internal else []
        for variant, resolved in [(v, False) for v in variants] + [(s, True) for s in dict.fromkeys(stepped)]:
            # a resolved run asks REPOSITORY_PATH alone; the line and each unescaped variant of it, the patterns it
            # can match in itself
            for what, r in repository if resolved else _shapes_in(variant, names):
                for m in r.finditer(variant):
                    if r is REPOSITORY_PATH:
                        if _github_org_page(variant, m):
                            continue
                        name = (m.group(1) or m.group(2) or m.group(3)).lower().rstrip(".").removesuffix(".git")
                        bare = m.group(1) is not None and m.group()[:1].lower() == "t"
                        if resolved and name in named:
                            continue
                        named.add(name)
                        if name in PUBLIC_REPOS or name in own_library(no) or (
                                bare and name == INTERNAL_PORT_REPO and (internal_port_source or (
                                    no in internal_port_lines and _repository_value(variant, m)))):
                            continue
                    if r is PRIVATE_HOST_NAME and (_ordinary_code_name(where, variant, m) or (
                            variant is line and (_gh_aw_docker_host(where, line, m)
                                                 or no in table_lines and _symbol_table_key(variant, m)))):
                        continue
                    if m.group().lower() not in seen:
                        seen.add(m.group().lower())
                        out.append(Finding("private-data", "%s:%d" % (where, no), what, key=_key(m.group())))
    if not source:
        mail = text if email_text is None else email_text
        # the lines that hold an `@` an address can hold (_address_ats), each with its own number
        for no, line in _lines_at(mail, _address_ats(mail)):
            for m in EMAIL.finditer(line):
                if EMAIL_OK.search(m.group()):
                    continue
                # user:password@host or user@host after a scheme's //: a URL's user information, which can be
                # a credential, and which no exception for an address clears
                if URL_USERINFO_BEFORE.search(line[:m.start()]):
                    what = "a URL's user information"
                elif internal:
                    # internal_only: a plain address names a place, and release_tree cuts the directory whole
                    # before a release, so the rule does not read one there.  A URL's user information names no
                    # place: it is a live credential wherever it is written, as a key and a token are.
                    continue
                else:
                    what = "an e-mail address"
                out.append(Finding("private-data", "%s:%d" % (where, no), what, key=_key(m.group())))
    return out


# -------------------------------------------------------------------- links

# Where a link in rendered text may go, each compared with the parsed URL (urls.parse): its scheme, host and port, and
# a prefix of its path.  ocaml/opam-repository is there because release.yaml's record of a fork build of the checker
# (images.checker_build) names the stock opam files of Rocq that the fork's are derived from, in that repository.
FIXED_URLS = ("https://github.com/google/oss-fuzz", "https://google.github.io/oss-fuzz",
              "https://rocq-prover.org", "https://github.com/rocq-prover/", "https://reuse.software",
              "https://spdx.org/", "https://www.qemu.org", "https://opam.ocaml.org",
              "https://github.com/ocaml/opam-repository")
URL = urls.URL
GHCR = re.compile(r"\bghcr\.io/theorem-labs/([a-z0-9._-]+)")
GHCR_PREFIX = "ghcr.io/theorem-labs/"   # what each match of GHCR holds: a text without it holds no image of GHCR
# The hosts GitHub serves a repository's contents from, the repository named first in the path; the API names it
# under /repos/.
GITHUB_HOSTS = ("github.com", "www.github.com", "codeload.github.com", "raw.github.com", "raw.githubusercontent.com")
WEB_SCHEMES = ("http", "https", "ws", "wss", "ftp")
NETWORK_HOST = re.compile(r"(?i)[a-z0-9._-]+|\[[0-9a-f:.]+\]")
# The dated snapshots of the Debian archive the runner image installs from
# (toolchain/runner.Dockerfile).  apt reads the archive over http, as Debian's
# own images do, and checks every index against the archive's signing key.
DEBIAN_SNAPSHOT = ("http://snapshot.debian.org/archive/debian/", "https://snapshot.debian.org/")
# The two pages AddressSanitizer's runtime carries in its .rodata strings and names in a report, which the
# comparison kit copies into a build record's evidence verbatim: the container-overflow page of the sanitizers
# wiki, and issue 189.  Each stands only as the link itself is written, character for character, and not as the
# page it opens: no other page of that repository, no query, no fragment, and no other spelling of the same page
# (another case, a port, a percent-encoded path, a dot segment).  "The link itself" is what urls.links gives
# (judge's ref): a bare URL to where the text stops carrying it, so the full stop or the bracket a report puts
# after it is not part of it, and a Markdown or an HTML destination with its escapes and character references
# decoded, which is the link GitHub builds from it.
SANITIZER_URLS = ("https://github.com/google/sanitizers/wiki/AddressSanitizerContainerOverflow",
                  "https://github.com/google/sanitizers/issues/189")
# The kit writes the runtime's output as a string literal, so the end of the printed line follows the URL as text:
# `...issues/189\n\x00`, four characters for \x00 and two for \n.  One such run at the very end, and the full stop
# a report may put before it, is not part of the page the line names, and nothing else is taken off: a backslash
# is a slash to a browser (urls.parse), so `...\..\..\evil-page` opens another page and stays a finding.
SANITIZER_TAIL = re.compile(r"\.?(?:\\(?:n|r|t|0|x[0-9a-fA-F]{2}))+$")
# Where GitHub shows a file of this repository, which its relative links resolve against: its own page, and for a
# README, the page of its directory too.
PAGE_BASE = "https://github.com/theorem-labs/oss-verify-proofs/blob/main/"
DIRECTORY_BASE = "https://github.com/theorem-labs/oss-verify-proofs/tree/main/"


def fact_urls(tree):
    out = set()

    def visit(v):
        if isinstance(v, dict):
            for x in v.values():
                visit(x)
        elif isinstance(v, list):
            for x in v:
                visit(x)
        elif isinstance(v, str) and v.startswith("https://"):
            out.add(v.rstrip("/"))

    for p in tree.projects.values():
        visit(p.data)
        for h in p.harnesses.values():
            visit(h.data)
    for f in tree.findings.values():
        visit(f.data)
    return out


def private_host(host):
    """Whether a machine host is an address that is not global, a single label, or a private suffix."""
    host = host.lower().rstrip(".")
    try:
        return not ipaddress.ip_address(host.strip("[]")).is_global
    except ValueError:
        pass
    try:
        address = socket.inet_ntoa(socket.inet_aton(host))
    except OSError:
        pass
    else:
        return not ipaddress.ip_address(address).is_global
    return "." not in host or any(host == s or host.endswith("." + s) for s in PRIVATE_SUFFIXES)


# a repository as GitHub names a fork's branch, owner:name, at the start of a path segment or after the `..` of a
# compare link's range (`main...theorem-labs:<name>:main`)
_OWNER_NAME = re.compile(r"(?:^|(?<=\.\.))theorem-labs:([^:]+)")


def theorem_repositories(u):
    """Every theorem-labs repository a parsed URL names, on any host: each path segment after a theorem-labs one
    (github.dev and vscode.dev/github/ open a repository too), each theorem-labs:<name> inside a segment
    (_OWNER_NAME), or the first segment on the organisation's Pages host, lower case."""
    parts = u.path.lower().split("/")
    out = [r.removesuffix(".git") for o, r in zip(parts, parts[1:]) if o == "theorem-labs" and r]
    out += [m.group(1).removesuffix(".git") for p in parts if "theorem-labs:" in p for m in _OWNER_NAME.finditer(p)]
    if u.host.lower().rstrip(".") == "theorem-labs.github.io" and len(parts) > 1 and parts[1]:
        out.append(parts[1].removesuffix(".git"))
    return out


def public_repository(u):
    """Whether a parsed URL is one of the public theorem-labs repositories, where GitHub serves it."""
    path = u.path.lower()
    if u.host == "api.github.com" and path.startswith("/repos/"):
        path = path[len("/repos"):]
    elif u.host not in GITHUB_HOSTS:
        return False
    parts = path.split("/")
    return len(parts) > 2 and parts[1] == "theorem-labs" and parts[2].removesuffix(".git") in PUBLIC_REPOS


def _segment_prefix(path, n):
    """Whether path[:n], a prefix of path, ends where a segment of path ends: it is the whole path, ends in /, or /
    follows it in path.  What _prefix_of asks with segment=True, and so the prefixes that admitting looks up."""
    return n == len(path) or (n > 0 and path[n - 1] == "/") or path[n] == "/"


def _prefix_of(u, allowed, segment=False):
    """Whether allowed (a URL) names the same scheme, host and port as u and a prefix of its path; with segment=True,
    a prefix that ends where a path segment ends (_segment_prefix)."""
    try:
        a = urls.parse(allowed)
    except urls.Unreadable:
        return False
    if a is None or (u.scheme, u.host, u.port) != (a.scheme, a.host, a.port) or not u.path.startswith(a.path):
        return False
    return not segment or _segment_prefix(u.path, len(a.path))


def sanitizer_url(ref):
    """Whether a link (ref, as urls.links read it) names one of the two pages ASan's runtime prints: written
    exactly as SANITIZER_URLS writes it, or with the one escaped tail the comparison kit's quoted output leaves
    after it (SANITIZER_TAIL).  Nothing else is taken off either end."""
    return bool(ref) and (ref in SANITIZER_URLS or SANITIZER_TAIL.sub("", ref, count=1) in SANITIZER_URLS)


def judge(u, known, strict=True, full=True, ref=None, own_library=frozenset()):
    """Whether a parsed link (urls.parse) may stay: it must not name a machine on a private network or a theorem-labs
    repository that is not public, but own_library's (the names the link's line may name as its private project's own
    library: _own_library).  A full link in rendered text, docs and facts (strict) must also be https and be
    one of ours, OSS-Fuzz's, one the facts record, or one of the two pages ASan's runtime prints, written as
    sanitizer_url wants it: ref, the link urls.links read, not the page it opens.  A link that opens nothing
    (None) is judged by its text alone."""
    if u is None:
        return True
    if u.host and (u.scheme in WEB_SCHEMES or NETWORK_HOST.fullmatch(u.host)) and private_host(u.host):
        return False
    if any(r not in PUBLIC_REPOS and r not in own_library for r in theorem_repositories(u)):
        return False
    if public_repository(u):
        return True
    if not (strict and full) or any(_prefix_of(u, d) for d in DEBIAN_SNAPSHOT):
        return True
    if u.scheme != "https":
        return False
    return (sanitizer_url(ref) or any(_prefix_of(u, f) for f in FIXED_URLS)
            or any(_prefix_of(u, k, segment=True) for k in known))


def link_strict(rel):
    """Rendered text, docs and facts: everything but the tools (tools/, and dev/enroll/, the enrollment scripts'
    place outside it), the tests, the workflows and the Buck2 build (buck2/, workflow_steps/ and the root's BUCK,
    .buckconfig and .buckroot: a lock file's registry URLs, a release URL in the wrapper), whose links are code, not
    content."""
    return not (rel.startswith(("tools/", "dev/enroll/", "tests/", ".github/", "buck2/", "workflow_steps/"))
                or rel in ("BUCK", ".buckconfig", ".buckroot"))


def _bases(where):
    bases = [PAGE_BASE + where]
    if os.path.basename(where).lower().startswith("readme"):
        bases.append((DIRECTORY_BASE + os.path.dirname(where)).rstrip("/"))
    return [urls.parse(b) for b in bases]


def link_targets(text, where):
    """(link, target) of each link a reader can follow in text, the file at where (urls.links): an absolute URL alone,
    and a Markdown or HTML link against each page that shows the file (_bases), in that order.  target is what a
    browser opens for it (urls.parse): None for a link that opens nothing, and False for one that urls.parse cannot
    read for sure.  What scan_links judges, and what write_inputs asks of the facts' URLs for a project's files.  A
    text that is not Markdown holds a link only as an absolute URL (urls.links), whose `://` it then holds: a text
    without one is not searched."""
    markdown = bool(urls.MARKDOWN.search(where))
    if not markdown and "://" not in text:
        return
    bases = None
    for link in urls.links(text, markdown):
        if link.kind == "link":
            bases = bases or _bases(where)
        for base in (bases if link.kind == "link" else [None]):
            try:
                target = urls.parse(link.ref, base)
            except urls.Unreadable:
                target = False
            yield link, target


def scan_links(text, where, known, strict=True, own_library=_no_library):
    """links.  Every link a reader can follow (link_targets), judged by what a browser opens for it: an absolute URL
    alone, a Markdown or HTML link against each page that shows the file, and another reading of the same text
    (GitHub's extent of a bare URL, the text with character references decoded, a line of Markdown as GitHub shows
    its text) for privacy only.  A URL urls.parse cannot read for sure is refused wherever this rule reads; one that
    opens nothing, only in rendered text, docs and facts (strict), and only as an absolute URL.  One finding per line
    and target.  own_library: as scan_shapes takes it, of the link's line.  A text holds an image of GHCR only after
    its prefix: a text without it is not searched for one."""
    out, reported, judged = [], set(), set()
    for link, target in link_targets(text, where):
        key = (link.line, link.ref if target is None or target is False else str(target))
        if (key, link.kind == "reading") in judged:
            continue
        judged.add((key, link.kind == "reading"))
        if target is False:
            ok = False
        elif target is None:
            ok = link.kind != "url" or not strict
        else:
            ok = judge(target, known, strict, full=link.kind != "reading", ref=link.ref,
                       own_library=own_library(link.line))
        if not ok and key not in reported:
            reported.add(key)
            out.append(Finding("links", "%s:%d" % (where, link.line),
                               "a link that is not on the allowlist: %s" % link.text))
    for no, line in enumerate(text.split("\n") if GHCR_PREFIX in text else (), 1):
        for m in GHCR.finditer(line):
            if not m.group(1).startswith("oss-fuzz-theorems-"):
                out.append(Finding("links", "%s:%d" % (where, no), "an image that is not one of ours: %s" % m.group()))
    return out


def fact_url_index(known):
    """{(scheme, host, port, path): [each URL of known that urls.parse reads so]}: what _prefix_of compares of an
    allowed URL, for admitting."""
    index = {}
    for k in known:
        try:
            a = urls.parse(k)
        except urls.Unreadable:
            continue
        if a is not None:
            index.setdefault((a.scheme, a.host, a.port, a.path), []).append(k)
    return index


def admitting(u, index):
    """Each URL of index (fact_url_index) k with _prefix_of(u, k, segment=True), for the parsed link u: the URLs that
    judge finds among the facts' for u.  Such a k has u's scheme, host and port, and a path that is a prefix of u's that
    _segment_prefix admits; so only those prefixes are looked up."""
    path = u.path
    for n in range(len(path) + 1):
        if _segment_prefix(path, n):
            yield from index.get((u.scheme, u.host, u.port, path[:n]), ())


# ------------------------------------------------------------------- proofs

# The commands of Rocq 9.2 that write a file a string literal names, each seen in rocq compile, which leaves the file in
# its working directory: Print Universes and Print Sorted Universes ('Universes written to file'), with the file name
# after an optional Subgraph ( ... ), whose names may be strings too, and an optional With or Without Constraint Sources
# (Print Grammar printable); and the control flag Profile with a file name, before a command, which writes <file>.json.
# Without the string each prints to the log alone and writes nothing, so each is matched only with its string, in the
# code with its comments blanked and its string literals' quotes kept (_quotes_kept).  Each is (its word, its pattern):
# every match of the pattern holds the word, so a text that holds no word holds no match (_quotes_kept's shortcut).
_FILE_NAMED_COMMANDS = (
    ("Universes", (r'Print\s+(?:Sorted\s+)?Universes(?=(?:\s+Subgraph\s*\((?:[^()"]|"[^"]*")*\))?'
                   r'(?:\s*\bWith(?:out)?\s+Constraint\s+Sources)?\s*")')),
    ("Profile", r'Profile(?=\s*")'))
_FILE_NAMED = "|".join(pattern for _word, pattern in _FILE_NAMED_COMMANDS)
_FILE_NAMED_WORDS = tuple(word for word, _pattern in _FILE_NAMED_COMMANDS)
# The proofs rule refuses each of them wherever it stands in the code, as it refuses a word of FORBIDDEN_IN_PROOFS,
# so Show Ltac Profile "<prefix>", which prints the Ltac profile and writes nothing, is refused with Profile
# "<file>".  scan_proof matches FILE_NAMED_IN_PROOFS over _quotes_kept, where the commands see their string:
# FORBIDDEN_IN_PROOFS cannot hold them, since the rules match it on the text with each string blanked, its quotes
# too (_Strip, _rule_word_matches).
FILE_NAMED_IN_PROOFS = re.compile(r"\b(?:" + _FILE_NAMED + r")\b")


def _blank(piece):
    """rocq.strip's blanking of a comment's or a string literal's piece, _BLANK.sub(" ", piece): each character a
    space but a line end, built a line at a time."""
    if "\n" not in piece:
        return " " * len(piece)
    return "\n".join(" " * len(line) for line in piece.split("\n"))


class _Strip:
    """rocq.strip of one Rocq text in each variant the rules ask for: strip(comments, strings) is rocq.strip(text,
    comments, strings).  The text is lexed once (rocq.tokens), at the first ask, and each variant is built at its own
    first ask; a piece is blanked a line at a time (_blank), where rocq.strip's regular expression takes a character at
    a time, which was most of its cost.  sentences() and words() are what the proof rules read of strip(), each found
    once, at its first ask.  scan_file gives one to each rule that reads its text stripped."""

    def __init__(self, text):
        self.text, self._tokens, self._variants = text, None, {}
        self._sentences = self._words = None
        self._leads = {}

    def __call__(self, comments=True, strings=True):
        variant = self._variants.get((comments, strings))
        if variant is None:
            if self._tokens is None:
                self._tokens = list(rocq.tokens(self.text))
            variant = self._variants[comments, strings] = "".join(
                _blank(piece) if (strings and kind == "string") or (comments and inside) else piece
                for kind, piece, inside in self._tokens)
        return variant

    def sentences(self):
        """Where each sentence of strip() starts (_sentence_starts)."""
        if self._sentences is None:
            self._sentences = _sentence_starts(self())
        return self._sentences

    def words(self):
        """The matches of the patterns of _RULE_WORDS in _apart(strip()), at strip()'s offsets (_rule_word_matches)."""
        if self._words is None:
            self._words = _rule_word_matches(self())
        return self._words

    def lead(self, at):
        """The typed lead of the sentence holding at, bounded by that sentence and cached for every rule."""
        starts = self.sentences()
        i = bisect.bisect_right(starts, at)
        if i not in self._leads:
            self._leads[i] = _Lead(self(), starts[i - 1], starts[i] if i < len(starts) else len(self.text))
        return self._leads[i]


# The first word of each alternative is a word of _RULE_WORDS below, or starts with one (Conjectures with Conjecture):
# the rules match this pattern only where one of those words starts (_rule_word_matches), so an alternative led by
# another word would never be tried.
# Conjectures is refused only where no `.` follows it: the keyword always takes a name or a binder after it, and a `.`
# after the word makes it a module's name or a qualified name (`Module Conjectures.`, `End Conjectures.`,
# `Conjectures.x`).  Proof libraries here name a module Conjectures.
FORBIDDEN_IN_PROOFS = re.compile(
    r"\b(?:Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures(?!\s*\.)|Admitted|admit|give_up"
    r"|Declare\s+ML\s+Module"
    r"|Declare\s+(?:Instance|Module)|Admit\s+Obligations"   # each declares an axiom wherever it stands
    r"|Redirect|Add\s+(?:Rec\s+)?LoadPath|Add\s+ML\s+Path|(?:Separate\s+|Recursive\s+)?Extraction"
    r"|Unset\s+(?:\w+\s+)*Checking|bypass_check|ReadFile(?:Bytes|Int63|String)|Locate\s+File)\b"
    r"|\bPrimitive\s+\w+\s*:"                      # a primitive declaration, not Set Primitive Projections
    r"|\bRegister\s+(?:Inline\s+)?[\w.]+\s+as\b")
# An attribute that prints a note of the file's choosing wherever its constant is used: deprecated and warn.  The note
# can print the line oft check's audit takes for an empty list of assumptions (the Verified Linux team's report,
# 2026-10-29).  Strings are blanked first, so `#[warnings="-deprecated"]`, which silences warnings, is not one.  The
# command form, `Attributes deprecated(...).`, sets them for the whole file; it is refused below, as a sentence.
NOTE_ATTRIBUTE = re.compile(r"#\[[^\]]*?\b(deprecated|warn)\b")
# Variable, Hypothesis and Context are a Section's assumptions, which End turns into arguments; outside any Section
# each is a #[local] Axiom or Parameter of the file.  A sentence's first word, after its control flags, attributes and
# legacy attributes, identifies Section, Module (not `Module M := N.`, an alias) and End (_Lead.opens).  Under
# the control flag Fail or Succeed it opens or closes nothing: Rocq runs that sentence and then undoes it, so neither
# `Succeed Section S.` nor `Fail Section S.` (which succeeds inside a proof, where Section is an error) opens one.  The
# flag is a control word, never an attribute: `#[Fail] End S.` closes the Section (Rocq only warns of an unsupported
# attribute, and a proof can silence that warning).  A flag joined to a Timeout's number counts too: Rocq ends the
# number where its digits end (_TIMEOUT_NUMBER), so `Timeout 5Succeed Section S.` is `Timeout 5 Succeed Section S.`.
# A flag is a piece of the lead of its own (_LEAD_PIECES), never a part of a goal selector, whose name is
# data: `[Fail']:{` undoes nothing.  Section and Module open only after Rocq's blanks, a byte-order mark, Timeouts and
# flags but Export, which before a name is the Export command (`Export Section S.` exports modules Section and S).
# After a bullet, a brace or a goal selector a proof is open, where Rocq opens neither, so none opens there, whatever
# notation the text stands for (`Tactic Notation "[x]:{" "Section"`).  After an attribute Rocq opens one, but lint
# takes no attributed Section or Module for a scope (docs/proving.md).  End closes the innermost block after any lead
# but one with Fail or Succeed.  _SECTION_WORD and _BLOCK_WORD take a word only where no `'`, word character or
# character from U+0080 up follows it, as a flag word (_LEAD_PIECES): Rocq's identifiers go on with Unicode letters,
# digits and marks, and `\b` holds before a mark (`Section` and U+0323 is a name, not Section).
# Rocq's blanks are a space, a tab, a CR and a LF (_BLANKS, the body of a character class).  Rocq reads U+00A0 as a
# letter, so `\u00a0Section` is one name (a tactic, after `Tactic Notation "\u00a0Section" ident(x)`) and
# `\u00a0Section S.` opens no Section, and it reads VT, FF and the rest of re's `\s` as no blank.  So between two
# words of a sentence, and two tokens of a notation's string, lint takes only Rocq's blanks, never `\s`; but a
# pattern each of whose matches is a refusal may take `\s` between two words: a wider class only refuses more.
_BLANKS = r" \t\r\n"
# Reset goes back in the file (`Section S. Reset S.` leaves no Section open, and rocq compile accepts it), so it is
# refused, but for `Reset Ltac Profile`, which only clears a profile; and so is Attributes, the command form of the
# note attributes.
_SECTION_WORD = re.compile(r"(Section|Module|End|Variables?|Hypothes[ie]s|Context|Reset|Attributes)(?![\w'\x80-\U0010ffff])")
_LTAC_PROFILE = re.compile(rf"[{_BLANKS}]+Ltac[{_BLANKS}]+Profile\b")


def _assumptions_outside_sections(strip, where, what="a proof"):
    """The proofs rule's findings on the words of _SECTION_WORD in the Rocq text of strip (a _Strip).  A sentence counts
    by its first word after its lead (_COMMAND_LEAD), so each place _SECTION_WORD matches counts, in the text's order,
    when its sentence's lead ends there; no other sentence is read, and the lead of each sentence read is matched
    once, at its first word.

    A word that a word character precedes is no candidate (_rule_word_matches leaves it out), and none is needed: a
    lead ends at its sentence's start, which is the text's start or a blank (the `.` of _SENTENCE_DOT has one after it),
    after a byte-order mark, which _COMMAND_LEAD takes before the pieces and not as one of them, or after one of its
    pieces (_LEAD_PIECES): Rocq's blanks, a bullet or brace of `[-+*{}]`, the `]` of an attribute, the `{` of a goal
    selector, a flag word, after which no word starts, since no word character follows it, or a Timeout's number, which
    _apart blanks where a letter follows it."""
    out, opened = [], []
    stripped = strip()
    line = _line_counter(stripped)
    for m in strip.words()[_SECTION_WORD]:
        lead = strip.lead(m.start())
        stop = lead.stop
        if lead.end != m.start():
            continue
        word = m.group(1)
        if word == "Reset":
            if not _LTAC_PROFILE.match(stripped, m.end()):
                out.append(Finding("proofs", "%s:%d" % (where, line(m.start())), "'Reset' goes back in the file, "
                                   "past an open Section too, which is not allowed in %s" % what))
            continue
        if word == "Attributes":
            out.append(Finding("proofs", "%s:%d" % (where, line(m.start())), "'Attributes' sets attributes of the "
                               "whole file (a deprecated or warn note prints wherever it is used), which is not "
                               "allowed in %s" % what))
            continue
        if word in ("Section", "Module", "End") and not lead.opens(word):
            continue
        if word == "Section":
            opened.append(word)
        elif word == "Module":
            if ":=" not in stripped[m.end():stop]:
                opened.append(word)
        elif word == "End":
            if opened:
                opened.pop()
        elif "Section" not in opened:
            out.append(Finding("proofs", "%s:%d" % (where, line(m.start())),
                               "%r outside a Section declares an axiom, which is not allowed in %s" % (word, what)))
    return out


# A sealed tie (OSSV-523; Verification v131's C6): `Module Type X_seal_t.`, each sentence of which is a field,
# `Parameter <name> : <type>.`, and right after its End, `Module X_seal : X_seal_t.`, which ascribes the
# type opaquely and defines each field by a Definition, Fixpoint, Lemma or Theorem of its own.  Such a Parameter is a
# field that a module of the file implements, no axiom, so the proofs rule passes it: Rocq checks the module against the
# type, and each theorem's Print Assumptions, which oft check's audit reads, still names any axiom that enters.  No other
# Parameter passes: none outside a module type; none of a type that no module implements, or that one implements
# transparently (`<:`), or that a functor implements, or a module that leaves a field undefined (an `Include X_seal_t.`
# there declares it); and none of a type whose name stands anywhere but in those three sentences (a functor's argument,
# a `Declare Module`, an Include).  None of the sentences named here, nor the module's End, has a flag, an attribute
# or a legacy attribute.
_SEAL_TYPE = re.compile(rf"Module[{_BLANKS}]+Type[{_BLANKS}]+(\w+_seal_t)[{_BLANKS}]*\.")
_SEAL_MODULE = re.compile(rf"Module[{_BLANKS}]+(\w+_seal)[{_BLANKS}]*:[{_BLANKS}]*(\1_t)[{_BLANKS}]*\.")
_SEAL_FIELD = re.compile(rf"Parameter[{_BLANKS}]+([^\W\d][\w']*)[{_BLANKS}]*:(?!=)")
_SEAL_DEFINITION = re.compile(rf"(?:Definition|Fixpoint|Lemma|Theorem)[{_BLANKS}]+([^\W\d][\w']*)(?![\w'])")
_BLOCK_WORD = re.compile(rf"(Section|Module|End)(?![\w'\x80-\U0010ffff])(?:[{_BLANKS}]+Type\b)?"
                         rf"(?:[{_BLANKS}]+(?:Import|Export)\b)?[{_BLANKS}]*([^\W\d][\w']*)?")


class _Block:
    """An open block of _sealed_parameters: seal, its match of _SEAL_TYPE or _SEAL_MODULE, else None; names, a type's
    fields (name: where its Parameter starts) or the names a module defines; plain, whether a type holds fields alone;
    types, the type whose End is its last sentence, holding fields alone (name: its fields), kept while the module that
    the next sentence opens is open; name, the name it opened with (None for the file's own)."""

    __slots__ = ("seal", "names", "plain", "types", "name")

    def __init__(self, seal, name):
        self.seal, self.names, self.plain, self.types, self.name = seal, {}, True, {}, name


def _sealed_parameters(strip):
    """Where each Parameter of a sealed tie (_SEAL_TYPE) starts in the Rocq text of strip (a _Strip): the matches of
    FORBIDDEN_IN_PROOFS that the proofs rule passes.  Blocks open and close as _assumptions_outside_sections reads
    them, and each End must name the innermost block: where one does not, or a `Module` sentence has both `:=` and
    `with` (`Module A <: T with Definition t := nat.` opens a module, which the test of `:=` takes for an alias), none
    passes.  A module implements only the type whose End is the sentence before it, so that nothing between them (an
    Import) rebinds the type's name; each identifier of the text is counted once, at the first such module."""
    stripped, starts, sealed, counts = strip(), strip.sentences(), set(), None
    blocks = [_Block(None, None)]   # each open block, the innermost last
    for s, stop in zip(starts, starts[1:] + [len(stripped)]):
        lead = strip.lead(s)
        at, top, bare = lead.end, blocks[-1], lead.bare
        word = _BLOCK_WORD.match(stripped, at, stop)
        if word and lead.opens(word.group(1)):
            if word.group(1) == "End":
                if top.name is not None and word.group(2) == top.name:
                    block = blocks.pop()
                    seal, types = bare and block.seal, blocks[-1].types
                    if seal and seal.re is _SEAL_TYPE and block.plain:
                        types[seal.group(1)] = block.names
                    elif seal and seal.re is _SEAL_MODULE:
                        fields = types.get(seal.group(2))
                        if fields and fields.keys() <= block.names.keys():
                            counts = counts or collections.Counter(re.findall(r"[\w']+", stripped))
                            if counts[seal.group(2)] == 3:
                                sealed.update(fields.values())
                    continue
                return set()   # an End that closes no block read here, or not the innermost one: tracking is lost
            if word.group(1) == "Section" or ":=" not in stripped[word.end():stop]:
                seal = bare and (_SEAL_TYPE.fullmatch(stripped, at, stop) or _SEAL_MODULE.fullmatch(stripped, at, stop))
                if not (seal and seal.re is _SEAL_MODULE and seal.group(2) in top.types):
                    top.types.clear()
                blocks.append(_Block(seal or None, word.group(2)))
                top.plain = False
                continue
            if re.search(r"\bwith\b", stripped[word.end():stop]):
                return set()
        top.types.clear()
        if top.seal is not None:
            named = bare and (_SEAL_FIELD if top.seal.re is _SEAL_TYPE else _SEAL_DEFINITION).match(stripped, at, stop)
            if named:
                top.names[named.group(1)] = at
            elif top.seal.re is _SEAL_TYPE:
                top.plain = False
    return sealed


# Generated from the installed libraries by Proofs.test_library_module_type_list; one last name part per line.
LIBRARY_MODULE_TYPES = frozenset(
    """
ALLOC_CFG
ALLOWED_EXITS
AddSubMul
AddSubMul'
AddSubMulNotation
BUDGETS
Bits
Bits'
BitsNotation
BoolOrdSpecs
BoolOrderFacts
BooleanDecidableType
BooleanDecidableType'
BooleanEqualityType
BooleanEqualityType'
CmpNotation
CmpSpec
CompareBasedOrder
CompareBasedOrderFacts
CompareFacts
CyclicType
DISTRIBUTION
DecStrOrder
DecStrOrder'
DecidableSet
DecidableType
DecidableType'
DecidableTypeBoth
DecidableTypeBoth'
DecidableTypeFull
DecidableTypeFull'
DecidableTypeOrig
DecidableTypeOrig'
DivMod
DivMod'
DivModNotation
DivideNotation
Eq
Eq'
EqLe
EqLe'
EqLeNotation
EqLt
EqLt'
EqLtLe
EqLtLe'
EqLtLeNotation
EqLtNotation
EqNotation
EqbNotation
EqbSpec
EqdepElimination
EqualityType
EqualityType'
EqualityTypeBoth
EqualityTypeBoth'
EqualityTypeOrig
EqualityTypeOrig'
EuclidSpec
Gcd
GenericSgn
HasAbs
HasBoolOrdFuns
HasBoolOrdFuns'
HasCmp
HasCompare
HasEq
HasEqBool
HasEqDec
HasEqb
HasLe
HasLeb
HasLt
HasLtb
HasMax
HasMin
HasMinMax
HasOrdOps
HasSgn
HasUsualEq
HasWOps
IMAGE_WF
IN
InfoTyp
Int
IsAddSubMul
IsEq
IsEqOrig
IsNZDomain
IsNZOrd
IsOneTwo
IsOpp
IsStrOrder
IsTotalOrder
LeBool
LeBool'
LeIsLtEq
LeNotation
LebIsTotal
LebIsTransitive
LebNotation
LebSpec
Log2
LtBool
LtBool'
LtIsTotal
LtLeNotation
LtNotation
LtbNotation
LtbSpec
MSetInterface_S_Ext
MSetRemoveMin
MakeRaw
MemImage
MiniDecidableType
MiniOrderedType
NAxiom
NAxiomsFullSig
NAxiomsFullSig'
NAxiomsMiniSig
NAxiomsMiniSig'
NAxiomsRec
NAxiomsRecSig
NAxiomsRecSig'
NAxiomsSig
NAxiomsSig'
NBasicProp
NBitsProp
NDivProp
NDivProp0
NDivPropPrivate
NDivSpecific
NExtraPreProp
NExtraProp
NExtraProp0
NGcdProp
NLcmProp
NLcmProp0
NLcmPropPrivate
NLog2Prop
NMaxMinProp
NParityProp
NPowProp
NSubProp
NZAddOrderProp
NZAddProp
NZAxiomsSig
NZAxiomsSig'
NZBaseProp
NZBasicFunsSig
NZBasicFunsSig'
NZBits
NZBits'
NZBitsSpec
NZDecOrdAxiomsSig
NZDecOrdAxiomsSig'
NZDecOrdSig
NZDecOrdSig'
NZDiv
NZDiv'
NZDivProp
NZDivSpec
NZDivSpec0
NZDomainSig
NZDomainSig'
NZGcd
NZGcd'
NZGcdSpec
NZLog2
NZLog2Prop
NZLog2Spec
NZMulOrderProp
NZMulProp
NZOrd
NZOrd'
NZOrdAxiomsSig
NZOrdAxiomsSig'
NZOrdSig
NZOrdSig'
NZOrderProp
NZParity
NZParityProp
NZPow
NZPow'
NZPowProp
NZPowSpec
NZProp
NZSqrt
NZSqrt'
NZSqrtProp
NZSqrtSpec
NZSqrtUpProp
NZSquare
Nop
OMNI_SPEC
OMNI_SPEC_ERROR_FREE
OneTwo
OneTwo'
OneTwoNotation
Opp
Opp'
OppCstNotation
OppNotation
Ops
OrderFunctions
OrderFunctions'
OrderedType
OrderedType'
OrderedTypeAlt
OrderedTypeFull
OrderedTypeFull'
OrderedTypeOrig
OrderedTypeWithLeibniz
Pow
Pow'
PowNotation
PredSortOfSimplSignature
PrivateBitwiseSpec
ProofIrrelevance
Props
QuotRem
QuotRem'
QuotRemNotation
QuotRemSpec
RawSets
RbaseSymbolsSig
RinvSig
S
SPEC
SPEC_ABORT
SPEC_BUDGETS
SPEC_BUDGETS_ABORT
SPEC_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_BUDGETS_EITHER
SPEC_BUDGETS_HWCAP_RV64GC
SPEC_BUDGETS_HWCAP_RV64GCV
SPEC_CFG
SPEC_EITHER
SPEC_ERROR_FREE
SPEC_ERROR_FREE_ABORT
SPEC_ERROR_FREE_BUDGETS
SPEC_ERROR_FREE_BUDGETS_ABORT
SPEC_ERROR_FREE_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_ERROR_FREE_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_ERROR_FREE_BUDGETS_EITHER
SPEC_ERROR_FREE_BUDGETS_HWCAP_RV64GC
SPEC_ERROR_FREE_BUDGETS_HWCAP_RV64GCV
SPEC_ERROR_FREE_CFG
SPEC_ERROR_FREE_EITHER
SPEC_ERROR_FREE_HWCAP_RV64GC
SPEC_ERROR_FREE_HWCAP_RV64GCV
SPEC_ERROR_FREE_SCFG
SPEC_ERROR_FREE_SCFG_ABORT
SPEC_ERROR_FREE_SCFG_BUDGETS
SPEC_ERROR_FREE_SCFG_BUDGETS_ABORT
SPEC_ERROR_FREE_SCFG_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_ERROR_FREE_SCFG_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_ERROR_FREE_SCFG_BUDGETS_HWCAP_RV64GC
SPEC_ERROR_FREE_SCFG_BUDGETS_HWCAP_RV64GCV
SPEC_ERROR_FREE_SCFG_EITHER
SPEC_HALTS_ALLOWED
SPEC_HALTS_ALLOWED_SCFG
SPEC_HALTS_ALLOWED_SCFG_BUDGETS
SPEC_HWCAP_RV64GC
SPEC_HWCAP_RV64GCV
SPEC_PATCH_CLASSIFY
SPEC_PATCH_CLASSIFY_ERROR_FREE
SPEC_PATCH_CLASSIFY_SCFG
SPEC_PATCH_CLASSIFY_SCFG_ERROR_FREE
SPEC_PATCH_CLASSIFY_SCFG_ERROR_FREE_HWCAP_RV64GC
SPEC_PATCH_CLASSIFY_SCFG_ERROR_FREE_HWCAP_RV64GCV
SPEC_PATCH_CLASSIFY_SCFG_HWCAP_RV64GC
SPEC_PATCH_CLASSIFY_SCFG_HWCAP_RV64GCV
SPEC_SCFG
SPEC_SCFG_ABORT
SPEC_SCFG_BUDGETS
SPEC_SCFG_BUDGETS_ABORT
SPEC_SCFG_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_SCFG_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_SCFG_BUDGETS_HWCAP_RV64GC
SPEC_SCFG_BUDGETS_HWCAP_RV64GCV
SPEC_SCFG_EITHER
SPEC_SV39
SPEC_SV57
SPEC_VA_ANY
SPURIOUS_CFG
SWithLeibniz
Sdep
Sets
SetsOn
Sfun
Sord
Sqrt
Sqrt'
SqrtNotation
StrOrder
StrOrder'
TotalLeBool
TotalLeBool'
TotalOrder
TotalOrder'
TotalTransitiveLeBool
TotalTransitiveLeBool'
Typ
TypElt
UNDER_REL
UsualBoolEq
UsualDecStrOrder
UsualDecStrOrder'
UsualDecidableType
UsualDecidableTypeBoth
UsualDecidableTypeFull
UsualDecidableTypeOrig
UsualEq
UsualEqualityType
UsualIsEq
UsualIsEqOrig
UsualOrderedType
UsualOrderedType'
UsualOrderedTypeFull
UsualOrderedTypeFull'
UsualStrOrder
UsualStrOrder'
UsualTotalOrder
UsualTotalOrder'
WOps
WRawSets
WS
WSets
WSetsOn
WSfun
ZAxiom
ZAxiomsMiniSig
ZAxiomsMiniSig'
ZAxiomsSig
ZAxiomsSig'
ZBasicProp
ZBitsProp
ZDecAxiomsSig
ZDecAxiomsSig'
ZDiv
ZDiv'
ZDivProp
ZDivSpecific
ZEuclid
ZExtraProp
ZGcdProp
ZLcmProp
ZMaxMinProp
ZMulOrderProp
ZParityProp
ZPowProp
ZQuot
ZQuot'
ZQuotProp
ZSgnAbsProp
ZeroSuccPred
ZeroSuccPred'
ZeroSuccPredNotation
""".split()
)
_MODULE_SENTENCE = re.compile(r"(?:Include|Module)(?![\w'\x80-\U0010ffff])|<\+")
_MODULE_TYPE_SENTENCE = re.compile(rf"Module[{_BLANKS}]+Type(?![\w'\x80-\U0010ffff])")
# _Strip blanks comments and strings.  Universe annotations stay code, as removing `@{...}` lets a notation token such
# as '@{|' hide a listed name up to a later `}`.  A name joins its parts around dots before its last part is tested.
_MODULE_NAME = re.compile(rf"(?<![\w'])[^\W\d][\w']*(?:[{_BLANKS}]*\.[{_BLANKS}]*[^\W\d][\w']*)*")


def _module_type_sentences(strip, where, what="a proof"):
    """Refuse a listed or sealed module type in an Include, a Module Type sentence holding `:=` or one holding `<+`.
    what: what the file is in each finding's words, as scan_proof takes it (a proof, or a shape file)."""
    stripped = strip()
    if "Include" not in stripped and "Module" not in stripped and "<+" not in stripped:
        return []
    out, starts, seen = [], strip.sentences(), set()
    line = _line_counter(stripped)
    for m in _MODULE_SENTENCE.finditer(stripped):
        i = bisect.bisect_right(starts, m.start())
        lead = strip.lead(m.start())
        if i in seen or m.group() != "<+" and lead.end != m.start():
            continue
        sentence = stripped[lead.end : lead.stop]
        if m.group() == "Module" and not (_MODULE_TYPE_SENTENCE.match(sentence) and ":=" in sentence):
            continue  # a `<+` in this sentence, if it holds one, reads it
        seen.add(i)
        for name in _MODULE_NAME.finditer(sentence):
            last = name.group().rsplit(".", 1)[-1].strip()
            if last in LIBRARY_MODULE_TYPES or last.endswith("_seal_t"):
                shown = " ".join(name.group().split())
                out.append(
                    Finding(
                        "proofs",
                        f"{where}:{line(lead.end)}",
                        f"this sentence names the module type {shown!r}, whose Parameters it can declare as "
                        f"axioms, which is not allowed in {what}",
                    )
                )
                break
    return out


# The commands that make a compile read a file: Load, Cd (which moves where Load and Extra Dependency look) and Extra
# Dependency.  Load and Cd are commands only where a sentence starts (the file's start, after a `.` and white space,
# or after a proof-mode bullet or brace), after any control flags (Time, Fail, Timeout 5, ...), attributes (#[...])
# and legacy attributes (Local, Program, ...); elsewhere they are ordinary names, such as the model's instruction
# constructor `Load`.  Extra Dependency is two keywords anywhere.  Every pattern runs over the whole text with comments
# and strings blanked, so a command split across lines is found.  The first word of each alternative is a word of
# _RULE_WORDS below, as FORBIDDEN_IN_PROOFS' are: _file_commands matches this pattern only where one of those words
# starts.
FILE_WORDS = re.compile(r"\b(?:(Load|Cd)|(Extra\s+Dependency))\b")
# A Timeout's number as Rocq reads it: `0x` and all the hexadecimal digits and `_` after it, or digits and `_`, each
# read whole.  Rocq ends the number there, so a word or another Timeout may follow it with no white space between:
# `Timeout 5Timeout 6Axiom` is `Timeout 5 Timeout 6 Axiom`.  So a lead takes each Timeout (_COMMAND_LEAD),
# and the rules' word scan reads the text with each such number that a letter follows blanked (_apart): white space
# stands before the number, so it starts a token wherever it stands, and so does the letter after it.
_TIMEOUT_NUMBER = r"(?:0[xX][0-9a-fA-F_]+(?![0-9a-fA-F_])|(?!0[xX])[0-9][0-9_]*(?![0-9_]))"
_TIMEOUT_JOINED = re.compile(rf"(Timeout[{_BLANKS}]+)({_TIMEOUT_NUMBER})(?=[A-Za-z])")
# The pieces of a lead, by kind: a blank of Rocq's, a bullet or brace, an attribute, a Timeout and its number
# (TIMEOUT_COMMAND), a goal selector and its brace, and a flag word.  A selector's name and an attribute's contents are
# data, never flag words.  A byte-order mark may stand first.  A flag word is one that no `'`, word character or
# character from U+0080 up follows: `Fail` and U+0323 is a name, and a symbol from U+0080 up, an arrow for one, right
# after a flag makes a sentence Rocq 9.2 rejects.  Rocq takes flags, attributes, then legacy attributes; taking them in
# any order also reads sentences Rocq rejects.
_LEAD_PIECES = {"space": rf"[{_BLANKS}]", "proof": r"[-+*{}]", "attribute": r"#\[[^\]]*\]",
                "timeout": rf"Timeout[{_BLANKS}]+{_TIMEOUT_NUMBER}",
                "selector": rf"(?:\d\w*(?:[{_BLANKS}]*[-,][{_BLANKS}]*\d\w*)*|\[[{_BLANKS}]*[^{_BLANKS}\[\]]+"
                            rf"[{_BLANKS}]*\]|!|all|par)[{_BLANKS}]*:[{_BLANKS}]*\{{",
                "flag": r"(?:Time|Instructions|Profile|Redirect|Fail|Succeed"
                        r"|Local|Global|Export|Polymorphic|Monomorphic|Cumulative|NonCumulative|Private|Program)"
                        r"(?![\w'\x80-\U0010ffff])"}
_COMMAND_LEAD = re.compile(r"\ufeff?(?:%s)*" % "|".join(_LEAD_PIECES.values()))
_LEAD_PIECE = re.compile("|".join("(?P<%s>%s)" % piece for piece in _LEAD_PIECES.items()))


class _Lead:
    """The lead of the sentence of code from start to stop (_COMMAND_LEAD), never read past stop, so a `#[` or a `[`
    that only a later sentence closes is no piece of it; _Strip.lead caches one for each sentence.  end: where it ends;
    stop: the stop given, where the sentence ends (_assumptions_outside_sections reads a Module sentence up to it);
    bare: whether it holds nothing but Rocq's blanks; undone: whether a flag of it is Fail or Succeed; structural:
    whether it holds only Rocq's blanks, a byte-order mark, Timeouts and flags but Export, so that a Section or Module
    may open after it (lint takes no attributed one for a scope, though Rocq does); timeouts: each Timeout's start."""
    def __init__(self, code, start, stop):
        lead = _COMMAND_LEAD.match(code, start, stop)
        self.end, self.stop, self.bare = lead.end(), stop, not lead.group().strip()
        self.undone, self.structural, self.timeouts = False, True, set()
        for m in _LEAD_PIECE.finditer(code, start, self.end):
            kind, flag = m.lastgroup, m.group("flag")
            self.undone = self.undone or flag in ("Fail", "Succeed")
            self.structural = self.structural and kind not in ("proof", "attribute", "selector") and flag != "Export"
            if kind == "timeout":
                self.timeouts.add(m.start())

    def opens(self, word):
        return not self.undone and (word == "End" or self.structural)


# A sentence ends at a `.` that a blank follows, but not at the second dot of a bare `..`, which Rocq lexes as one
# token (a recursive notation's body, stdpp's `λ..`, `∀..`, `∃..`): `(cons x .. Section (cons y nil) ..)` is one
# sentence, and no Section opens in it.  A third dot (`...`) ends one, as Rocq lexes `..` then `.`.  The test of the
# dots before the `.` stands after it (the `.` and the one before it are not a bare `..`), so that re's search skips
# from one `.` to the next, where a leading lookbehind has it try every character.
_SENTENCE_DOT = re.compile(rf"\.(?<!(?<!\.)\.\.)(?=[{_BLANKS}])")
# Rocq lexes a declared token whole, so a `(` or a `"` inside one opens no comment or string there, where rocq.strip
# opens one and blanks what follows: after `Notation "<(*" := 0.` and `Definition a := <(*.`, every later sentence is
# hidden from these rules.  Only a declared token with a `"`, or with a `(` after its first character, can do that.
# The libraries that proofs import declare four such tokens, `.(`, `` `( ``, `module:(` and `red_flags:(` (Print
# Keywords after importing each module a proof imports); so a proof declares no token with a `"`, or with a `(` after
# anything but `.`, `` ` `` or `:`, and writes no comment right after `.`, `` ` `` or `:`.  Nor does a proof declare a
# token that ends in `.` (but `..`, Rocq's own): after `Notation "x '+.' 'Section' y" := 0.`, the sentence
# `Check (1 +. Section 2).` reads to these rules as a sentence that ends at `+.` and one that opens a Section.
# no leading `\b`: _lexer_doubts matches it where a word of _RULE_WORDS starts, which no word character precedes
_TOKEN_DECLARATION = re.compile(r"(?:Notation|Infix|where)\b")
_UNSAFE_TOKEN = re.compile(rf'""|[^{_BLANKS}.`:]\(')
_COMMENT_AFTER = re.compile(r"[.`:](?=\(\*)")


def _sentence_starts(stripped):
    """Where each sentence of the stripped Rocq text starts, in order: at the text's start, and after each
    _SENTENCE_DOT."""
    return [0] + [e.end() for e in _SENTENCE_DOT.finditer(stripped)]


def _line_counter(text):
    """A function of a position in text, giving the number of its line, counting from 1, for positions asked in
    order: each count goes on from the position asked before it, so the line numbers of a rule's findings cost one
    pass over the text, where a count from the text's start for each cost one pass for each."""
    at, no = 0, 1

    def line(pos):
        nonlocal at, no
        no += text.count("\n", at, pos)
        at = pos
        return no
    return line


# Where the four patterns above can match, keyed by the pattern, as _SHAPE_TEXTS is: the first word of each of its
# alternatives.  _rule_word_matches finds the matches of all four in one pass over the text, where a pass for each
# cost four: re reads a character at a time to find the next place a pattern can start, so a pass costs a pass over
# the text whatever it looks for.  It finds each place where one of these words starts, and the word's pattern decides
# there (pattern.match), so the table holds no more of a pattern than its first words.
#
# The scan (_rule_word_scan) writes each word with the `\b` before it as a lookbehind after it -- `(?<!\wLoad)` is "no
# word character before Load", which is what `\b` tests before a word character, and which holds at the text's start.
# So written, each alternative starts with a literal letter, and re's search skips in C to a character one of them
# starts with; a leading `\b` stops that search and has re try the whole pattern at every character.  The words'
# alternation is factored by their common prefixes, each shared letter written once:
# `(?:A(?:d(?:d(?<!\wAdd)|mit(?<!\wAdmit))|ttributes(?<!\wAttributes)|xiom(?<!\wAxiom))|C(?:d(?<!\wCd)|on(?:...` -- so
# where a word can start, re reads each letter after it once, where with an alternative for each whole word it read
# the letters again for each word that starts with them.  On the proof files of a 1-in-100 sample of this repository's
# files (4,187 texts, 146 MB, stripped) in a gVisor pod, finditer over all the words took 1.23 s so, against 1.54 s
# for the alternation of whole words, longest first, and gave the same matches.  A match is its word alone, so no
# word is hidden inside the match of another: a word of this table holds word characters only, so a word that starts
# inside another is preceded by a word character, and its own lookbehind leaves it out.  Such a word is no match of
# FORBIDDEN_IN_PROOFS or of FILE_WORDS, which are led by `\b`, and _assumptions_outside_sections and _lexer_doubts
# refuse one (their docstrings say why), so leaving it out keeps every finding.  The scan tries the longer words
# first -- where a word ends and longer ones go on, their letters come before its lookbehind, as Extraction's before
# Extra's in `E(?:nd(?<!\wEnd)|xtra(?:ction(?<!\wExtraction)|(?<!\wExtra)))` -- so that where Extraction stands it
# gives Extraction, never the Extra of FILE_WORDS that starts it: FILE_WORDS cannot match there, since it takes Extra
# only before white space.
_RULE_WORDS = {
    FORBIDDEN_IN_PROOFS: ("Axiom", "Parameter", "Conjecture", "Admit", "admit", "give_up", "Declare", "Redirect", "Add",
                          "Separate", "Recursive", "Extraction", "Unset", "bypass_check", "ReadFile", "Locate",
                          "Primitive", "Register"),
    _SECTION_WORD: ("Section", "Module", "End", "Variable", "Hypothes", "Context", "Reset", "Attributes"),
    _TOKEN_DECLARATION: ("Notation", "Infix", "where"),
    FILE_WORDS: ("Load", "Cd", "Extra"),
}
_RULE_PATTERN_OF_WORD = {word: pattern for pattern, words in _RULE_WORDS.items() for word in words}


def _rule_word_scan(words):
    """A pattern that matches each of words where no word character precedes it, the longer words first: the words'
    alternation factored by their common prefixes (see _RULE_WORDS)."""
    def rest(prefix):
        # the pattern after prefix of the words that start with it: each next letter followed by its own rest, then,
        # where one of the words is prefix itself, that word's lookbehind, so that the longer words are tried first
        here = [word for word in words if word.startswith(prefix)]
        alternatives = [c + rest(prefix + c) for c in sorted({word[len(prefix)] for word in here if word != prefix})]
        alternatives += [r"(?<!\w%s)" % prefix] if prefix in here else []
        return alternatives[0] if len(alternatives) == 1 else "(?:%s)" % "|".join(alternatives)
    return re.compile(rest(""))


_RULE_WORD_SCAN = _rule_word_scan(_RULE_PATTERN_OF_WORD)
# The words above that start with a lower-case letter: a lower-case letter opens far more of a Rocq text's words
# than a capital does, so these alternatives have re's search stop at many more characters than the others.  A text
# that holds none of these words at all is scanned without them, which drops no match: a word that is nowhere in the
# text starts no match.  `in` reads the text as memchr does, where re's search reads a character at a time.
_RULE_LOWER_WORDS = tuple(word for word in _RULE_PATTERN_OF_WORD if not word[:1].isupper())
_RULE_WORD_SCAN_CAPITAL = _rule_word_scan([word for word in _RULE_PATTERN_OF_WORD if word[:1].isupper()])


def _apart(stripped):
    """stripped with the number of each _TIMEOUT_JOINED blanked, so that the word after it starts one (offsets kept)."""
    return _TIMEOUT_JOINED.sub(lambda m: m[1] + _blank(m[2]), stripped) if "Timeout" in stripped else stripped


def _rule_word_matches(stripped):
    """{pattern: its matches} for each pattern of _RULE_WORDS in _apart(stripped), each list in the text's order:
    the pattern at the first word of its own that no word character precedes, at or after the end of its match before
    it, which is the match its own finditer gives (but for one that a word character precedes: see _RULE_WORDS)."""
    stripped = _apart(stripped)   # so a word right after a Timeout's number starts a word (_TIMEOUT_JOINED)
    found = {pattern: [] for pattern in _RULE_WORDS}
    ends = dict.fromkeys(_RULE_WORDS, 0)
    for w in (_RULE_WORD_SCAN if any(word in stripped for word in _RULE_LOWER_WORDS)
              else _RULE_WORD_SCAN_CAPITAL).finditer(stripped):
        pattern = _RULE_PATTERN_OF_WORD[w.group()]
        if w.start() >= ends[pattern]:
            m = pattern.match(stripped, w.start())
            if m:
                ends[pattern] = m.end()
                found[pattern].append(m)
    return found


def _file_commands(strip, where, rule, what):
    """The findings on the commands of FILE_WORDS in the Rocq text of strip (a _Strip)."""
    out = []
    stripped = strip()
    line = _line_counter(stripped)
    for m in strip.words()[FILE_WORDS]:
        if m.group(1) and strip.lead(m.start()).end != m.start():
            continue
        word = " ".join(m.group().split())
        out.append(Finding(rule, "%s:%d" % (where, line(m.start())), "%r is not allowed in %s" % (word, what)))
    return out


# a string literal of a Rocq file's code ("" inside one is a quote; an unclosed one runs to the end), as rocq.tokens
# reads one: its text, then its closing quote
_STRING_LITERAL = re.compile(r'"((?:[^"]|"")*)("?)')
_NOT_LINE_END = re.compile(r"[^\n]")


def _quotes_kept(strip):
    """The code of the Rocq text of strip (a _Strip) with each string literal blanked but its quotes, lines and offsets
    kept: where strip() blanks the quotes too, a pattern sees here where a string stands (FILE_NAMED_IN_PROOFS).  None
    when the text holds no word of _FILE_NAMED_WORDS, where FILE_NAMED_IN_PROOFS then matches nothing."""
    if not any(word in strip.text for word in _FILE_NAMED_WORDS):
        return None
    # its comments blanked, so each `"` left is one of a string literal of the code (rocq.tokens)
    return _STRING_LITERAL.sub(lambda m: '"' + _NOT_LINE_END.sub(" ", m.group(1)) + m.group(2), strip(strings=False))


def _lexer_doubts(strip, where, what="a proof"):
    """The places where Rocq could lex the text of strip (a _Strip) otherwise than rocq.strip does (see
    _TOKEN_DECLARATION).  A declaration that a word character precedes is no candidate (_rule_word_matches leaves it
    out, as the test here did: re's `\\w` in a pattern of str is a character that `isalnum()` holds for, or `_`)."""
    out = []
    text, stripped = strip.text, strip()
    comment = _line_counter(text)
    for m in _COMMENT_AFTER.finditer(text) if ".(*" in text or "`(*" in text or ":(*" in text else ():
        if stripped[m.start()] == m.group() and stripped[m.end()] == " ":   # code, then a comment's `(*`
            out.append(Finding("proofs", "%s:%d" % (where, comment(m.end())),
                               "a comment right after %r, which a token can take its '(' into, is not allowed in %s"
                               % (m.group(), what)))
    line = _line_counter(text)
    stop = 0
    for m in strip.words()[_TOKEN_DECLARATION]:
        if m.start() < stop:
            continue
        starts = strip.sentences()
        # the string literals of this sentence after the keyword, up to the first _SENTENCE_DOT after it
        i = bisect.bisect_right(starts, m.end())
        stop, at = (starts[i] - 1 if i < len(starts) else len(stripped)), m.end()
        # every finding below is a string literal of the sentence, so a sentence with no `"` is not lexed
        for kind, piece, inside in rocq.tokens(text[at:stop]) if text.find('"', at, stop) >= 0 else ():
            if kind == "string" and not inside and _UNSAFE_TOKEN.search(piece, 1, len(piece) - 1):
                out.append(Finding("proofs", "%s:%d" % (where, line(at)),
                                   "a notation token with a '\"', or a '(' after anything but '.', '`' or ':', is not "
                                   "allowed in %s" % what, key=piece))
            if kind == "string" and not inside:
                for word in re.split(rf"[{_BLANKS}]+", piece[1:-1]):
                    token = word[1:-1] if len(word) > 2 and word[0] == word[-1] == "'" else word
                    if token.endswith(".") and token != "..":
                        out.append(Finding("proofs", "%s:%d" % (where, line(at)),
                                           "a notation token that ends in '.' is not allowed in %s: these rules "
                                           "would end a sentence there" % what, key=piece))
                        break
            at += len(piece)
    return out


# A wall-clock limit makes a check depend on the machine's load: a tactic that fits its limit on an idle machine can
# run out on a loaded one. So no Rocq file of the repository (proofs/, theories/, projects/, tests/ and the templates
# that render .v files) states one: no `timeout` or `timeoutf` used as a name at all (the Ltac tactical with a number
# or a variable, Ltac2's `Control.timeout` and `Control.timeoutf` under any qualifier or import), no
# `Set Default Timeout <n>.`, no `Timeout <n>` command prefix, unless the line that has it ends with a justification
# comment, `(* timeout-ok: <why> *)`, saying why an expiry cannot fail the check: it only makes the proof take another
# alternative that is itself a proof step. A reviewer judges the reason; lint checks only that one is there.
WALL_CLOCK = (
    re.compile(r"(?<![A-Za-z0-9_'])(?:[A-Za-z_][A-Za-z0-9_']*\.)*timeoutf?(?![A-Za-z0-9_'])"),
    re.compile(rf"Set[{_BLANKS}]+Default[{_BLANKS}]+Timeout[{_BLANKS}]+[0-9]+"),
)
# A Timeout control flag, `Timeout` and its number (_TIMEOUT_NUMBER), counts where it is a Timeout piece of its
# sentence's lead (_Lead.timeouts; timeout_violations), as Load and Cd count where their sentence's lead ends: Rocq
# reads one there as the flag whatever follows its number, since a notation may start a tactic with any character
# (`Timeout 5-~x.` after `Tactic Notation "-~x" := exact I.`), and one elsewhere as a name (`Check (Timeout 5(0)).`).
# The sentence ends are those _lexer_doubts guards, which scan_wall_clock runs on every file it reads.
TIMEOUT_COMMAND = re.compile(_LEAD_PIECES["timeout"])
TIMEOUT_JUSTIFIED = re.compile(r"\(\*\s*timeout-ok:\s*(?:(?!\*\))\S)(?:(?!\*\))[^\n])*\*\)[ \t]*$")
# A Ltac2 `@external` binds a name to any OCaml primitive of a plugin, `"timeout"` among them, under a name that need
# not say so. So each one must bind a primitive on this list, (plugin, primitive), and no justification comment
# allows another. The declaration is read with its comments blanked and its string literals kept.
EXTERNAL_ALLOWED = frozenset({("rocq-runtime.plugins.ltac2", "string_get")})
EXTERNAL = re.compile(r"@\s*external\b")
_STRING = r'"((?:[^"]|"")*)"'
EXTERNAL_PRIMITIVE = re.compile(r"[^\"]*?:=\s*" + _STRING + r"\s*" + _STRING)


def wall_clock_scanned(rel):
    """Whether rel is a Rocq file outside the proofs folders that the wall-clock check reads (scan_proof reads those,
    proof_rocq)."""
    return (rel.endswith(".v") and rel.startswith(("theories/", "projects/", "tests/")) and not proof_rocq(rel)
            or rel.startswith("tools/oft/templates/") and rel.endswith(".v.tmpl"))


def timeout_violations(code, commented, *, strip):
    """(line, text) of each wall-clock limit lint refuses: `code` is a file's text without comments or string
    literals, `commented` the same with its comments kept (rocq.strip, comments=False); both keep its offsets.
    strip: the text's _Strip, whose strip() is code; its leads tell a Timeout flag (_Lead.timeouts) from a name."""
    lines = commented.split("\n")
    out, justified = set(), {}
    for regex in WALL_CLOCK + (TIMEOUT_COMMAND,):
        line = _line_counter(code)
        for m in regex.finditer(code):
            if regex is TIMEOUT_COMMAND and m.start() not in strip.lead(m.start()).timeouts:
                continue
            no = line(m.start())
            if no not in justified:   # each line's comment read once
                justified[no] = TIMEOUT_JUSTIFIED.search(lines[no - 1])
            if not justified[no]:
                out.add((no, " ".join(m.group().split())))
    return sorted(out)


def external_violations(code, uncommented):
    """(line, primitive) of each Ltac2 `@external` that binds no primitive of EXTERNAL_ALLOWED: `code` is a file's text
    without comments or string literals, `uncommented` the same with its string literals kept (rocq.strip,
    strings=False); both keep its offsets. primitive is None where the declaration cannot be read."""
    out = []
    for m in EXTERNAL.finditer(code):
        p = EXTERNAL_PRIMITIVE.match(uncommented, m.end())
        prim = (p.group(1).replace('""', '"'), p.group(2).replace('""', '"')) if p else None
        if prim not in EXTERNAL_ALLOWED:
            out.append((code.count("\n", 0, m.start()) + 1, prim))
    return out


def scan_wall_clock(text, where, stripped=None, *, strip=None, doubts=True):
    """The findings of the wall-clock check (timeout_violations, external_violations) on the Rocq file `text`, and
    those of _lexer_doubts, which guard the sentence ends it reads, unless doubts is false (scan_proof gives them).
    strip: the text's _Strip, which scan_file shares among the rules that read the text stripped (None: its own)."""
    strip = _Strip(text) if strip is None else strip
    out = _lexer_doubts(strip, where, "Rocq source") if doubts else []
    if "imeout" not in text and "external" not in text:
        return out
    stripped = strip() if stripped is None else stripped
    out += [Finding("proofs", "%s:%d" % (where, no),
                   "'%s' is not allowed in Rocq source: a wall-clock limit can fail a check on a loaded machine "
                   "(keep one only on a line that ends with '(* timeout-ok: <why> *)')" % form)
           for no, form in timeout_violations(stripped, strip(comments=False), strip=strip)]
    out += [Finding("proofs", "%s:%d" % (where, no),
                    "a Ltac2 @external may bind only a primitive of lint.EXTERNAL_ALLOWED (%s); this one binds %s"
                    % (", ".join('"%s" "%s"' % a for a in sorted(EXTERNAL_ALLOWED)),
                       '"%s" "%s"' % prim if prim else "a primitive lint cannot read"))
            for no, prim in external_violations(stripped, strip(strings=False))]
    return out


def scan_proof(text, where, what="a proof", *, strip=None):
    """proofs.  The findings of the proof rules on the Rocq file text at where, what it is (a proof, or a shape file:
    scan_file) in each finding's words: no word of FORBIDDEN_IN_PROOFS and no command of FILE_NAMED_IN_PROOFS, no
    note attribute, no axiom outside a Section, nothing Rocq could lex otherwise than these rules, no command that
    reads a file, no sentence that names a listed or sealed module type (_module_type_sentences) and no wall-clock
    limit.  strip: as scan_wall_clock takes it."""
    out = []
    strip = _Strip(text) if strip is None else strip
    stripped = strip()
    line = _line_counter(stripped)
    found = strip.words()[FORBIDDEN_IN_PROOFS]
    sealed = _sealed_parameters(strip) if "_seal_t" in stripped and any(m.group() == "Parameter" for m in found) else ()
    words = found
    code = _quotes_kept(strip)
    if code is not None:   # each command of FILE_NAMED_IN_PROOFS too, in its place among the words
        words = sorted(words + list(FILE_NAMED_IN_PROOFS.finditer(code)), key=lambda m: m.start())
    for m in words:
        if m.start() in sealed:
            continue
        word = " ".join(m.group().split())
        out.append(Finding("proofs", "%s:%d" % (where, line(m.start())), "%r is not allowed in %s" % (word, what)))
    note = _line_counter(stripped)
    for m in NOTE_ATTRIBUTE.finditer(stripped) if "#[" in stripped else ():
        out.append(Finding("proofs", "%s:%d" % (where, note(m.start())),
                           "the attribute %r is not allowed in %s" % (m.group(1), what)))
    out += (
        _assumptions_outside_sections(strip, where, what)
        + _lexer_doubts(strip, where, what)
        + _file_commands(strip, where, "proofs", what)
        + _module_type_sentences(strip, where, what)
    )
    return out + scan_wall_clock(text, where, strip=strip, doubts=False)


# A proof file's licence lines (NOTICE; docs/adding-a-proof.md, requirement 7) open it, in its first HEADER_LINES
# lines.  A file made from Anthropic's proofs has Anthropic's two lines, its copyright and
# `SPDX-License-Identifier: Apache-2.0 OR MIT`, and its fuzz target's build record names the three texts that licence
# ships with; a file written here is under the MIT licence, with no licence line or the one line `MIT`; a file that
# restates a program's instruction words or holds data computed from one opens with the comment of its kind
# (PROGRAM_LINES) and has no other licence lines, since its code keeps the program's licences; and a third-party proof
# file, taken from another project's proofs, keeps that project's licence, one of THIRD_PARTY_LICENCES, and is a row
# of THIRD_PARTY that pins its bytes (load_third_party).  In a project whose project.yaml says `release: private` and
# whose folder holds a NOTICE file (private_projects), a file written here is under that NOTICE instead, and has the
# two lines PRIVATE_LINES with {project} its own project: no proof file there is under MIT.  PRIVATE_LINES is the one
# statement of that form: requirement 7 quotes it, and test_lint.Licence.test_the_docs_quote_the_private_lines holds
# the two together.
ANTHROPIC_TEXTS = ("LICENSES/anthropic-proofs-LICENSE", "LICENSES/anthropic-proofs-LICENSE-MIT",
                   "LICENSES/anthropic-proofs-NOTICE")
ANTHROPIC_LICENCE = "Apache-2.0 OR MIT"
PROOF_LICENCES = (ANTHROPIC_LICENCE, "MIT")
THIRD_PARTY = "tools/oft/third-party-proofs.yaml"
# the schema of a row of THIRD_PARTY (schemas/third-party-proofs.yaml), and the licences it lets a row give
THIRD_PARTY_SCHEMA = "third-party-proofs"
THIRD_PARTY_LICENCES = tuple(schema.load_schema(THIRD_PARTY_SCHEMA)["defs"]["row"]["fields"]["spdx"]["values"])
PRIVATE_LICENCE = "LicenseRef-Proprietary"
# a project's NOTICE, as a pattern of paths.py (lint alone admits it: LINT_ONLY_HAND)
PROJECT_NOTICE = "projects/{project}/NOTICE"
PRIVATE_LINES = ("(* Copyright Theorem Labs. All rights reserved: see %s. *)" % PROJECT_NOTICE,
                 "(* SPDX-License-Identifier: %s *)" % PRIVATE_LICENCE)
PROGRAM_LINES = ("(* Machine-generated data computed from the task's compiled program image",
                 "(* This file states or restates instruction words of the task's compiled program")
HEADER_LINES = 10
# NOTICE, and its sentence on the classifiers and the originals that a harness publishes (docs/licensing.md, "Harness
# copies and binaries"), which the root README says too (templates/README.md.tmpl): while a harness.yaml publishes one,
# NOTICE holds the sentence (check_notice).  NOTICE wraps its lines, so there each run of blanks and line ends reads
# as one space.
NOTICE = "NOTICE"
NOTICE_IMAGES = ("The classifiers and the originals that a harness publishes are under the licences of the code that "
                 "they are built from, as its builds are.")
# a licence tag wherever it is on its line, in any comment style: a tag the rule cannot see ships the wrong licence.  A
# carriage return before a line feed is part of the line end, here and in _ANTHROPIC_COPYRIGHT.
_SPDX = re.compile(r"SPDX-License-Identifier:[ \t]*(.*?)[ \t\r]*(?:\*\)|$)", re.M)
_ANTHROPIC_COPYRIGHT = re.compile(r"^\(\* Copyright \d{4} Anthropic PBC \*\)[ \t]*\r?$", re.M)
# each copyright of Anthropic a line names: one that is not exactly _ANTHROPIC_COPYRIGHT was changed, unless it restates
# that line's words in a file that has it (_ANTHROPIC_RESTATED)
_ANTHROPIC_NAMED = re.compile(r"Copyright\b[^\n]*?\bAnthropic\b", re.I)
# Anthropic's copyright in its own words, ending there: how a doc comment under the licence lines restates the notice
_ANTHROPIC_RESTATED = re.compile(r"Copyright \d{4} Anthropic PBC(?=[ \t]*(?:[.;,]|\*\)|\r?$))", re.M)
# the words of PRIVATE_LINES' copyright line, for any project (group 1), wherever they are on a line, in any comment: in
# the head they name the file's own project, and below it they are out of place.  _PRIVATE_ANY_CASE reads them in any
# case, as _ANTHROPIC_NAMED reads Anthropic's name: in the head a copy that is not in _PRIVATE_NAMED's case was changed.
# _PRIVATE_MARK is a plain text, lower-cased, that every match holds, for a cheap search first.
_PRIVATE_WORDS = PRIVATE_LINES[0][len("(* "):-len(". *)")]
_PRIVATE_MARK = _PRIVATE_WORDS.split("{project}")[0].lower()
_PRIVATE_NAMED = re.compile(re.escape(_PRIVATE_WORDS).replace(re.escape("{project}"), r"([^/\s]+)"))
_PRIVATE_ANY_CASE = re.compile(_PRIVATE_NAMED.pattern, re.I)
# a licence tag, a copyright of Anthropic, changed or not, or the words of PRIVATE_LINES' copyright line, in any case,
# wherever it is on its line: below HEADER_LINES it is out of place
_LICENCE_LINE = re.compile(r"SPDX-License-Identifier:|(?i:Copyright\b[^\n]*?\bAnthropic\b)|(?i:%s)"
                           % _PRIVATE_NAMED.pattern)
# the copyright line of PRIVATE_LINES, for any project (group 1), as a whole line: how scan_licence reads it in the head
_PRIVATE_COPYRIGHT = re.compile("^" + re.escape(PRIVATE_LINES[0]).replace(re.escape("{project}"), r"([^/\s]+)")
                                + r"[ \t]*\r?$", re.M)
# a licence named in words: in a head with no licence line (no tag, no copyright of Anthropic's and no copyright line of
# a project's NOTICE) a file under another licence would read as one written here, so scan_licence asks it for the tag
# of the licence it names.  Each entry starts and ends on a word boundary.  The words of a notice match in any case; a
# short name only in the spellings of the licence itself (GPL, not gpl), since in other cases it is an ordinary
# identifier (`Definition mpl := 0.`).  A phrase may wrap, so between two of its words any run of blanks, line ends and
# comment marks (_WRAP) stands for the space; each "Licen[cs]e" takes either spelling.
_WRAP = r"(?:\s|\(\*|\*\)|\*)+"
_LICENCE_WORDS = re.compile(r"\b(?:%s)\b" % "|".join(["(?i:%s)" % w.replace(" ", _WRAP) for w in (
    # the licences by the names their notices give them
    "GNU General Public Licen[cs]e", "GNU Lesser General Public Licen[cs]e", "GNU Library General Public Licen[cs]e",
    "GNU Affero General Public Licen[cs]e", "Apache Licen[cs]e", "Mozilla Public Licen[cs]e",
    "Eclipse Public Licen[cs]e", "Boost Software Licen[cs]e", "BSD Licen[cs]es?", "ISC Licen[cs]e",
    "Creative Commons",
    # the opening words of the notices that need not name their licence: MIT's grant, BSD's conditions, the GNU
    # licences' first sentence, and the grant of any licence by name
    "Permission is hereby granted", "Redistribution and use in source and binary forms",
    "This program is free software", "Licen[cs]ed under")] + [
    # the short names a notice or a comment uses for them, a version joined on or not (GPLv2, LGPL-2.1, CECILL-2.1)
    r"[LA]?GPL(?:v\d+(?:\.\d+)*)?", "MPL", "CeCILL", "CECILL"]))


@functools.lru_cache(maxsize=1)   # scan_file reads the same head twice, in scan_licence and then in bare_licence
def _licence_words(head):
    """The matches of _LICENCE_WORDS in a file's head outside its string literals, whose encoded data can spell a short
    name by chance (as the e-mail and link checks read a proof); offsets are the head's.  A tuple, since the cache
    gives each caller the same one."""
    if _LICENCE_WORDS.search(head) is None:   # most heads name none: lex only the ones that may
        return ()
    return tuple(_LICENCE_WORDS.finditer(rocq.strip(head, comments=False)))


# a Rocq file of a fuzz target's proofs folder, in either layout (layout.PROOF_HARNESS_PROJECT_RE)
_PROJECT_PROOF = re.compile(layout.PROOF_HARNESS_PROJECT_RE + r"/.+\.v$")


def anthropic_targets(root):
    """The fuzz targets, as "<project>/<harness>" (layout.unit_of), whose build record (provenance/PROVENANCE.yaml of
    the fuzz target's proofs folder, in either layout) lists every one of ANTHROPIC_TEXTS under proofs.texts.  Each
    record is read as a file of the tree (_tree_yaml): one it reads nothing of (a symbolic link on its path, a file that
    is not regular or over its cap, not UTF-8 or no YAML) counts as naming none; facts.load reports it."""
    out = set()
    for top, lay in (("proofs", layout.OLD), ("projects", layout.NEW)):
        base = os.path.join(root, top)
        for p in sorted(os.listdir(base)) if os.path.isdir(base) else []:
            pd = os.path.join(base, p)
            for h in sorted(os.listdir(pd)) if os.path.isdir(pd) else []:
                if lay == layout.OLD and "proofs/" + p in layout.NO_PLACE:
                    continue
                rel = layout.record_path(p, h, lay)
                if not os.path.lexists(os.path.join(root, rel)):
                    continue
                data = _tree_yaml(root, rel)
                pr = data.get("proofs") if isinstance(data, dict) else None
                texts = pr.get("texts") if isinstance(pr, dict) else None
                if isinstance(texts, list) and all(t in texts for t in ANTHROPIC_TEXTS):
                    out.add("%s/%s" % (p, h))
    return frozenset(out)


# The table of third-party proof files, THIRD_PARTY: what it holds, and the one exemption its rows make.  Each row pins
# one file of a fuzz target's proofs folder that comes from another project's proofs (docs/adding-a-proof.md,
# requirement 7, case 3) by its path and the SHA-256 of its bytes, and names its licence (spdx, one of
# THIRD_PARTY_LICENCES), where it comes from (upstream: the repository, as <owner>/<name> on GitHub, the commit and,
# when given, the file's path there) and the lines of the upstream author's notice (notice: its first and last line,
# from 1).  Those bytes, and no others, are under that licence (scan_licence), and the notice's lines are the one part
# of them the private-data rule does not read (scan_file): the notice names its author's address, and every other line
# of the file is read as in any proof.  The row names the lines by number, so the table holds no address of its own;
# the pinned bytes fix what those lines hold.  A file under the row's licence ships with that licence's text: the tree
# holds it at LICENSES/<owner>-<name>-LICENSE of the upstream repository, a text of PINNED_VERBATIM but none of
# ANTHROPIC_TEXTS, so lint holds it to its bytes (scan_third_party_text, scan_pinned).  A row may come before its file:
# a row whose file the tree does not hold publishes nothing, and is no finding.  Only this module reads the table and
# the schema of its rows, schemas/third-party-proofs.yaml (keys.NOT_THE_CHECKER names both).


def _third_party_row(row, at):
    """What is wrong with row, the row of THIRD_PARTY at `at` (files[<i>]), each naming its field: what the schema of
    a row says (THIRD_PARTY_SCHEMA, schema.validate_def), and then what it cannot say, that its path is a Rocq file of
    a fuzz target's proofs folder and its notice's first line is not after its last."""
    problems = schema.validate_def(THIRD_PARTY_SCHEMA, "row", row, at)
    if problems:
        return problems
    if not proof_rocq(row["path"]):
        problems.append("%s.path: %r is not a Rocq file of a fuzz target's proofs folder" % (at, row["path"]))
    if row["notice"]["first"] > row["notice"]["last"]:
        problems.append("%s.notice: its first line, %d, is after its last, %d"
                        % (at, row["notice"]["first"], row["notice"]["last"]))
    return problems


def load_third_party(root):
    """({path in the per-project layout (layout.canonical): row of THIRD_PARTY}, the licence findings of the table
    itself).  A tree without the table has no third-party proof file.  A table _text does not read (a symbolic link on
    its path, a file that is not regular or is over its cap), one that does not load, or one that is not one mapping
    whose one key, `files`, is the list of its rows, is a finding and gives no row; a row that is not of its form
    (_third_party_row), or whose path an earlier row names, in either layout, is a finding that names what is wrong,
    field by field, and is no row, so its file is held to the rules of any other proof file."""
    if not os.path.lexists(os.path.join(root, THIRD_PARTY)):
        return {}, []
    try:
        text = _text(root, THIRD_PARTY, "strict")
        if text is None:
            return {}, [Finding("licence", THIRD_PARTY, "the table of third-party proof files is not a regular file of "
                                                      "the tree of at most %d bytes, so it is not read and gives no "
                                                      "row" % facts.file_cap(THIRD_PARTY))]
        data = yamlio.load(text, THIRD_PARTY)
    except (UnicodeDecodeError, yamlio.YamlError) as e:
        return {}, [Finding("licence", THIRD_PARTY, "the table of third-party proof files does not load: %s" % e)]
    if not isinstance(data, dict) or set(data) != {"files"} or not isinstance(data["files"], list):
        return {}, [Finding("licence", THIRD_PARTY, "the table of third-party proof files is one mapping whose one "
                                                  "key, files, is the list of its rows (files: [] when there is none)")]
    rows, out = {}, []
    for i, row in enumerate(data["files"]):
        at = "files[%d]" % i
        problems = _third_party_row(row, at)
        if not problems and layout.canonical(row["path"]) in rows:
            problems = ["%s.path: %r is a path an earlier row names, in either layout" % (at, row["path"])]
        if problems:
            out.append(Finding("licence", THIRD_PARTY, "; ".join(problems)))
            continue
        rows[layout.canonical(row["path"])] = row
    return rows, out


def file_sha256(path, cap):
    """The SHA-256, in hex, of the bytes of the regular file at path, of at most cap bytes; None when it is not one
    (facts.read_bounded)."""
    try:
        return hashlib.sha256(facts.read_bounded(path, cap)).hexdigest()
    except facts.BoundedFileError:
        return None


# The path of the notice that came with the proofs made from Anthropic's bundle, at the root: a key of PINNED_VERBATIM
# and one of ANTHROPIC_TEXTS.  A build record that lists the notice holds a copy of it in its own LICENSES/.
_NOTICE = "LICENSES/anthropic-proofs-NOTICE"


def _notice_copy(rel):
    """Whether rel is the notice at _NOTICE or a copy of it: a file named anthropic-proofs-NOTICE whose own folder is
    named LICENSES, at any depth (a build record's copy, say).  The two names match only in this exact case.  Each such
    file is held to the pin of _NOTICE (scan_pinned), and no licence-pending entry holds its finding
    (_settle_pending)."""
    return rel == _NOTICE or rel.endswith("/" + _NOTICE)


def scan_pinned(path, rel):
    """The licence finding of rel, the file at path, when it is a text of PINNED_VERBATIM or a copy of the notice
    (_notice_copy) and its bytes are not its pin, whatever the other rules find in it.  A copy of the notice is held to
    the pin of the root's notice, _NOTICE, since its one correct value is those bytes.  Every other path is held only to
    the pin of its own path.  The message names the pin's key and SHA-256.  Any other file has none."""
    key = _NOTICE if _notice_copy(rel) else rel
    if key not in PINNED_VERBATIM:
        return []
    digest = file_sha256(path, facts.file_cap(rel))
    if digest == PINNED_VERBATIM[key]:
        return []
    return [Finding("licence", rel, "a licence text that lint pins is the bytes of its pin (the pin of %s in "
                                    "PINNED_VERBATIM, tools/oft/lint.py): this file's SHA-256 is %s, the pin's %s "
                                    "(docs/adding-a-proof.md, requirement 7)"
                                    % (key, digest or "unread", PINNED_VERBATIM[key]))]


def third_party_text(row):
    """The path of the licence text of a row of THIRD_PARTY: LICENSES/<owner>-<name>-LICENSE of its upstream
    repository, <owner>/<name> (docs/adding-a-proof.md, requirement 7, case 3)."""
    return "LICENSES/%s-LICENSE" % row["upstream"]["repository"].replace("/", "-")


def scan_third_party_text(root, where, row):
    """The licence finding of the file at where, a row's file of THIRD_PARTY whose bytes are the ones its row pins and
    so under the row's licence, when the text of that licence (third_party_text) is not a text of PINNED_VERBATIM, is
    one of Anthropic's own (ANTHROPIC_TEXTS: an upstream anthropic/proofs names one), or the tree does not hold it.
    scan_pinned holds the text itself to its pin."""
    text = third_party_text(row)
    if text not in PINNED_VERBATIM or text in ANTHROPIC_TEXTS:
        missing = "lint pins no third-party licence text at that path (PINNED_VERBATIM in tools/oft/lint.py)"
    elif not os.path.isfile(os.path.join(root, text)):
        missing = "the tree holds no file there"
    else:
        return []
    return [Finding("licence", where, "a third-party proof file under %s has that licence's text in the tree, at %s, "
                                      "whose bytes lint pins: %s (docs/adding-a-proof.md, requirement 7)"
                                      % (row["spdx"], text, missing))]


def check_notice(tree):
    """licence: while a harness.yaml publishes a classifier or an original (lists it and does not withhold it:
    facts.Harness.classifier_builds, original_builds), NOTICE holds NOTICE_IMAGES, its sentence on them; else one
    finding at NOTICE names the first such harness.  A NOTICE that is not read as text (none, a link, a file over its
    cap) holds no sentence, and a tree that publishes neither has no finding, whatever NOTICE says.  The rule reads
    the whole tree, so every lint runs it, one with --changed-only too: a change to NOTICE alone that drops the
    sentence is refused."""
    first = next((h for h in tree.harnesses() if h.classifier_builds() or h.original_builds()), None)
    if first is None:
        return []
    text = read_text(tree.path(NOTICE), facts.file_cap(NOTICE))
    if text is not None and NOTICE_IMAGES in " ".join(text.split()):
        return []
    return [Finding("licence", NOTICE, "%s publishes a classifier or an original, so NOTICE holds the sentence on them "
                                       "(NOTICE_IMAGES in tools/oft/lint.py; docs/licensing.md), and it does not: %s"
                                       % (os.path.join(first.dir, "harness.yaml"), NOTICE_IMAGES))]


def _blank_lines(text, first, last):
    """text with its lines first to last (from 1) blanked, each character a space: lines and offsets kept."""
    lines = text.split("\n")
    for i in range(first - 1, min(last, len(lines))):
        lines[i] = " " * len(lines[i])
    return "\n".join(lines)


# the licence _row_licence gives a row's file that its row refuses: no licence applies to its licence lines, which
# scan_licence does not read
_REFUSED = object()


def _row_licence(root, rel, path, text, blanked, row):
    """The one step that decides whether the proof file rel, at path, is under the licence of row, its row of
    THIRD_PARTY (None for none; text is the file's text, and blanked the same with its string literals blanked, or
    None): (the licence findings of its row, the text the private-data shapes read, the text the e-mail check reads,
    the licence scan_licence applies to its licence lines).  A file no row names is read whole, and its licence lines
    are judged as any proof file's (licence None).  A row's file whose bytes are the ones its row pins is under the
    row's licence (its spdx), whose text the tree must hold (scan_third_party_text), and the private-data shapes do
    not read the lines of its upstream author's notice, which name the author's address; it is refused when it has
    fewer lines than the row names as that notice.  One whose bytes are not the row's is refused, whatever its licence
    lines say, and read whole.  A refused file has no licence (_REFUSED): its refusal is the last of its licence
    findings, and scan_licence does not read it."""
    if row is None:
        return [], text, blanked, None
    digest = file_sha256(path, facts.file_cap(rel))
    if digest != row["sha256"]:
        return [Finding("licence", rel, "a third-party proof file is the bytes its row of %s pins: this file's SHA-256 "
                                        "is %s, the row's %s (docs/adding-a-proof.md, requirement 7)"
                                        % (THIRD_PARTY, digest or "unread", row["sha256"]))], text, blanked, _REFUSED
    first, last = row["notice"]["first"], row["notice"]["last"]
    shapes_text = _blank_lines(text, first, last)
    email_text = None if blanked is None else _blank_lines(blanked, first, last)
    found = scan_third_party_text(root, rel, row)
    count = text.count("\n") + (not text.endswith("\n"))
    if last > count:
        found.append(Finding("licence", rel, "its row of %s gives lines %d to %d as the upstream author's notice, and "
                                             "the file has %d lines" % (THIRD_PARTY, first, last, count)))
        return found, shapes_text, email_text, _REFUSED
    return found, shapes_text, email_text, row["spdx"]


def private_projects(tree):
    """{project: whether PROJECT_NOTICE, its NOTICE, is a file} of each project whose project.yaml says
    `release: private`.  A proof file of such a project with a NOTICE is under that NOTICE (PRIVATE_LINES) unless it is
    made from Anthropic's proofs, opens with the comment of its kind or is a row's file of THIRD_PARTY, under its row's
    licence (_row_licence), and the lines of PRIVATE_LINES are refused in any other project (scan_licence).  Read once
    for each lint run, as anthropic_targets is; a change to a NOTICE has --changed-only read every file
    (read_by_every_verdict)."""
    return {name: os.path.isfile(tree.path(PROJECT_NOTICE.format(project=name)))
            for name, p in tree.projects.items() if p.data.get("release") == "private"}


def scan_licence(text, where, targets, licence=None, private=None):
    """The findings of the licence rule on the proof file `text` at `where`.  targets: anthropic_targets, or None for a
    contributor's pull request, whose build records the maintainer writes before it merges
    (docs/adding-a-proof.md, requirement 7): then the licence lines are checked, and the record is not.  licence: the
    licence of THIRD_PARTY_LICENCES that the file's row of THIRD_PARTY puts it under (_row_licence decides it), which
    its licence line gives, or None for a file that no row puts under one: no such file is under a licence of
    THIRD_PARTY_LICENCES.  private: private_projects, or None for a tree with no project that is `release: private`."""
    lines = text.split("\n", HEADER_LINES)
    head = "\n".join(lines[:HEADER_LINES])
    rest = lines[HEADER_LINES] if len(lines) > HEADER_LINES else ""
    # a plain search first: most files have none (lower: a changed copyright line may spell the name in any case).  The
    # two words are ASCII, hold no k and end in no i; and str.lower() gives an ASCII character for a character that is
    # not ASCII in two cases alone (ReferenceRules.test_scan_licence of test_lint_equivalence holds them): the Kelvin
    # sign, a k, and `İ`, an i and then a combining dot, which is not ASCII (a capital sigma's lowering reads its
    # neighbours, and is Greek either way).  So a word's match in rest.lower() is the lowering of a run of rest's ASCII
    # characters (the Kelvin sign's k is in neither word, and the i of `İ`, which the dot follows, could only end one),
    # and the word stands in rest.lower() just where it stands in the lowering of rest with each other character
    # written as a `?`, which is in neither word.  That ASCII copy of a text that is not ASCII lowers several times
    # faster than the text itself, which str.lower() reads a character at a time; an ASCII text lowers as it is.  (re,
    # with each letter as a class of its two cases or with re.I in ASCII, would copy nothing, but it searches a text
    # several times slower than a copy lowers and `in` searches it.)
    low = (rest if rest.isascii() else rest.encode("ascii", "replace").decode("ascii")).lower()
    if "SPDX-License-Identifier" in rest or "anthropic" in low or _PRIVATE_MARK in low:
        late = _LICENCE_LINE.search(text, len(head) + 1)
        if late:
            return [Finding("licence", "%s:%d" % (where, text.count("\n", 0, late.start()) + 1),
                            "a licence line opens the file, in its first %d lines (docs/adding-a-proof.md, "
                            "requirement 7)" % HEADER_LINES)]
    spdx_lines = list(_SPDX.finditer(head))
    anthropic = _ANTHROPIC_COPYRIGHT.search(head) is not None
    notices = list(_PRIVATE_COPYRIGHT.finditer(head))
    mentions = list(_PRIVATE_NAMED.finditer(head))   # notices' words, on those lines and on any other
    spdx = spdx_lines[0].group(1) if spdx_lines else None
    at = "%s:%d" % (where, head.count("\n", 0, spdx_lines[0].start()) + 1) if spdx_lines else where
    if lines[0].startswith(PROGRAM_LINES) and (spdx_lines or anthropic or mentions):
        return [Finding("licence", at, "a file that restates a program's instruction words or holds data computed "
                                       "from one has no other licence lines: its code keeps the program's licences "
                                       "(docs/adding-a-proof.md, requirement 7)")]
    other = next((m for m in spdx_lines[1:] if _expression(m) != _expression(spdx_lines[0])), None)
    if other is not None:   # a second tag that names the same licence restates it (a doc comment, say)
        return [Finding("licence", "%s:%d" % (where, head.count("\n", 0, other.start()) + 1),
                        "a proof file has one licence: this tag says %r, the first one %r" % (other.group(1), spdx))]
    if licence is not None and spdx != licence:
        return [Finding("licence", at, "its row of %s gives the licence %s, so its licence line, in its first %d "
                                       "lines, is SPDX-License-Identifier: %s (docs/adding-a-proof.md, requirement 7)"
                                       % (THIRD_PARTY, licence, HEADER_LINES, licence))]
    unit = layout.unit_of(where)
    project = unit.split("/")[0] if unit else None
    # None: the file's project is not `release: private`; False: it is, and has no NOTICE; True: it is, with a NOTICE
    held = (private or {}).get(project)
    if spdx is not None and spdx not in PROOF_LICENCES and spdx != PRIVATE_LICENCE and licence is None:
        if spdx in THIRD_PARTY_LICENCES:
            return [Finding("licence", at, "%r is the licence of a third-party proof file, which a row of %s pins by "
                                           "its path and the SHA-256 of its bytes, and no row names this file "
                                           "(docs/adding-a-proof.md, requirement 7)" % (spdx, THIRD_PARTY))]
        if held:
            return [Finding("licence", at, "%r is neither licence a proof file of %s has: %s, with Anthropic's "
                                           "copyright, for one made from Anthropic's proofs, or %s for one under %s"
                                           % (spdx, project, ANTHROPIC_LICENCE, PRIVATE_LICENCE,
                                              PROJECT_NOTICE.format(project=project)))]
        return [Finding("licence", at, "%r is neither licence a proof file has: %s, with Anthropic's copyright, for "
                                       "one made from Anthropic's proofs, or MIT for one written here (NOTICE)"
                                       % (spdx, ANTHROPIC_LICENCE))]
    for copy in _PRIVATE_ANY_CASE.finditer(head):
        if _PRIVATE_NAMED.match(head, copy.start()) is None:
            return [Finding("licence", "%s:%d" % (where, head.count("\n", 0, copy.start()) + 1),
                            "the copyright line of a project's NOTICE is `%s`, unchanged (docs/adding-a-proof.md, "
                            "requirement 7)" % PRIVATE_LINES[0].format(project="<project>"))]
    if spdx == PRIVATE_LICENCE and not held:
        return [Finding("licence", at, "%s is the licence of a proof file under its project's NOTICE, in a project "
                                       "whose project.yaml says `release: private` and whose folder holds a NOTICE "
                                       "file (docs/adding-a-proof.md, requirement 7); %s"
                                       % (PRIVATE_LICENCE, "there is no " + PROJECT_NOTICE.format(project=project)
                                          if held is False else
                                          "the project.yaml of this file's project does not say `release: private`"))]
    if anthropic and spdx != ANTHROPIC_LICENCE:
        return [Finding("licence", at, "a file with Anthropic's copyright line was made from Anthropic's proofs, so "
                                       "its licence line is SPDX-License-Identifier: %s (NOTICE)" % ANTHROPIC_LICENCE)]
    if spdx == ANTHROPIC_LICENCE and not anthropic:
        return [Finding("licence", at, "%s is the licence of a file made from Anthropic's proofs, which keeps "
                                       "Anthropic's copyright line, `(* Copyright <year> Anthropic PBC *)`, above "
                                       "it (NOTICE)" % ANTHROPIC_LICENCE)]
    for named in _ANTHROPIC_NAMED.finditer(head):
        if not (_ANTHROPIC_COPYRIGHT.match(head, head.rfind("\n", 0, named.start()) + 1)
                or (anthropic and _ANTHROPIC_RESTATED.match(head, named.start()))):
            return [Finding("licence", "%s:%d" % (where, head.count("\n", 0, named.start()) + 1),
                            "Anthropic's copyright line is `(* Copyright <year> Anthropic PBC *)`, unchanged "
                            "(docs/adding-a-proof.md, requirement 7)")]
    if spdx == PRIVATE_LICENCE and not any(m.group(1) == project and m.start() < spdx_lines[0].start()
                                           for m in notices):
        return [Finding("licence", at, "a file under %s has the line `%s` in its first %d lines, above its tag "
                                       "(docs/adding-a-proof.md, requirement 7)"
                                       % (PRIVATE_LICENCE, PRIVATE_LINES[0].format(project=project), HEADER_LINES))]
    foreign = next((m for m in mentions if m.group(1) != project), None)
    if foreign is not None:
        return [Finding("licence", "%s:%d" % (where, head.count("\n", 0, foreign.start()) + 1),
                        "this line names %s: a proof file of %s names no NOTICE but its own project's, %s "
                        "(docs/adding-a-proof.md, requirement 7)"
                        % (PROJECT_NOTICE.format(project=foreign.group(1)), project,
                           PROJECT_NOTICE.format(project=project)))]
    if mentions and spdx != PRIVATE_LICENCE:
        return [Finding("licence", "%s:%d" % (where, head.count("\n", 0, mentions[0].start()) + 1),
                        "this line goes with the tag `%s` under it and with no other licence lines: a proof file has "
                        "one licence (docs/adding-a-proof.md, requirement 7)" % PRIVATE_LINES[1])]
    if spdx is None and not lines[0].startswith(PROGRAM_LINES):
        # no licence line is left in the head (a copyright of Anthropic's, or the words of the copyright line of a
        # project's NOTICE, with no tag was refused above), so the file reads as one written here, under MIT or, in a
        # project that is `release: private` with a NOTICE, under that NOTICE: a head that names another licence in
        # words must say it with its tag.  So such a head of a private project gets this finding, not the one below.
        worded = _licence_words(head)
        if worded:
            words = ", ".join(repr(w) for w in dict.fromkeys(re.sub(_WRAP, " ", m.group()) for m in worded))
            under = (" under MIT" if not held else
                     ", which in %s is under %s" % (project, PROJECT_NOTICE.format(project=project)))
            return [Finding("licence", "%s:%d" % (where, head.count("\n", 0, worded[0].start()) + 1),
                            "its first %d lines name a licence in words (%s) and hold no licence line, so it reads as "
                            "a file written here%s: give it the SPDX-License-Identifier line of the licence they name "
                            "(docs/adding-a-proof.md, requirement 7)" % (HEADER_LINES, words, under))]
    if held and (spdx == "MIT" or (spdx is None and not lines[0].startswith(PROGRAM_LINES))):
        return [Finding("licence", at, "no proof file of %s, whose project.yaml says `release: private` and whose "
                                       "folder holds %s, is under MIT: one made from Anthropic's proofs has "
                                       "Anthropic's two lines, one of a program's instruction words or data opens with "
                                       "the comment of its kind, and any other has the lines `%s` and `%s` "
                                       "(docs/adding-a-proof.md, requirement 7)"
                                       % (project, PROJECT_NOTICE.format(project=project),
                                          PRIVATE_LINES[0].format(project=project), PRIVATE_LINES[1]))]
    if spdx != ANTHROPIC_LICENCE or targets is None:
        return []
    if unit not in targets:
        return [Finding("licence", at, "a file under %s needs a build record, %s, that lists %s under proofs.texts "
                                       "(NOTICE)" % (ANTHROPIC_LICENCE,
                                                     layout.record_path(*unit.split("/"), layout.of_path(where)),
                                                     ", ".join(ANTHROPIC_TEXTS)))]
    return []


def bare_licence(text):
    """Whether a proof file carries no licence line at all: _LICENCE_LINE, this module's own test of one (a licence
    tag, a copyright of Anthropic's, changed or not, or the words of the copyright line of a project's NOTICE, in any
    case, so a changed copy of that line is no bare file but a finding of scan_licence), matches nothing where
    scan_licence reads them (the first HEADER_LINES lines), the file does not open with the comment of its kind
    (PROGRAM_LINES), which carries none because the program's code in it keeps the program's licences
    (docs/adding-a-proof.md, requirement 7.1), and those lines name no licence in words (_licence_words).

    No rule reads this.  Requirement 7 says a file with no licence lines was written here, under the MIT licence, so
    scan_licence rightly finds nothing in one that names no other licence; but a file whose Anthropic header was
    dropped is the same bytes, and a count of findings cannot see it.  A whole-tree lint counts these files and prints
    the count (bare_report), which fails nothing: the count is what a later series writing the licence lines works
    down.  A file whose licence line is wrong -- a changed copyright of Anthropic's, a tag naming a licence no proof
    file has -- has a licence line and is no part of this count: it already fails the licence rule, and counting it
    twice would read as more debt of this kind than there is.  Nor is a file whose head names a licence in words with
    no licence line, for the same reason: the licence rule asks it for the tag of that licence.  For the same reason
    too scan_file leaves out of the count a bare file of a project that is `release: private` with a NOTICE
    (private_projects): no proof file there is under MIT, so scan_licence refuses it, and it is a finding, not debt."""
    lines = text.split("\n", HEADER_LINES)
    head = "\n".join(lines[:HEADER_LINES])
    return (_LICENCE_LINE.search(head) is None and not lines[0].startswith(PROGRAM_LINES)
            and not _licence_words(head))


def bare_report(bare):
    """The lines a whole-tree lint prints for the proof files that carry no licence line (bare_licence): the total,
    then one line per fuzz target, the most first and ties by name, since a total alone names nothing to work on.
    It is a count and not a finding, so it is printed where the sparse-checkout notice is, on stderr, and `oft lint`'s
    own summary line on stdout is untouched."""
    units = sorted(bare.items(), key=lambda kv: (-kv[1], kv[0] or ""))
    return "\n".join(["oft lint: %d proof file(s) in %d fuzz target(s) carry no licence line (no SPDX tag, no "
                      "copyright line of Anthropic's and no licence named in words in their first %d lines, and not "
                      "a file that opens with the comment of its kind): a count, which fails nothing"
                      % (sum(bare.values()), len(units), HEADER_LINES)]
                     + ["oft lint:   %s: %d" % (u or "(no fuzz target)", n) for u, n in units])


def _expression(tag):
    """The licence expression of an _SPDX match, as a sentence may end it: a closing stop or comma and runs of blanks
    do not count."""
    return " ".join(tag.group(1).rstrip(".;,").split())


_PROJECT_PREFILTER = re.compile(r"\b(?:Load|Cd|Dependency)\b")


def scan_project_rocq(text, where, *, strip=None):
    """A generated Rocq file of projects/ reads no file while it compiles (generate --check holds it to its
    rendering; this says why, if the rendering ever does).  The ReadFile commands are left to the generator.  strip:
    the text's _Strip, which scan_file shares among the rules that read the text stripped (None: one of its own)."""
    if not _PROJECT_PREFILTER.search(text):
        return []
    strip = _Strip(text) if strip is None else strip
    return _file_commands(strip, where, "proofs", "a file of projects/")


# The build files oft check builds a fuzz target's proofs from, in either layout: the statement folder's dune, which is
# the statement theory; the barrier dune of the per-project proofs folder, which shuts that folder out of it; and the
# proof library's lib/dune (check._guard_above, check._lib_targets).
BUILD_FILE = re.compile(r"(?:projects/[^/]+/[^/]+/(?:proofs/)?|%s/lib/)dune" % layout.PROOF_HARNESS_RE)
# What such a file may hold: the rule of check.build_file_problems in pull request #2900 (OSSV-688), which oft check
# applies itself once that merges.  At most one rocq.theory stanza, whose fields are name,
# package and theories alone, each of plain names, and at most one include_subdirs stanza of a mode.  A (flags ...)
# field there, or an (env ...) stanza, reaches `rocq compile` of the statements or of the library, and the audit cannot
# see every flag: a library typed with -impredicative-set loads into the wrapper without a word, since Rocq 9.2.0
# checks only the rewrite-rules flag of a library it loads (kernel/safe_typing.ml, check_flags_for_library), and Print
# Assumptions names no constant typed under it (vernac/assumptions.ml).  The set is written here, not read from the
# templates: generate --check holds each of these files to its template's rendering, so a template that renders a
# field puts that field in a file this rule reads.
THEORY_FIELDS = ("name", "package", "theories")
SUBDIRS_MODES = ("no", "unqualified", "qualified")
# The reader takes blanks, ; comments, parentheses and atoms of printable ASCII but ( ) ; " # |, and stops at anything
# else: a string, a block string, #| and #; (comments to some dune versions) and any other character are refused, not
# read, so nothing dune reads otherwise than this reader does gets through.
_DUNE_TOKEN = re.compile(r"[ \t\r\n\f]+|;[^\n]*|[()]|[!$-'*-:<-{}~]+")
_DUNE_NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*")


def _dune_forms(text):
    """The forms of the build file text as nested lists of atoms (_DUNE_TOKEN); ValueError for text it does not
    read."""
    top, stack, i = [], [], 0
    cur = top
    while i < len(text):
        m = _DUNE_TOKEN.match(text, i)
        if m is None:
            raise ValueError("%r at character %d is not read here" % (text[i], i))
        tok, i = m.group(), m.end()
        if tok == "(":
            stack.append(cur)
            cur.append([])
            cur = cur[-1]
        elif tok == ")":
            if not stack:
                raise ValueError("a ')' with no '('")
            cur = stack.pop()
        elif tok[0] not in " \t\r\n\f;":
            cur.append(tok)
    if stack:
        raise ValueError("a '(' with no ')'")
    return top


def _shown(form):
    return form if isinstance(form, str) else "(%s)" % " ".join(_shown(f) for f in form)


def build_file_problems(text):
    """What in text, a build file oft check builds from (BUILD_FILE), THEORY_FIELDS and SUBDIRS_MODES do not allow
    (the comment above them), one line each; [] when nothing.  A text the reader cannot read is one problem."""
    try:
        stanzas = _dune_forms(text)
    except ValueError as e:
        return ["it cannot be read: %s" % e]
    out, seen = [], set()
    for s in stanzas:
        head = s[0] if isinstance(s, list) and s and isinstance(s[0], str) else None
        if head not in ("rocq.theory", "include_subdirs"):
            out.append("%s is no rocq.theory or include_subdirs stanza" % _shown(s))
        elif head in seen:
            out.append("a second %s stanza" % head)
        elif head == "include_subdirs":
            if len(s) != 2 or s[1] not in SUBDIRS_MODES:
                out.append("%s names no mode of %s" % (_shown(s), ", ".join(SUBDIRS_MODES)))
        else:
            fields = set()
            for f in s[1:]:
                name = f[0] if isinstance(f, list) and f and isinstance(f[0], str) else None
                values = f[1:] if name else []
                if name not in THEORY_FIELDS:
                    out.append("%s in rocq.theory, which may hold only %s" % (
                        _shown(f), ", ".join("(%s ...)" % n for n in THEORY_FIELDS)))
                elif name in fields:
                    out.append("a second (%s ...) in rocq.theory" % name)
                elif (not values or (name != "theories" and len(values) != 1)
                      or not all(isinstance(v, str) and _DUNE_NAME.fullmatch(v) for v in values)):
                    out.append("%s in rocq.theory names %s" % (
                        _shown(f), "no list of plain names" if name == "theories" else "no one plain name"))
                fields.add(name)
        seen.add(head)
    return out


def scan_build_file(text, where):
    """proofs.  One finding for each thing the build file text at where (BUILD_FILE) holds that build_file_problems
    does not allow, naming it."""
    return [Finding("proofs", where, "%s; oft check builds from this file, so it holds a theory's name, package and "
                                     "theories and an include_subdirs mode alone" % p)
            for p in build_file_problems(text)]


# -------------------------------------------------------- contract-literals

# A contract file: the contract of one function, <fn>_c.v, under the Prog/ folder of a unit's proof library for the
# plain build (lib/Prog/) or for another build (lib/U/Prog/, lib/A/Prog/, lib/B/Prog/), in either layout.
CONTRACT_FILE = re.compile(layout.PROOF_HARNESS_RE + r"/lib/(?:[UAB]/)?Prog/(?:[^/]+/)*[^/]+_c\.v$")
# the paths row of a build's symbol fact, whose file name must be a build its harness.yaml publishes
SYMBOL_FACT = "projects/{project}/{harness}/symbols/*.tsv"
# the paths row of a whole program's shape file (OSSV-976's kind doc, section 3(c)), which only a whole program whose
# proof library names the model holds (dependencies.names_model)
SHAPE_FILE = "projects/{project}/{harness}/shape/*.v"
SHAPE_FILE_UNIT = (
    "a shape file, a definition of an until-stopped statement's shape, is a whole program's whose proof library names "
    "the model %s in its dependency file (whole_program: true in harness.yaml; %s), and %s/%s is not one")
# a shape file's path (SHAPE_FILE): it fixes what a statement means and oft check compiles it, so scan_file scans its
# text as a proof's (scan_proof)
SHAPE_ROCQ = re.compile(r"projects/[^/]+/[^/]+/%s/[^/]+\.v" % facts.SHAPE_DIR)
# the paths row of a build's line fact, whose file name must be a build without UBSan its harness.yaml publishes
LINE_FACT = "projects/{project}/{harness}/lines/*.tsv"
# the builds a fact of SYMBOL_FACT or LINE_FACT may be named for, of a facts.Harness, and the finding for another name
FACT_BUILDS = {SYMBOL_FACT: (facts.Harness.builds, "%r is no build %s/%s publishes"),
               LINE_FACT: (lambda h: facts.builds_without_ubsan(h.data), "%r is no build without UBSan that %s/%s "
                                                                         "publishes")}
# A hexadecimal numeral as Rocq lexes one, not the end of an identifier (A_0x132a0): its digits (and _), then a
# fraction (a `.` and at least one digit, so a sentence's full stop is none) and a binary exponent, each optional:
# 0x1.32ap16 is 0x132a0 (rocq 9.2, in Q).  Groups: the digits, the fraction's digits, the exponent.  It is an address
# when its value is an integer and an allocated section of one of the unit's builds holds it (scan_contract);
# any other (the image's base, a division's magic multiplier, a float's bits, a stack bound) is a number Symbols.v
# could not name.
_HEX = re.compile(r"(?<![\w'])0[xX]([0-9a-fA-F][0-9a-fA-F_]*)(?:\.([0-9a-fA-F][0-9a-fA-F_]*))?"
                  r"(?:[pP]([+-]?[0-9][0-9_]*))?")
# A decimal numeral as Rocq lexes one, not inside a name (A_78496, s_1) and not a field after a `.`: its digits (and
# _), then a fraction and a decimal exponent, each optional: 784.96e2 is 78496 (rocq 9.2, in Q).  Groups: the digits,
# the fraction's digits, the exponent.  It is an address under the same rule as a hexadecimal one (scan_contract): an
# integer that an allocated section holds, so a small count, size or offset is none.
_DECIMAL = re.compile(r"(?<![\w'.])([0-9][0-9_]*)(?:\.([0-9][0-9_]*))?(?:[eE]([+-]?[0-9][0-9_]*))?(?![\w'])")
# the most digits an integer below 2^64 has
_DIGITS_64 = len(str(2 ** 64))
# What a contract may use of one build's symbol fact (build_symbols)
BuildSymbols = collections.namedtuple("BuildSymbols", "table shared sections")


def build_symbols(rows):
    """What a contract may use of a build whose symbol fact is rows ([symbols.Sym]), as generate.symbols_v renders
    the build's module of Symbols.v: table, what the module defines (symbols.table); shared, {path: (name, what,
    paths)} of each path a name that two or more rows share would have, which the module does not define
    (names.symbol_idents), with the paths of that kind the module gives the functions of that name of a whole program,
    by their object files (none for a fuzz target); and sections, (address, end, name) of each allocated section that
    holds a byte, by address.  ValueError as names.symbol_idents."""
    tab = symbols.table(rows)
    given = collections.defaultdict(list)   # name: the identifiers the module gives the functions and objects of it
    for ident, r in tab.functions.items():
        given[r.name].append(ident)
    shared = {}
    for r in rows:
        section = r.kind == "section"
        ident = names.section_ident(r.name) if section else names.rocq_ident(r.name)
        if (tab.sections if section else tab.functions).get(ident) is None:
            for which, path in enumerate(symbols.paths(ident, section)):
                shared.setdefault(path, (r.name, "sections" if section else "functions or objects",
                                         [] if section else [symbols.paths(i, False)[which] for i in given[r.name]]))
    return BuildSymbols(tab, shared, tuple(sorted((r.address, r.address + r.size, r.name) for r in rows
                                                  if r.kind == "section" and r.size)))


def _section_of(value, builds):
    """(section, build) of the first build, in the order of builds, with an allocated section that holds the address
    value (of its sections that do, the one that starts last: a TLS section's addresses overlap the sections after
    it), or None."""
    for build, syms in builds.items():
        held = [(start, name) for start, end, name in syms.sections if start <= value < end] if syms else []
        if held:
            return max(held)[1], build
    return None


def contract_symbols(tree, rels):
    """{"<project>/<harness>": {build: build_symbols of its symbol fact}} of each unit with a contract file among rels,
    for each of its symbol facts (facts.Harness.symbol_facts), in that order, as generate.symbols_v reads them; None for
    a fact that does not load, which check_binary_facts reports, or that oft generate refuses (rules.symbol_facts,
    which check_binary_facts reports too).  A unit with no symbol fact is left out."""
    out = {}
    for unit in sorted({layout.unit_of(rel) for rel in rels if CONTRACT_FILE.match(rel)}):
        p, h = unit.split("/")
        harness = tree.projects[p].harnesses.get(h) if p in tree.projects else None
        for b, _rec, rel in harness.symbol_facts() if harness is not None else ():
            try:
                out.setdefault(unit, {})[b] = build_symbols(symbols.load(tree.path(rel))[1])
            except (ValueError, facts.BoundedFileError):
                out.setdefault(unit, {})[b] = None
    return out


def _numeral_parts(m):
    """(digits, fraction, sign, magnitude) of a _HEX or _DECIMAL match, with _ removed: the significand's digits, the
    fraction's digits, the exponent's sign, and its magnitude with leading zeros removed.  The two bases differ only
    after this parsing."""
    digits, fraction = m.group(1).replace("_", ""), (m.group(2) or "").replace("_", "")
    exponent = (m.group(3) or "0").replace("_", "")
    return digits, fraction, -1 if exponent.startswith("-") else 1, exponent.lstrip("+-").lstrip("0") or "0"


def _hex_value(m):
    """The value of a _HEX numeral when it is an integer below 2^64, which an address of a riscv64 program is; else
    None.  No power of two past that bound is computed, so no exponent makes lint build a huge number."""
    digits, fraction, sign, magnitude = _numeral_parts(m)
    mantissa = int(digits + fraction, 16)
    if not mantissa:
        return 0
    if len(magnitude) > 18:
        return None   # 2^(10^18) and more, or a fraction finer than any numeral a file holds
    shift = sign * int(magnitude) - 4 * len(fraction)
    if shift >= 0:
        return mantissa << shift if mantissa.bit_length() + shift <= 64 else None
    if -shift > mantissa.bit_length() or mantissa & ((1 << -shift) - 1):
        return None   # a fraction is left
    return mantissa >> -shift


def _decimal_value(m):
    """The value of a _DECIMAL numeral when it is an integer below 2^64; else None.  No power of ten past that bound
    is computed, and int() reads no more digits than such a number has."""
    digits, fraction, sign, magnitude = _numeral_parts(m)
    digits = (digits + fraction).lstrip("0") or "0"
    if len(magnitude) > 18:
        return 0 if digits == "0" else None
    shift = sign * int(magnitude) - len(fraction)
    if shift < 0:
        if digits == "0":
            return 0
        if -shift > len(digits) or digits[shift:].strip("0"):
            return None   # a fraction is left
        digits = digits[:shift].lstrip("0") or "0"
        shift = 0
    if digits == "0":
        return 0
    if len(digits) + shift > _DIGITS_64:
        return None
    value = int(digits) * 10 ** shift
    return value if value < 2 ** 64 else None


def scan_contract(text, where, builds, *, strip=None):
    """contract-literals.  The findings on the contract file `text` at `where` of a unit with symbol facts,
    builds ({build: build_symbols of its fact, or None for one that does not load}): each numeral, hexadecimal or
    decimal, whose value an allocated section of one of the builds holds, an address, which a rebuild moves and
    Symbols.v names; and
    each reference to Symbols.v (symbols.reference), read as the whole name Rocq reads, that the build's module does
    not define, so that a function the build lost (inlined, merged) is named before any compile (spec R3).  Comments
    and strings do not count (rocq.strip).  strip: as scan_wall_clock takes it."""
    stripped = (_Strip(text) if strip is None else strip)()
    out = []
    for numeral, value_of in ((_HEX, _hex_value), (_DECIMAL, _decimal_value)):
        for m in numeral.finditer(stripped):
            value = value_of(m)
            held = None if value is None else _section_of(value, builds)
            if held is not None:
                out.append((m.start(), "%s is inside %s of %s: name it from Symbols" % ((m.group(),) + held)))
    for m in symbols.ROCQ_NAME.finditer(stripped):
        ref = symbols.reference(m.group())
        if ref is None:
            continue
        module, path = ref
        build = symbols.BUILD_OF[module]
        if not path:
            continue   # the module itself (Import Symbols.Plain.)
        if build not in builds:
            msg = "%s has no symbol fact: Symbols.v has no module %s" % (build, module)
        elif builds[build] is None or symbols.defines(builds[build].table, path):
            continue   # defined, or a fact that does not load: check_binary_facts or oft generate reports that
        elif path in builds[build].shared:
            name, what, told = builds[build].shared[path]
            msg = ("%s has no symbol %s: %s names two or more %s of %s, so Symbols.v %s"
                   % (build, path, name, "functions" if told else what, build,
                      "names each by its object file: " + render.join_words(told) if told else "gives it no identifier"))
        else:
            msg = "%s has no symbol %s" % (build, path)
        out.append((m.start(), msg))
    return [Finding("contract-literals", "%s:%d" % (where, stripped.count("\n", 0, pos) + 1), msg)
            for pos, msg in sorted(out)]


# -------------------------------------------------------------- read-from

# A generated or ported proof file names the binary its numerals were read from, in a comment of its own that the
# start-up tools write (dev/stream/.../pins.py):
#
#     (* Read from: <file> (<project>/<harness> <build>) sha256 <hex>; unstripped twin sha256 <hex> *)
#
# and, where the generator wrote the pin inside the parenthesis,
#
#     (* Read from: <file> (<project>/<harness> <build>, pin <hex>); unstripped twin sha256 <hex> *)
#
# Until this rule nothing read those comments, so one that named another fuzz target's image passed every check.
# <file> must be the `file` of a build its own fuzz target's harness.yaml records, and every digest the comment
# holds must be that build's pinned SHA-256.  Three things are left alone, each because the facts cannot judge it or
# it is not this fuzz target's claim: the unstripped twin, which is the same link without --strip-all, read for its
# symbol names, and which no harness.yaml pins (tools/oft/symbols.py), so its clause is cut out before the digests
# are read; a withheld build, which shows no digest at all (the `withheld` rule); and a build record's copy of
# someone else's proof text, which scan_file does not pass here.
#
# A fourth: the donor's line in a relocated file.  A proof ported from another fuzz target keeps the line that says
# which image the donor's numerals were read from, and gains a line of its own for this fuzz target's image; the
# donor's line is never rewritten, because that would make the file say something false to satisfy a check.  Such a
# line names another fuzz target's binary, and it passes ONLY when the same file also carries a `Read from:` that
# names a build of its OWN fuzz target whose name and SHA-256 are the pin that unit's harness.yaml gives.  Three
# things this deliberately does not do, each of which would make the rule weaker than no rule at all for the name it
# cleared: a name that is no build of any fuzz target the tree records is still a finding (read_from_donor_names);
# a donor line alone, with no line of this fuzz target's own, is still a finding; and a pin that cannot be read --
# a withheld build, or a record with no sha256 -- is not a pin that matched, so it clears nothing.  The pins are the
# ones the tree being linted holds: facts.load reads the checkout at the ref CI checked out and no other ref, and
# never a local rebuild of a binary.
# An exempt donor line does not fail, and it is not invisible either: it is counted and reported (READ_FROM_DONOR,
# split_donors), as a pending licence finding is.
# The comment's text runs to its `*)`, or to the end of the file when it has none: a `(.*?)\*\)` that can fail
# backtracks over every start, which on a 5 MiB file with an unclosed `(* Read from:` takes hours rather than the
# milliseconds this costs.
READ_FROM = re.compile(rf"\(\*\s*Read from:[{_BLANKS}]*([^\s()]+)(.*?)(?:\*\)|\Z)", re.S)
READ_FROM_TWIN = re.compile(rf"unstripped twin[{_BLANKS}]+sha256[{_BLANKS}]+[0-9a-f]{{64}}")
READ_FROM_DIGEST = re.compile(r"(?<![0-9A-Za-z])[0-9a-f]{64}(?![0-9A-Fa-f])")

# the rule name of an exempt donor line: not a finding, and not silence either (split_donors, donors_by_unit)
READ_FROM_DONOR = "read-from-donor"


def read_from_builds(tree, rel):
    """{the file name of a build of rel's fuzz target: (build, its harness.yaml record)}, or None when the tree holds
    no harness.yaml for that fuzz target (facts.load reports that on its own)."""
    project, _, harness = (layout.unit_of(rel) or "").partition("/")
    p = tree.projects.get(project)
    h = None if p is None else p.harnesses.get(harness)
    if h is None:
        return None
    return {rec["file"]: (b, rec) for b, rec in h.builds(published_only=False)
            if isinstance(rec, dict) and isinstance(rec.get("file"), str)}


def read_from_donor_names(tree):
    """The `file` of every build of every fuzz target the tree records: the names a `Read from:` line can carry that
    are some fuzz target's binary.  A relocated file's donor line names one of these; a typo, a stale name or an
    invented one names none, and is a finding whatever else the file carries.  One pass over the facts, kept on the
    tree (each worker process of a run has its own copy of it, and reads every proof file through it)."""
    found = getattr(tree, "_read_from_donor_names", None)
    if found is None:
        found = {rec["file"] for p in tree.projects.values() for h in p.harnesses.values()
                 for _, rec in h.builds(published_only=False)
                 if isinstance(rec, dict) and isinstance(rec.get("file"), str)}
        tree._read_from_donor_names = found
    return found


def read_from_own_pin(comments, builds):
    """True where one of the file's `Read from:` comments names a build of its own fuzz target and every SHA-256 it
    holds is that build's pin: the line a relocated file gains for the image its own numerals were read from.  A
    build whose record gives no pin (a withheld one, or one with no sha256 at all) cannot be matched, so it never
    makes this true: a pin that cannot be read is not a pin that matched.  comments: [(name, the text after it)]."""
    for name, rest in comments:
        if name not in builds:
            continue
        pin = builds[name][1].get("sha256")
        if not isinstance(pin, str):
            continue
        digests = READ_FROM_DIGEST.findall(rest)
        if digests and all(d == pin for d in digests):
            return True
    return False


def scan_read_from(text, where, tree):
    """read-from.  The findings on the proof file `text` at `where`: each `(* Read from: ... *)` comment names a
    binary its own fuzz target's harness.yaml records, and every SHA-256 it holds outside the unstripped twin's
    clause is the size-and-SHA-256 pin harness.yaml gives that build.  A withheld build shows no digest at all (the
    `withheld` rule says so), so a comment that names one is left alone: there is nothing to compare it with.  A
    relocated file's donor line, which names another fuzz target's binary, is exempt only where the same file also
    carries a line of its own fuzz target's that matches that unit's pin (read_from_own_pin); it comes back as a
    READ_FROM_DONOR item, which split_donors counts and reports and never fails."""
    if "Read from:" not in text:
        return []
    builds = read_from_builds(tree, where)
    if builds is None:
        return []
    found = [(m.start(), m.group(1), READ_FROM_TWIN.sub("", m.group(2))) for m in READ_FROM.finditer(text)]
    own_pin = read_from_own_pin([(name, rest) for _, name, rest in found], builds)
    out = []
    for start, name, rest in found:
        at = "%s:%d" % (where, text.count("\n", 0, start) + 1)
        if name not in builds:
            if own_pin and name in read_from_donor_names(tree):
                out.append(Finding(READ_FROM_DONOR, at,
                                   "reads %s, which is another fuzz target's binary; this file also names the "
                                   "pinned build of %s, so it is a relocated file keeping the donor's line"
                                   % (name, layout.unit_of(where))))
                continue
            out.append(Finding("read-from", at, "reads %s, which is no build of %s: its builds are %s"
                               % (name, layout.unit_of(where),
                                  ", ".join(sorted(builds)) if builds else "none")))
            continue
        build, rec = builds[name]
        pin = rec.get("sha256")
        if not isinstance(pin, str):
            continue   # a withheld build: harness.yaml gives no digest to compare with
        digests = READ_FROM_DIGEST.findall(rest)
        if not digests:
            out.append(Finding("read-from", at, "reads %s and names no SHA-256 of it, so it pins no build: "
                                                "harness.yaml pins the %s build at sha256 %s (%s bytes)"
                               % (name, build, pin, rec.get("bytes"))))
            continue
        for d in digests:
            if d != pin:
                out.append(Finding("read-from", at,
                                   "reads %s at sha256 %s, but harness.yaml pins the %s build of %s at sha256 %s "
                                   "(%s bytes)" % (name, d, build, layout.unit_of(where), pin, rec.get("bytes"))))
    return out


def donors_by_unit(donors):
    """[(fuzz target, how many exempt donor `Read from:` lines its files carry)], sorted by fuzz target: what
    `oft lint` prints of them unless it is asked for each one (--list-donors)."""
    return sorted(collections.Counter(finding_unit(f) for f in donors).items())


def split_donors(found, donors=None):
    """The exempt donor lines of found (READ_FROM_DONOR) go to donors, a list, when one is given, and never to the
    result: a relocated file's donor line does not fail, and the population stays visible instead of becoming
    invisible.  This is how a pending licence finding is reported (apply_pending), for the same reason."""
    kept = []
    for f in found:
        if f.rule == READ_FROM_DONOR:
            if donors is not None:
                donors.append(f)
        else:
            kept.append(f)
    return kept


# --------------------------------------------------------- paths, withheld

# What may hold binary bytes (a NUL byte): a counterexample's and a finding's runs, in either layout (layout.py), a
# mutant run's input kept as evidence in a fuzz target's provenance and a statement's instance (the same kind of file:
# a fuzz input), and the tests' fixtures; and a classifier program that its proof.yaml pins (classifier_programs),
# which is proof data its proof verifies on its own.  Binary data anywhere else is a release asset, not a file in git.
BINARY_OK = tuple("%s/%s" % (d, run) for lay in layout.LAYOUTS
                  for d in (layout.counterexample_dir("*", "*", "*", lay), layout.finding_dir("*", "*", "*", lay))
                  for run in ("input.bin", "control.bin")) + (
    "projects/*/*/proofs/provenance/evidence/mutants/*/input.bin",
    "projects/*/*/proofs/provenance/evidence/instances/*", "tools/oft/tests/**",
    "dev/stream/tests/data/img-overlap-preset/bin/fuzz_preset/fuzz_preset.asan",
    "dev/stream/tests/data/img-overlap-preset/bin/fuzz_preset/fuzz_preset.asan-ubsan",
    "dev/stream/tests/data/img-overlap-preset/unstripped/fuzz_preset/fuzz_preset.asan",
    "dev/stream/tests/data/img-overlap-preset/unstripped/fuzz_preset/fuzz_preset.asan-ubsan")
NUL_BYTE = "a NUL byte: binary data is a release asset, not a file in git"


def classifier_programs(tree):
    """{path: (sha256, proof directory)} of each classifier program a proof.yaml pins (classifier.elf and
    classifier.sha256): the one ELF file, and the one binary file, a proof directory may hold."""
    return {pd.path + "/" + pd.data["classifier"]["elf"]: (pd.data["classifier"]["sha256"], pd.path)
            for pd in tree.proofs.values() if pd.data.get("classifier")}

# This tuple lists the only ELF files kept in git, besides a classifier program that its proof.yaml pins.  check_paths
# skips the ELF rule for a path listed here and then applies the NUL-byte rule to it, so BINARY_OK allows each path too.
# A path under tools/oft/tests/fixtures/elf/ is for a small ELF file of the tests of tools/oft, built as the README.md
# of that directory says; BINARY_OK's tools/oft/tests/** allows it.  A path under
# dev/stream/tests/data/img-overlap-preset/ is for a fuzz_preset image of record that the stream's overlap test reads;
# the SHA256SUMS of that directory pins it, and BINARY_OK lists it by exact path.  pr.yml lints a change by its base's
# rules, so a path goes in here before its file does.
ELF_FIXTURES = ("tools/oft/tests/fixtures/elf/two.stripped", "tools/oft/tests/fixtures/elf/two.unstripped",
                "tools/oft/tests/fixtures/elf/computed_goto_global.elf",
                "tools/oft/tests/fixtures/elf/computed_goto_biased.elf",
                "tools/oft/tests/fixtures/elf/named.stripped", "tools/oft/tests/fixtures/elf/named.unstripped",
                "tools/oft/tests/fixtures/elf/named-moved.stripped",
                "tools/oft/tests/fixtures/elf/named-moved.unstripped",
                "dev/stream/tests/data/img-overlap-preset/bin/fuzz_preset/fuzz_preset.asan",
                "dev/stream/tests/data/img-overlap-preset/bin/fuzz_preset/fuzz_preset.asan-ubsan",
                "dev/stream/tests/data/img-overlap-preset/unstripped/fuzz_preset/fuzz_preset.asan",
                "dev/stream/tests/data/img-overlap-preset/unstripped/fuzz_preset/fuzz_preset.asan-ubsan")
DERIVED_FILE = "a derived file (.vo, .hex, .pyc, ...): these are never stored"


# What `index_files` answers when it asked git and git could not answer, which is neither "the index holds it"
# nor "there is no index here".  An error that becomes a permission is how a check stops checking: four of them
# were found in one evening (a manifest blob that would not read scoring as "no manifest", `uv export --frozen`
# exiting 0 on a stale lock, a file of planted cases under a `main()` nobody called, and a job skipped behind an
# unrelated red), so a path that this cannot check against the index is a finding (the review of 669).
INDEX_UNREADABLE = object()


def index_files(root):
    """Every path in git's index; None where root is no git checkout; INDEX_UNREADABLE where git could not say.

    `walk` lists the untracked files .gitignore does not exclude as well, which is right for "what could be
    committed" and wrong for "what a provenance line may name": a path that is on this disk and in nobody's
    index passes here and fails in CI, and a check that disagrees with CI teaches people to distrust CI.

    The two absences are different and are kept apart.  A tree with no `.git` (a fixture, an unpacked release)
    has no index to disagree with, and the other conditions still judge the path.  A tree that HAS one and whose
    git will not read it is a question this cannot answer, and the caller refuses rather than allows.
    """
    if not os.path.exists(os.path.join(root, ".git")):
        return None
    try:
        r = subprocess.run(["git", "-C", root, "ls-files", "-z", "--cached"], capture_output=True)
    except OSError:
        return INDEX_UNREADABLE
    if r.returncode != 0:
        return INDEX_UNREADABLE
    return {p for p in r.stdout.decode().split("\0") if p}


def index_links(root, among):
    """The paths of `among` that git's index holds as symbolic links (mode 120000): a sparse checkout leaves them off
    disk, so only the index says what they are.  Empty when among is empty or root is no git checkout."""
    if not among or not os.path.exists(os.path.join(root, ".git")):
        return set()
    r = subprocess.run(["git", "-C", root, "ls-files", "-z", "-s", "--cached"], capture_output=True)
    if r.returncode != 0:
        raise IndexUnreadable(r.stderr.decode("utf-8", "replace").strip())
    out = set()
    for rec in r.stdout.decode().split("\0"):
        meta, _, rel = rec.partition("\t")
        if rel in among and meta.startswith("120000 "):
            out.add(rel)
    return out


# Hand-written files that only lint judges, kept here rather than in paths.TABLE because paths.py is part of the
# checker (keys.NOT_THE_CHECKER does not name it), so a pattern added there re-keys every unit.  The two skills that
# move here from the shared skills plugin: how to find the proved statement a new statement ports from, and how to
# restate a text without copying it; the commit that adds their files also adds both to release_tree.INTERNAL, which
# cuts them from a release.  And toolchain/requirements.txt, the PyYAML pin the checker image installs
# (toolchain/checker.Dockerfile), which the release that moves tools/oft/ to oft/ and oftdev/ gives a paths.TABLE row.
# And toolchain/rocq-patches/*.patch, the kernel patches the checker image builds Rocq 9.2.0 with (OSSV-644; the
# Dockerfile pins each by its SHA-256): here first, since pr.yml lints a change by its base's rules, and the change that
# adds the patches can pass only a lint whose base admits them.
# And dev/licence/, the shared licence-record generator (OSSV-400) and its tests, which every unit's made_from.py calls:
# lint admits it, and pr.yml lints a change by its base's rules; it is outside tools/, so keys.checker, which lists
# tools/ alone, holds none of it; and a release carries it, since release_tree.INTERNAL does not name it.
# And the files of the three checks that each pull request of the public repository gets, which OSSV-553's change,
# the one after this one, adds: here first, since pr.yml lints a change by its base's rules.  The held-content
# workflow scans the text a pull request adds for keys and names that must stay private; its scanner, its pattern
# table, the lines no pattern may match and the digest of its private patterns are under .github/held/.  The workflow
# that scans the public repository's pull requests with the private patterns is internal (LINT_ONLY_INTERNAL, below;
# Dispatch issue OSSV-898), and no release carries it.  The statement-freeze and pin-coherence workflows have their
# scripts under .github/guards/.  Each is named by its exact path, so a new file in .github/held/ or .github/guards/ has
# no class until a change names it; and a release carries them, since release_tree.INTERNAL does not name them.
# The tests of the three checks, which OSSV-553 adds under tools/oft/tests/, have the class of a paths.TABLE row.
# And the files of the public repository's review that no paths.TABLE row matches.  The pattern .github/review/** admits
# each file under .github/review/, at any depth: the review's rules files, review.md and review-answer.md, and the
# copies of the skills that the review loads, each with its licence where it has one.  So a new file there needs no
# change to lint.  Four exact entries admit the files of the gh-aw workflow that runs the review:
# .github/workflows/review.md, the workflow's source; .github/workflows/review.lock.yml, the workflow that
# `gh aw compile` writes from it; .github/workflows/issue-reply.yml, the plain workflow that posts a reply to an issue
# once its text is approved; and .github/aw/actions-lock.json, gh-aw's pins of the actions that the
# compiled workflow uses.  All of these are here first, since pr.yml lints a change by its base's rules: so the entries
# are on main before the files.  An exact entry gives a neighbour no class; and a release carries them, since
# release_tree.INTERNAL does not name them.
# And .github/workflows/workflow-size.yml, which Dispatch issue OSSV-841 adds: a workflow of its own that fails a pull
# request or a merge queue group in which any workflow file is over 490,000 bytes.  GitHub starts no run of a workflow
# file over 500 KB, so pr.yml's own guard cannot run once pr.yml is past that, and this small file still starts.  Here
# first, since pr.yml lints a change by its base's rules; a release carries it, as it carries pr.yml, which it guards.
# And the scripts of pr.yml's steps under .github/scripts/pr/, which OSSV-841 moves there so that pr.yml stays well under
# that limit: each holds one step's run text byte for byte, and the step's whole `run:` calls it from the commit the
# workflow runs from.  Here first, since pr.yml lints a change by its base's rules.  Each is named by its exact path, so
# a new file in .github/scripts/ has no class until a change names it; a release carries them, as it carries pr.yml.
# And the four scripts of pr.yml's unread_tables job, which OSSV-299's R6 adds with the job (pull request #3566):
# unread-tables-touched.sh, unread-tables-overlay.sh, unread-tables-install.sh and unread-tables-ratchet.sh, each the
# run text of one of the job's steps, as OSSV-299's R10 asks of a body over 10 lines.  Here first, for the same reason.
# And .github/repo-pair-import-paths, a path of the move of this repository's export to the public repository
# (Dispatch issue OSSV-602): here first, since pr.yml lints a change by its base's rules.  The export publishes the file
# from .public/ (LINT_ONLY_INTERNAL, below).  Lint must admit the file on the public repository's main, where main-gate
# runs lint on each pull request.  So it is hand and not internal, and the cut keeps it.  It is named by its exact path,
# so a neighbour gets no class.
# And .github/workflows/service.yml, which Dispatch issue OSSV-299 adds: a workflow that pr.yml and release-check.yml
# call, which holds the jobs of a half of a run on the shared Rocq build service.  Here first, since pr.yml lints a
# change by its base's rules; a release carries it, as it carries pr.yml, which calls it.  It is named by its exact
# path, so a neighbour gets no class.
# And .github/workflows/search-rows-rocq.yml, which Dispatch issue OSSV-464 adds: a workflow that pr.yml calls, which
# holds the compiled rows' test job.  Here first, since pr.yml lints a change by its base's rules; a release carries it,
# as it carries pr.yml, which calls it.  It is named by its exact path, so a neighbour gets no class.
# And the files that OSSV-299's R10 adds: the five workflows that pr.yml calls once its jobs are split among them
# (pr-check.yml, pr-after-lint.yml, pr-after-plan.yml, pr-drafts.yml and pr-queue.yml), the scripts under
# .github/scripts/pr/ of the long step bodies that R10 moves out of pr.yml and those workflows, and the two scripts of
# the check_rules job of .github/workflows/service.yml.  Here first, since pr.yml lints a change by its base's rules; a
# release carries them, as it carries pr.yml.  Each is named by its exact path, so a neighbour gets no class.
# And a project's NOTICE (PROJECT_NOTICE), which a maintainer writes for a project whose proof files are under it
# (private_projects, scan_licence): here first, since pr.yml lints a change by its base's rules, and the change that
# adds a NOTICE can pass only a lint whose base admits it.  No key reads it (keys.py reads a project's project.yaml
# and harness.yaml files alone).  The release cut keeps nothing of a `release: private` project but its project.yaml
# in the held form and its page (release_tree), so a NOTICE ships only with a project that is not private: check_paths
# refuses one there.
# And .github/workflows/stall-guard.py, the relay through which each job of pr.yml and of the workflows it calls reaches
# github.com (tools/oft/README.md, "The stall guard"): in .github/workflows/ so that a change to it needs the Workflows
# permission, as one to pr.yml does.  Here first, since pr.yml lints a change by its base's rules; a release carries
# it, as it carries pr.yml, which starts it.  It is named by its exact path, so a neighbour gets no class.
# And the shipped files of the Buck2 build of Dispatch issue OSSV-1393, at paths that no pattern matched before it:
# .buckconfig, which holds local values alone (the build service's are in its internal twin, below), and .buckroot,
# Buck2's empty marker of the project's root; the root BUCK, the targets of theories/ and of the checker's files;
# buck2/bin/buck2, the wrapper, a text file (the rule paths refuses an ELF file there), which a release's build runs
# too; the rules, the generated files, the platforms, the toolchains and the Python environment (buck2/rules/,
# buck2/gen/, buck2/platforms/, buck2/toolchains/, buck2/python/) and the .bzl files of buck2/ itself; and
# workflow_steps/, the one folder of the modules that hold the logic of a shipped workflow's steps, outside tools/ so
# that a module added there moves no key.  The folder is buck2/, not buck/, which differs from the root BUCK only in
# case: the rule paths refuses two such paths, of which a checkout on a case-insensitive file system keeps one.  A build
# file (each BUCK, PACKAGE, BUCK_TREE and .bzl file outside projects/<p>/, buck2/memory_classes.bzl among them) names
# what a release may leave out only inside marked blocks, which the cut takes out (release_tree.MARKED_BUILD_FILES).
# Here first, since pr.yml lints a change by its base's rules; a release carries them, since release_tree.INTERNAL does
# not name them.  A build file in a folder that a paths.TABLE row covers, such as tools/oft/**, dev/stream/**, tests/**
# or changes/*/*, needs no entry here, since classify_path reads these lists only for a path that no row matches; two
# entries of these lists that match one path fail the rule paths.
LINT_ONLY_HAND = (".claude/skills/porting-released-proofs/SKILL.md",
                  ".claude/skills/porting-released-proofs/references/*.md",
                  ".claude/skills/clean-room-restatement/SKILL.md",
                  ".claude/skills/clean-room-restatement/references/*.md",
                  "toolchain/requirements.txt",
                  "toolchain/rocq-patches/*.patch",
                  "dev/licence/**",
                  ".github/workflows/held-content.yml",
                  ".github/held/held_content_scan.py",
                  ".github/held/detectors.tsv",
                  ".github/held/must-pass-lines.txt",
                  ".github/held/private-detectors.sha256",
                  ".github/workflows/statement-freeze.yml",
                  ".github/guards/statement_freeze.py",
                  ".github/workflows/pin-coherence.yml",
                  ".github/guards/pin_coherence.py",
                  ".github/review/**",
                  ".github/workflows/review.md",
                  ".github/workflows/review.lock.yml",
                  ".github/workflows/issue-reply.yml",
                  ".github/aw/actions-lock.json",
                  ".github/workflows/workflow-size.yml",
                  ".github/scripts/pr/check-build-files.sh",
                  ".github/scripts/pr/lint-left-out.sh",
                  ".github/scripts/pr/lint-strip.sh",
                  ".github/scripts/pr/lps-pin-labels.sh",
                  ".github/scripts/pr/lps-pin-manifest.sh",
                  ".github/scripts/pr/lps-pin-packages.sh",
                  ".github/scripts/pr/made-from-records.sh",
                  ".github/scripts/pr/made-from-tests.sh",
                  ".github/scripts/pr/plan-elsewhere.sh",
                  ".github/scripts/pr/plan-lint-gate.sh",
                  ".github/scripts/pr/stream-tools-base-tree.sh",
                  ".github/scripts/pr/stream-tools-entry-points.sh",
                  ".github/scripts/pr/stream-tools-history.sh",
                  ".github/scripts/pr/stream-tools-pins.sh",
                  ".github/scripts/pr/plan.sh",
                  ".github/scripts/pr/plan-fork-drafts.sh",
                  ".github/scripts/pr/lint-ledger.sh",
                  ".github/scripts/pr/lint.sh",
                  ".github/scripts/pr/lint-binscan.sh",
                  ".github/scripts/pr/lint-render.sh",
                  ".github/scripts/pr/check-dependencies.sh",
                  ".github/scripts/pr/check-statements.sh",
                  ".github/scripts/pr/check-draft-ids.sh",
                  ".github/scripts/pr/check-drafts.sh",
                  ".github/scripts/pr/check.sh",
                  ".github/scripts/pr/check-log-links.sh",
                  ".github/scripts/pr/stream-tools-shellcheck-key.sh",
                  ".github/scripts/pr/stream-tools-shellcheck.sh",
                  ".github/scripts/pr/stream-tools-changed.sh",
                  ".github/scripts/pr/stream-tools-check.sh",
                  ".github/scripts/pr/stream-tools-collect.sh",
                  ".github/scripts/pr/unread-tables-touched.sh",
                  ".github/scripts/pr/unread-tables-overlay.sh",
                  ".github/scripts/pr/unread-tables-install.sh",
                  ".github/scripts/pr/unread-tables-ratchet.sh",
                  ".github/repo-pair-import-paths",
                  ".github/workflows/service.yml",
                  ".github/workflows/search-rows-rocq.yml",
                  ".github/workflows/pr-check.yml",
                  ".github/workflows/pr-after-lint.yml",
                  ".github/workflows/pr-after-plan.yml",
                  ".github/workflows/pr-drafts.yml",
                  ".github/workflows/pr-queue.yml",
                  ".github/scripts/pr/plan-hold.sh",
                  ".github/scripts/pr/plan-workflow-size.sh",
                  ".github/scripts/pr/plan-pr-head.sh",
                  ".github/scripts/pr/plan-reach.sh",
                  ".github/scripts/pr/lint-base.sh",
                  ".github/scripts/pr/tests-reviewed.sh",
                  ".github/scripts/pr/tests-released-pin.sh",
                  ".github/scripts/pr/check-work.sh",
                  ".github/scripts/pr/lps-pin-verifier-base.sh",
                  ".github/scripts/pr/lps-pin-pin.sh",
                  ".github/scripts/pr/lps-pin-attestation.sh",
                  ".github/scripts/pr/lps-pin-runner-attestation.sh",
                  ".github/scripts/pr/lps-pin-runner-tools.sh",
                  ".github/scripts/pr/lps-pin-no-project-models.sh",
                  ".github/scripts/pr/lps-pin-opam-packages.sh",
                  ".github/scripts/pr/lps-pin-theories.sh",
                  ".github/scripts/pr/cluster-tests-pytest.sh",
                  ".github/scripts/pr/corpus-rows-history.sh",
                  ".github/scripts/pr/corpus-rows-checker.sh",
                  ".github/scripts/pr/rekey-rekey.sh",
                  ".github/scripts/pr/rekey-own.sh",
                  ".github/scripts/pr/release-window-window.sh",
                  ".github/scripts/pr/release-window-drift.sh",
                  ".github/scripts/pr/required-collect.sh",
                  ".github/scripts/pr/service-check-rules-work.sh",
                  ".github/scripts/pr/service-check-rules-tree.sh",
                  ".github/workflows/stall-guard.py",
                  ".buckconfig",
                  ".buckroot",
                  "BUCK",
                  "buck2/bin/buck2",
                  "buck2/rules/**",
                  "buck2/gen/**",
                  "buck2/platforms/**",
                  "buck2/toolchains/**",
                  "buck2/python/**",
                  "buck2/*.bzl",
                  "workflow_steps/**",
                  PROJECT_NOTICE)
# What only this repository has, as paths.TABLE's internal rows are, that only lint judges, here for the same reason:
# a row of paths.TABLE is part of the checker, and the INTERNAL of paths.py is made of those rows.  dev/enroll/, the
# place of the scripts that carry a merged theorem-labs/oss-verify enrollment into these facts, which enroll.yml and
# enroll-build.yml run and no check opens: outside tools/, so keys.checker, which lists tools/ alone, holds none of
# them (OSSV-276; they leave tools/enroll/, whose paths.TABLE row is internal, in the commit after this one, since
# pr.yml lints a change by its base's rules).  And .github/rekey-window, the file on main whose bytes say whether a
# re-key window is open (pr.yml's rekey job reads it from the base's tree): only this repository opens such a window
# (OSSV-413).  release_tree.INTERNAL is each entry of this list (a directory with its trailing /, a file as
# it is), then the INTERNAL of paths.py, then release_tree.SKILLS
# (test_release_tree.test_every_internal_path_is_one_the_cut_removes), so the cut removes dev/enroll/ whole and the
# window file, and is_internal reads them for secrets alone, as it reads tools/enroll/.
# paths.TABLE's tools/enroll/** row then matches nothing.  A dev/enroll/** row and a .github/rekey-window row of
# paths.TABLE could take the place of the first two entries.  Dispatch issue OSSV-424 changed paths.py and kept them
# here: its R5 names this list as the place of the scan workflow (.github/workflows/held-refscan.yml), and it moves
# no other entry.
# dev/gateway-model/, the model gateway's formal model (OSSV-498): Rocq definitions and an extracted checker that its
# own build script builds, and that no checker unit reads but a whole program whose dependency file names it
# (tools/oft/dependencies.py: its theories/ alone, in that unit's key and view); no release carries it, so the cut
# removes it whole; and .github/workflows/gateway-model.yml, the workflow that builds and checks it.
# And .github/workflows/gateway-model-group.yml, which Dispatch issue OSSV-498 adds: a workflow that pr.yml calls,
# which holds the model gateway's formal model's jobs of a merge queue group.  Here first, since pr.yml lints a change
# by its base's rules.  No release carries it: the cut removes it, and pr.yml's job gateway_model, which calls it, and
# each line of pr.yml that names that job are in marked blocks that the cut takes out (OSSV-1046).  It is named by its
# exact path, so a neighbour gets no class.
# dev/evals/, the tools that run this repository's evals (OSSV-643: dev/evals/paired-run/, the runner and the
# sandbox of a paired run), which no check opens and no release carries, so the cut removes it whole and no unit's
# key moves; and .github/workflows/paired-run.yml, the workflow that runs the paired run's tests.
# repo-pairs/ and nine workflows of the move of this repository's export to the public repository (Dispatch issue
# OSSV-602): here first, since pr.yml lints a change by its base's rules.  They are the parts and the workflows of the
# repository pair on this repository's side, so no release carries them: the cut removes them, and lint reads them for
# secrets alone.  repo-pairs/ holds the parts of the pair.  Dispatch issue OSSV-860 adds it with four workflows:
# .github/workflows/repo-pair-export.yml, .github/workflows/repo-pair-import.yml,
# .github/workflows/repo-pair-preview.yml and .github/workflows/repo-pair-scan.yml.  Dispatch issue OSSV-862 adds
# .github/workflows/maintainer-holds.yml, .github/workflows/repo-pairs-ready.yml,
# .github/workflows/public-projection.yml and .github/workflows/public-scan.yml.  The last pull request of Dispatch
# issue OSSV-602 adds .github/workflows/release-pull-request.yml.  Each workflow is named by its exact path, so a
# neighbour gets no class.
# .public/ is a path of the same move (Dispatch issue OSSV-602): the public text of files that the export publishes at
# other paths.  Dispatch issue OSSV-862 commits its first files, so it is here first for the same reason.  The paths
# rule gives each file of .public/ the class internal at its .public/ path, and its byte rules read that path too: the
# size cap, and the refusal of a NUL byte, of an ELF file and of a Git LFS pointer.  The cap is facts.file_cap of the
# .public/ path, for example 5,242,880 bytes for .public/index/statements.tsv against 67,108,864 for
# index/statements.tsv.  No lint exception clears a paths finding.  The per-file text rules read each file of .public/
# for a private key or an access token alone (SECRETS),
# as they read every internal path.  At a .public/ path, the text rules that depend on where a path starts would judge
# the file wrongly, so they do not read it.  Another check judges the published text: the public repository's CI lints
# the published tree at its real paths.  Later pull requests of the move add two more checks.  The guard of the export
# (Dispatch issue OSSV-860) reads the lines that each export commit adds.  The check public-projection (Dispatch issue
# OSSV-862) holds each file of .public/ equal to what the cut writes.  The cut removes .public/, so no release carries
# the directory at its own path.
# .github/workflows/rocq-release.yml, the release test of the shared Rocq build service (OSSV-299) on the service's
# test instance, the one workflow whose token the service's release-test account accepts (INFRA-4207).  `oft check`
# does not open it, so no release carries it.
# .github/workflows/platform-release.yml, which the pull request of Dispatch issue OSSV-838 adds: the release workflow
# of this repository, which makes each platform release from this repository's main.  It is here first, since
# pr.yml lints a change by its base's rules.  It never ships: only this repository makes a release, as with
# publish.yml and publish-gate.yml, which paths.py holds internal.
# .github/workflows/held-refscan.yml, the daily scan of the public refs for held fuzz targets, which the pull request
# of Dispatch issue OSSV-377 adds: the cut removes it too.
# .github/workflows/held-content-private.yml, the scan of the public repository's pull requests with the private rows,
# which no release carries (Dispatch issue OSSV-898).  It runs in this repository alone, so the cut removes it too.
# .github/workflows/verdicts.yml, the one writer of the store of build-cluster results (Dispatch issue OSSV-832), which
# no check opens and no release carries: here first, since pr.yml lints a change by its base's rules, and the cut
# removes it too.
# .github/workflows/rocq-dev.yml, which the pull request of Dispatch issue OSSV-868 adds: the weekly check of every
# unit on a checker built from upstream Rocq's dev, which gates nothing and calls agent-infra's CI route; it is here
# first, since pr.yml lints a change by its base's rules; no release carries it.
# .github/workflows/dequeued.yml, which the pull request of Dispatch issue INFRA-5358 adds: on pull_request_target's
# `dequeued`, it cancels the pr.yml runs of the merge queue groups a pull request left.  The public repository has no
# merge queue, so no release carries it; it is here first, since pr.yml lints a change by its base's rules.
# .github/workflows/enroll-push.yml, which the pull request of Dispatch issue OSSV-1027 adds: on a push to an enroll/<p>
# branch, or to a build-only/<p>/input-row-<...> branch, it starts enroll-build.yml for that project's image build.  It
# runs in this repository alone, so no release carries it; it is here first, since pr.yml lints a change by its base's
# rules.  It is named by its exact path, so a neighbour gets no class.
# .github/README.md, the page GitHub shows on this repository's front page in place of the root README.md, which
# OSSV-668 stops committing: here first, since pr.yml lints a change by its base's rules.  It is internal, so the cut
# removes it, and a release's front page is its own rendered README.md.  It is named by its exact path.
# .github/actions/arc-check/action.yml and .github/actions/arc-check/arc-check.sh, the two files of the internal local
# action: it runs a proof check of verdicts.yml and rocq-dev.yml on agent-infra's ARC runner scale set
# linux-14cpu-ephemeral under runc, since the checker needs a 2 GiB stack, which gVisor does not give.  They are here
# first, since pr.yml lints a change by its base's rules.  Each is named by its exact path, so a neighbour gets no
# class.  No release carries them, so the cut removes them too.
# .github/workflows/candidate.yml, the workflow that runs the release checks of a pull request into this repository's
# main (Dispatch issue OSSV-892), which no check opens and no release carries: here first, since pr.yml lints a change
# by its base's rules, and the cut removes it too.
# .github/facts-review/, the facts review's fresh reader, trim.py, which runs in the review job of
# .github/workflows/facts-review.yml with the model credential, and the fixtures of its tests (fixtures/review-trim/):
# the facts review is internal, so no release carries them, and the cut removes the directory whole.  A paths.TABLE
# row would re-key every unit, so the one pattern .github/facts-review/** admits each file under the directory here.
# .github/actions/check-route/action.yml, the internal local action that the pull request of Dispatch issue OSSV-1011
# adds: it holds the route of the proof checks of a pull request and calls agent-infra's action, which the public
# repository cannot use.  It is here first, since pr.yml lints a change by its base's rules.  It is named by its exact
# path, so a neighbour gets no class.  No release carries it, so the cut removes it too.
# .github/workflows/job-route-admission.yml, the internal workflow that a pull request of Dispatch issue LINUX-2713
# adds: in a merge queue group whose head commit's message holds its marker, it signs in as the merge queue's own
# account and runs the base's copy of agent-infra's admission check of the build cluster's Job route for that account
# (tools/publish/job-route-admission/).  It is here first, since pr.yml lints a change by its base's rules.  It is
# named by its exact path, so a neighbour gets no class.  No release carries it, so the cut removes it too.
# .github/workflows/branch-references.yml scans every branch and cross-repository pull request head for committed file
# references to candidate branches of OSSV branch cleanup.  Only this repository runs it, so no release carries it and
# the cut removes it too.
# The internal files of the Buck2 build of Dispatch issue OSSV-1393, which name the build service's internal addresses
# or this repository's internal tools: Buck2's local configuration, the name .buckconfig with the suffix .local, which
# holds the client's instance and header and the platforms' pools and images, which the shipped .buckconfig and
# platforms read (its entry is written in two parts, as the rule private-data reads the whole name as a private host
# name); buck2/internal/, the commands of the CI workflow (ci/), its reports (report/) and the route of its token to
# the build service (proxy/), in one folder whose name no released test joins through, as test_release_tree's
# ReleasedTests reads a join by the last part of a folder the cut removes; and the two workflows
# .github/workflows/ci.yml and .github/workflows/ci-reentry.yml.  And projects/{project}/BUCK, a project's build file,
# outside every statement folder, so that no unit's key moves (keys.py reads a project's project.yaml and harness.yaml
# files alone): it is the generator's output over this repository's facts, held units included, so each release
# removes it (release_tree.INTERNAL_PATTERNS, which writes the placeholder as `*`) until stage 1's switch, which writes
# it from the release's own facts, moves this entry to LINT_ONLY_HAND.  Here first, since pr.yml lints a change by its
# base's rules.  No release carries them, so the cut removes them too.
# .legion/, the last entry here: Legion's role files for this repository's work (.legion/roles/<role>.md), which Legion
# reads from main and gives to each role of an issue here.  They name Dispatch issues and this repository's internal
# tools, and no release carries them, so the cut removes the directory whole.  It is here first, since pr.yml lints a
# change by its base's rules.
# .github/workflows/search-rows.yml, the first entry, publishes the search rows of main's commits with this
# repository's own account (OSSV-464): only this repository publishes them, so the cut removes it too.
LINT_ONLY_INTERNAL = (".github/workflows/search-rows.yml",
                      "dev/enroll/**", ".github/rekey-window", "dev/gateway-model/**",
                      ".github/workflows/gateway-model.yml", ".github/workflows/gateway-model-group.yml",
                      "dev/evals/**", ".github/workflows/paired-run.yml",
                      "repo-pairs/**", ".github/workflows/repo-pair-export.yml",
                      ".github/workflows/repo-pair-import.yml", ".github/workflows/repo-pair-preview.yml",
                      ".github/workflows/repo-pair-scan.yml", ".github/workflows/maintainer-holds.yml",
                      ".github/workflows/repo-pairs-ready.yml", ".github/workflows/public-projection.yml",
                      ".github/workflows/public-scan.yml", ".github/workflows/release-pull-request.yml", ".public/**",
                      ".github/workflows/rocq-release.yml",
                      ".github/workflows/platform-release.yml", ".github/workflows/held-refscan.yml",
                      ".github/workflows/held-content-private.yml", ".github/workflows/verdicts.yml",
                      ".github/workflows/rocq-dev.yml", ".github/workflows/dequeued.yml",
                      ".github/workflows/enroll-push.yml", ".github/README.md",
                      ".github/actions/arc-check/action.yml", ".github/actions/arc-check/arc-check.sh",
                      ".github/workflows/candidate.yml", ".github/facts-review/**",
                      ".github/actions/check-route/action.yml",
                      ".github/workflows/job-route-admission.yml",
                      ".github/workflows/branch-references.yml", ".buckconfig" ".local", "buck2/internal/**",
                      ".github/workflows/ci.yml", ".github/workflows/ci-reentry.yml", "projects/{project}/BUCK",
                      ".legion/**")


def classify_path(rel):
    """paths.classify, then LINT_ONLY_HAND (hand) and LINT_ONLY_INTERNAL (internal) for a path no paths.TABLE pattern
    matches."""
    m = paths.classify(rel)
    if m:
        return m
    return ([("hand", p, b) for p in LINT_ONLY_HAND if (b := paths.match(p, rel)) is not None]
            + [("internal", p, b) for p in LINT_ONLY_INTERNAL if (b := paths.match(p, rel)) is not None])


@functools.lru_cache(maxsize=1)
def _internal_firsts():
    """(firsts, lasts) for is_internal's early exit, or None when a pattern can match a path that neither names.
    firsts: the first segments of the entries of PATHS_INTERNAL and of the patterns of LINT_ONLY_INTERNAL with no
    placeholder ({), each a literal that a path under it, or the path itself, starts with (paths.is_internal compares an
    entry as a string, and paths.match a literal segment as itself).  lasts: "/" and the last segment of each pattern
    with a placeholder, a literal that each path it matches ends with.  projects/{project}/BUCK is tested by its last
    segment and not its first, since projects/ holds nearly every file of the tree, each of which would take the full
    test.  None when a first segment, or a last segment of a pattern with a placeholder (** among them), holds a
    placeholder or a glob (*, ?, [): another path can match it."""
    plain = PATHS_INTERNAL + tuple(p for p in LINT_ONLY_INTERNAL if "{" not in p)
    lasts = tuple("/" + p.rsplit("/", 1)[-1] for p in LINT_ONLY_INTERNAL if "{" in p)
    firsts = frozenset(p.split("/", 1)[0] for p in plain)
    if any(c in s for s in list(firsts) + list(lasts) for c in "{*?["):
        return None
    return firsts, lasts


def is_internal(rel):
    """paths.is_internal, or a path of LINT_ONLY_INTERNAL: what only this repository has, which no release carries.  A
    path whose first segment is none of theirs (_internal_firsts) takes no further test, but where it ends with the
    last segment of a pattern with a placeholder, which alone it then tests."""
    index = _internal_firsts()
    if index is not None:
        firsts, lasts = index
        if rel.split("/", 1)[0] not in firsts:
            return rel.endswith(lasts) and any(paths.match(p, rel) is not None for p in LINT_ONLY_INTERNAL if "{" in p)
    return paths.is_internal(rel) or any(paths.match(p, rel) is not None for p in LINT_ONLY_INTERNAL)


def _secret_only(rel):
    """Whether the per-file text rules read rel for secrets alone, and cluster-word as every other text file
    (scan_internal_secrets): an internal path (is_internal), which no release carries, where dev/stream/bin/ holds the
    publishing scanner's needles, host paths and addresses on purpose.  The directories the cut removes whose files
    keep a row of their own (paths.INTERNAL_DIRS) are read as those rows say: dev/stream/ by internal_only,
    docs/reference/ and changes/ by every rule."""
    return is_internal(rel) and not rel.startswith(paths.INTERNAL_DIRS)


def check_paths(tree, files, unread=(), links=None, internal_tree=False, *, jobs=1, read=None):
    """paths, path by path: each file's name, and the bytes of each file on disk.  unread: the tracked files a sparse
    checkout leaves off disk (left_out).  Their names are judged as every other file's (pattern, project, harness,
    statement), so a stray path under a proof library still fails; their bytes are not read, and a symbolic link
    among them is a finding, since its target cannot be judged.  links: the paths of unread that git's index holds as
    symbolic links (index_links), or None to ask git here; a per-project run takes them from its input file.
    pr.yml's lint takes such a checkout (lint_files_left_out) where its plan answers so (tools/oft/README.md, the lint
    job), and the lint job then checks out each left-out file that changed: a file still left out did not change, and
    keeps the verdict its bytes had there.  whole_tree_lint reads every file in every merge queue group.  read: whether
    the per-file rules read a path (_run's read: under --changed-only, the files that differ from its BASE, or every
    file), or None for every path.  Each path gets its name checks (a derived file's too, which reads the name alone, on
    each path that is a regular file on disk), and its bytes are read where read admits it, and for each path under
    the classifier/ folder of a directory whose proof.yaml read admits (one the change deletes too), since that file
    says whether the path is the program it pins (classifier.elf, which is always under classifier/:
    schemas/proof.yaml), whose SHA-256 it then checks, or an ELF file or a NUL byte no proof pins.  Under --changed-only
    the byte checks so read each path under the classifier/ folder of a changed proof.yaml, not only the scope; that is
    wider than the "only" of Dispatch issue OSSV-1032's spec, so no verdict is lost, and its plan's W2 chose it.  So
    --changed-only may leave the bytes of an unchanged file unread, which is sound since a lint of the whole tree reads
    every byte in every merge group (pr.yml's whole_tree_lint, pull request #2869, which its required job judges;
    decision 3 of Dispatch issue OSSV-1029).  jobs: the processes that judge the paths (forked_map); the findings, in
    the order of the paths, do not depend on it.  Each finding names its path, so a run gives it to the part of that
    path's project (project_of).  The rules over every name of the tree are check_tree_paths', and the size of each
    proof folder is check_proof_folders'.  internal_tree: whether the tree is the internal one (it has PUBLISH_DIR),
    where cluster-word judges the name of each of these paths (cluster_word_name), whatever read admits and a left-out
    one too: so a --changed-only run judges every name."""
    programs = classifier_programs(tree)
    unread = {rel for rel in unread if not paths.ignored(rel)}
    links = index_links(tree.path(""), unread) if links is None else links
    rels = sorted(set(files) | unread)
    # the files the patch entries of each project name, in its patches folder (facts.Project.patch_path), as needed:
    # each process fills its own
    entry_files = {}

    def bytes_read(rel):
        if read is None or read(rel):
            return True
        # a path under the classifier/ folder of a directory whose proof.yaml read admits, a deleted one too: every
        # program a proof.yaml pins is such a path (a classifier.elf with a `.`, a `..` or an empty part names no path
        # of the tree)
        at = rel.find("/classifier/")
        while at >= 0:
            if read(rel[:at] + "/proof.yaml"):
                return True
            at = rel.find("/classifier/", at + 1)
        return False

    def derived(rel):
        """Whether rel names a derived file where none may be: a check of the name alone, so check_paths gives it to
        every path that is a regular file on disk, read admits its bytes or not (every path keeps its name checks:
        decision D-A of Dispatch issue OSSV-1032, condition 1)."""
        return rel.endswith(DERIVED_SUFFIXES) or "__pycache__" in rel.split("/")

    def one(rel):
        """The findings of the path rel, in their order."""
        out = []
        if QUOTED_NAME.search(rel):
            # git lists such a name quoted (even with core.quotePath=false), and the changed-path list CI reads
            # (pr.yml, check_changes, oft plan) holds it in that form: no path pattern can judge it
            out.append(Finding("paths", rel, "a name with a '\"', a '\\' or a control character"))
            return out
        if internal_tree:
            out += cluster_word_name(rel)
        if os.path.basename(rel).casefold() == ".gitattributes" and rel != ".gitattributes":
            # It sets how git checks out the files under it, so their bytes on disk, which the text rules read, can
            # differ from their blobs (a working-tree-encoding hides a file's text).  The top one alone is allowed, and
            # its lines are judged below.  In any case: a case-insensitive file system (macOS, Windows, where
            # docs/adding-a-proof.md has contributors lint) opens `.GitAttributes` when git asks for `.gitattributes`,
            # and APFS folds case as Unicode does, so it opens `.gitattributeſ` too, which str.lower keeps apart.
            out.append(Finding("paths", rel, "a .gitattributes below the top of the tree, which changes how the files "
                               "under it are checked out" if "/" in rel else "a .gitattributes in another case, which "
                               "a case-insensitive checkout (macOS, Windows) reads as the top one"))
        m = classify_path(rel)
        if len(m) != 1:
            out.append(Finding("paths", rel, "matches no path pattern" if not m else
                               "matches %d path patterns: %s" % (len(m), [x[1] for x in m])))
            return out
        cls, pat, b = m[0]
        p = b.get("project")
        if p is not None and p not in tree.projects:
            out.append(Finding("paths", rel, "no project %r" % p))
            return out
        h = b.get("harness")
        if h is not None:
            proj = tree.projects[p]
            if h not in proj.harnesses:
                out.append(Finding("paths", rel, "no included harness %r in %s" % (h, p)))
                return out
            s = b.get("statement")
            if s is not None and s not in proj.harnesses[h].statements:
                out.append(Finding("paths", rel, "no statement %r" % s))
            if pat in FACT_BUILDS:
                builds, refusal = FACT_BUILDS[pat]
                build = os.path.basename(rel)[:-len(".tsv")]
                if build not in dict(builds(proj.harnesses[h])):
                    out.append(Finding("paths", rel, refusal % (build, p, h)))
            if pat == SHAPE_FILE and not dependencies.names_model(proj.harnesses[h]):
                out.append(Finding("paths", rel, SHAPE_FILE_UNIT % (dependencies.MODEL, dependencies.FILE, p, h)))
        if pat in PATCH_PATTERNS:
            if p not in entry_files:
                entry_files[p] = {tree.projects[p].patch_path(e["file"])
                                  for e in tree.projects[p].data.get("patches", [])}
            if rel not in entry_files[p]:
                out.append(Finding("paths", rel, "no patches entry of %s names it" % p))
        if pat == PROJECT_NOTICE and tree.projects[p].data.get("release") != "private":
            out.append(Finding("paths", rel, "a project's NOTICE is the licence of the proof files of a project whose "
                                             "project.yaml says `release: private` (docs/adding-a-proof.md, "
                                             "requirement 7): %s's does not, so a release would publish this file"
                                             % p))
        if rel in unread:
            if rel in links:
                out.append(Finding("paths", rel, "a symbolic link this sparse checkout leaves out: its target is not "
                                   "judged here"))
            return out
        if not bytes_read(rel):
            # its bytes are left unread: of the checks below only the derived file's runs (it reads the name alone),
            # on a regular file as below
            if derived(rel) and stat.S_ISREG(os.lstat(tree.path(rel)).st_mode):
                out.append(Finding("paths", rel, DERIVED_FILE))
            return out
        full = tree.path(rel)
        st = os.lstat(full)
        if stat.S_ISLNK(st.st_mode):
            out.append(Finding("paths", rel, "a symbolic link"))
            return out
        if not stat.S_ISREG(st.st_mode):
            out.append(Finding("paths", rel, "not a regular file"))
            return out
        size, cap = st.st_size, facts.file_cap(rel)
        if size > cap:
            out.append(Finding("paths", rel, "%d bytes, over the %d-byte cap" % (size, cap)))
        if derived(rel):
            out.append(Finding("paths", rel, DERIVED_FILE))
        try:
            with os.fdopen(facts.open_bounded(full, max(size, cap)), "rb") as f:
                head = f.read(64)
                digest = hashlib.sha256(head) if rel in programs else None
                nul = b"\0" in head
                for chunk in iter(lambda: f.read(1 << 20), b""):
                    nul = nul or b"\0" in chunk
                    if digest is not None:
                        digest.update(chunk)
                    elif nul:
                        break
        except facts.BoundedFileError as e:
            out.append(Finding("paths", rel, str(e)))
            return out
        if digest is not None:
            if digest.hexdigest() != programs[rel][0]:
                out.append(Finding("paths", rel, "a classifier program whose SHA-256 is not the classifier.sha256 of "
                                   "%s/proof.yaml" % programs[rel][1]))
        elif head.startswith(b"\x7fELF") and rel not in ELF_FIXTURES:
            out.append(Finding("paths", rel, "an ELF file: binaries are release assets, not files in git"))
        elif nul and not any(paths.match(p, rel) is not None for p in BINARY_OK):
            out.append(Finding("paths", rel, NUL_BYTE))
        if head.startswith(LFS_POINTER):
            out.append(Finding("paths", rel, "a Git LFS pointer"))
        if rel == ".gitattributes" and size <= cap:   # over its cap, it is a finding already and is not read
            attributes = facts.read(full)
            if "filter=lfs" in attributes:
                out.append(Finding("paths", rel, "an LFS filter"))
            # a checkout in another encoding than the blob's hides a file's text from the text rules
            if "working-tree-encoding" in attributes:
                out.append(Finding("paths", rel, "a working-tree-encoding"))
        return out
    return [f for found in forked_map(one, rels, jobs, chunksize=PATHS_CHUNK) for f in found]


def check_tree_paths(tree, files, unread=()):
    """paths, over every name of the tree (files and the unread ones, as check_paths takes them): two paths equal up
    to case, a note of a project the tree does not list, and an old-layout path beside a per-project one.  Each reads
    every name, so it is the cross-project part's."""
    out = []
    every_name = sorted(set(files) | {rel for rel in unread if not paths.ignored(rel)})
    # A checkout on a case-insensitive file system (macOS, Windows) keeps one of two paths equal up to case and
    # silently drops or overwrites the other: every path, and every directory on it, must differ from the rest in more
    # than case.
    spellings = collections.defaultdict(list)
    for rel in every_name:
        parts = rel.split("/")
        for n in range(1, len(parts) + 1):
            p = "/".join(parts[:n])
            seen = spellings[p.lower()]
            if p not in seen:
                if seen:
                    out.append(Finding("paths", p, "equal up to case to %s: a case-insensitive checkout keeps only one"
                                       % seen[0]))
                seen.append(p)
    out += [Finding("paths", rel, "notes for a project this release does not list") for rel in every_name
            if tree.projects and rel.startswith("notes/") and rel[len("notes/"):-len(".md")] not in tree.projects]
    # an unported pull request lays old-layout files over a per-project base: `oft port-layout` moves them
    if any(layout.of_path(rel) == layout.NEW for rel in every_name):
        out += [Finding("paths", rel, "an old-layout path in a per-project tree: run ./oft port-layout")
                for rel in every_name if layout.of_path(rel) == layout.OLD]
    return out


def check_proof_folders(tree, projects=None):
    """paths: each proof folder of projects (None: every project) holds no more than PROOF_DIR_CAP bytes."""
    out = []
    for sid, pd in tree.proofs.items():
        if projects is not None and sid.split("/")[0] not in projects:
            continue
        total = sum(os.path.getsize(os.path.join(dp, f)) for dp, _, fs in os.walk(tree.path(pd.path)) for f in fs)
        if total > PROOF_DIR_CAP:
            out.append(Finding("paths", pd.path, "%d bytes of proof, over the %d-byte cap" % (total, PROOF_DIR_CAP)))
    return out


# The facts of a build that are each of its pinned binary, by the method of facts.Harness that lists them, called with
# the harness: the command that writes one, its loader ((the sha256 its header names, its rows); facts.BoundedFileError
# for a file it does not read), the error that loader refuses a text with, and the rule its rows keep, called with
# the harness and the rows (None: none past the loader)
BINARY_FACTS = ((facts.Harness.symbol_facts, "oft symbols", symbols.load, ValueError, rules.symbol_fact),
                (facts.Harness.line_facts, "oft lines", lambda path: (binary_code.load(path).sha256, None),
                 binary_code.Refused, None))


def check_binary_facts(tree, files, projects=None):
    """schema: a build's symbol fact (`oft symbols`) and its line fact (`oft lines`) each read as their module reads
    them (symbols.load, binary_code.load), and each is of the binary harness.yaml pins for the build: a rebuild that
    changes the binary leaves the fact stale until its command runs again.  A symbol fact also gives Symbols.v
    (rules.symbol_fact, by which oft generate refuses it too: a whole program's, and only a whole program's, names
    object files, and there a function of a name other functions share names its own).  Only a fact among files is
    read, of a unit of projects (None: every project), and neither loader reads a symbolic link, a special file or a
    file over its cap: check_paths reports each."""
    listed = set(files)
    out = []
    for h in _harnesses_of(tree, projects):
        for facts_of, command, load, refused, rule in BINARY_FACTS:
            for build, rec, rel in facts_of(h):
                if rel not in listed:
                    continue
                try:
                    sha256, rows = load(tree.path(rel))
                except facts.BoundedFileError:
                    continue
                except refused as e:
                    out.append(Finding("schema", rel, str(e)))
                    continue
                pin = rec.get("sha256")
                if sha256 != pin:
                    out.append(Finding("schema", rel, "of the binary with sha256 %s, but harness.yaml pins builds.%s"
                                       ".sha256 %s: run %s again for this build" % (sha256, build, pin, command)))
                if rule is None:
                    continue
                try:
                    rule(h, rows)
                except ValueError as e:
                    out.append(Finding("schema", rel, str(e)))
    return out


def _projects_of(tree, projects):
    """The loaded projects of tree that projects names (None: every one), in tree.projects' order: what a step of the
    per-project mode reads of the facts (plan D1)."""
    return [proj for name, proj in tree.projects.items() if projects is None or name in projects]


def _harnesses_of(tree, projects):
    """tree.harnesses() of the projects that projects names (None: every one), in its order."""
    return [h for h in tree.harnesses() if projects is None or h.project.name in projects]


def check_deviation(tree, projects=None):
    """schema: a fuzz target of a project in shapes.REQUIRED carries `deviation`, and every `deviation` says what
    its build record (deviation.from_recipe) and the TLS scans of its builds that are not withheld
    (deviation.load_scans, deviation.compare) say.  A build record that from_recipe cannot read is a finding that names
    the file and the line.  projects: the projects whose fuzz targets are judged (None: every one)."""
    out = []
    for h in _harnesses_of(tree, projects):
        rel = "%s/harness.yaml" % h.dir
        record = h.data.get("deviation")
        if record is None:
            if h.project.name in shapes.REQUIRED and not h.whole_program():   # a whole program's is optional
                out.append(Finding("schema", rel, "deviation: required for project %s" % h.project.name))
            continue
        builds = h.data.get("builds")
        if not isinstance(record, dict) or not isinstance(builds, dict):
            continue   # rules.check reports the shape
        try:
            derived = deviation.from_recipe(tree, h)
        except ValueError as e:
            out.append(Finding("schema", rel, "deviation: the build record cannot be read: %s" % e))
            continue
        out += [Finding("schema", rel, msg)
                for msg in deviation.compare(record, derived, deviation.load_scans(tree, h), builds)]
    return out


def _instance(tree, h, name, inst):
    """The messages of statement name's instance record inst: its file is a regular file of fewer than
    facts.INSTANCE_MAX_BYTES bytes whose size and SHA-256 are the record's, and on which the driver does what `path`
    says: it refuses a file of max_input_bytes or more (theories/Driver.v), and calls the harness only on a file of its
    whole header (facts.driver_calls)."""
    field = "statements.%s.instance." % name
    if not isinstance(inst.get("file"), str) or not re.fullmatch(r"[A-Za-z0-9._-]+", inst["file"]):
        return []   # rules.check reports the name
    rel = layout.instance_path(h.project.name, h.name, tree.unit_layout("%s/%s" % (h.project.name, h.name)),
                               inst["file"])
    try:
        listed = os.lstat(tree.path(rel))
    except OSError:
        return [field + "file: %s is not in the tree" % rel]
    if stat.S_ISLNK(listed.st_mode):
        return [field + "file: %s is a symbolic link, not a regular file" % rel]
    if not stat.S_ISREG(listed.st_mode):
        return [field + "file: %s is not a regular file" % rel]
    if listed.st_size >= facts.INSTANCE_MAX_BYTES:
        return [field + "bytes: %s has %d bytes, but the driver refuses a file of %d bytes or more "
                "(theories/Driver.v, max_input_bytes)" % (rel, listed.st_size, facts.INSTANCE_MAX_BYTES)]
    try:
        f = facts.read_instance(tree.path(rel))
    except facts.BoundedFileError as e:
        return [field + "file: %s cannot be read: %s" % (rel, e)]
    out = []
    if inst.get("bytes") != f.bytes:
        out.append(field + "bytes: is %s, but %s has %d bytes" % (inst.get("bytes"), rel, f.bytes))
    if inst.get("sha256") != f.sha256:
        out.append(field + "sha256: is %s, but %s has sha256 %s" % (inst.get("sha256"), rel, f.sha256))
    if inst.get("path") == "reaches-harness" and facts.driver_calls(f.data) is None:
        if f.bytes < facts.DRIVER_HEADER_MIN:
            out.append(field + "path: reaches-harness, but %s has %d bytes, fewer than the driver's %d-byte header: "
                       "the driver exits 2 without calling the harness (theories/Driver.v)"
                       % (rel, f.bytes, facts.DRIVER_HEADER_MIN))
        else:
            need = facts.driver_header_bytes(f.data)
            out.append(field + "path: reaches-harness, but %s has %d bytes, and its config word asks for %d "
                       "config bytes after it, so %d bytes: the driver exits 2 without calling the harness "
                       "(theories/Driver.v)" % (rel, f.bytes, need - facts.DRIVER_HEADER_MIN, need))
    return out


def check_instances(tree, projects=None):
    """schema: every statement of a project in shapes.REQUIRED carries `instance`, and each `instance` names a
    regular file in evidence/instances/ of the build record's folder, of fewer than facts.INSTANCE_MAX_BYTES bytes,
    with the record's size and SHA-256, on which the driver calls the harness when the record's path is
    reaches-harness (at least the driver's header and the config bytes it asks for; refused-by-driver runs with no
    input file argument, so any size is that path).  Each message names the field.  A classifier statement
    (shapes.CLASSIFIER_KINDS) is left out: it has no instance form, so it takes none (rules._classifier_statement).
    projects: the projects whose fuzz targets are judged (None: every one)."""
    out = []
    for h in _harnesses_of(tree, projects):
        rel = "%s/harness.yaml" % h.dir
        statements = h.data.get("statements")
        for name, s in sorted(statements.items()) if isinstance(statements, dict) else ():
            if isinstance(s, dict) and s.get("kind") in shapes.CLASSIFIER_KINDS:
                continue
            inst = s.get("instance") if isinstance(s, dict) else None
            if inst is None:
                if h.project.name in shapes.REQUIRED and not h.whole_program():   # a whole program takes none
                    out.append(Finding("schema", rel, "statements.%s.instance: required for project %s"
                                       % (name, h.project.name)))
            elif isinstance(inst, dict):
                out += [Finding("schema", rel, msg) for msg in _instance(tree, h, name, inst)]
    return out


def check_whole_program_private(tree, projects=None):
    """whole-program-private: a whole program (whole_program: true) is a unit of a project whose project.yaml says
    `release: private`, since no public release takes one yet (OSSV-980, R1): another issue lifts this rule.
    projects: the projects judged (None: every one)."""
    return [Finding("whole-program-private", "%s/harness.yaml" % h.dir, WHOLE_PROGRAM_PRIVATE % h.project.name)
            for h in _harnesses_of(tree, projects)
            if h.whole_program() and h.project.data.get("release") != "private"]


WHOLE_PROGRAM_PRIVATE = (
    "whole_program: true, and projects/%s/project.yaml does not say `release: private`: a whole program is private, "
    "since a public release takes none: `oft lint --release` wants all four builds of a public unit (check_records), "
    "tools/publish/release_pins.py wants each build's file named <name>.<build> (BUILD_FILE), and the release cut "
    "removes dev/gateway-model/, so a public unit that reads the model cannot compile in a release")


# a file under a proof library in either layout: (the library's folder, the path inside it)
_IN_LIB = re.compile(r"(%s/lib)/(.+)" % layout.PROOF_HARNESS_RE)


def _library_files(names):
    """{library folder: the paths under it} of each proof library, in either layout, that names, the tracked names of
    the run (walk's and those a sparse checkout leaves out, left_out), hold (_IN_LIB): so that a library a sparse
    checkout leaves out but for its dune file, its list and its dependency file is still a library.  check_top_lemmas
    and check_dependencies read it."""
    held = {}
    for rel in names:
        m = _IN_LIB.fullmatch(rel)
        if m:
            held.setdefault(m.group(1), set()).add(m.group(2))
    return held


def check_top_lemmas(tree, libraries, projects=None):
    """top-lemmas: the proof library of a whole program (lib/ of its proofs folder, in either layout) names its top
    lemmas in lemmas.LIST, which `oft check --parts lemmas` audits, UTF-8 text, each a <module>.<lemma> listed once
    (lemmas.parse; an empty list names none and is no finding); a fuzz target's library has none, since the part is a
    whole program's.  A unit with no library needs no list.  libraries: _library_files of the run; a list is parsed
    where it is on disk, and one read_bounded does not read is check_paths' to report.  projects: the projects judged
    (None: every one)."""
    out = []
    for h in _harnesses_of(tree, projects):
        for lay in layout.LAYOUTS:
            lib = layout.proof_lib_dir(h.project.name, h.name, lay)
            if lib not in libraries:
                continue
            listed = lemmas.path(lib)
            if not h.whole_program():
                if lemmas.LIST in libraries[lib]:
                    out.append(Finding("top-lemmas", listed, TOP_LEMMAS_FUZZ_TARGET))
                continue
            if lemmas.LIST not in libraries[lib]:
                out.append(Finding("top-lemmas", lib, TOP_LEMMAS_MISSING % listed))
                continue
            try:
                data = facts.read_bounded(tree.path(listed), facts.MAX_BYTES)
            except (OSError, facts.BoundedFileError):
                continue
            for n, why in lemmas.parse(data)[1]:
                out.append(Finding("top-lemmas", "%s:%d" % (listed, n), why))
    return out


TOP_LEMMAS_MISSING = (
    "a whole program's proof library lists its top lemmas, which `oft check --parts lemmas` compiles and audits, in "
    "%s (one <module>.<lemma> a line; an empty list names none), and this one has none")
TOP_LEMMAS_FUZZ_TARGET = (
    "a fuzz target has no list of top lemmas: the part that audits one, `oft check --parts lemmas`, is a whole "
    "program's (whole_program: true in harness.yaml), and a fuzz target's lemmas are audited through the proofs that "
    "use them")


def check_dependencies(tree, libraries, projects=None):
    """dependencies: a proof library's dependency file (dependencies.FILE, in either layout) reads as
    dependencies.SCHEMA and names only paths of dependencies.REGISTRY, none twice (dependencies.parse), and only a
    whole program's library has one: a fuzz target's proofs read no dependency.  libraries: _library_files of the run;
    a file is parsed where it is on disk.  projects: the projects judged (None: every one)."""
    out = []
    for h in _harnesses_of(tree, projects):
        for lay in layout.LAYOUTS:
            lib = layout.proof_lib_dir(h.project.name, h.name, lay)
            if dependencies.FILE not in libraries.get(lib, ()):
                continue
            listed = dependencies.path(lib)
            if not h.whole_program():
                out.append(Finding("dependencies", listed, DEPENDENCIES_FUZZ_TARGET))
                continue
            try:
                dependencies.of_lib(tree.root, lib)
            except dependencies.DependencyError as e:
                out.append(Finding("dependencies", listed, e.why))
    return out


def check_dependency_modules(tree, files):
    """dependencies: each module of a dependency's folder (dependencies.ROOTS) that a check can build, every one but
    those the dependency's exclude names (dependencies.REGISTRY), passes the proof rules as a proof file does
    (scan_proof, FORBIDDEN_IN_PROOFS): it declares no axiom, loads no ML module, reads or writes no file and changes no
    load path, and is read as text, as scan_file reads a proof file (UNREAD_ROCQ).  Each finding is this rule's, at the
    module's line, or at the module for one that is not read.  files: the files of the run (walk)."""
    out = []
    for dep, entry in sorted(dependencies.REGISTRY.items()):
        folder, what = dependencies.root(dep) + "/", DEPENDENCY_MODULE % dep
        for rel in sorted(f for f in files if f.startswith(folder) and f.endswith(".v")):
            if rel[len(folder):-len(".v")].replace("/", ".") in entry["exclude"]:
                continue
            text = read_text(tree.path(rel), facts.file_cap(rel))
            if text is None:
                out.append(Finding("dependencies", rel, UNREAD_ROCQ + " as " + what))
                continue
            out += [Finding("dependencies", f.where, f.msg, f.key) for f in scan_proof(text, rel, what)]
    return out


DEPENDENCIES_FUZZ_TARGET = (
    "a fuzz target has no dependency file: only a whole program's proofs may read a dependency "
    "(whole_program: true in harness.yaml; tools/oft/dependencies.py)")
# what a module of a dependency is, in the words of scan_proof's findings ("... is not allowed in <it>")
DEPENDENCY_MODULE = (
    "a module of the dependency %s (only a module its exclude names, which no check builds, may hold it: "
    "tools/oft/dependencies.py REGISTRY)")


def check_project_pages(tree, projects=None):
    """Every project folder holds the project page `oft generate` renders.  Only a release tree must: the page is a
    shared generated file (paths.SHARED), so a new project's facts pull request does not carry it, and a release cut
    renders every file.  projects: the projects judged (None: every one)."""
    out = []
    for proj in _projects_of(tree, projects):
        if not os.path.isfile(tree.path(proj.dir, "README.md")):
            out.append(Finding("paths", proj.dir, "no README.md (run ./oft generate)"))
    return out


def _ledger(root):
    """The findings files of the tree at root, in either layout (each fuzz target's findings folder and each project's
    unpatched.yaml), by their path in the new layout (layout.canonical): {that path: [its paths at root]}.  Outside
    the ignored folders, and the bin/ of each old-layout findings/<p>/, which `oft fetch --findings` filled.  The
    pull-request workflow sparse-checks out the base's findings beside the base's tools just for this ledger
    comparison; never load it as facts, since the head's trusted tools judge the proposed tree."""
    found = []
    for dp, dns, fns in os.walk(os.path.join(root, "findings")):
        rel = os.path.relpath(dp, root).replace(os.sep, "/")
        if rel.count("/") == 1:
            dns[:] = [d for d in dns if d != "bin"]
        found += [rel + "/" + fn for fn in fns]
    for dp, dns, fns in os.walk(os.path.join(root, "projects")):
        rel = os.path.relpath(dp, root).replace(os.sep, "/")
        depth = rel.count("/")   # 1: projects/<p>, 2: projects/<p>/<h>, 3 and more: its findings folder
        dns[:] = [d for d in dns if not paths.ignored(rel + "/" + d) and (depth != 2 or d == "findings")]
        found += [rel + "/" + fn for fn in fns if depth >= 3 or depth == 1 and fn == "unpatched.yaml"]
    out = {}
    for rel in found:
        out.setdefault(layout.canonical(rel), []).append(rel)
    return out


_FINDING_FILE = re.compile(layout.FINDING_FILE_RE)
_UNPATCHED_FILE = re.compile(layout.UNPATCHED_FILE_RE)
# What a finding's runs are of: CI re-runs its record against these, so they never change once the base has it.
# Its state, summary, upstream and patch text may.
_FIXED_FILES = ("input.bin", "control.bin")


def _ledger_yaml(root, rel, cap=facts.FINDING_FILE_CAP):
    return yamlio.load(facts.read_bounded(os.path.join(root, rel), cap).decode(), where=os.path.join(root, rel))


def _runner(release):
    """images.runner of a release.yaml's YAML: the image CI re-runs findings in."""
    images = release.get("images") if isinstance(release, dict) else None
    return images.get("runner") if isinstance(images, dict) else None


def _fixed_evidence(tree, base, ledger, held):
    """Each finding the base has keeps its input.bin and control.bin, its statements include the base's (a longer list
    makes a stronger claim, and CI checks each), and the unpatched pin of each build its statements name stays as it
    is; a pin for another build may be added or changed.  Its recorded runs of those builds stay as they are too,
    unless the proposed tree's runner image (release.yaml's images.runner) differs from the base's: the base is
    checked, so its runs are what that runner gave on those pins, and only another runner gives others.  The builds
    are read from the base record's statement names (names.statement_builds), as `oft ledger` reads them.  ledger and
    held are the findings files of the base and of the proposed tree (_ledger), so a file is compared with itself
    wherever the proposed tree moved it, and each change is reported where the proposed tree has it.  A file the
    proposed tree deleted is reported as a deletion, and one the loader refused as a tree error, so neither is
    compared here."""
    out = []
    ran = {}   # (project, harness) -> the builds a base finding of it names
    base_runner = _runner(_ledger_yaml(base, "release.yaml", facts.file_cap("release.yaml")))
    new_runner = None not in (base_runner, _runner(tree.release)) and _runner(tree.release) != base_runner
    for key in sorted(ledger):
        if not (_FINDING_FILE.match(key) and key.endswith("/finding.yaml")):
            continue
        d = key[:-len("/finding.yaml")]
        _, p, h, _, s = d.split("/")
        was = _ledger_yaml(base, ledger[key][0])
        builds = {b for st in was["statements"] for b in names.statement_builds(st) or ()}
        ran.setdefault((p, h), set()).update(builds)
        for name in _FIXED_FILES:
            fixed = d + "/" + name
            for now in held.get(fixed, ()) if fixed in ledger else ():
                try:
                    proposed = facts.read_bounded(tree.path(now), facts.FINDING_INPUT_CAP)
                except facts.BoundedFileError:
                    continue
                if proposed != facts.read_bounded(os.path.join(base, ledger[fixed][0]), facts.FINDING_INPUT_CAP):
                    out.append(Finding("paths", now, "a finding's %s is never changed: %s" % (name, now)))
        head = tree.findings.get("%s/%s/%s" % (p, h, s))
        rel = head.path + "/finding.yaml" if head else ledger[key][0]
        dropped = sorted(set(was["statements"]) - set(head.data["statements"])) if head else []
        if dropped:
            out.append(Finding("paths", rel, "a finding's statements only grow: %s no longer names %s"
                               % (rel, ", ".join(dropped))))
        # a state only moves forward from one whose patch the pinned build carries (rules.SERIES_STATES): for an
        # enrolled project an open finding holds back only its statements, so a return to open would release most of
        # a hold while that build still carries the patch.  A pruned or not-a-defect finding has no such build, and a
        # defect found in it later must be able to go back to open.
        if head and head.data.get("state") == "open" and was.get("state") in rules.SERIES_STATES:
            out.append(Finding("paths", rel, "a finding's state never returns to open: %s was %s"
                               % (rel, was["state"])))
        for which in ("input", "control") if head and "input" in was and not new_runner else ():
            for b in sorted(builds & set(was[which]), key=schema.BUILDS.index):
                if (head.data.get(which) or {}).get(b) != was[which][b]:
                    out.append(Finding("paths", rel, "a finding's recorded runs are never changed: %s %s.%s"
                                       % (rel, which, b)))
    for p in sorted({p for p, _ in ran}):
        was_at = ledger.get(layout.unpatched_path(p, layout.NEW))
        head = tree.unpatched.get(p)
        if was_at is None or head is None:
            continue
        pinned = _ledger_yaml(base, was_at[0])["harnesses"]
        rel = tree.unpatched_paths[p]
        for (q, h), builds in sorted(ran.items()):
            if q != p:
                continue
            was, now = pinned.get(h, {}), head["harnesses"].get(h, {})
            for b in sorted(builds & set(was), key=schema.BUILDS.index):
                if was[b] != now.get(b):
                    out.append(Finding("paths", rel, "a finding's unpatched pins are never changed: %s harnesses.%s.%s"
                                       % (rel, h, b)))
    return out


SHARED_INTERNAL = ("a shared generated file: the internal repository's main holds none, so no pull request there adds "
                   "or changes one, a release included. Each release renders it, and ./oft generate --shared-only "
                   "renders it in a checkout (./oft generate --skip-shared renders every other generated file)")
SHARED_FILE = ("a shared generated file: only a release pull request changes it, to the render (./oft generate "
               "--skip-shared renders every other generated file)")
SHARED_DIFFERS = ("a shared generated file that differs from the render: a release pull request carries one only as "
                  "./oft generate renders it from this tree (run ./oft generate)")
SHARED_UNRENDERED = ("a shared generated file, and ./oft generate renders nothing from this tree (%s): a release pull "
                     "request carries one only as the render writes it")


def _shared_render(tree):
    """{path: bytes} of each shared generated file (paths.SHARED) as `oft generate` writes it for tree: the text that
    generate.render_all gives, which generate.run writes and `generate --check` compares, in UTF-8 with no newline
    translation.  Where generate.run renders nothing for tree, the reason in words instead: the facts have an error,
    there is no release.yaml, a sparse checkout leaves out a proof library (layout.unwritten_libraries), or the
    render stops (a symbol fact that does not load: rules.symbol_facts, which check_binary_facts reports)."""
    if tree.errors:
        return "the facts have %d error(s)" % len(tree.errors)
    if tree.release is None:
        return "there is no release.yaml"
    missing = layout.unwritten_libraries(tree.root, sorted("%s/%s" % (h.project.name, h.name)
                                                           for h in tree.harnesses()))
    if missing:
        return "this checkout leaves out the proof library %s" % missing[0][1]
    try:
        rendered = generate.render_all(tree)
    except (ValueError, facts.BoundedFileError) as e:
        return "the render stops: %s" % e
    return {rel: text.encode("utf-8") for rel, text in rendered.items() if paths.is_shared(rel)}


def _is_render(tree, rel, rendered):
    """Whether the file at rel is a regular file whose bytes are its render, rendered[rel] (_shared_render)."""
    try:
        return rel in rendered and facts.read_bounded(tree.path(rel), facts.file_cap(rel)) == rendered[rel]
    except facts.BoundedFileError:
        return False


def check_changes(tree, changed, kind, base=None):
    """The pull-request half of `paths`.  kind: release | maintainer | contributor.  base is the trusted base tree
    when CI compares the findings ledger: every record remains in the proposed tree, the unpatched pins remain while
    its project has a base finding, and what a base finding's runs are of stays as it is (_fixed_evidence).  The base
    is walked as well as changed read, since a diff that detects renames lists a moved file only where it went.  A
    file is the same in either layout (layout.canonical): a finding the pull request moves to the other layout is
    neither deleted nor free to change.  A deletion of a shared generated file (paths.SHARED) passes.  In the internal
    tree (it has PUBLISH_DIR), no pull request carries one, a release included.  In the public tree, any pull request
    but a release carries none, and a release carries each one byte for byte as `oft generate` renders it from the
    proposed tree (_shared_render, made once, and only for a release that carries one): the public line has no render
    after the merge, so the release commit is that render."""
    out = []
    ledger = _ledger(base) if base else {}
    held = _ledger(tree.root)
    render = None   # _shared_render of the proposed tree, made at the first shared generated file a release carries
    with_finding = {key.split("/")[1] for key in ledger if _FINDING_FILE.match(key) and key.endswith("/finding.yaml")}
    gone = {rel for rel in list(changed) + [rel for rels in ledger.values() for rel in rels]
            if not os.path.lexists(tree.path(rel)) and layout.canonical(rel) not in held}
    for rel in sorted(gone):
        if _FINDING_FILE.match(rel):
            out.append(Finding("paths", rel, "a finding is never deleted: %s" % rel))
        m_unpatched = _UNPATCHED_FILE.fullmatch(rel)
        if m_unpatched and (m_unpatched.group(1) or m_unpatched.group(2)) in with_finding:
            out.append(Finding("paths", rel, "a finding's unpatched pins are never deleted: %s" % rel))
    if base:
        out += _fixed_evidence(tree, base, ledger, held)
    for rel in changed:
        m = paths.classify(rel)
        cls = m[0][0] if len(m) == 1 else None
        if cls == "facts" and kind != "release":
            out.append(Finding("paths", rel, "an exported fact: only a release pull request changes it"))
        if kind == "contributor" and cls not in ("contrib", "gen") and not rel.startswith("docs/"):
            out.append(Finding("paths", rel, "outside the proofs and counterexamples folders, docs/ and generated "
                                             "files"))
        if kind != "release" and (rel.startswith("theories/") or rel.startswith("toolchain/")):
            out.append(Finding("paths", rel, "changes every statement: only a release pull request changes it"))
        # A shared generated file.  A deletion passes.  The internal repository (its tree has PUBLISH_DIR) holds none
        # of them on main, and each release renders them, so no pull request there carries one, a release included.
        # In the public repository, any pull request but a release carries none.  A release there carries the file
        # only as `oft generate` renders it from this tree: the public line has no render after the merge, so the
        # release commit is that render.
        if not (paths.is_shared(rel) and os.path.lexists(tree.path(rel))):
            continue
        if os.path.isdir(tree.path(PUBLISH_DIR)):
            out.append(Finding("paths", rel, SHARED_INTERNAL))
            continue
        if kind != "release":
            out.append(Finding("paths", rel, SHARED_FILE))
            continue
        render = _shared_render(tree) if render is None else render
        if isinstance(render, str):
            out.append(Finding("paths", rel, SHARED_UNRENDERED % render))
        elif not _is_render(tree, rel, render):
            out.append(Finding("paths", rel, SHARED_DIFFERS))
    return out


WITHHELD_FLAG = {"source-bundle": "source_bundle", "not-yet-published": "unpublished"}
BUILD_DETAIL = ("bytes", "sha256", "segments")


def withheld_reasons(h):
    """The reasons (the `withheld` values of harness.yaml) for which an item of harness h is withheld: a withheld
    build, a withheld image (a classifier or an original, which asks for the project's flag as a build does;
    rules._published_image checks that it shows no pin), and each statement of status withheld.  check_disclosure holds
    a project's flags to them, and oft release-tree drops each flag that no item it keeps gives
    (release_tree.cut_withheld)."""
    images = (list(h.data["builds"].values()) + [rec for _role, _b, rec in h.classifier_builds(False)]
              + [rec for _b, rec in h.original_builds(False)])
    reasons = {rec["withheld"] for rec in images if rec.get("withheld")}
    reasons.update(s.data.get("withheld") for s in h.statements.values() if s.data["status"] == "withheld")
    return reasons


def check_disclosure(tree, projects=None):
    """withheld: a withheld item shows no detail, and the project says, by
    reason and without counting, that it withholds something.  A withheld
    build carries no size, digest or segment count (a digest of a build that
    is not published would let anyone test a guess at its bytes), and a
    withheld statement carries no evidence and no fingerprint.  projects: the
    projects judged (None: every one)."""
    out = []
    for proj in _projects_of(tree, projects):
        reasons = set()
        for h in proj.harnesses.values():
            where = os.path.join(h.dir, "harness.yaml")
            reasons |= withheld_reasons(h)
            for b, r in h.data["builds"].items():
                if r.get("withheld"):
                    shown = [k for k in BUILD_DETAIL if k in r]
                    if shown:
                        out.append(Finding("withheld", where, "builds.%s is withheld but shows %s" % (b, ", ".join(shown))))
                else:
                    missing = [k for k in BUILD_DETAIL if k not in r]
                    if missing:
                        out.append(Finding("withheld", where, "builds.%s is published but has no %s" % (b, ", ".join(missing))))
            for s in h.statements.values():
                if s.data["status"] == "withheld" and s.fingerprint:
                    out.append(Finding("withheld", where, "statements.%s is withheld but has a fingerprint" % s.name))
        wh = proj.data.get("withheld") or {}
        for reason, flag in WITHHELD_FLAG.items():
            if reason in reasons and not wh.get(flag):
                out.append(Finding("withheld", proj.dir, "withholds an item (%s) but does not say so: add withheld.%s"
                                   % (reason, flag)))
            if wh.get(flag) and reason not in reasons:
                out.append(Finding("withheld", proj.dir, "withheld.%s, but nothing is withheld for that reason" % flag))
    return out


PLACEHOLDER_VALUE = re.compile(r"(?<![0-9a-f])0{40}(?:0{24})?(?![0-9a-f])")


def check_placeholders(tree, rels):
    """schema: a digest or commit of all zeros is a placeholder for something not
    published yet (an image, a tag).  It must never read as a pin, so each line
    that still holds one is a finding until the real value replaces it.  The
    finding names the line and what it pins, so that replacing one placeholder
    visibly clears its finding while the others stay.  rels: the files read."""
    out = []
    for rel in rels:
        p = tree.path(rel)
        if not os.path.isfile(p):
            continue
        for no, line in enumerate(facts.read(p).splitlines(), 1):
            if PLACEHOLDER_VALUE.search(line):
                what = re.split(r"[:=@]", line.strip().lstrip("-").strip(), maxsplit=1)[0].strip() or "a value"
                out.append(Finding("schema", "%s:%d" % (rel, no), "%s is a placeholder digest or commit (all "
                                   "zeros): replace it with the published value before a release" % what))
    return out


# ---------------------------------------------------- records, model, pins

# The classes a build recipe's patch may have, each one build glue: a release's recipe fixes no defect
# (docs/adding-a-proof.md, requirement 4).
GLUE = ("Build adaptation.", "Reproducible build.", "Portability.", "Platform adaptation.", "Harness output.",
        "Harness reporting.", "Fuzz harness.")
UNFINISHED = re.compile(r"\b(?:pending|NOASSERTION|TODO)\b")
COPYLEFT = re.compile(r"\bL?GPL")
# licence.source_bundle as a build record writes it (Contract C1, tools/enroll/README.md): a list of entries, each a
# file by name and the SHA-256 the facts pin it with, and no release (project.yaml's assets and release.yaml name those)
BUNDLE_ENTRY = ("file", "sha256")
SHA256 = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
IMAGE_DIGEST = re.compile(r"(?:\S+@)?sha256:[0-9a-f]{64}")
# what a build record names an archive by (Contract C1): project.yaml's assets are the one place that names its release
PIN = ("file", "bytes", "sha256")
STATIC_ASAN = "https://github.com/theorem-labs/static-asan"
DOCKERFILE = "toolchain/checker.Dockerfile"
LPS_PATHS = "toolchain/lps-core.paths"
# the models a checker image may be built from, as the tree being linted holds them (model.py reads the running tools')
MODEL_YAML = "tools/oft/model.yaml"


def record_units(tree):
    """[(project, harness)] of every fuzz target with a proof directory or a build record."""
    units = {tuple(sid.split("/")[:2]) for sid in tree.proofs}
    return sorted(units | set(tree.records_at))


def record_path(tree, project, harness):
    """The build record of a fuzz target, in the layout its proofs folder is in (layout.py)."""
    return layout.record_path(project, harness, tree.unit_layout("%s/%s" % (project, harness)))


def _read_record(tree, where):
    """The build record at where, as a mapping, or None: one that is missing, is not a bounded regular file or is
    not a YAML mapping (facts.load has reported the last two)."""
    try:
        r = yamlio.load(facts.read_bounded(tree.path(where), facts.file_cap(where)).decode("utf-8"), where)
    except (facts.BoundedFileError, UnicodeDecodeError, yamlio.YamlError):
        return None
    return r if isinstance(r, dict) else None


def _mapping(v):
    return v if isinstance(v, dict) else {}


def _unfinished(x, path=""):
    """Each unfinished value of a build record, by its path: a string with pending, NOASSERTION or TODO in it, or a
    key `pending: true`; never under a key whose name ends in _in_release_records, which says what an earlier
    release's records held."""
    if isinstance(x, dict):
        for k, v in x.items():
            if str(k).endswith("_in_release_records"):
                continue
            if k == "pending" and v is True:
                yield "%s.pending: true" % path
            else:
                yield from _unfinished(v, "%s.%s" % (path, k))
    elif isinstance(x, list):
        for i, v in enumerate(x):
            yield from _unfinished(v, "%s[%d]" % (path, i))
    elif isinstance(x, str) and UNFINISHED.search(x):
        yield "%s: %s" % (path, x[:70])


def _pin(value, where, kind="asset"):
    """(file, bytes and sha256 of value, None) when they are a release asset pin as the definition kind of
    project.yaml's schema states one, less its release, else (None, why not).  A build record names each archive by
    file, bytes and SHA-256 only (Contract C1): project.yaml's assets are the one place that names its release.  A
    record written before C1 still names one, so the pin returned then holds that release too (_is_pin compares it)."""
    picked = {k: value[k] for k in ("release",) + PIN if k in value} if isinstance(value, dict) else value
    s = schema.load_schema("project")
    spec = s["defs"][kind]
    spec = dict(spec, fields=dict(spec["fields"], release=dict(spec["fields"]["release"], optional=True)))
    problems = []
    schema._check(spec, picked, where, s["defs"], problems)
    return (None, "; ".join(problems)) if problems else (picked, None)


def _is_pin(pin, asset):
    """Whether pin (a build record's archive, as _pin returns it) is asset, an archive project.yaml's assets pin: the
    same file, bytes and sha256, and the same release when the record names one."""
    return isinstance(asset, dict) and pin == {k: asset.get(k) for k in pin}


# The file of a fuzz target's binary in its build record, <name>.<build> (its harness.yaml holds it to
# <harness>.<build>: facts.build_file_problems); harness's build definition also admits a whole program's file, the
# program's own name.
FUZZ_TARGET_RECORD_FILE = r"^[A-Za-z0-9._+-]+\.(" + "|".join(schema.BUILDS) + ")$"


def _record_builds(binaries, whole_program):
    """({build: (sha256, bytes)} of a build record's binaries, None), or (None, why they are not one typed entry for
    each build they name): each as harness's build definition, a fuzz target's (whole_program false) with a file of
    FUZZ_TARGET_RECORD_FILE."""
    if not isinstance(binaries, list):
        return None, "binaries is %.80r, not a list" % (binaries,)
    s = schema.load_schema("harness")
    spec = s["defs"]["build"]
    if not whole_program:
        fields = spec["fields"]
        spec = dict(spec, fields=dict(fields, file=dict(fields["file"], pattern=FUZZ_TARGET_RECORD_FILE)))
    out = {}
    for i, b in enumerate(binaries):
        at = "binaries[%d]" % i
        build = _mapping(b).get("build")
        if not isinstance(build, str) or build not in schema.BUILDS:
            return None, "%s.build is %.40r, not one of %s" % (at, build, ", ".join(schema.BUILDS))
        if build in out:
            return None, "binaries names the build %s more than once" % build
        problems = []
        schema._check(spec, {k: b[k] for k in ("file", "bytes", "sha256") if k in b}, at, s["defs"], problems)
        problems += ["%s: missing key %r" % (at, k) for k in ("bytes", "sha256") if k not in b]
        if problems:
            return None, "; ".join(problems)
        out[build] = (b["sha256"], b["bytes"])
    return out, None


def bundle_pins(tree, proj):
    """{(file, sha256)} of every file a build record of proj's may cite in its licence.source_bundle: the archives
    proj's project.yaml pins (bin, src, src_manifest, port) and its binary archive's recipe, release.yaml's recipes,
    and release.yaml's source archives (sources.toolchain, sources.sysroot)."""
    a = (proj.data.get("assets") or {}) if proj else {}
    pins = list(a.values()) + [(a.get("bin") or {}).get("recipe")] + list(facts.release_recipes(tree))
    sources = (tree.release or {}).get("sources") or {}
    pins += [sources.get(k) for k in ("toolchain", "sysroot")]
    return {(v["file"], v["sha256"]) for v in pins if isinstance(v, dict) and "file" in v and "sha256" in v}


def bundle_problems(bundle, project, pins):
    """Why a build record's licence.source_bundle is not the corresponding source of its GPL- or LGPL-licensed
    component ([] when it is): Contract C1's list of {file, sha256} entries, which names <project>-src.tar.zst, each
    file once, and each with the SHA-256 that pins ({(file, sha256)}, bundle_pins) gives it."""
    if not (isinstance(bundle, list) and bundle and all(
            isinstance(e, dict) and sorted(e) == sorted(BUNDLE_ENTRY) and isinstance(e["file"], str)
            and isinstance(e["sha256"], str) and SHA256.fullmatch(e["sha256"]) for e in bundle)):
        return ["a GPL- or LGPL-licensed component, and licence.source_bundle is %.80r, not a list of {file, sha256} "
                "entries (Contract C1; tools/enroll/c1-source-bundle writes it from the text before)" % (bundle,)]
    out = []
    files = [e["file"] for e in bundle]
    if "%s-src.tar.zst" % project not in files:
        out.append("licence.source_bundle does not cite %s-src.tar.zst, the project's source archive" % project)
    twice = sorted({f for f in files if files.count(f) > 1})
    if twice:
        out.append("licence.source_bundle cites %s more than once" % ", ".join(twice))
    unpinned = ["%s (sha256 %s)" % (e["file"], e["sha256"]) for e in bundle if (e["file"], e["sha256"]) not in pins]
    if unpinned:
        out.append("licence.source_bundle cites %s, which neither projects/%s/project.yaml's assets nor release.yaml's "
                   "recipes and sources pin with that sha256" % (", ".join(unpinned), project))
    return out


def static_asan_pins(tree):
    """(field, value, record) for each build record that reads as a mapping, in the order of record_units.  A fallback
    record gives the field fallback.static_asan.public_commit, since the unpublished internal recipe built its original
    binaries.  Each other record gives the field toolchain.static_asan.commit.  VALUE is what the record holds there,
    as YAML reads it (None when it holds nothing): it can be a full commit id or any other value.  RECORD is the
    record's path."""
    for p, h in record_units(tree):
        where = record_path(tree, p, h)
        r = _read_record(tree, where)
        if r is None:
            continue
        if r.get("fallback"):
            yield ("fallback.static_asan.public_commit",
                   _mapping(_mapping(r["fallback"]).get("static_asan")).get("public_commit"), where)
        else:
            yield ("toolchain.static_asan.commit",
                   _mapping(_mapping(r.get("toolchain")).get("static_asan")).get("commit"), where)


def static_asan_commits(tree):
    """({commit: [record]}, {commit: [record]}): the full commit ids of static-asan the build records name, each with
    the records that name it: toolchain.static_asan.commit of each record a recipe or a port built, and
    fallback.static_asan.public_commit of each fallback record (whose original binaries the unpublished internal
    recipe built).  The values come from static_asan_pins, and a value that is no full commit id is left out."""
    own, fallback = {}, {}
    for field, c, where in static_asan_pins(tree):
        if isinstance(c, str) and COMMIT.fullmatch(c):
            (fallback if field == "fallback.static_asan.public_commit" else own).setdefault(c, []).append(where)
    return own, fallback


def check_records(tree, projects=None):
    """records (with --release): every fuzz target with a proof has a build record, and each record is complete and
    says what the facts say: no unfinished value; its binaries are the published builds of its harness.yaml, all four
    (a whole program of a `release: private` project: its one build, plain);
    what built them (a builder image of release.yaml that its project.yaml's build.builder names, images.builder[0]
    when a recipe built them, since both publish paths rebuild every recipe-built target in that image; a port record
    names no recipe; a fallback record's complete fallback block); LICENSES/ exactly the texts its components name;
    the upstream licence; for a GPL- or LGPL-licensed component, a source bundle (Contract C1's list of {file, sha256})
    that cites the project's source archive and only files its project.yaml or release.yaml pins with those sha256s
    (the release gate asks more: that each is published on its release); build glue only among its recipe's patches;
    and its overlay files as recipe/MANIFEST.tsv pins them.  The recipe a record cites is the schema rule's
    (rules._records).  A record's port and archives, and its port patches, are compared with the facts on every lint,
    not here (check_records_every_lint).  projects: the projects whose fuzz targets are judged (None: every one).  The
    one static-asan commit every record of its kind names, which reads every record, is check_static_asan's."""
    out = []
    release = tree.release or {}
    builders = (release.get("images") or {}).get("builder") or []
    for p, h in record_units(tree):
        if projects is not None and p not in projects:
            continue
        where = record_path(tree, p, h)
        base = os.path.dirname(where)
        add = lambda msg: out.append(Finding("records", where, msg))   # noqa: E731
        if not os.path.isfile(tree.path(where)):
            add("no build record: every fuzz target with a proof has one, which says what built its binaries")
            continue
        r = _read_record(tree, where)
        if r is None:
            continue
        proj = tree.projects.get(p)
        har = proj.harnesses.get(h) if proj else None
        project_yaml = "projects/%s/project.yaml" % p
        pending = list(_unfinished(r))
        if pending:
            add("unfinished values, which a published record never has (pending, NOASSERTION or TODO): %s"
                % "; ".join(pending[:4]))
        # the binaries: each side typed before they are compared, by each build's sha256 and bytes
        whole_program = har is not None and har.whole_program()
        recb, error = _record_builds(r.get("binaries") or [], whole_program)
        if error:
            add(error)
        harness_yaml = "projects/%s/%s/harness.yaml" % (p, h)
        hb = {b: (rec.get("sha256"), rec.get("bytes")) for b, rec in har.builds()} if har else {}
        # a whole program of a `release: private` project has one build, plain (facts.harness_fields); a public
        # release takes no whole program (check_whole_program_private), so its records want all four
        want = ("plain",) if whole_program and proj.data.get("release") == "private" else schema.BUILDS
        if not hb:
            add("%s has no published builds, and the record names binaries of them" % harness_yaml)
        elif len(hb) != len(want):
            add("%s publishes %d builds, not %d" % (harness_yaml, len(hb), len(want)))
        if recb is not None and hb and recb != hb:
            add("binaries differ from the published builds of %s (each build's sha256 and bytes): %s"
                % (harness_yaml, ", ".join(b for b in schema.BUILDS if recb.get(b) != hb.get(b))))
        if recb is not None and len(recb) != len(want):
            add("%d binaries, not %d: a record has one of each build" % (len(recb), len(want)))
        # what built them
        fb = r.get("fallback")
        tc = _mapping(r.get("toolchain"))
        if fb:
            fb = _mapping(fb)
            fsa, rb = _mapping(fb.get("static_asan")), _mapping(fb.get("rebuild"))
            digest = lambda s: isinstance(s, str) and IMAGE_DIGEST.fullmatch(s)   # noqa: E731
            if not (fb.get("reason") and isinstance(fb.get("recipe_commit"), str)
                    and COMMIT.fullmatch(fb["recipe_commit"]) and digest(fb.get("builder_image"))
                    and (fb.get("toolchain_image") is None or digest(fb.get("toolchain_image")))):
                add("fallback: a reason, the recipe commit, and the builder image (and toolchain image, if given) by "
                    "digest: recipe %.12s, builder %s" % (fb.get("recipe_commit"), str(fb.get("builder_image"))[-20:]))
            for k in ("internal_commit", "public_commit"):
                if not (isinstance(fsa.get(k), str) and COMMIT.fullmatch(fsa[k])):
                    add("fallback.static_asan.%s is %.50r, not a full commit id" % (k, fsa.get(k)))
            if not (rb.get("verdict") == "identical x4" and isinstance(rb.get("evidence"), str)
                    and rb["evidence"].strip()):
                add("fallback: the rebuild gave identical x4, with its evidence: %s: %s"
                    % (rb.get("by"), rb.get("verdict")))
        else:
            ported = r.get("port") is not None
            if ported and r.get("recipe") is not None:
                add("the record names a port and a recipe: a port built the binaries, or a recipe did")
            image = tc.get("builder_image")
            own = ((proj.data.get("build") or {}).get("builder") if proj else None)
            if image not in builders:
                add("toolchain.builder_image %s is not one of release.yaml's images.builder" % str(image)[-20:])
            elif not ported and image != builders[0]:
                add("toolchain.builder_image %s is not release.yaml's images.builder[0]: both publish paths rebuild a "
                    "recipe-built target in images.builder[0]" % str(image)[-20:])
            elif image != own:
                add("toolchain.builder_image %s is not %s's build.builder" % (str(image)[-20:], project_yaml))
            c = _mapping(tc.get("static_asan")).get("commit")
            if not (isinstance(c, str) and COMMIT.fullmatch(c)):
                add("toolchain.static_asan.commit is %.50r, not a full commit id" % (c,))
        # the licences: every component's texts in LICENSES/ and nothing else, and the upstream licence
        lic = _mapping(r.get("licence"))
        comps = [c for c in lic.get("components") or [] if isinstance(c, dict)] \
            if isinstance(lic.get("components"), list) else []
        texts = {t for c in comps for t in c.get("texts") or [] if isinstance(t, str)}
        files = set()
        for dp, dns, fns in os.walk(tree.path(base, "LICENSES")):
            files |= {os.path.relpath(os.path.join(dp, n), tree.path(base)).replace(os.sep, "/")
                      for n in fns + [d for d in dns if os.path.islink(os.path.join(dp, d))]}
        if not files or files != texts:
            why = (["not named " + ", ".join(sorted(files - texts))] if files - texts else []) + \
                (["missing " + ", ".join(sorted(texts - files))] if texts - files else []) + \
                ([] if files else ["no file under LICENSES/"])
            add("LICENSES/ is not the texts licence.components names: " + "; ".join(why))
        upstream = _mapping(r.get("upstream")).get("licence")
        if upstream in (None, "", "NOASSERTION", "pending"):
            add("upstream.licence is %r: the record names the upstream licence" % (upstream,))
        # a GPL- or LGPL-licensed component ships with its corresponding source, which the facts pin, so the
        # publishing workflow downloads and checks it, and attaches it to a public release before the commit
        if any(COPYLEFT.search(str(c.get("licence"))) for c in comps):
            for problem in bundle_problems(lic.get("source_bundle"), p, bundle_pins(tree, proj)):
                add(problem)
        # the recipe: build glue only, and its overlay files as recipe/MANIFEST.tsv pins them
        recipe = _mapping(r.get("recipe"))
        if r.get("port") is None:
            patches = recipe.get("patches") or []
            bad = ["%s (%s)" % (x.get("patch"), x.get("class")) if isinstance(x, dict) else repr(x)
                   for x in (patches if isinstance(patches, list) else [patches])
                   if not (isinstance(x, dict) and x.get("class") in GLUE)]
            if bad:
                add("recipe.patches are not all build glue: %s" % "; ".join(bad[:3]))
        overlay = recipe.get("overlay") or []
        if overlay:
            try:
                manifest = facts.read_bounded(tree.path(base, "recipe", "MANIFEST.tsv"),
                                              facts.MAX_BYTES).decode("utf-8")
            except (facts.BoundedFileError, UnicodeDecodeError):
                manifest = ""
            pins = {l.split("\t")[0]: l.split("\t")[1] for l in manifest.splitlines()[1:] if l.count("\t") >= 2}
            bad = []
            for f in overlay if isinstance(overlay, list) else [overlay]:
                rel = "%s/recipe/%s" % (base, f)
                try:
                    ok = (isinstance(f, str) and not f.startswith("/") and ".." not in f.split("/")
                          and hashlib.sha256(facts.read_bounded(tree.path(rel), facts.file_cap(rel))).hexdigest()
                          == pins.get(f))
                except facts.BoundedFileError:
                    ok = False
                if not ok:
                    bad.append(str(f))
            if bad:
                add("recipe.overlay files missing, or not of the sha256 recipe/MANIFEST.tsv gives: %s"
                    % "; ".join(bad))
    return out


def check_static_asan(tree):
    """records (with --release): every build record of a kind names one static-asan commit: the one commit most of
    them name, if one is, else each.  It reads every build record, so it is the cross-project part's."""
    out = []
    for what, named in zip(("toolchain.static_asan.commit", "fallback.static_asan.public_commit"),
                           static_asan_commits(tree)):
        top = max((len(w) for w in named.values()), default=0)
        leaders = [c for c, w in named.items() if len(w) == top]
        for c, wheres in sorted(named.items()) if len(named) > 1 else ():
            if leaders == [c]:
                continue
            others = ", ".join("%s (%d)" % (o, len(named[o])) for o in sorted(named) if o != c)
            out += [Finding("records", w, "%s is %s, and other build records name %s: every build record names the "
                            "one static-asan commit its kind of record was built with" % (what, c, others))
                    for w in wheres]
    return out


def check_records_every_lint(tree, projects=None):
    """records, on every lint, with or without --release or --changed-only: each build record agrees with its
    project's pins, and each port patch of a project that ships names its source (Dispatch issue OSSV-887).
    The pins: a record with a port and no fallback block names its project.yaml's build.oss_verify (repository, commit
    and path) and port archive (assets.port); every record names its project.yaml's binary archive (assets.bin) and
    source archives (assets.src and assets.src_manifest), by file, bytes and sha256 (Contract C1: a record names no
    release, and one written before C1 names project.yaml's); and a port-built project's binary archive goes with its
    port archive (assets.port).  So a change of a pin alone fails each record it leaves behind.
    The port patches (_port_patch_sources) of each record with a port mapping, of a project that ships (one that
    facts.hold does not hold whole; a fallback record among them, since the patches of its port copy ship too), name
    their sources and follow the record's copy of the port's series.  The match reads no finding, so the lint of a
    cut, which holds none, gives the same answer: a public finding's patch passes through its own patches entry, which
    rules._public_entries holds to the finding's bytes and url.
    A record that is missing or cannot be read gives nothing here (check_records names a missing one, and facts.load
    one it cannot read), and the port patches of a project whose project.yaml did not load are not judged (the schema
    rule refuses that file).  projects: the projects whose records and project.yaml are judged (None: every one)."""
    out = []
    wanted = None if projects is None else set(projects)
    whole = facts.hold(tree).whole
    digests = {}
    for p, h in record_units(tree):
        if wanted is not None and p not in wanted:
            continue
        where = record_path(tree, p, h)
        r = _read_record(tree, where)
        if r is None:
            continue
        add = lambda msg: out.append(Finding("records", where, msg))   # noqa: E731
        proj = tree.projects.get(p)
        project_yaml = "projects/%s/project.yaml" % p
        pa = (proj.data.get("assets") or {}) if proj else {}
        # the port that built them, and its archive
        if not r.get("fallback") and r.get("port") is not None:
            port = _mapping(r["port"])
            named = facts.port(proj) if proj else None
            if named is None or {k: port.get(k) for k in ("repository", "commit", "path")} != named:
                add("port is not %s's build.oss_verify" % project_yaml)
            pin, error = _pin(port.get("asset"), "port.asset")
            if error or not _is_pin(pin, pa.get("port")):
                add("port.asset is not %s's assets.port%s" % (project_yaml, ": " + error if error else ""))
        # the archives they ship in, and their source
        pin, error = _pin(r.get("binary_asset"), "binary_asset")
        if error or not _is_pin(pin, pa.get("bin")):
            add("binary_asset is not %s's assets.bin%s" % (project_yaml, ": " + error if error else ""))
        record_src, errors = {}, []
        for k, kind in (("src", "asset"), ("src_manifest", "manifest_asset")):
            if _mapping(r.get("source_asset")).get(k):
                pin, error = _pin(r["source_asset"][k], "source_asset." + k, kind)
                record_src[k] = pin
                errors += [error] if error else []
        project_src = [k for k in ("src", "src_manifest") if pa.get(k)]
        if errors or sorted(record_src) != project_src or not all(_is_pin(record_src[k], pa[k]) for k in project_src):
            why = errors or [("the record has %ssource_asset.%s, and project.yaml has %sassets.%s"
                              % ("" if k in record_src else "no ", k, "" if k in project_src else "no ", k))
                             for k in ("src", "src_manifest") if (k in record_src) != (k in project_src)]
            add("source_asset is not %s's assets.src and assets.src_manifest%s"
                % (project_yaml, ": " + "; ".join(why) if why else ""))
        # the patches the port's build applies
        if isinstance(r.get("port"), dict) and proj is not None and p not in whole:
            if p not in digests:
                digests[p] = _entry_digests(tree, proj)
            out += _port_patch_sources(tree, where, proj, r["port"], digests[p])
    for name, proj in sorted(tree.projects.items()):
        a = proj.data.get("assets") or {}
        if (wanted is None or name in wanted) and "bin" in a and facts.port(proj) and "port" not in a:
            out.append(Finding("records", "projects/%s/project.yaml" % name, "a port-built project's binary archive "
                               "goes with its port archive, and assets.port is missing"))
    return out


def _entry_digests(tree, proj):
    """{sha256: [(index, entry)]} of the patches entries of proj's project.yaml, by the bytes of each entry's file: a
    regular file within its cap, where facts.Project.patch_path places it (in the old layout's patches folder when the
    file is there, else in that of the tree's facts layout, facts.Tree.layout, which the per-project mode takes from
    its input files: _InputTree).  A file that is missing, or is not a regular file within its cap, has no bytes
    (rules._entry_files reports it)."""
    out = {}
    for i, entry in enumerate(proj.data.get("patches") or []):
        name = _mapping(entry).get("file")
        if not isinstance(name, str):
            continue
        rel = proj.patch_path(name)
        digest = file_sha256(tree.path(rel), facts.file_cap(rel))
        if digest is not None:
            out.setdefault(digest, []).append((i, entry))
    return out


def _names_its_source(entry):
    """Whether a patches entry of project.yaml names its patch's source: a fix disclosed upstream (upstream reported or
    fixed-upstream, with a url), or build glue (upstream not-a-defect)."""
    upstream = entry.get("upstream")
    return upstream == "not-a-defect" or (upstream in ("reported", "fixed-upstream") and bool(entry.get("url")))


def _record_series(tree, where, path):
    """(the copy of the port's series that the build record at where keeps, None), or (None, why it is not read):
    <its provenance folder>/port/<path>/series, path its port.path.  A path that is not a string, is absolute or has a
    .. part, and a symbolic link on the way to the series, would lead the read out of the record, so then nothing is
    read (rules._port_record guards the copy at project.yaml's port.path so)."""
    if not isinstance(path, str):
        return None, "port.path is %.80r, not a path, so the record's copy of the port's series is not read" % (path,)
    if os.path.isabs(path) or ".." in path.split("/"):
        return None, ("port.path %s is absolute or has a .. part, so it leaves the record, and no copy of the port's "
                      "series there is read" % path)
    series = os.path.join(os.path.dirname(where), "port", path, "series")
    parts = series.split("/")
    for n in range(1, len(parts) + 1):
        rel = "/".join(parts[:n])
        if os.path.islink(tree.path(rel)):
            return None, ("%s is a symbolic link on the way to the record's copy of the port's series, which the rules "
                          "do not follow out of the checkout" % rel)
        if not os.path.lexists(tree.path(rel)):
            break
    return series, None


def _port_patch_sources(tree, where, proj, port, digests):
    """The records findings on the port patches of the build record at where, of proj, a project that ships, whose
    port mapping is port.  Each entry of port.patches, a patch file name and a sha256, has the bytes of a patches entry
    of proj's project.yaml that names its source (digests, _entry_digests; _names_its_source), whatever file that entry
    names; one such entry among several with those bytes is enough.  And port.patches lists, in order, the names that
    the record's copy of the port's series lists (_record_series, read as rules.series_names reads a series), so a
    record that lists a patch has that copy.  No finding is read."""
    out = []
    add = lambda msg: out.append(Finding("records", where, msg))   # noqa: E731
    project_yaml = "%s/project.yaml" % proj.dir
    patches = port.get("patches", [])
    if not isinstance(patches, list):
        add("port.patches is %.80r, not a list of entries of a patch file name and its sha256" % (patches,))
    for i, x in enumerate(patches if isinstance(patches, list) else []):
        name, digest = _mapping(x).get("file"), _mapping(x).get("sha256")
        if not (isinstance(name, str) and rules.PATCH_NAME.fullmatch(name)
                and isinstance(digest, str) and SHA256.fullmatch(digest)):
            add("port.patches[%d] is %.80r, not a mapping of a patch file name and its sha256 (64 lower-case hex "
                "digits)" % (i, x))
            continue
        having = digests.get(digest, [])
        if not having:
            add("port.patches[%d] %s (sha256 %s): no patches entry of %s has its bytes, so the patch names no source "
                "(a patches entry, its file in the project's patches folder, of a fix disclosed upstream: upstream "
                "reported or fixed-upstream, with a url; or of build glue: upstream not-a-defect)"
                % (i, name, digest, project_yaml))
        elif not any(_names_its_source(e) for _, e in having):
            add("port.patches[%d] %s: of the patches entries of %s, %s %s its bytes, and none names its source (a fix "
                "disclosed upstream is reported or fixed-upstream, with a url; build glue is not-a-defect)"
                % (i, name, project_yaml, ", ".join("patches[%d] %s (upstream %s, %s)"
                                                    % (j, e.get("file"), e.get("upstream"),
                                                       "url %s" % e["url"] if e.get("url") else "no url")
                                                    for j, e in having), "has" if len(having) == 1 else "have"))
    series, why = _record_series(tree, where, port.get("path"))
    if why:
        add(why)
        return out
    if not isinstance(patches, list):
        return out
    named = [x.get("file") if isinstance(x, dict) else x for x in patches]
    if not os.path.lexists(tree.path(series)):
        if patches:
            add("port.patches lists %s, and the record has no copy of the port's series, %s, which says what its build "
                "applies" % (_patch_names(named), series))
        return out
    try:
        raw = facts.read_bounded(tree.path(series), facts.file_cap(series)).decode()
    except (facts.BoundedFileError, UnicodeDecodeError) as e:
        add("%s, the record's copy of the port's series, cannot be read (%s), so the order of port.patches is not "
            "known" % (series, e))
        return out
    listed = [n for _, n in rules.series_names(raw)]
    if named != listed:
        add("port.patches lists %s, and the record's copy of the port's series, %s, lists %s: port.patches names the "
            "patches that series applies, in its order" % (_patch_names(named), series, _patch_names(listed)))
    return out


def _patch_names(names):
    """names, a list of patch file names, as a finding says them."""
    return ", ".join(str(n) for n in names) or "no patch"


# `enrolled` as the enrollment writes it (tools/enroll/facts.py, enrolled_fields): a primary_contact that is a
# person, and not the `n/a` of a seeded project or of a pipeline test's fixture.  No module of tools/oft imports
# tools/enroll (keys.NOT_THE_CHECKER), so the rule is written out again here, word for word, and
# test_records.Enrolled pins the pair of them, case by case.
# `null` is in both because they read the same file with different loaders: yamlio takes only the lower-case
# spelling as YAML's null and leaves `NULL` and `Null` as text, where PyYAML, which the enrollment uses, makes all
# three None.  Without it the lint would ask for `enrolled: true` on a file the enrollment read as naming nobody.
# A quoted "null" is no address either side.
def takes_part(contact):
    """Whether a maintainers' project.yaml names a primary_contact that is a person."""
    return contact is not None and str(contact).strip().lower() not in ("", "n/a", "null")


def check_enrolled(tree, projects=None):
    """schema: `enrolled` says what the maintainers' own project.yaml says, and nothing else sets it.

    The field is not the enrollment list: that list is theorem-labs/oss-verify's `projects/`, and a project of it
    is in this repository only once its facts are written.  Here the field says that the maintainers of a project
    this repository holds take part, and it is written from one file: the copy of the OSS Verify port that each
    build record keeps, `<record>/port/<path>/projects/<project>/project.yaml`, which is the maintainers' own file
    at the commit `build.oss_verify` names.  `enrolled: true` goes in exactly when that file names a
    primary_contact that is a person; a seeded project, whose contact is `n/a` or absent, gets no field, and
    `enrolled: false` is never written: absence is the negative (docs/facts.md, tools/oft/schemas/project.yaml).

    The field weakens a hold -- an open finding of an enrolled project holds back only the statements it names,
    not the whole project (facts.hold) -- so a hand-written `true` would publish statements that a release must
    not carry, and a lost one holds back a project that may ship.  Nothing re-read it after the enrollment wrote
    it; this rule does, on every lint.

    Only a record whose `port` is the project's own build.oss_verify is read: a record of another port commit says
    nothing about the maintainers at this one.  A recipe-built project has no such copy, and no finding here.
    projects: the projects judged (None: every one)."""
    out = []
    for name, proj in sorted(tree.projects.items()):
        if projects is not None and name not in projects:
            continue
        where = "projects/%s/project.yaml" % name
        field = proj.data.get("enrolled")
        if field is not None and field is not True:
            out.append(Finding("schema", where, "enrolled is %.50r: the only value is true, and a project whose "
                               "maintainers do not take part has no such field" % (field,)))
        named = facts.port(proj)
        if named is None:
            continue
        says = {}
        for h in sorted(proj.harnesses):
            record = record_path(tree, name, h)
            r = _read_record(tree, record)
            if r is None:
                continue
            port = _mapping(r.get("port"))
            if {k: port.get(k) for k in ("repository", "commit", "path")} != named:
                continue
            copied = os.path.join(os.path.dirname(record), "port", named["path"], "project.yaml")
            enrol = _read_record(tree, copied)
            if enrol is None:
                continue
            says.setdefault(takes_part(enrol.get("primary_contact")), []).append(copied)
        if len(says) > 1:
            out.append(Finding("schema", where, "the build records disagree on the maintainers' primary_contact: "
                               "%s names one, and %s names none or n/a"
                               % (min(says[True]), min(says[False]))))
        elif says and bool(field) is not next(iter(says)):
            party, copy = next(iter(says.items()))
            out.append(Finding("schema", where, "%s names %s primary_contact, so %s"
                               % (min(copy), "a person as" if party else "no",
                                  "add `enrolled: true` after status" if party
                                  else "remove `enrolled`, which no seeded project has")))
    return out


# A top-level key of project.yaml or harness.yaml whose name reads as a way to name a model or a checker: model-field
# refuses one the schema does not list, naming the form a project or a harness names its own model with, so that a
# model spelled another way is refused as the model it tried to name and not as an unknown key alone (OSSV-769)
MODEL_SPELLING = re.compile(r"model|semantic|checker|lps|image", re.IGNORECASE)


def check_model_field(tree, release=False):
    """model-field: a project names its own model and checker in its project.yaml, and a harness its own in its
    harness.yaml (tools/oft/unitmodel.py), only in the form OSSV-292's spec v33 (part 7) fixes.  Any project, public or
    private, and any harness may (OSSV-775, R1), and a release keeps the blocks of each file it publishes while their
    model commit is public (OSSV-798); `ossv-gate publish`'s refusal of such a source (R2) is that route's, not this
    rule's.  On every lint, not only with --release.

    In each file: both blocks or neither, each a mapping (unitmodel.resolve refuses the rest, fail closed);
    semantics.name is release.yaml's, since a file's own model is the same package at another commit; images.checker
    is a checker images.yml pushes, by digest (unitmodel.CHECKER_PATTERN).  Each block the file's parsed top-level keys
    hold is a line of its text that is `semantics:` or `images:` and nothing else: no quote, no escape, no flow
    mapping, so that the plain line is the one spelling of a block key, and the resolver, which parses a harness.yaml
    only when its bytes hold the name of a block, misses no block this rule passes (OSSV-775 plan, D4).  In a
    harness.yaml the two blocks are the file's last top-level entries (OSSV-775 plan, D1), so that the key and the
    view of each sibling, which hold the file less its blocks (unitmodel.strip_model), cut them as whole lines, and
    strip_model, given the file's text with no line break translated, cuts them: a file it refuses (a line break other
    than \\n and \\r\\n, a kept block scalar just above the blocks, ...) would leave every sibling with no key and no
    view, so its refusal is this rule's finding.  A project.yaml holds its blocks where the enrollment writes them
    (tools/enroll/facts.py), since no key cuts one.  A top-level key the schema does not list whose name reads as a
    model's (MODEL_SPELLING: `model:`, `checker:`, `lps_commit:`, ...) is refused naming the form, so that it is read
    as the model it tried to name and not as an unknown key alone.  A file the schema refused is read here from its
    file (_facts_text, as _text reads it), since the loader keeps none of it.  The resolver's refusal of a file the
    loader judged is the loader's (facts.load records it, a schema finding), so this rule does not say it again; the
    loader judges a harness.yaml only when its project.yaml resolves, so this rule says the refusal of any other.

    A project.yaml's own images block, and a harness.yaml's alike, may hold images.checker_build, the record of its
    checker's build from Theorem's fork of Rocq in release.yaml's form (OSSV-135; the two schemas hold copies of
    release.yaml's definition); unitmodel.py gives no record, so this rule reads it from the block's data
    (_OwnRecords), a harness.yaml's as a project.yaml's.  Each value the record copies is the value it copies, by
    check_fork_build's rule (fork_build_pairs, the defaults of the Dockerfile with release alone), and its model's are
    the file's own (_own_record_findings).  A project's or a harness's own checker is a fork build with its record
    exactly when release.yaml's is: from the switch to the fork's Rocq, when release.yaml holds a record, a block with
    none is refused; before it, a block with one is refused, since no period has two checkers deciding a verdict.  And
    one checker image has one record: a block that names release.yaml's checker, or an earlier file's, with another
    record is refused naming both files, since CI keys a checker's record by its digest.  Each finding names the
    file."""
    out = []
    try:
        name = unitmodel.resolve(tree.release).semantics["name"]
    except unitmodel.UnitModelError:
        name = None   # the schema rule says what release.yaml lacks
    records = _OwnRecords(tree, release)
    pdir = tree.path("projects")
    for p in sorted(os.listdir(pdir)) if os.path.isdir(pdir) else []:
        proj = tree.projects.get(p)
        judged = proj is not None   # whether facts.load judged the project's harnesses (its project.yaml resolves)
        if judged:
            try:
                proj.own_model()
            except unitmodel.UnitModelError:
                judged = False
        out += _model_field(tree, "project", "projects/%s/project.yaml" % p, None if proj is None else proj.data,
                            proj is not None, name, records)
        hdir = os.path.join(pdir, p)
        for h in sorted(os.listdir(hdir)) if os.path.isdir(hdir) else []:
            if h in layout.NOT_A_HARNESS or not os.path.isdir(os.path.join(hdir, h)):
                continue
            har = proj.harnesses.get(h) if proj is not None else None
            out += _model_field(tree, "harness", "projects/%s/%s/harness.yaml" % (p, h),
                                None if har is None else har.data, har is not None and judged, name, records)
    return out


def _model_field(tree, owner, where, data, recorded, name, records):
    """check_model_field's findings on where, a project.yaml or a harness.yaml (owner "project" or "harness"): data is
    what the loader kept of it, or None for a file it kept nothing of, which is read here (none for a file that is not
    there); recorded, whether the loader recorded the resolver's refusal of it; name, release.yaml's semantics.name, or
    None when release.yaml names no model; records, the lint's _OwnRecords, which holds the block's
    images.checker_build."""
    text = None
    if data is None:
        text = _facts_text(tree, where)
        if text is None:
            return []
        try:
            data = yamlio.load(text, where)
        except yamlio.YamlError:
            return []   # the schema rule says why
    if not isinstance(data, dict):
        return []
    out = []
    fields = schema.load_schema(owner)["defs"][owner]["fields"]
    for key in sorted(k for k in data if isinstance(k, str) and k not in fields and MODEL_SPELLING.search(k)):
        out.append(Finding("model-field", where, "%.60r is no key of %s.yaml: a %s names its own model and checker "
                           "with %s" % (key, owner, owner, unitmodel.FORM)))
    named = [k for k in unitmodel.BLOCKS if k in data]
    if not named:
        return out
    try:
        m = unitmodel.own(data, where=where, harness=owner == "harness")
    except unitmodel.UnitModelError as e:
        if not recorded:   # else facts.load recorded this refusal, which the schema rule reports
            out.append(Finding("model-field", where, e.why))
        return out
    lines = set((text if text is not None else _facts_text(tree, where) or "").split("\n"))
    for key in named:
        if key + ":" not in lines:
            out.append(Finding("model-field", where, "%s is a top-level key of this file, and no line of it is `%s:` "
                               "and nothing else: write the key at the start of its line, with no quote and no "
                               "escape, and its mapping in block style on the lines below it (no `{...}`), since "
                               "tools/oft/unitmodel.py parses a harness.yaml only when its bytes hold the name of a "
                               "block" % (key, key)))
    keys = list(data)
    if owner == "harness" and set(keys[-len(unitmodel.BLOCKS):]) != set(unitmodel.BLOCKS):
        first = min(keys.index(k) for k in unitmodel.BLOCKS)
        after = next(k for k in keys[first:] if k not in unitmodel.BLOCKS)
        out.append(Finding("model-field", where, "semantics and images are not the file's last two top-level entries "
                           "(%.60r comes after %s), and a harness names its own model with its two blocks as the last "
                           "entries of its harness.yaml, so that the key and the view of each of its siblings, which "
                           "hold the file less them (tools/oft/unitmodel.py, strip_model), cut them as whole lines: "
                           "move both to the end of the file" % (after, keys[first])))
    elif owner == "harness":
        # strip_model reads the file's line breaks as they are, so its text is read with none translated
        raw = _facts_text(tree, where, newline="")
        try:
            unitmodel.strip_model(raw or "", where)
        except unitmodel.UnitModelError as e:
            out.append(Finding("model-field", where, "%s; the key and the view of each of its siblings hold the file "
                               "less them (tools/oft/unitmodel.py, strip_model), so none of them can be computed while "
                               "it holds them so" % e.why))
    if name is not None and m.semantics["name"] != name:
        out.append(Finding("model-field", where, "semantics.name is %.80r and release.yaml's is %r: a %s's own model "
                           "is that package at another commit, so write `name: %s`"
                           % (m.semantics["name"], name, owner, name)))
    if not unitmodel.CHECKER_PATTERN.fullmatch(m.checker):
        out.append(Finding("model-field", where, "images.checker is %.120r, no checker images.yml pushes: write "
                           "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>, the checker built "
                           "at semantics.commit, by digest" % (m.checker,)))
    out += records.findings(owner, where, m, data["images"].get("checker_build"))
    return out


class _OwnRecords:
    """What model-field holds the images.checker_build of each own block to, across the files of one lint: fork,
    release.yaml's record, or None before the switch to the fork's Rocq; first, {checker: (the first file that names it
    with a record, release.yaml before every other file, that record)}; and sources, the tree's model.yaml
    (_model_lines) and, with release, its Dockerfile, read when a record first needs them."""

    def __init__(self, tree, release):
        images = _mapping(_mapping(tree.release).get("images"))
        self.fork = images.get("checker_build") if isinstance(images.get("checker_build"), dict) else None
        self.first = {}
        if self.fork is not None and isinstance(images.get("checker"), str):
            self.first[images["checker"]] = ("release.yaml", self.fork)
        self.tree, self.release, self.sources = tree, release, None

    def findings(self, owner, where, m, record):
        """model-field's findings on where, the file of owner ("project" or "harness") whose blocks name the model m,
        of record, its images.checker_build, or None when its images holds none."""
        out = []
        if record is None:
            if self.fork is not None:
                out.append(Finding("model-field", where, "images holds no checker_build, and release.yaml's checker is "
                                   "a build of Theorem's fork of Rocq with its record: from the switch to the fork, a "
                                   "%s's own checker is a fork build too, with its record, so name the fork checker "
                                   "images.yml built at semantics.commit and copy the record its run printed into "
                                   "images.checker_build" % owner))
            return out
        if self.fork is None:
            out.append(Finding("model-field", where, "images.checker_build records a build of the checker from "
                               "Theorem's fork of Rocq, and release.yaml holds no such record: a %s's own checker is "
                               "a fork build only from the switch to the fork, when release.yaml's is one too, since "
                               "no period has two checkers deciding a verdict, so until then name the stock checker "
                               "images.yml built at semantics.commit, with no checker_build" % owner))
        if not isinstance(record, dict):
            return out   # the schema rule says what it is
        if self.sources is None:
            self.sources = _model_lines(self.tree), (_text(self.tree.root, DOCKERFILE) or "") if self.release else ""
        lines, dockerfile = self.sources
        out += _own_record_findings(self.tree, owner, where, m.commit, record, lines, dockerfile, self.release)
        first, theirs = self.first.setdefault(m.checker, (where, record))
        if theirs != record:
            out.append(Finding("model-field", where, "images.checker %s is %s's too, with another "
                               "images.checker_build: one checker image has one record, so name the checker this "
                               "record describes, or give it %s's record" % (m.checker, first, first)))
        return out


def _model_lines(tree):
    """The tree's own tools/oft/model.yaml (MODEL_YAML) as data (_text), or None where it is missing, unreadable or no
    YAML: the lines a project's or a harness's own model is one of, as the tree being linted holds them, and not as
    the running tools' (model.load)."""
    text = _text(tree.root, MODEL_YAML)
    try:
        return None if text is None else yamlio.load(text, MODEL_YAML)
    except yamlio.YamlError:
        return None


def _own_record_findings(tree, owner, where, commit, record, lines, dockerfile, release):
    """model-field's findings, on where, of the record of the own checker of owner ("project" or "harness"; record,
    its images.checker_build) at the model commit commit: fork_build_pairs, with the file's sources for the model.  Its
    model's commit is commit, its semantics.commit; its pathspecs and its hash are those of the line of lines
    (_model_lines) whose commit is commit (model.line_named), the line images.yml builds the checker from.  A `cut:`
    file of that line is read by model.cut_pathspecs with _text, and a cut that is no relative path inside the tree,
    or a file _text does not read, is no cut: one finding that names the commit and none of the file's text.  So is a
    commit on no line, or a line whose cut is package/, which no checker is built from, and then the record's
    pathspecs and hash are held to nothing.  A project or a harness has no rocq.version, so rocq.opam_version is held
    to nothing either."""
    out, sources = [], [("commit", "semantics.commit", commit)]
    line = model.line_named(commit, lines)
    if line is None:
        out.append(Finding("model-field", where, "semantics.commit %s is the commit of no line of %s, so "
                           "images.checker_build.contexts.lps copies the pathspecs and the hash of no model images.yml "
                           "builds a checker from: a %s names only a model that file carries"
                           % (commit, MODEL_YAML, owner)))
    else:
        try:
            specs = model.cut_pathspecs(line, tree.root, read=functools.partial(_text, tree.root))
        except (model.ModelError, KeyError, TypeError) as e:
            out.append(Finding("model-field", where, "the line of %s for semantics.commit %s has no cut this lint can "
                               "read (%s), so images.checker_build.contexts.lps copies the pathspecs of no cut"
                               % (MODEL_YAML, commit, e)))
        else:
            if specs is None:
                out.append(Finding("model-field", where, "the line of %s for semantics.commit %s cuts package/, which "
                                   "no fork checker is built from: images.yml builds a %s's checker from the "
                                   "pathspecs of its line, which images.checker_build.contexts.lps copies"
                                   % (MODEL_YAML, commit, owner)))
            else:
                of_line = "the %s of the line of " + MODEL_YAML + " for semantics.commit"
                sources += [("paths", of_line % "pathspecs", specs),
                            ("tree_sha256", of_line % "sha256", line.get("sha256"))]
    return out + _copies("model-field", where, fork_build_pairs(record, sources, dockerfile, release=release))


def _facts_text(tree, rel, newline=None):
    """The text of the facts file rel, its line breaks read as open's newline says (None: each \\r\\n and lone \\r is
    read as \\n, facts.text_mode; "": none is translated), or None when facts.read_tree_file reads nothing (a symbolic
    link on its path, a file that is not regular or over its cap, no such file) or it cannot be read as UTF-8 (the
    schema rule says why)."""
    try:
        data = facts.read_tree_file(tree.root, rel)
        return data.decode("utf-8") if newline == "" else facts.text_mode(data)
    except (facts.BoundedFileError, UnicodeDecodeError):
        return None


def _unit_models(tree):
    """(release.yaml's unitmodel.UnitModel, or None when release.yaml names no model; {unit: its UnitModel}) of every
    fuzz target the loader read, "<project>/<harness>": its harness's own model, else its project's own
    (facts.Harness.own_model), else release.yaml's.  A unit whose project.yaml or harness.yaml the resolver refuses is
    left out: the schema rule (facts.load records the refusal) or model-field says why, and fails the lint."""
    try:
        release = unitmodel.resolve(tree.release)
    except unitmodel.UnitModelError:
        release = None   # the schema rule says what release.yaml lacks
    models = {}
    for p, proj in sorted(tree.projects.items()):
        for h, har in sorted(proj.harnesses.items()):
            try:
                m = har.own_model() or release
            except unitmodel.UnitModelError:
                continue
            if m is not None:
                models["%s/%s" % (p, h)] = m
    return release, models


def _model_words(m, where):
    """How a finding names what a file is at, m a unitmodel.UnitModel: the file that names it, the package, version and
    commit of its model, and the checker that checks it, since two checkers built from two models can stand beside
    the same model fields (OSSV-766's window)."""
    model = m.model()
    return "%s's model (%s %s at %s) in checker %s" % (where, model["name"], model["version"], model["commit"],
                                                       m.checker)


def _logical_path(namespace, rel):
    """The logical path oft check loads the Rocq file rel under (the -Q mappings of check.py: _loadpath, compile_lib,
    a proof's own, and the controls' <namespace>.Tests), or None for a file no compile loads as a library.
    theories/<f>.v is <namespace>.Core.<f> and tests/<f>.v <namespace>.Tests.<f>; of a fuzz target, in either layout,
    a file of its proof library is <namespace>.Proofs.<p>.<h>.lib.<f>, a file of a proof
    <namespace>.Proofs.<p>.<h>.<statement>.<f>, and a file of its statement folder <namespace>.<p>.<h>.<f>; <f> is the
    path below the mapped folder, a dot for each slash.  A counterexample's or a finding's folder holds no library."""
    parts = layout.canonical(rel)[:-len(".v")].split("/")
    if parts[0] == "theories" and len(parts) > 1:
        return ".".join([names.rocq_core(namespace)] + parts[1:])
    if parts[0] == "tests" and len(parts) > 1:
        return ".".join([names.rocq_tests(namespace)] + parts[1:])
    if parts[0] != "projects" or len(parts) < 4 or parts[2] in layout.NOT_A_HARNESS:
        return None
    p, h = parts[1], parts[2]
    if parts[3] == "proofs":
        return ".".join([names.rocq_proof(namespace, p, h, parts[4])] + parts[5:]) if len(parts) > 5 else None
    if parts[3] in layout.CHANGE_NAMES:
        return None
    return ".".join([names.rocq_harness(namespace, p, h)] + parts[3:])


# where contracts._REQUIRE ends a Require sentence: a full stop before a blank or the end (not _SENTENCE_DOT's rule)
_REQUIRE_END = re.compile(r"\.(?=\s|\Z)")


def _require_text(text):
    """rocq.strip(text) as far as contracts._REQUIRE reads it, or None for a text with no Require.  A long generated
    file requires its libraries at its top, so it is lexed only up to the first full stop in code after its last
    `Require`: every Require keyword is before that stop, so every Require sentence ends at it or earlier, and the
    prefix lexes as it does in the whole text.  When that stop is in a comment or a string, the whole text is lexed."""
    last = text.rfind("Require")
    if last < 0:
        return None
    stop = _REQUIRE_END.search(text, last)
    if stop is not None:
        stripped = rocq.strip(text[:stop.end()])
        if stripped[stop.start()] == ".":
            return stripped
    return rocq.strip(text)


def check_model_import(tree, files, scope=None, jobs=1):
    """model-import (R3 of OSSV-769: two models never meet in one proof): a Rocq file at one model requires no file
    that is checked at another.  What a file is at is its model together with the checker that checks it (a
    UnitModel's model() and checker), since a checker is built from one model: a project or a harness that names
    release.yaml's model commit with another checker is at another model (OSSV-766's window, when release.yaml's
    images.checker was built from a model other than its semantics.commit).  A fuzz target's files are at its own
    unit's model (unitmodel.py: its harness's own, else its project's own, else release.yaml's), so two harnesses of
    one project can be at two models (OSSV-775, D5); theories/ and tests/ are at release.yaml's, but the files of
    theories/ that compile at every model (unitmodel.CORE_AT_EVERY_MODEL), which each unit builds in its own view and
    checker, and which are all of theories/ that a unit at another model (unitmodel.at_another_model) builds, keys and
    views.  So a file at model M is refused when it requires (a) a file of another fuzz target, of its own project or
    of another, whose model is not M, or (b) a file of theories/ outside CORE_AT_EVERY_MODEL, or of tests/, while M is
    not release.yaml's model: theories/Premises.v differs at the first model a project names, curl's, and tests/
    requires it.  A unit at another model keeps its own copy, at that model, of what it needs in its proof library.
    The finding is on the requiring file, and names the required file and both models, each with the file that names
    it and its checker.

    Each Require is read as contracts.py reads one (_REQUIRE in the text with its comments and strings blanked, the
    `From X Require Y.` form and the qualified `Require X.Y.` alike) and resolved as contracts._libraries resolves it,
    as Rocq 9.2 finds a library, against the logical path of every Rocq file of files at once (_logical_path), every
    unit's, so that a build file that maps another unit's library hides nothing.  A name with no From prefix is taken
    whole only: Rocq takes a partly qualified name without a prefix only in a -R path, and oft check maps every
    library with -Q.

    Cheap on a whole tree: with no unit at a model of its own it reads no file.  With one, it lexes every Rocq file of
    such a unit, and of the other Rocq files, whose bytes it reads, only those that hold the identifier of the project
    or of the fuzz target of such a unit beside a dot (`.curl`, `curl.`, `fuzz_bufq.`), each only as far as its last
    Require (_require_text).  A Require reaches a file of such a fuzz target only by a name that holds one of them as
    a part, but a partial name under <namespace> or <namespace>.Proofs alone (`From OSSVerify Require lib.X.`), which
    Rocq looks up only in the libraries a compile maps, and for a fuzz target those are its own and the core's.  The
    bytes are searched for each identifier alone first, and for its two dotted forms only where it is: each dotted
    form holds the identifier, so the test holds on exactly the files that hold a dotted form, and a file that holds
    no identifier is searched once for each, not twice.  A file over its cap, or no regular file, is not read:
    check_paths reports it.  The files are read on up to jobs processes (forked_map), as the per-file rules read
    theirs, and the findings come back in the order of the files, so they do not depend on jobs.  Each process
    resolves a Require's (prefix, library) once a run (lookup), since a file asks about 17 times and most pairs come
    again: contracts._libraries reads nothing but the pair and modules, which stays as it is for the run, and judge
    only iterates over what it gives; a name that is the whole logical path of a file is found by that path (first),
    not along every module of its last name.

    scope: the files whose bytes it reads, the per-file rules' scope of a --changed-only run (_run), or None for
    every file.  It resolves against the logical path of every file whatever the scope, but under --changed-only
    reads only the changed files, as the per-file rules do: a finding there can come only from a changed file, or
    from a change to the facts (a project.yaml, a harness.yaml, release.yaml) or to the running tools, and for either
    _run reads every file (read_by_every_verdict, running_tools)."""
    release, models = _unit_models(tree)
    own = {u for u, m in models.items() if m.own}
    if release is None or not own:
        return []
    from . import contracts   # contracts imports lint at its top, so lint takes its Require reading here
    default = (release.model(), release.checker)   # what a file of no fuzz target is at
    logical = {rel: m for rel, m in ((rel, _logical_path(tree.namespace, rel)) for rel in files if rel.endswith(".v"))
               if m is not None}
    modules = {}   # contracts._libraries's form: {last name: [(logical path, file)]}
    first = {}     # {logical path: its first file in the order of logical, which is each list of modules' order}
    for rel, m in logical.items():
        modules.setdefault(m.rsplit(".", 1)[-1], []).append((m, rel))
        first.setdefault(m, rel)
    idents = {names.ident(part) for u in own for part in u.split("/")}
    # (identifier, `.` + identifier, identifier + `.`), as bytes, of each identifier
    needles = [(i.encode(), ("." + i).encode(), (i + ".").encode()) for i in sorted(idents)]

    # This run's, made at each call: a run in the same process (as the tests make) can have another tree's modules.
    # A forked worker starts with the parent's, empty, and fills its own.
    @functools.lru_cache(maxsize=None)
    def lookup(prefix, library):
        """contracts._libraries(modules, prefix, library), as a tuple, which no caller can change.  When the whole
        name (prefix.library, or library with no prefix) is the logical path of a file, it is first[whole] alone, as
        _libraries gives it: the whole name's last part is library's, so every file of that path is in the one list
        _libraries walks, in the order of logical as in first, and _libraries returns the first of them alone as soon
        as it meets it, whatever it met before."""
        whole = library if prefix is None else prefix + "." + library
        if whole in first:
            return (first[whole],)
        return tuple(contracts._libraries(modules, prefix, library))

    # (what the file is at, its model as model() with the checker that checks it, and its words, which name the file
    # that names the model) of a file of no fuzz target, and of each unit's
    home = (default, _model_words(release, release.where))
    placed = {u: ((m.model(), m.checker), _model_words(m, m.where)) for u, m in models.items()}

    def at(rel):
        """(what the file rel is at, its model as model() with its checker, and its words), or None when its unit's
        project.yaml or harness.yaml does not resolve, or the loader read no harness.yaml of its unit."""
        unit = layout.unit_of(rel)
        return home if unit is None else placed.get(unit)

    def judge(rel):
        """The findings of rel, a file whose unit resolves (at)."""
        unit = layout.unit_of(rel)
        mine = at(rel)
        try:
            data = facts.read_bounded(tree.path(rel), facts.file_cap(rel))
        except facts.BoundedFileError:
            return []
        if unit not in own and not any(i in data and (left in data or right in data) for i, left, right in needles):
            return []
        stripped = _require_text(data.decode("utf-8", "replace"))
        if stripped is None:
            return []
        out, named = [], set()
        for req, _words, libraries in contracts._requires(stripped):
            prefix = req.group(1)
            for library in libraries:
                for d in lookup(prefix, library):
                    if d == rel or d in named or (prefix is None and logical[d] != library):
                        continue
                    named.add(d)
                    to = layout.unit_of(d)
                    if to is not None:
                        theirs = placed.get(to)   # at(d), whose unit is to
                        if to == unit or theirs is None or theirs[0] == mine[0]:
                            continue
                        why = ("a file of %s, which is at %s" % (to, theirs[1]),
                               "a fuzz target's files are compiled at its own model alone, so two models would meet "
                               "in one proof")
                    elif mine[0] != default and d.startswith(("theories/", "tests/")) \
                            and d not in unitmodel.CORE_AT_EVERY_MODEL:
                        why = ("which is checked at %s alone" % home[1],
                               "only %s compile at every model, so keep a copy of what it needs, at this model, in the "
                               "fuzz target's proof library" % ", ".join(unitmodel.CORE_AT_EVERY_MODEL))
                    else:
                        continue
                    out.append(Finding("model-import", rel, "line %d requires %s (%s), %s, and this file%s is at %s: "
                                       "%s" % (stripped.count("\n", 0, req.start()) + 1, d, logical[d], why[0],
                                               ", of %s," % unit if unit else "", mine[1], why[1])))
        return out

    to_read = [rel for rel in sorted(logical) if (scope is None or rel in scope) and at(rel) is not None]
    return [f for found in forked_map(judge, to_read, jobs) for f in found]


# What the licence lines of a proof file say about the fuzz targets it was made from (OSSV-289, R1): a path that begins
# with the proofs folder of a fuzz target, in either layout, and is no part of a longer path: no character of a name or
# a slash before it, so `lib/proofs/p/h/` and `xprojects/p/h/proofs/` name none.  Groups 1 and 2 are the project and the
# harness of the old layout's form, 3 and 4 those of the new layout's.
_NAME = r"[\w.+-]+"
_NAMES_PROOFS = re.compile(r"(?<![\w.+/-])(?:proofs/(%s)/(%s)/|projects/(%s)/(%s)/proofs/)" % ((_NAME,) * 4))
_HARNESS_YAML = re.compile(r"projects/([^/]+)/([^/]+)/harness\.yaml")


def _fuzz_targets(files):
    """The fuzz targets of the tree, as "<project>/<harness>": each folder projects/<project>/<harness>/ with a
    harness.yaml among files."""
    return {"%s/%s" % m.groups() for m in (_HARNESS_YAML.fullmatch(rel) for rel in files
                                           if rel.endswith("/harness.yaml")) if m}


def _head_bytes(data, lines):
    """The first `lines` lines of data, without the last line end: data up to its `lines`-th line feed, or all of it
    when it holds fewer.  The bytes after the head are not copied."""
    end = -1
    for _ in range(lines):
        end = data.find(b"\n", end + 1)
        if end < 0:
            return data
    return data[:end]


def read_head(path, cap):
    """The first HEADER_LINES lines of the file at path, cut and decoded as scan_licence cuts and decodes its head, or
    None where read_text gives None: a binary file, or one that is not a regular file of at most cap bytes
    (check_paths reports a link, a special file or a file over its cap, so none is followed here).  Only the head is
    read: a proof file can hold megabytes, and a whole tree holds about 310,000 of them.  The bytes come from os.read
    on the descriptor open_bounded gives, with no buffered file object: a system call costs most of the time of a read
    here."""
    try:
        fd = facts.open_bounded(path, cap)
    except facts.BoundedFileError:
        return None
    try:
        data = os.read(fd, 8192)
        if b"\0" in data:   # the bytes read_text looks at for a NUL
            return None
        chunks, newlines = [data], data.count(b"\n")
        while data and newlines < HEADER_LINES:   # a head of long lines: read on to its last line
            data = os.read(fd, 65536)
            chunks.append(data)
            newlines += data.count(b"\n")
    finally:
        os.close(fd)
    return _head_bytes(b"".join(chunks), HEADER_LINES).decode("utf-8", errors="replace")


def _record_sources(tree, where):
    """(the string items of proofs.sources, whether proofs.sources is absent or a list of strings) of the build record
    at where, or None for a record that is not judged: one that does not load, or that has no `proofs:` mapping (the
    schema and records rules say what is wrong with it).  A proofs.sources that is no list has no items."""
    record = _read_record(tree, where)
    proofs = record.get("proofs") if record is not None else None
    if not isinstance(proofs, dict):
        return None
    sources = proofs.get("sources", [])
    if not isinstance(sources, list):
        return [], False
    items = [s for s in sources if isinstance(s, str)]
    return items, len(items) == len(sources)


def _holds(entry, name):
    """Whether the text of an entry of proofs.sources holds the fuzz target `name` as a whole name: with no character
    of a name on either side.  A slash is a boundary, so an entry that gives the proofs folder's path holds the name,
    and a longer name (zlib/api-driver-two) does not hold a shorter one (zlib/api-driver)."""
    return re.search(r"(?<![\w.+-])%s(?![\w.+-])" % re.escape(name), entry) is not None


SOURCES_RULE = "sources"


def check_sources(tree, files, scope=None, pr_kind=None, jobs=1, taken=frozenset()):
    """sources (R1 and R2 of OSSV-289): the build record of a fuzz target names, in an entry of its proofs.sources,
    each other fuzz target that a proof file of its own names, and its proofs.sources is a list of strings.  A proof
    file names the fuzz target <project>/<harness> (a folder projects/<project>/<harness>/ with a harness.yaml among
    files) when its first HEADER_LINES lines hold Anthropic's copyright line, as the licence rule writes it
    (_ANTHROPIC_COPYRIGHT), and a path that begins with proofs/<project>/<harness>/ or
    projects/<project>/<harness>/proofs/, whatever word comes before it (_NAMES_PROOFS).  An entry holds the name
    when it stands in the entry whole (_holds).  Only the string items of proofs.sources count: a name in
    proofs.origin, in proofs.modified or in a YAML comment does not.

    The findings are on the build record (their `where`): one for each pair of a record and a fuzz target that no
    entry holds, which names the fuzz target and the first file, in sorted order, that names it; and one for a
    proofs.sources that is no list of strings (a string, or a list with a mapping in it), whose pairs are judged
    against its string items.  The record of a file is its own fuzz target's, in the file's own layout, so a file that
    `oft port-layout` moved is judged by the record next to it; a path of the file's own fuzz target, in either layout,
    is not counted, while the file's other paths are (layout.unit_of).  A record that does not load, or has no `proofs:`
    mapping, is not judged (_record_sources).

    pr_kind "contributor", a pull request from outside, gives no finding and reads no file: the maintainer writes the
    build record before the merge, and the licence rule does not read the build record in that kind either.  Any other
    kind runs the rule, a merge queue group and a push (which pr.yml lints as kind "release") among them.

    taken: the fuzz targets, "<project>/<harness>", whose folder a release took from the public repository: a held
    project's, each kept unit, whose model is not public, and each unit that a platform release leaves out
    (--exclude-unit), but the held entries and each unit whose proofs folder a platform release takes from the internal
    tree (--held-proofs-from-source) (read_taken; _run gives the set in a tree with no tools/publish/ alone, else it is
    empty).  Their files are public main's copies, which this rule did not judge.  A
    proof file of a taken fuzz target names nothing, and the build record of a taken fuzz target is not judged, neither
    its pairs nor its shape.  A proof file of another fuzz target that names a taken fuzz target is judged as before.

    Cheap on a whole tree: each proof file is read as far as its head only (read_head), on up to jobs processes
    (forked_map), and the findings come back in the order of the files, so they do not depend on jobs.  With jobs None
    (a run that --jobs does not name: _run), the rule chooses the number from the proof files that it reads, as
    check_held does: default_jobs() for PARALLEL_FILES files or more, else 1.  scope: the proof files that are read, the
    per-file rules' scope of a --changed-only run (_run), or None for every one.  A run with a scope has no changed
    build record and no changed harness.yaml (read_by_every_verdict makes such a change read every file), so the shape
    of a record is judged only in a run that reads every file, and, under a scope, for the records of the pairs that it
    finds."""
    if pr_kind == "contributor":
        return []
    targets = _fuzz_targets(files)

    def names(rel):
        """The fuzz targets, other than rel's own, that rel names."""
        head = read_head(tree.path(rel), facts.file_cap(rel))
        if head is None or "proofs/" not in head or _ANTHROPIC_COPYRIGHT.search(head) is None:
            return ()
        named = {"%s/%s" % ((m[1], m[2]) if m[1] else (m[3], m[4])) for m in _NAMES_PROOFS.finditer(head)}
        return tuple(sorted((named & targets) - {layout.unit_of(rel)}))

    to_read = sorted(rel for rel in files if proof_rocq(rel) and (scope is None or rel in scope))
    if taken:
        to_read = [rel for rel in to_read if layout.unit_of(rel) not in taken]
    jobs = jobs or (default_jobs() if len(to_read) >= PARALLEL_FILES else 1)
    pairs = {}   # build record -> {fuzz target: the first file that names it}
    for rel, named in zip(to_read, forked_map(names, to_read, jobs)):
        unit = layout.unit_of(rel) if named else None
        if unit is not None:
            record = layout.record_path(*unit.split("/"), layout.of_path(rel))
            for target in named:
                pairs.setdefault(record, {}).setdefault(target, rel)
    records = set(pairs)
    if scope is None:
        records |= {rel for rel in files if rel.endswith("/PROVENANCE.yaml") and _BUILD_RECORD.match(rel)}
    if taken:
        records = {rel for rel in records if layout.unit_of(rel) not in taken}
    out = []
    for record in sorted(records):
        judged = _record_sources(tree, record)
        if judged is None:
            continue
        items, shaped = judged
        if not shaped:
            out.append(Finding(SOURCES_RULE, record, "proofs.sources is not a list of strings: write it as a list "
                                                     "and each entry as a string. Only the string entries count."))
        for target, rel in sorted(pairs.get(record, {}).items()):
            if not any(_holds(item, target) for item in items):
                out.append(Finding(SOURCES_RULE, record, "%s holds Anthropic's copyright line and a path of the fuzz "
                                                         "target %s in its first %d lines. No entry of "
                                                         "proofs.sources holds the whole name of this fuzz target. "
                                                         "Add an entry that names it."
                                                         % (rel, target, HEADER_LINES)))
    return out


# --------------------------------------------------------------- provenance-path (OSSV-289, R7)

# The words of a provenance line: its verb, and the next word, which names a path or does not.
PROVENANCE_WORDS = re.compile(r"(?i)\b(?:copied|relocated|ported|made) from[ \t]+(\S+)")
# What a word may end with that its path does not hold, removed from the end again and again until none is left: `'s`,
# `:<n>` or `:<n>-<m>` of decimal digits, or one of `.,;:)`.  The pattern is written backwards.  _strip_word matches it
# on the word reversed, each match at the end of the last, so its time is linear in the length of the word.  A run of
# the one-character endings is one match, which removes what one match for each would remove.
_WORD_END = re.compile(r"s'|[.,;:)]+|(?:[0-9]+-)?[0-9]+:")
# The word after the word of a match of PROVENANCE_WORDS, matched at the end of the match: the first word that
# str.split gives of the rest of the line (\s is the white space of str.split).
_NEXT_WORD = re.compile(r"\s*(\S+)")
# A path in the old layout, and in the per-project one: (project, harness, the rest below the proofs folder).  The rest
# may be empty in both: `proofs/<p>/<h>/` and `projects/<p>/<h>/proofs/` name the proofs folder itself (R7).  It is
# anything else too, a `..` among it: _named resolves it.
_OLD_PATH = re.compile(r"proofs/([^/]+)/([^/]+)/(.*)")
_NEW_PATH = re.compile(r"projects/([^/]+)/([^/]+)/proofs/(.*)")
# What pins the source a line names: a token of seven or more characters of [0-9a-f] with no letter or digit beside it
# (R7's words, read literally: seven decimal digits are one too), or a digest.  Such a line stays true for the content
# it pins, and a one-commit-deep clone, or a donor not released yet, cannot be read to check it.
_PINNED = re.compile(r"(?<![A-Za-z0-9])[0-9a-f]{7,}(?![A-Za-z0-9])|file sha256 [0-9a-f]+|generator [0-9a-f]+")
# derive_y.py writes a provenance line into each copy it makes, which names the file it copied.  Two forms are read:
# `derived from <path> of this library by derive_y.py`, <path> below the fuzz target's proofs folder (lib/A/Rt/X.v), and
# `copied from <path>.v ... by derive_y.py`, <path> in either layout.  The form that names a path at a commit
# (`<path>.v at <commit>, derived by derive_y.py`) is not read.
DERIVE_Y = "by derive_y.py"
_DERIVED_FROM = re.compile(r"derived from (\S+?) of this library")
_COPIED_FROM = re.compile(r"copied from ((?:proofs/[^/\s]+/[^/\s]+|projects/[^/\s]+/[^/\s]+/proofs)/\S+?\.v)\b")
PROVENANCE_RULE = "provenance-path"
_PROVENANCE_KEYS = {"path", "rule", "line", "reason"}
ProvenanceLine = collections.namedtuple("ProvenanceLine", "number text derive_y named")


def _strip_word(word):
    """word without the endings that its path does not hold (_WORD_END)."""
    back, end = word[::-1], 0
    while True:
        m = _WORD_END.match(back, end)
        if m is None:
            return word[:len(word) - end]
        end = m.end()


def _split_path(path):
    """(project, harness, the rest below the proofs folder) of a path of either layout, or None."""
    m = _OLD_PATH.fullmatch(path) or _NEW_PATH.fullmatch(path)
    return m.groups() if m else None


def _provenance_path(word, following, own, targets):
    """(project, harness, rest) of the path that `word`, the word after a verb, names, or None for a word that names
    none: the word with its endings removed.  `proofs/<p>/<h>/<rest>` and `projects/<p>/<h>/proofs/<rest>` name that
    path in the two layouts; `lib/<rest>` names it under own, the (project, harness) of the file's own proofs folder;
    and a word that is a fuzz target <p>/<h> of targets, with a following word that begins `lib/`, as the fleet tool
    shacite writes it, names that path under <p>/<h>.  A word that is in targets and is no `<p>/<h>` of two non-empty
    parts names none, whatever targets holds.  following: the word after `word` on its line, or None."""
    word = _strip_word(word)
    read = _split_path(word)
    if read is not None:
        return read
    if word.startswith("lib/"):
        return own + (word,)
    if word in targets and following is not None:
        following = _strip_word(following)
        target = word.split("/")
        if following.startswith("lib/") and len(target) == 2 and all(target):
            return tuple(target) + (following,)
    return None


def _resolved(path):
    """Lexically resolve `.` and `..` and collapse repeated `/`, preserving a trailing slash.  No file system is
    consulted and no symbolic link is followed.  Leading `..` components remain when a relative path leaves the
    tree.  Canonical paths, including the paths of git's index, are returned unchanged."""
    parts = path.split("/")
    if "." not in parts and ".." not in parts and "" not in parts[:-1]:
        return path
    resolved = posixpath.normpath(path)
    return resolved + "/" if path.endswith("/") else resolved


def _proofs_folder_of(path, lay):
    """The proofs-folder prefix, with its slash, containing path in layout lay, or "" when there is none.  Paths in
    counterexamples, findings or the other layout's proofs folders have no such prefix.  cut_away is false for "",
    so listing a fuzz target grants no proof-folder exemption to those destinations."""
    probe = path.rstrip("/") + "/"
    unit = layout.unit_of(probe)
    if unit is not None:
        folder = layout.proofs_dir(*unit.split("/"), lay) + "/"
        if probe.startswith(folder):
            return folder
    return ""


def _named(read, word, lay, found):
    """Add (word, path, folder) to found once per resolved path for read=(project, harness, rest).  path is the
    citation's resolved destination; its written proofs-folder prefix is read in the file's layout lay.  folder is
    its containing proofs-folder prefix in lay, with its slash, or "" outside those proofs folders.  word is the
    matched source word, only the target word for the fleet form.  None or a read of other than three parts adds
    nothing."""
    if read is None or len(read) != 3:
        return
    folder = layout.proofs_dir(read[0], read[1], lay) + "/"
    path = _resolved(folder + read[2])
    if not (path + "/").startswith(folder):
        folder = _proofs_folder_of(path, lay)
    if path not in found:
        found[path] = (word, path, folder)


# What provenance_lines gives of a proof file: lines, {number: text} of the lines that the provenance-path rule reads,
# and block, the number of the last line of the file's leading comment block (_leading_block).
ProvenanceRead = collections.namedtuple("ProvenanceRead", "lines block")
# the blanks before a file's first comment, in bytes: Rocq's blanks (rocq._BLANKS)
_LEADING_BLANKS = re.compile(rb"[ \t\n\r]*")


def _leading_block(data):
    """The number of the last line of the leading comment block of data, a proof file's bytes: from line 1, the
    comments and the blanks between them, nested as Rocq reads them (rocq.tokens), up to the line that holds the first
    character of code, which is not in the block.  A string literal outside a comment is code.  0 when line 1 holds
    code; the number of the last line when the file holds no code.  The bytes are read as Latin-1, one character for
    each byte: rocq.tokens reads only `(*`, `*)` and `"`, which UTF-8 never writes inside another character."""
    start = _LEADING_BLANKS.match(data).end()
    if start == len(data):
        return data.count(b"\n") + 1
    if not data.startswith(b"(*", start):
        return data.count(b"\n", 0, start)
    text = data.decode("latin-1")
    at = 0   # where piece starts in text
    for kind, piece, inside in rocq.tokens(text):
        if not inside:
            rest = piece.lstrip(" \t\n\r") if kind == "text" else piece
            if rest:
                return text.count("\n", 0, at + len(piece) - len(rest))
        at += len(piece)
    return text.count("\n") + 1


def provenance_lines(rel, data):
    """ProvenanceRead of the proof file rel, from data, its bytes: the lines that the provenance-path rule reads, each
    with its number from 1, in the order of the lines, and decoded as UTF-8 (a bad byte as U+FFFD), and the last line
    of its leading comment block (_leading_block).  The lines are the first HEADER_LINES + 1 lines, the lines of the
    leading comment block, and each line that holds DERIVE_Y, wherever it stands.  The rule reads no other line:
    scan_provenance_paths reads a line of the first HEADER_LINES lines and the line after it, for a pin, and, past
    those, a line that holds DERIVE_Y, without the line after it; _carried reads the first HEADER_LINES lines, and
    takes the sources of a file from the lines of its leading comment block too.  A file with no DERIVE_Y is decoded
    only to its line HEADER_LINES + 1, or to the end of its leading comment block when that is later.  None where the
    rule reads no line of rel: data is None, or holds more bytes than rel's cap (facts.file_cap, as read_bounded
    refuses such a file), or holds a NUL byte in its first 8192 bytes (read_text reads no such file).
    check_provenance_paths reads each file with this function, and head_altered_proof_files compares a file at the base
    and in the checkout with it (_compared_lines), so the two read the same lines."""
    if data is None or len(data) > facts.file_cap(rel) or b"\0" in data[:8192]:
        return None
    block = _leading_block(data)
    keep = max(HEADER_LINES + 1, block)
    if DERIVE_Y.encode() not in data:
        data = _head_bytes(data, keep)
    lines = enumerate(data.decode("utf-8", errors="replace").split("\n"), 1)
    return ProvenanceRead({number: line for number, line in lines if number <= keep or DERIVE_Y in line}, block)


def provenance_lines_on_disk(rel, path):
    """provenance_lines of the file at path, the proof file rel on disk, or None for a file that read_bounded refuses:
    a symbolic link, a special file, or one over rel's cap."""
    try:
        return provenance_lines(rel, facts.read_bounded(path, facts.file_cap(rel)))
    except facts.BoundedFileError:
        return None


class _TargetShaped:
    """A container that holds each word of the form `<p>/<h>` (two non-empty parts, one slash), as targets for
    scan_provenance_paths.  It holds every fuzz target of any tree, since a fuzz target is such a word, and more, so a
    scan with it names every line that a scan with the fuzz targets of the tree names, and may name a few more."""

    def __contains__(self, word):
        parts = word.split("/")
        return len(parts) == 2 and all(parts)


def _source_lines(numbered, rel, targets):
    """The lines of numbered, provenance_lines of the proof file rel, that name the sources of rel, as a list of
    ProvenanceLine: scan_provenance_paths with pins False, since a line that a pin exempts from the rule names a source
    too, over the first HEADER_LINES lines and the whole leading comment block, and each line that holds DERIVE_Y.
    _carried takes the sources of a file from these lines, and _compared_lines takes the source statements past line
    HEADER_LINES + 1 from them, so the gate's trigger and the rule read the same lines.  targets: as for
    scan_provenance_paths."""
    return scan_provenance_paths(numbered.lines, rel, targets, pins=False, last=max(HEADER_LINES, numbered.block))


def _compared_lines(rel, numbered):
    """What a verdict on another file can read of numbered, provenance_lines of the proof file rel: (lines 1 to
    HEADER_LINES + 1, {number: text}, and the texts, in their order, of the later lines that hold DERIVE_Y or that are
    source statements of the leading comment block), or None for None.  A source statement is a line of the block that
    _source_lines gives, with each word `<p>/<h>` read as a fuzz target (_TargetShaped), as the compare has no tree to
    say which are: it can take a line for a statement that the rule does not, and never the reverse.  Another line of
    the block, such as the prose of a licence header, names no source, so an edit of it changes no verdict on another
    file.
    No verdict on another file reads the number of a later line: _carried reads the first HEADER_LINES lines, and the
    scan reads no number of a line that holds DERIVE_Y or of a source.  A finding gives such a number, but only a
    finding of the file itself.  head_altered_proof_files compares two files with this, so a line added or removed above
    a later DERIVE_Y line or source statement is no edit.  An edit that moves a source statement into the block, or out
    of it, changes the texts."""
    if numbered is None:
        return None
    sources = {read.number for read in _source_lines(numbered, rel, _TargetShaped())}
    return ({n: t for n, t in numbered.lines.items() if n <= HEADER_LINES + 1},
            [t for n, t in numbered.lines.items() if n > HEADER_LINES + 1 and (DERIVE_Y in t or n in sources)])


def scan_provenance_paths(lines, rel, targets, pins=True, last=HEADER_LINES):
    """The lines of the proof file at `rel` that name a path, as a list of ProvenanceLine (the line's number from 1,
    its text, whether it holds DERIVE_Y, and its [(matched source word, resolved destination, containing proofs-folder
    prefix with its slash or "")]), in the order of the lines.  lines: {number: text} of the lines of the file, in
    their order, such as provenance_lines gives; the scan reads no other line.  Two kinds of line:

    - in the first `last` lines (HEADER_LINES), each match of PROVENANCE_WORDS (R7), unless a pin exempts the line:
      _PINNED on the line itself, or on the next one while the comment that holds the match does not close (`*)`)
      after the match on its own line.  A line that holds DERIVE_Y is not read this way.
    - wherever it is, each line that holds DERIVE_Y: the paths of _DERIVED_FROM and _COPIED_FROM, its commit and its
      pins not read.

    With pins False, no pin exempts a line: the scan gives the paths that every provenance line names, as _carried
    takes the sources of a file, with last the end of the file's leading comment block when that is past
    HEADER_LINES.  _named reads the written proofs-folder prefix in rel's layout, then resolves the destination
    lexically.  The destination can leave that layout; its proofs-folder field is then empty.
    targets: the fuzz targets of the tree (_fuzz_targets), which a `made from <p>/<h> lib/...` line may name."""
    parts = rel.split("/")
    lay = layout.of_path(rel)
    own = (parts[1], parts[2])   # the project and the harness of a file of a proofs folder, in either layout
    out = []
    for number, line in lines.items():
        found = {}   # an ordered set of the paths the line names, with what names each (_named)
        if DERIVE_Y in line:
            for m in _DERIVED_FROM.finditer(line):
                _named(own + (m.group(1),), m.group(1), lay, found)
            for m in _COPIED_FROM.finditer(line):
                _named(_split_path(m.group(1)), m.group(1), lay, found)
        elif number <= last and PROVENANCE_WORDS.search(line) and not (pins and _PINNED.search(line)):
            # a pin on the line exempts each match of the line, so the branch reads no pinned line
            pinned_next = pins and _PINNED.search(lines.get(number + 1, "")) is not None   # the next line of the file
            close = line.rfind("*)")   # where the line's last `*)` starts, or -1
            for m in PROVENANCE_WORDS.finditer(line):
                if pinned_next and close < m.end():
                    continue   # no `*)` after the match on its line closes the comment, and the next line pins it
                after = _NEXT_WORD.match(line, m.end())
                read = _provenance_path(m.group(1), after.group(1) if after else None, own, targets)
                if read is not None:
                    _named(read, m.group(1), lay, found)
        if found:
            out.append(ProvenanceLine(number, line, DERIVE_Y in line, list(found.values())))
    return out


def _holds_folder(sorted_held, prefix):
    """Whether a path of sorted_held, a sorted list, begins with prefix (a folder's path with its slash)."""
    i = bisect.bisect_left(sorted_held, prefix)
    return i < len(sorted_held) and sorted_held[i].startswith(prefix)


# The most sources that provenance-path reads down one chain for a carried line (_carried), not counting the copy: a
# source of the copy is the first, a source of that source the second, and so on.  A chain of copies is short, and a
# longer one ends as not carried.
CARRIED_DEPTH = 8


def _carried(line, rel, numbered, read, refusal, held, targets, clears, memo, cut_away, exempt):
    """Whether `line`, the text of a judged line of the proof file rel that check_provenance_paths refuses in rel's own
    fuzz target, is a carried line that passes in a source of rel.  A copy can carry a line byte for byte from its
    source, and such a line can name a path of the source's own fuzz target.  Requirement 7 of docs/adding-a-proof.md
    has a copy carry its source's licence lines so (case 2), but this function checks no case: it takes a line of any
    proof file.  numbered: provenance_lines of rel.  The sources of rel are the proof files (proof_rocq) but rel that
    the lines of _source_lines name: a line that a pin exempts from the rule also names a source.  No source is checked
    to be the file that rel came from.  The search reads a source that held holds, the paths of git's index (never
    INDEX_UNREADABLE).  line is carried from a source when it is, byte for byte, one of the source's first HEADER_LINES
    lines.  read(source) gives provenance_lines of the source, or None for a file that it does not give.  That is a file
    that read_bounded refuses, or one with a NUL byte, or a left-out one that git cannot give, or that HEAD holds as a
    symbolic link, or that check_provenance_paths did not read from git yet.  Such a file carries nothing.  So a
    symbolic link is no source, on disk (read_bounded refuses it) or in git, and the line is judged in rel's own fuzz
    target.  The line passes in that source by its paths when the source judges no line with that text (a pin there
    exempts it), or when no path of such a line has a refusal in the source's own fuzz target (refusal:
    check_provenance_paths's, with its cut-tree exemption).  It passes there too when clears(source, line) is true and
    line holds no DERIVE_Y, since no entry clears a derive_y line.  Else it passes when it is a carried line of the
    source that passes in a source of that source, and so on down the chain.  check_provenance_paths judges a line,
    and asks whether an entry is unneeded, with clears true for no line (cleared_by_none): a file's verdict never
    depends on another file's entry.  It gives clears true for the entries (cleared_by_any, cleared_in_base) only to ask
    whether line is carried from a source line that an entry lists.

    cut_away(folder) is true, in a cut tree, for the proofs folder (with its slash) of a listed fuzz target: one that
    the key REMOVED_KEY or the key TAKEN_KEY of lint-exceptions.yaml names (check_provenance_paths gives the test).  It
    is always false in a tree with tools/publish/.  The cut tree does not hold a listed source, or holds public main's
    older copy of it, so the search does not ask whether the source holds the line.  check_provenance_paths judges
    some files inside a listed fuzz target: each file of a removed fuzz target, and a file of a taken fuzz target that
    the change adds or edits.  For the lines of such a file, cut_away is false for the file's own fuzz target, and
    exempt is False.  exempt is True for a judged line of any other file.  For such a line, rule (i) applies when the
    search reaches a named source in a fuzz target that cut_away names.  The rule reads line as if it stood in that
    source (scan_provenance_paths of line alone).  line passes when each path that it names there lands in a proofs
    folder in the source's layout that cut_away names.  A derive_y line never passes so.  Else the search skips that
    source: the line does not pass there, and the search goes no step down its chain.  The source can be a source of
    rel itself, or one further down the chain through sources that hold line in their first HEADER_LINES lines.
    exempt is False in the searches for the entries and for the lines of a file inside a listed fuzz target: there
    the search skips each source in a fuzz target that cut_away names, so such a source makes no line pass.

    Rule (i) has a residual, in a cut tree alone: it can make a missing relative path (`lib/...`) pass when the line's
    paths, read in a listed source, all resolve inside listed proofs folders.  This is one way for a relative path
    to pass, not the only one; the other ways are above.  The lint of this repository judges that line with every
    file present.  A file inside a listed fuzz target that check_provenance_paths judges has no such residual.

    The search goes breadth first, from rel, to the sources that hold line in their first HEADER_LINES lines, and
    reaches each file once at the least number of steps.  A chain of copies has at most CARRIED_DEPTH sources, not
    counting rel, and the search ends at that depth.  The line is carried exactly when some chain of that length
    reaches a source where it passes, and a shortest such chain visits no file twice.  So a loop of sources, or a
    longer chain, ends as not carried, never in an error, and the work is the size of the sources that hold line, not
    the number of chains.  memo: a dict that the caller keeps for the run (an empty one to begin with), which holds
    what the search finds of a file from its lines alone: its sources, the texts of its first HEADER_LINES lines, and
    its scan.  targets: the fuzz targets of the tree (_fuzz_targets), and in a cut tree the listed ones too."""
    def of(what, path, make):
        """memo's value for `what` of the file path, made once from the lines of path."""
        if (what, path) not in memo:
            memo[what, path] = make()
        return memo[what, path]

    def sources(path, lines):
        """(source, the proofs folder with a slash that the source lies in, or "") of each source of path, in their
        order, each once."""
        return of("sources", path, lambda: tuple(dict.fromkeys(   # an ordered set
            (p, folder) for named in _source_lines(lines, path, targets) for _, p, folder in named.named
            if proof_rocq(p))))

    def holds(path, lines):
        head = of("head", path, lambda: frozenset(t for n, t in lines.lines.items() if n <= HEADER_LINES))
        return line in head

    def passes(path, lines):
        if DERIVE_Y not in line and clears(path, line):
            # an entry of the source lists the line: only in the searches for the note and the leave (cleared_by_any,
            # cleared_in_base)
            return True
        scan = of("scan", path, lambda: scan_provenance_paths(lines.lines, path, targets))
        return all(refusal(p, folder) is None for same in scan if same.text == line for _, p, folder in same.named)

    def lands(source):
        """Rule (i): line names at least one path when read in source's layout, and every resolved destination lies
        in a proofs folder accepted by cut_away."""
        named = [folder for same in scan_provenance_paths({1: line}, source, targets) for _, _, folder in same.named]
        return bool(named) and all(cut_away(folder) for folder in named)

    seen = {rel}   # the files that the search has reached
    level = [(rel, numbered)]
    for _ in range(CARRIED_DEPTH):
        following = []
        for path, lines in level:
            for source, folder in sources(path, lines):
                if source in seen:
                    continue
                seen.add(source)
                if cut_away(folder):
                    if exempt and DERIVE_Y not in line and lands(source):
                        return True   # rule (i): each path of line, read in that source, is in such a fuzz target
                    continue
                there = read(source) if source in held else None
                if there is None or not holds(source, there):
                    continue
                if passes(source, there):
                    return True
                following.append((source, there))
        level = following
    return False


def check_provenance_paths(tree, files, unread, scope, held, deleted, edited, added, entries, base_entries, cut, taken,
                           removed, taken_base, jobs=1):
    """provenance-path (R7 of OSSV-289): a proof file's provenance lines name a file, or a folder that holds one, of
    git's index.  Which lines, and what each names: scan_provenance_paths.  A judged path is held when `held` has it,
    or, as a folder, has a path below it ("a folder that holds one"); a line whose path is not held is a finding at
    `<file>:<line>` that gives the word as the line writes it, the path it reads, and why.  held: the paths of git's
    index that are on disk (walk) or that a sparse checkout leaves out (left_out), as OSSV-595's rule had it, so that
    a deletion that is not committed yet fails before CI; the tree's files where root is no git checkout; and
    INDEX_UNREADABLE where git could not list its index, then each judged path is a finding that says so (a check that
    cannot read what it checks refuses).  unread: the tracked files a sparse checkout leaves
    out.  The rule runs in every kind of run, a contributor's included: the maintainer does not write a line's file
    before the merge.

    A judged line that the rule refuses in its file's own fuzz target, because held does not hold a path that it names
    (so never where held is INDEX_UNREADABLE), is judged again in the sources of its file (_carried): the proof files
    that the provenance lines of the file name, a line that a pin exempts among them, in the first HEADER_LINES lines
    and in the whole leading comment block.  It is no finding when the file carries it byte for byte from the first
    HEADER_LINES lines of a source and it passes there by its paths, by the same rule, and so on down the chain
    (_carried with cleared_by_none).  An entry of a source does not make it pass: a file's verdict never depends on
    another file's entry.  Else the finding is the one of the line in its own file.  When an entry lists the line in a
    source down the chain (_carried with cleared_by_any; never a derive_y line), the finding also says that the line is
    carried from a source line that an entry lists, and that the file needs its own entry for the line.  A source that
    a sparse checkout leaves out (unread) is read from git's objects at HEAD (_head_blobs).  The parent process reads
    such files for all the lines that wait on them, in one call for each round, and then judges those lines (settle).
    So such a line gets the verdict and the finding of a whole checkout.  A source that git cannot give carries
    nothing, and so does a symbolic link (_carried).  The rule judges no line of a left-out file.

    A tree with tools/publish/, this repository, judges every line with all its sources present, and reads no hold: a
    hold that a change adds or lifts changes no verdict there.  A cut tree reads two lists of fuzz targets, each
    `<project>/<harness>`: removed, the fuzz targets whose proofs folder the cut removed, and taken, the fuzz targets
    whose folder a release took from public main.  A listed fuzz target is a fuzz target of either list.  In a cut
    tree, a judged path that lies in the proofs folder of a listed fuzz target, in the layout of the file, is not
    refused (cut_away, in refusal).  Normalization applies to the parsed path (_named): _provenance_path first strips
    word-ending punctuation with _strip_word.  Thus a final `..` on an ordinary source word is stripped, whereas an
    interior `..` can take the parsed path out of its folder.  No destination outside a proofs folder of the file's
    layout gets that folder's exemption, including counterexamples, findings and the other layout's proofs folders.
    The rule also judges some files
    inside a listed fuzz target: each file of a fuzz target of removed, which a change wrote after the cut removed the
    folder, and a file of taken_base (below).  For such a file, a path in its own proofs folder is not exempt, and a
    path in another listed proofs folder stays exempt (exempts).  So a file that a change adds to the proofs folder
    of a fuzz target of removed changes no other file's exemption.  Like any file that a change adds, it can make a
    path exist that a line of another file names: that line then passes, and an entry whose line now names only held
    paths is refused (below), which a maintainer removes, since a contributor's pull request cannot change
    tools/oft/lint-exceptions.yaml.  A refused line of any other file also passes by rule (i)
    (_carried with exempt True).  The rule applies when the line's search reaches a named source in a listed fuzz
    target.  The line passes when each path that it names, read as if the line stood in that source, lands in a listed
    proofs folder in that source's layout.  A derive_y line never passes so.  Rule (i) does not apply to a file inside
    a listed fuzz target (exempt False).  The rule is per line: each other refused line of the file is judged on its
    own.  The cut tree does not hold a listed source, or holds public main's older copy of it, and the lint of this
    repository judges the line with the source present.  A path or a source in a fuzz target that neither list names
    is refused when the tree does not hold it, also when its fuzz target's proofs folder holds no file.  The public
    repository is a cut tree,
    and the pull requests of its contributors are checked there alone, so an absence that the cut did not list stays
    refused.  A contributor's pull request cannot change the lists: check_changes refuses each change of
    tools/oft/lint-exceptions.yaml in a contributor's run.  Rule (i) can make a missing relative path in a file that
    names a listed source pass under the conditions of _carried.  The exemption is for the judged lines alone: in
    the searches for the entries (below), a listed source makes no line pass.  So the lint of a cut tree does not call
    unneeded an entry that this repository needs.

    cut: whether the tree is a cut tree, one that has no tools/publish/ (PUBLISH_DIR, as check_port_none reads it;
    _run decides it once for this rule and for sources).  The exemptions of a cut tree apply in every run, with or
    without --release.  This repository has tools/publish/, so there no exemption of a cut tree applies.  A cut tree has
    no entry that is new against the base either: each entry of a cut tree came through the cut from the internal tree,
    whose lint refused a new entry unless a source line that the base lists carries its line, and a publication brings
    the entries of the files that it publishes (a platform release takes those of a held project from public main).

    removed: the fuzz targets whose proofs folder the cut removed (read_removed of the key REMOVED_KEY, which `oft
    release-tree` and a platform release write; _run gives the set in a cut tree alone, else it is empty).  Every file
    of such a fuzz target is judged, each of its lines, with its own fuzz target not exempt (exempts).  In a cut tree,
    the shacite form `<project>/<harness> lib/...` of a listed fuzz target is read as a path, also with no harness.yaml
    (targets).

    taken: the fuzz targets, "<project>/<harness>", whose folder a release took from the public repository: a held
    project's, each kept unit, whose model is not public, and each unit that a platform release leaves out
    (--exclude-unit), but the held entries and each unit whose proofs folder a platform release takes from the internal
    tree (--held-proofs-from-source) (read_taken; _run gives the set in a cut tree alone, else it is empty).  Their
    files are public main's copies, which this rule did not judge.  The rule judges no line of an
    unchanged proof file of a taken fuzz target.  A run with no base commit judges no line of a file of a taken fuzz
    target: a run with no --changed-only, such as a whole-tree lint, the release gate's, or a --changed run without
    --changed-only.  A run with a base commit, the commit that --changed-only names, judges a file of taken_base in
    part: a file of a taken fuzz target that the change adds or edits.  It does so also when the per-file rules read
    every file (no scope).  It judges only the lines that the change adds or alters.  The file's other lines are
    public main's copy.  For the lines that the rule judges, a path in the file's own proofs folder is not exempt, a
    path in another listed proofs folder stays exempt, and rule (i) does not apply (exempts).  An entry whose path is in
    a taken fuzz target is judged for its keys alone: it is no finding when its file is not held, when its line is
    gone, when its line now names only held paths, or when its line is a carried line that passes in a source of its
    file.  A judged path of another fuzz target's file that lies in the proofs folder of a taken fuzz target is not
    refused: the tree holds public main's older copy of that fuzz target, so a verdict against that copy says nothing
    true of the line, and the lint of this repository, where the path's file is present, judges the line.

    taken_base: {path: provenance_lines of the file at the commit that --changed-only names, or None} for each proof
    file of a taken fuzz target that differs from that commit (_run, _base_provenance), and empty in a run with no
    --changed-only.  The rule judges a line of such a file unless a line that scan_provenance_paths gives of the file
    at that commit has the same text and names the same paths (old_lines).  So a line that the change moves and does
    not change is not judged, and a line whose pin the change removes is, also when a pin on the next line hid only a
    part of its paths.  None is a file that the commit does not hold, such as one that the change adds: each of its
    lines is new.  None is also a file whose copy at the commit cannot be read: git cannot give its bytes or list the
    commit's tree, or the commit holds it as a symbolic link.  The rule then judges every line of the file: it fails
    closed.

    scope: the proof files that are read, the per-file rules' scope of a --changed-only run (_run), or None for every
    one (but a file of a taken fuzz target only when taken_base holds it).  deleted: the proof files that the change
    deletes or renames (deleted_proof_files).  edited: the proof files of the commit that --changed-only names in which
    the change edits a line that a verdict on another file can read (head_altered_proof_files), which _run gives only to
    a run with a scope whose change deletes none.  When a run with a scope has deleted or edited files, a line of a file
    that did not change can name a deleted file, or be carried from an edited one.  So the run reads every proof file,
    and says so on stderr.  When its sparse checkout leaves proof files out as well, no rule judges their lines, and it
    gives one finding that names the first deleted or edited file and asks for the whole checkout.  added: the proof
    files that the change adds and that held holds (_head_proof_changes), which _run gives only to a run with a scope
    whose change deletes none.  The line of an entry can pass in an added file.  So when added is not empty, the run
    judges every entry, as a run that reads every proof file does: it reads the file of each entry, but not every proof
    file.

    entries: the entries of tools/oft/lint-exceptions.yaml of rule provenance-path, as _run reads them, and
    base_entries: the ProvenanceBase of the base, the commit of the checkout that --pending-base names (_base_entries):
    the (path, line) of its entries, in their order, and that checkout; or None where the run has no base (a local lint,
    the tests job's whole-tree lint), in which case no entry is new.  The rule settles its entries
    itself, and EXCEPTION_RULES does not name its kind, so apply_exceptions ignores them, and the lint of
    the base, which does not know the kind, passes a pull request that adds the rule and its entries together.  An
    entry has exactly the keys path, rule, line and reason, each a non-empty text; another is a finding on
    EXCEPTIONS.  It clears each finding of a judged line (not a derive_y line, which no entry clears) of its file
    whose text is its `line`, and no line of another file.  It is a finding when its line is gone: its file is not
    held, or the run judges the file (it reads every proof file, the file is in scope, or added is not empty) and no
    line of its first HEADER_LINES lines is that text; when its line now names a file: every path the line names (read
    as the rule reads it) is held, which needs no read of the file; when the run judges the file and the rule refuses a
    line of it with that text in its own fuzz target, but that line passes in a source of the file by its paths, with
    no entry clearing anywhere down the chain (_carried with cleared_by_none); and when it is new against the base, in
    a tree that has tools/publish/.  An entry that the base does not list is not new when it stands for an entry of the
    base for the same file that the tree no longer holds (followed): each line of the file's first HEADER_LINES lines
    with the entry's text and no DERIVE_Y, judged or not, names the same paths, as scan_provenance_paths reads them, a
    pin on the next line included, as each such line of the base's copy of the file with the base entry's text, and
    there is at least one of each; and no later change outside those lines, one that removes the next line's pin, makes
    words `<p>/<h>` fuzz targets, or both, can make them name a path that the base's lines, after the same change, would
    not name (stands_for).  Where the lines stand does not matter.  The new entries take such base entries in their
    order in entries: each takes the first one, in the base's order, that names its paths and that no earlier one took,
    so a base entry stands for one new entry at most.  So a change that rewrites only the words of a listed line, and
    its entry with it, adds no entry, also when it drops a path that a pin on the next line hid, while a changed, added
    or dropped path, a path added or moved behind a pin on the next line or after a word `<p>/<h>` that is no fuzz
    target yet, or named through another such word, a line put behind a pin, a pin removed from the next line, or a
    second copy of the line that names other paths makes the entry new.  The
    base's copy of a file is read from git's objects at the HEAD of the checkout (_head_blobs), all such files in one
    call, and only for a new entry that may stand for a base entry; a copy that cannot be read, of the base or of the
    tree, matches nothing, and the entry stays new.  A new entry is no finding when its line is carried from a source
    line that the base already lists: _carried with cleared_in_base, which clears with each entry that the base and the
    tree both hold, finds a source down the chain whose entry lists the line.  An entry that only the tree holds gives
    no such leave, so two new files that name each other cannot give each other's new entries leave.  Each such finding
    says to remove the entry, but the one of a new entry says to fix the line.  No entry makes another entry unneeded,
    and no verdict reads the rule's verdict on another entry, so the rule judges each entry once.  The searches for the
    entries read from git only through settle, as those of the judged lines do.

    Each proof file is read as bytes once by the process that judges it (facts.read_bounded, as read_text bounds it), on
    up to jobs processes (forked_map), and the rule keeps the lines that it reads (provenance_lines, lines_of): the
    first HEADER_LINES + 1 lines, the last one for a pin on the next line, the lines of the leading comment block, and
    each line that holds DERIVE_Y, which can stand on any line.  Only a file with DERIVE_Y is decoded whole as UTF-8.
    _leading_block reads a file that opens with a comment as Latin-1, and lexes it up to its first code.  A source of a
    refused line is read from disk once for each process, and what _carried finds of its lines is kept for the run
    (memo), also in a run that does not read the source's own lines.  _carried reaches each file once, so the work for
    a refused line is the size of the files that hold it, never the number of chains of sources.  A left-out source is
    read from git once (settle).  The file of each entry that the run judges, and of each new entry that may stand for
    a base entry, is read once, from disk, or from git's objects at HEAD when a sparse checkout leaves it out (all such
    files in one call).  The findings come back in the
    order of the files, so they do not depend on jobs.  With jobs None (a run that --jobs does not name: _run), the
    rule chooses the number from the proof files that it reads, as check_held does: default_jobs() for PARALLEL_FILES
    files or more, else 1."""
    listed = taken | removed
    targets = _fuzz_targets(files) | listed
    proofs = [rel for rel in files if proof_rocq(rel)]
    out = []
    if deleted:
        changes, does = deleted, ("deletes or renames %d proof file(s)%s" if held is not INDEX_UNREADABLE else
                                  "touches %d proof file(s)%s, and git could not list its index to say which are gone")
        reach, there = "a line of a file that did not change can name one", "a line of one of them can name it"
    else:
        changes = edited
        does = "edits a line that provenance-path reads in %d proof file(s) that the --changed-only commit holds%s"
        reach, there = "a file that did not change can carry a line from one", "one of them can carry a line from it"
    if changes:
        if scope is not None:
            print("oft lint --changed-only: this change %s, and %s: provenance-path reads the provenance lines of "
                  "every proof file" % (does % (len(changes), " (%s first)" % changes[0]), reach), file=sys.stderr)
        left = sum(map(proof_rocq, unread))
        if left:
            out.append(Finding(PROVENANCE_RULE, changes[0], "this change %s, and this sparse checkout leaves %d proof "
                               "file(s) out: %s, and no rule judges their lines. Lint the whole checkout"
                               % (does % (len(changes), ""), left, there)))
    every = scope is None or bool(changes)   # the run reads every proof file: no scope, or a change above
    to_read = proofs if every else [rel for rel in proofs if rel in scope]
    if taken:   # a file of a taken fuzz target is read only when the change adds or edits it (taken_base)
        to_read = [rel for rel in to_read if layout.unit_of(rel) not in taken or rel in taken_base]
    jobs = jobs or (default_jobs() if len(to_read) >= PARALLEL_FILES else 1)
    sorted_held = () if held is INDEX_UNREADABLE else sorted(held)

    def is_held(path):
        return path in held or _holds_folder(sorted_held, path.rstrip("/") + "/")

    def cut_away(folder, own=None):
        """Whether, in a cut tree, the judged paths in the fuzz target whose proofs folder is folder (with its slash)
        are exempt: it is a listed fuzz target, and it is not own.  own: the fuzz target of a file that the rule judges
        inside a listed fuzz target (exempts), or None.  Always false in a tree with tools/publish/, where both lists
        are empty."""
        unit = layout.unit_of(folder)
        return unit != own and unit in listed

    def refusal(path, folder, own=None):
        """Why path is refused, or None.  An unreadable index always refuses.  Otherwise a held path or a path whose
        proofs-folder prefix is accepted by cut_away(folder, own) passes.  folder is in the file's layout, or ""."""
        if held is INDEX_UNREADABLE:
            return "which could not be checked: git could not list its index"
        if is_held(path) or cut_away(folder, own):
            return None
        return "which is neither a file nor a folder of git's index"

    def exempts(rel):
        """(refusal, cut_away, exempt) for the lines of rel and for the searches of its lines (_carried).  A file that
        the rule judges inside a listed fuzz target is a file of taken_base, or any file of a fuzz target of removed:
        the cut removed that proofs folder, so a change wrote each file that it holds now.  For such a file, its own
        fuzz target is not exempt (own), and rule (i) does not apply to its lines (exempt False).  For any other file:
        refusal, cut_away and True."""
        own = layout.unit_of(rel)
        if rel not in taken_base and own not in removed:
            return refusal, cut_away, True
        return functools.partial(refusal, own=own), functools.partial(cut_away, own=own), False

    def old_lines(rel):
        """The lines of rel that the rule does not judge, as (text, the paths that it names) pairs, since the base's
        copy of rel holds them: for a file of taken_base that the base holds, the pairs of the lines that
        scan_provenance_paths gives of that copy.  Else none: every line of rel is judged."""
        base = taken_base.get(rel)
        if base is None:
            return frozenset()
        return frozenset((line.text, tuple(line.named)) for line in scan_provenance_paths(base.lines, rel, targets))

    def lines_of(rel):
        """provenance_lines of rel on disk (provenance_lines_on_disk)."""
        return provenance_lines_on_disk(rel, tree.path(rel))

    def lines_cleared(numbered, rel, text, known=targets, next_pin=True):
        """[the named of each line of numbered, provenance_lines of rel, that an entry with text clears]: the lines of
        its first HEADER_LINES lines with that text and no DERIVE_Y, whether the rule judges them or not, as
        scan_provenance_paths reads them with the fuzz targets known, and the next line's pin read when next_pin, else
        each line alone, as if no line followed it: a pin on the line itself stays, since no change outside the line
        removes it.  [] for None, a copy that cannot be read, so that it matches nothing (followed)."""
        if numbered is None or DERIVE_Y in text:
            return []
        numbers = [number for number, line in numbered.lines.items() if number <= HEADER_LINES and line == text]
        if not next_pin:
            return [[n for same in scan_provenance_paths({number: text}, rel, known) for n in same.named]
                    for number in numbers]
        named = {same.number: same.named for same in scan_provenance_paths(numbered.lines, rel, known)}
        return [named.get(number, []) for number in numbers]

    def stands_for(rel, now, line, then, old):
        """Whether the new entry (rel, line) stands for the base entry (rel, old), now and then the tree's and the
        base's copies of rel (provenance_lines): each line with its text names the paths that each line with old names
        as the rule reads them, and no later change outside the lines can make a line with its text name a path that a
        line with old, after the same change, does not.  Such a change removes the pin on the next line, makes words
        `<p>/<h>` fuzz targets, or both.  A path needs at most that pin removed and the one word after a verb that it is
        named through in the fleet form (_provenance_path), and a line names the union of what its words name, so the
        reading with the next line's pin removed, and each word `<p>/<h>` after a verb on the head's lines alone made a
        fuzz target, with that pin read and removed, cover every such change; a word of the base's lines alone names
        more there only.  The words are read from the text, as _named keeps one naming of each path.  The head's lines
        are held within what each of the base's lines names."""
        def paths(copy, text, known=targets, next_pin=True):
            return [frozenset(p for _, p, _ in named) for named in lines_cleared(copy, rel, text, known, next_pin)]

        def within(known, next_pin):
            return frozenset().union(*paths(now, line, known, next_pin)) <= frozenset.intersection(
                *paths(then, old, known, next_pin))

        head, base = paths(now, line), paths(then, old)
        if not head or not base or len(set(head + base)) != 1:
            return False
        shaped = _TargetShaped()
        words = {word for word in (_strip_word(m.group(1)) for m in PROVENANCE_WORDS.finditer(line))
                 if word in shaped and not word.startswith("lib/") and word not in targets}
        return within(targets, False) and all(within(targets | {word}, next_pin) for word in sorted(words)
                                              for next_pin in (True, False))

    fetched = {}   # provenance_lines of each left-out file that fetch read from git's objects
    disk = {}   # provenance_lines_on_disk of each file that a search or the entries read, read once
    memo = {}   # what _carried finds of a file from its lines alone, kept for the run

    def fetch(paths):
        """Read the left-out files paths from git's objects at HEAD into fetched, in one call (_head_blobs, which gives
        no symbolic link here).  A file that git cannot give gets None."""
        blobs, _ = _head_blobs(tree.root, sorted(paths), links=False)
        fetched.update((rel, provenance_lines(rel, blobs.get(rel))) for rel in paths)

    def reader(wants):
        """The read of _carried: lines_of, but a left-out file (unread) gives its lines in fetched.  A left-out file
        that fetched does not have yet gives None, and its path is added to wants.  A file on disk is read once, and the
        lines go in disk: only the sources of a refused line and the files of the entries, never the file of each
        judge."""
        def read(rel):
            if rel in fetched:
                return fetched[rel]
            if rel in unread:
                wants.add(rel)
                return None
            if rel not in disk:
                disk[rel] = lines_of(rel)
            return disk[rel]
        return read

    exact = {}   # an ordered set: the (path, line) of each exact entry
    for e in entries:
        if set(e) != _PROVENANCE_KEYS or not all(isinstance(e[k], str) and e[k] for k in _PROVENANCE_KEYS):
            out.append(Finding(PROVENANCE_RULE, EXCEPTIONS, "an entry of rule %s for %s must have exactly the keys "
                               "path, rule, line and reason, each a non-empty text" % (PROVENANCE_RULE, e.get("path"))))
        else:
            exact[(e["path"], e["line"])] = None
    cleared = frozenset(exact)   # the (path, line) of every entry as it stands
    entry_texts = frozenset(line for _, line in exact)   # the line of every entry
    # {path: [line]}: for each proof file that held holds, the line of each entry of the base for it that the tree no
    # longer holds, in the base's order; a new entry of the file can stand for one of them (followed)
    gone = collections.defaultdict(list)
    if not cut and base_entries is not None:
        for path, old in base_entries.listed:
            if (path, old) not in exact and proof_rocq(path) and (held is INDEX_UNREADABLE or path in held):
                gone[path].append(old)
    fresh = [(path, line) for path, line in exact if path in gone and (path, line) not in base_entries.listed]

    def cleared_by_any(path, line):
        """Whether an entry clears the line of path: the search for a source line that an entry lists, which the
        finding of a judged line names (_carried)."""
        return (path, line) in cleared

    def cleared_in_base(path, line):
        """Whether an entry clears the line of path, and the base lists that entry too: the search that gives a new
        entry leave."""
        return (path, line) in cleared and (path, line) in base_entries.listed

    def cleared_by_none(path, line):
        """No clearance: the verdict on a judged line, and whether an entry is unneeded.  A file's verdict never depends
        on another file's entry."""
        return False

    def may_inherit(text):
        """Whether a finding of the line text can name a missing entry: an entry lists that text, and the line holds no
        DERIVE_Y (no entry clears such a line).  judge asks only for a line that no entry of its file clears."""
        return text in entry_texts and DERIVE_Y not in text

    def is_new(path, line):
        """Whether the entry (path, line) is new against the base, in a tree that has tools/publish/: the base does not
        list it, and it stands for no base entry that the tree no longer holds (followed)."""
        return (not cut and base_entries is not None and (path, line) not in base_entries.listed
                and (path, line) not in followed)

    def judge(rel):
        """(numbered, [(found, wants, inherits)]) of rel.  There is one (found, wants, inherits) for each line of rel
        that the rule refuses in rel's own fuzz target, that no entry of rel clears (an entry clears no derive_y line),
        and that _carried does not find carried by its paths (cleared_by_none).  For a file of taken_base, the rule
        judges only the lines that are not lines of the base's copy (old_lines).  For a file that the rule judges inside
        a listed fuzz target, its own fuzz target is not exempt, and rule (i) does not apply (exempts).  A line that an
        entry of rel clears runs no search: it is no finding whatever the search says.  found: its refusals, as (number,
        text, derive_y, word, path, why).  wants: the left-out files that _carried waits on (empty: the line is
        refused).  inherits: whether the line is carried from a source line that an entry lists (_carried with
        cleared_by_any), False when may_inherit says no, and None while the line waits (settle answers it then).  A
        search with entries reads a part of what the same search without them reads, so with no wait it waits on no
        file either.  numbered: provenance_lines of rel (lines_of) when a line waits, else None."""
        numbered = lines_of(rel)
        if numbered is None:
            return None, ()
        refuse, away, exempt = exempts(rel)
        old = old_lines(rel)
        refused = []
        for line in scan_provenance_paths(numbered.lines, rel, targets):
            if (line.text, tuple(line.named)) in old:
                continue   # a line of the base's copy of a file of a taken fuzz target: public main's, not judged
            found = []
            for word, path, folder in line.named:
                why = refuse(path, folder)
                if why is not None:
                    found.append((line.number, line.text, line.derive_y, word, path, why))
            if not found or (not line.derive_y and (rel, line.text) in cleared):
                continue
            if held is INDEX_UNREADABLE:
                refused.append((found, set(), False))
                continue
            wants = set()
            if _carried(line.text, rel, numbered, reader(wants), refuse, held, targets, cleared_by_none, memo, away,
                        exempt):
                continue
            inherits = (None if wants else may_inherit(line.text) and _carried(
                line.text, rel, numbered, reader(set()), refuse, held, targets, cleared_by_any, memo, away, exempt))
            refused.append((found, wants, inherits))
        if not refused:
            return None, ()
        return (numbered if any(wants for _, wants, _ in refused) else None), refused

    asks = []   # (line, its file, the file's lines_of, entries that clear, exempt, wants): a _carried that waits on git

    def ask(line, rel, numbered, clear, exempt, wants):
        """The index in asks of a _carried of line in rel, with the entries clear and exempt (exempts for a judged line,
        False for an entry), that waits on the left-out files wants (settle)."""
        asks.append((line, rel, numbered, clear, exempt, wants))
        return len(asks) - 1

    def settle():
        """[bool] for each of asks: whether its line is carried (_carried), with the left-out files read from git's
        objects at HEAD (fetch).  A round reads the files that the lines wait on in one call, and tries each waiting
        line again.  A line can then wait on a file one step further down its chain, so there are at most CARRIED_DEPTH
        rounds.  A file that git cannot give carries nothing."""
        answers = [None] * len(asks)
        want = set().union(*(wants for _, _, _, _, _, wants in asks))
        while want:
            fetch(want)
            want = set()
            for i, (line, rel, numbered, clear, exempt, _) in enumerate(asks):
                if answers[i] is None:
                    wants = set()
                    refuse, away, _ = exempts(rel)
                    if _carried(line, rel, numbered, reader(wants), refuse, held, targets, clear, memo, away, exempt):
                        answers[i] = True
                    elif wants:
                        want |= wants
                    else:
                        answers[i] = False
        return answers

    def search(line, rel, numbered, clear):
        """_carried of the line of an entry of rel (exempt False) with the entries clear, as a verdict: (its answer,
        None), or (None, the index in asks of it) when it waits on left-out files (settle)."""
        wants = set()
        refuse, away, _ = exempts(rel)
        if _carried(line, rel, numbered, reader(wants), refuse, held, targets, clear, memo, away, False):
            return True, None
        return (None, ask(line, rel, numbered, clear, False, wants)) if wants else (False, None)

    def answer(verdict):
        """The answer of a verdict, once settle has run."""
        now, waits = verdict
        return now if waits is None else answers[waits]

    judged = []   # (file, [(found, carried by its paths, inherits)]) of each file with a refused line, each a verdict
    for rel, (numbered, refused) in zip(to_read, forked_map(judge, to_read, jobs)):
        lines = []
        for found, wants, inherits in refused:
            text = found[0][1]
            if wants:
                exempt = exempts(rel)[2]
                passes = (None, ask(text, rel, numbered, cleared_by_none, exempt, wants))
                inherits = ((None, ask(text, rel, numbered, cleared_by_any, exempt, wants)) if may_inherit(text)
                            else (False, None))
            else:
                passes, inherits = (False, None), (inherits, None)
            lines.append((found, passes, inherits))
        if lines:
            judged.append((rel, lines))
    unneeded = "is carried from a source of its file, where the line passes. Remove the entry"
    # the files of the entries that the run judges, each read once: every entry's when the run reads every proof file
    # or the change adds one (an added file can be a source from which an entry's line passes), else those in scope;
    # and the file of each new entry that may stand for a base entry (fresh).  A left-out file is read from git's
    # objects at HEAD, all of them in one call
    judges = every or bool(added)
    entry_files = sorted({path for path, _ in exact if proof_rocq(path) and (judges or path in scope)
                          and layout.unit_of(path) not in taken and (held is INDEX_UNREADABLE or path in held)})
    fresh_files = sorted({path for path, _ in fresh})
    left = {path for path in entry_files + fresh_files if path in unread}
    if left:
        fetch(left)
    read = reader(set())
    entry_lines = {path: read(path) for path in entry_files}
    followed = set()   # the entries of fresh that each stand for a base entry of gone (is_new)
    if fresh:
        blobs, _ = _head_blobs(base_entries.root, fresh_files, links=False)
        now = {path: read(path) for path in fresh_files}
        then = {path: provenance_lines(path, blobs.get(path)) for path in fresh_files}
        stood_for = set()   # the base entries that an entry of fresh stands for
        for path, line in fresh:
            for old in gone[path]:
                if (path, old) not in stood_for and stands_for(path, now[path], line, then[path], old):
                    stood_for.add((path, old))
                    followed.add((path, line))
                    break
    judged_entries = []   # (path, line, about, why or None) of each judged entry
    # (path, line): (its line passes in a source by its paths, it has leave), each a verdict of search, for each entry
    # whose line the rule refuses in its file
    verdicts = {}
    for path, line in exact:
        if layout.unit_of(path) in taken:
            continue
        # the whole line: two entries of one file can share any first part of it, and a finding must name one entry
        about = "an entry of rule %s for %s (line %r)" % (PROVENANCE_RULE, path, line)
        why = None
        numbered = entry_lines.get(path)   # None: the run does not judge the file, or cannot read it
        if held is not INDEX_UNREADABLE and path not in held:
            why = "names a file that git's index does not hold: remove the entry"
        elif numbered is not None and line not in (t for n, t in numbered.lines.items() if n <= HEADER_LINES):
            why = "is gone: no line of the first %d lines of its file is this line. Remove the entry" % HEADER_LINES
        if why is None and held is not INDEX_UNREADABLE and proof_rocq(path):
            named = [p for read in scan_provenance_paths({1: line}, path, targets) if not read.derive_y
                     for _, p, _ in read.named]
            if named and all(is_held(p) for p in named):
                why = "now names only paths that the tree holds, each a file or a folder holding one. Remove the entry"
        if why is None and held is not INDEX_UNREADABLE and numbered is not None:
            scanned = scan_provenance_paths(numbered.lines, path, targets)
            refuse = exempts(path)[0]   # as judge refuses a line of the file
            if any(same.text == line and not same.derive_y and any(refuse(p, f) is not None for _, p, f in same.named)
                   for same in scanned):
                by_paths = search(line, path, numbered, cleared_by_none)
                leave = (search(line, path, numbered, cleared_in_base) if by_paths[0] is not True and is_new(path, line)
                         else (False, None))
                verdicts[(path, line)] = (by_paths, leave)
        judged_entries.append((path, line, about, why))
    answers = settle()
    for rel, refused in judged:
        for found, passes, inherits in refused:
            if answer(passes):
                continue   # carried from a left-out source, where it passes by its paths
            for number, text, derive_y, word, path, why in found:   # judge left out each line that an entry clears
                what = "this derive_y.py line" if derive_y else "this provenance line"
                msg = "%s names %s, read as %s, %s" % (what, word, path, why)
                if answer(inherits):
                    msg += (". It is carried from a source line that an entry lists. %s needs its own entry of rule %s "
                            "for the line %r" % (rel, PROVENANCE_RULE, text))
                out.append(Finding(PROVENANCE_RULE, "%s:%d" % (rel, number), msg))
    neither = ((False, None), (False, None))
    for path, line, about, why in judged_entries:
        by_paths, leave = verdicts.get((path, line), neither)
        if why is None and answer(by_paths):
            why = unneeded
        if why is None and is_new(path, line) and not answer(leave):
            why = ("is new against the base: this rule takes a new entry only for a line that is carried from a source "
                   "line that the base already lists, or for a line that keeps the paths of a base entry that the tree "
                   "no longer holds. Fix the line")
        if why is not None:
            out.append(Finding(PROVENANCE_RULE, EXCEPTIONS, "%s %s" % (about, why)))
    return out


# The form of a name in a project's private_harnesses: the harness half of HELD_ENTRY, the form of a held entry
# `<project>/<harness>` that every reader of the held entries takes (tools/publish/release_pins.py,
# dev/stream/bin/release_pins.py), each of which refuses the whole list for one entry outside it.  The schema's
# harness-name is wider.  The scanners look for the bare name in every published file (disclosure.held_forms), so a
# held name has HELD_NAME_MIN characters or more: a short name also matches text that does not name the harness.
HELD_NAME = re.compile(r"[a-z0-9][a-z0-9_-]*")
HELD_NAME_MIN = 8
HOLD_WHOLE = "Hold a harness that this list cannot name with its whole project instead (`release: private`)."
# The way out for a field that holds every fuzz target of its project that builds: the project publishes no binary
# then, so a person holds the whole project.
HOLD_PROJECT = "Hold the whole project with `release: private` instead."


def _fuzz_targets_that_build(proj):
    """The names of the fuzz targets of proj (a loaded facts.Project) that its private_harnesses may not all hold,
    sorted: each one with a published build (facts.Harness.builds).  The cut removes the held fuzz targets and then
    runs the rules of rules.py, and its refusal of "'assets' with every binary withheld" uses this same test."""
    return sorted(h.name for h in proj.harnesses.values() if h.builds())


def check_private_harnesses(tree):
    """schema: each project's `private_harnesses` names harnesses that every reader of the held entries can hold, and
    leaves its project a fuzz target that builds, unless the project is `release: private`.

    The field names the fuzz targets of its project that no public repository may hold while the rest of the project
    publishes, and `oft generate` writes them as `<project>/<harness>` lines to tools/publish/private-harnesses.txt.
    This rule refuses a field that is not a list.  It refuses each name of the list that is one of these five:

    1. A name outside HELD_NAME, or a name of fewer than HELD_NAME_MIN characters.
    2. A name that is a harness of another project (a folder with a harness.yaml, or an entry of that project's
       project.yaml).  The scanners match a held harness by its bare name, so they would also hold back the files of
       the other harness.
    3. A name that the bare form of the match rule (disclosure.held_match) finds, whole or in part, in the name of
       another harness of any project or in the name of any project, its own project included in both.  The scanners
       would also hold back the files of that name, and the cut stops on a kept file that names it ("nothing
       changed").  The bare form matches only where no letter, digit or `_` is next to the name, so `held_target`
       is found in `held_target-v2` and not in `held_target_v2`.
    4. A name whose Rocq module (`<project>.<harness>`, each part by names.ident) is also the module of a kept harness
       of its own project when case is ignored.  A kept harness is a harness of the project (a folder with a
       harness.yaml, or an entry of its project.yaml) that the field does not name.  names.ident writes each
       character outside [A-Za-z0-9_] as `_`, so zlib's held `url_fuzzer` has the module of a kept `URL_FUZZER`,
       `url-fuzzer`, `url.fuzzer` or `url+fuzzer`.  The cut looks for the module of each held fuzz target in every
       kept file (disclosure.needles) and ignores case, so it stops on the Statements.v of that kept harness
       ("nothing changed").  The match rule of 3 does not find these names: it is case-sensitive, and `-`, `.` and
       `+` are not `_` to it.
    5. A name that the cut or a scanner finds in what the release keeps (disclosure.held_name_stops): in the name, the
       entry form, the path or the rendered Rocq module of a fuzz target of any project that no field holds, or in the
       name or the path of any project.  The cut reads them with its own needles of the held entry (its module, case
       folded, and the entry by held_match), and both ossv-binscan --held read them in lower case.  So json keeping
       url-fuzzer (module json.url_fuzzer) or PARSE_CBOR_X, or zlib keeping an entry zlib.Url_Fuzzer, is refused when
       zlib holds url_fuzzer or parse_cbor_x: the cut or the gate would stop every publication on those files, and no
       exceptions row clears a held hit.  Rule 4 is a case of this one.  Rules 2 and 3 also cover the harnesses that a
       field holds.

    A name has at most one of these findings: the first that applies.  The rule also refuses a name given more than
    one time.  And it refuses a project that is not `release: private` and has a fuzz target that builds
    (_fuzz_targets_that_build) when its field holds every such fuzz target, whatever the field does with a fuzz
    target that does not build: the cut then keeps no published binary of the project, and rules.py refuses its
    'assets' ("'assets' with every binary withheld").  The cut holds a `release: private` project back whole, so such
    a project may hold every fuzz target in its field.  A name may come before its harness's files exist.  The
    message of the refusal of a field that holds every fuzz target that builds tells a person to hold the whole
    project (HOLD_PROJECT).  Each other message tells a person to hold such a harness with its whole project
    (HOLD_WHOLE).

    facts.load does not load a project.yaml that the schema refuses, so this rule reads the field of such a file from
    the file itself (_tree_yaml): the schema finding says what the shape breaks, and this one gives the way out.  Such
    a project has no loaded fuzz target, so the refusal of a field that holds every fuzz target that builds does not
    judge it.  The field given two times makes the file unreadable (yamlio refuses a repeated key), so then the schema
    finding alone speaks.

    disclosure is imported in this function and not at load: disclosure imports this module at load, so an import at
    load is a cycle."""
    from . import disclosure

    pdir = tree.path("projects")
    folders = sorted(n for n in os.listdir(pdir) if os.path.isdir(os.path.join(pdir, n))) \
        if os.path.isdir(pdir) else []
    data = {}
    for name in folders:
        if name in tree.projects:
            data[name] = tree.projects[name].data
            continue
        raw = _tree_yaml(tree.root, os.path.join("projects", name, "project.yaml"))
        if isinstance(raw, dict):
            data[name] = raw
    held = {name: d["private_harnesses"] for name, d in data.items() if "private_harnesses" in d}
    if not held:
        return []
    harnesses = {}   # project -> the name of each folder with a harness.yaml and of each entry of its project.yaml
    for name in folders:
        d = os.path.join(pdir, name)
        found = {h for h in os.listdir(d) if h != "bin" and os.path.isfile(os.path.join(d, h, "harness.yaml"))}
        entries = data.get(name, {}).get("harnesses")
        found |= {e["name"] for e in entries if isinstance(e, dict) and isinstance(e.get("name"), str)} \
            if isinstance(entries, list) else set()
        harnesses[name] = found
    # each name in which the scanners could find a held name, as (label, name): the name of each project, and the
    # name of each harness of it
    every_name = [("project %s" % p, p) for p in folders] + \
        [("harness %s/%s" % (p, x), x) for p in folders for x in sorted(harnesses[p])]
    # what the release keeps of each project and of each fuzz target that no field holds, as (label, text): the
    # project's name and path, and the fuzz target's name, entry, path and rendered Rocq module, which its files hold
    held_all = {(p, h) for p, f in held.items() if isinstance(f, list) for h in f if isinstance(h, str)}
    kept_texts = [("project %s" % p, t) for p in folders for t in (p, "projects/%s/" % p)] + \
        [("harness %s/%s" % (p, k), t) for p in folders for k in sorted(harnesses[p]) if (p, k) not in held_all
         for t in (k, "%s/%s" % (p, k), "projects/%s/%s/" % (p, k), names.rocq_harness(tree.namespace, p, k))]
    out = []
    for name, field in sorted(held.items()):
        where = os.path.join("projects", name, "project.yaml")
        if not isinstance(field, list):
            out.append(Finding("schema", where, "private_harnesses is %.50r, not a list of harness names. %s"
                               % (field, HOLD_WHOLE)))
            continue
        listed = []
        for h in field:   # each name one time, in its order: a repeat has a finding of its own (below)
            if not (isinstance(h, str) and h in listed):
                listed.append(h)
        # the Rocq module name (names.ident) in lower case of each harness of the project that the field does not name
        kept = {k: names.ident(k).lower() for k in harnesses[name] if k not in listed}
        for h in listed:
            if not isinstance(h, str) or not HELD_NAME.fullmatch(h):
                why = "which is not of the form %s that every reader of the held entries takes" % HELD_NAME.pattern
            elif len(h) < HELD_NAME_MIN:
                why = ("which has fewer than %d characters: the scanners look for the bare name in every published "
                       "file, and a short name also matches text that does not name the harness" % HELD_NAME_MIN)
            else:
                others = sorted(p for p, hs in harnesses.items() if p != name and h in hs)
                if others:
                    why = ("which is also a harness of %s: the scanners match a held harness by its bare name, so "
                           "they would also hold back the files of that harness" % ", ".join(others))
                else:
                    entry = "%s/%s" % (name, h)
                    # the other two forms of entry match only where its bare name matches too: this is the bare form
                    inside = sorted(label for label, text in every_name
                                    if label != "harness " + entry and disclosure.held_match(text, [entry]))
                    if inside:
                        why = ("which the scanners also find in the name of %s: they match the bare name of a held "
                               "harness wherever no letter, digit or `_` is next to it, so they would also hold back "
                               "the files of that name" % ", ".join(inside))
                    else:
                        module = names.ident(h).lower()
                        twins = sorted("harness %s/%s" % (name, k) for k, ident in kept.items() if ident == module)
                        if twins:
                            why = ("whose Rocq module %s.%s is also the module of %s when case is ignored: the cut "
                                   "looks for the module of each held harness in every kept file and ignores case, so "
                                   "it would stop on the files of that kept harness"
                                   % (names.ident(name), names.ident(h), ", ".join(twins)))
                        else:
                            stops = disclosure.held_name_stops(entry, kept_texts)
                            if not stops:
                                continue
                            why = ("which the cut or the scanners find in the name, the path or the Rocq module of %s: "
                                   "the cut looks for the held entry and its module in every kept file, and the "
                                   "scanners look for the held entry in lower case, so each would stop every "
                                   "publication on the files of that name" % ", ".join(stops))
            out.append(Finding("schema", where, "private_harnesses names %.50r, %s. %s" % (h, why, HOLD_WHOLE)))
        for h in sorted({h for h in field if isinstance(h, str) and field.count(h) > 1}):
            out.append(Finding("schema", where, "private_harnesses names %r more than one time: name each held "
                               "harness one time. %s" % (h, HOLD_WHOLE)))
        proj = tree.projects.get(name)
        built = _fuzz_targets_that_build(proj) if proj and proj.data.get("release") != "private" else []
        if built and all(h in listed for h in built):
            out.append(Finding("schema", where, "private_harnesses holds every fuzz target of %s that publishes a "
                               "build (%s), so the cut would keep no published binary of %s and would stop (\"'assets' "
                               "with every binary withheld\"). %s" % (name, ", ".join(built), name, HOLD_PROJECT)))
    return out


# The directory that only the internal tree has: the cut removes it whole (release_tree.INTERNAL).
PUBLISH_DIR = "tools/publish"
NO_PORT = ("is %s, which only the cut writes: it stands for the port's internal copy of a project with a held fuzz "
           "target. This tree has %s/, so it is not a cut. Name the repository of the port: %s or %s"
           % (schema.NO_PORT_REPOSITORY, PUBLISH_DIR, schema.OSS_VERIFY_REPOSITORY, schema.INTERNAL_PORT_REPOSITORY))


def check_port_none(tree):
    """schema: in a tree that has tools/publish/ (the internal tree), no project.yaml's build.oss_verify.repository
    and no build record's port.repository is `none` (schema.NO_PORT_REPOSITORY).  The cut writes `none` in place of
    the port's internal copy for a project with a held fuzz target, so a tree without tools/publish/ (a release)
    takes it.  In the internal tree these fields name the repository that holds the port.  This rule is in lint, not
    in rules.py, because rules.check also runs inside `oft check`'s views."""
    if not os.path.isdir(tree.path(PUBLISH_DIR)):
        return []
    out = []
    for name, proj in sorted(tree.projects.items()):
        if (facts.port(proj) or {}).get("repository") == schema.NO_PORT_REPOSITORY:
            out.append(Finding("schema", "projects/%s/project.yaml" % name, "build.oss_verify.repository " + NO_PORT))
    for _unit, rel in sorted(tree.records_at.items()):
        r = _read_record(tree, rel)
        if r is not None and _mapping(r.get("port")).get("repository") == schema.NO_PORT_REPOSITORY:
            out.append(Finding("schema", rel, "port.repository " + NO_PORT))
    return out


# The rule `held`: what it says of a file a change touches that names what the release holds back, after the label the
# cut's search gives (`oft release-tree` prints "error: <path> names <label>"), and of one it cannot read
HELD_NAMED = "names %s: the release keeps this file, so oft release-tree stops on it"
HELD_LEFT_OUT = ("this sparse checkout leaves this file out, and git cannot give its bytes here, so the rule held "
                 "cannot read it: check it out, or lint the whole tree")


def _proofs_at(root, commit, folder):
    """The names of the statement folders of the proofs folder `folder` that held a proof at commit (a folder named as a
    statement, directly under it, but lib/ and provenance/, with a proof.yaml and a Proof.v and no Refutation.v; a
    library's or a build record's file of that name is none, and a refutation may keep a stale Proof.v beside its
    Refutation.v), by git's tree there (no file is read), or None when git cannot say.  A proof with a stale
    Refutation.v is counted as none, so the rule then reads its proofs folder once more, which can only add a read."""
    try:
        listed = subprocess.run(["git", "-C", root, "ls-tree", "-r", "-z", "--name-only", commit, "--", folder + "/"],
                                capture_output=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    names = collections.defaultdict(set)
    for rel in listed.decode("utf-8", "surrogateescape").split("\0"):
        parts = rel[len(folder) + 1:].split("/") if rel.startswith(folder + "/") else []
        if len(parts) == 2 and parts[0] not in ("lib", "provenance") and _STATEMENT_NAME.fullmatch(parts[0]):
            names[parts[0]].add(parts[1])
    return {s for s, files in names.items() if {"proof.yaml", "Proof.v"} <= files and "Refutation.v" not in files}


# a statement's name, as the facts' schema allows it: the name of a statement folder of a proofs folder
_STATEMENT_NAME = re.compile(schema.SCALARS["statement-name"])


def _kept_again(root, tree, kept, hold, rels, compare):
    """(statement folders, proofs folders) whose files the release keeps and may not have kept before the change
    rels: of the statement folders the release keeps (kept, their paths), each that a path of rels is in (a
    refutation that became a proof keeps the folder's other files); and the proofs folder of each fuzz target that rels
    touch (layout.unit_of) of which the release keeps a statement folder but kept no proof at compare, the commit
    --changed-only compares with (no statement folder with a proof there that the hold does not hold back, by git's
    tree: _proofs_at), or, where git cannot say, of which every kept statement folder holds a path of rels.  The cut
    keeps a proofs folder, its proof library and build record with it, only beside a proof it keeps."""
    statements, proofs = set(), set()
    kept = [k.replace(os.sep, "/") for k in kept]
    for unit in sorted({layout.unit_of(rel) for rel in rels} - {None}):
        p, h = unit.split("/")
        d = layout.proofs_dir(p, h, tree.unit_layout(unit)).replace(os.sep, "/")
        mine = [k for k in kept if k.startswith(d + "/")]
        if not mine:
            continue
        statements.update(k for k in mine if any(rel == k or rel.startswith(k + "/") for rel in rels))
        before = _proofs_at(root, compare, d) if compare else None
        if before is None:
            again = all(any(rel.startswith(k + "/") for rel in rels) for k in mine)
        else:
            again = all("%s/%s/%s" % (p, h, s) in hold.ids for s in before)
        if again:
            proofs.add(d)
    return statements, proofs


def newly_kept(root, tree, cut, hold, rels, unread, compare):
    """[path]: the files the release keeps that the change rels may have made it keep, beside rels: each file of each
    folder _kept_again gives, on disk or left out of a sparse checkout (unread), but one under a path the cut
    removes."""
    removed = [r.rstrip("/") for r in cut.removed]
    statements, proofs = _kept_again(root, tree, cut.kept, hold, rels, compare)
    found = set()
    for folder in sorted(statements | proofs):
        for dirpath, _, files in os.walk(os.path.join(root, folder)):
            rd = os.path.relpath(dirpath, root).replace(os.sep, "/")
            found.update(rd + "/" + f for f in files)
        found.update(rel for rel in unread if rel.startswith(folder + "/")
                     and not any(rel.startswith(r + "/") for r in removed))
    return sorted(found - set(rels))


# The mode with which git's index and trees hold a symbolic link, as `git ls-files -s` and `git ls-tree` write it.
LINK_MODE = b"120000"


def _tree_blobs(root, rev, rels):
    """{path: (mode, blob id)} of each of rels that the tree of commit rev holds as a blob, a file or a symbolic link
    (LINK_MODE), or None when git cannot list that tree, or when rev begins with `-`, which git would read as an option.
    The modes and the blob ids are as git writes them, as bytes."""
    if rev.startswith("-"):
        return None
    try:
        listed = subprocess.run(["git", "-C", root, "-c", "core.quotePath=false", "ls-tree", "-r", "-z", rev],
                                check=True, capture_output=True, env=dict(os.environ, GIT_NO_LAZY_FETCH="1")).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    wanted, blobs = set(rels), {}
    for rec in listed.split(b"\0"):
        meta, _, path = rec.partition(b"\t")
        rel = path.decode("utf-8", "surrogateescape")
        fields = meta.split(b" ")
        if rel in wanted and len(fields) == 3 and fields[1] == b"blob":
            blobs[rel] = (fields[0], fields[2])
    return blobs


def _blob_bytes(root, ids):
    """{id: bytes} of each of ids (blob ids, hex, as bytes) that git can give in the checkout root.  One `git cat-file
    --batch` reads them, with no lazy fetch (GIT_NO_LAZY_FETCH).  The blobs that a partial clone lacks are then fetched
    from origin in one request, as pr.yml's lint job fetches the left-out files it checks out
    (.github/scripts/pr/lint-left-out.sh), and read in one more; no blob is fetched one at a time."""
    quiet = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    git = ["git", "-C", root, "-c", "core.quotePath=false"]

    def read(ids):
        """{oid: bytes} of each of ids that git has here."""
        try:
            data = subprocess.run(git + ["cat-file", "--batch"], input=b"".join(o + b"\n" for o in ids),
                                  check=True, capture_output=True, env=quiet).stdout
        except (OSError, subprocess.CalledProcessError):
            return {}
        got, at = {}, 0
        while at < len(data):
            end = data.index(b"\n", at)
            head = data[at:end].split(b" ")
            at = end + 1
            if len(head) == 3:
                size = int(head[2])
                got[head[0]] = data[at:at + size]
                at += size + 1
        return got
    ids = sorted(set(ids))
    got = read(ids) if ids else {}
    absent = [o for o in ids if o not in got]
    if absent:
        subprocess.run(git + ["-c", "fetch.negotiationAlgorithm=noop", "fetch", "--no-tags", "--no-write-fetch-head",
                              "--recurse-submodules=no", "--filter=blob:none", "--stdin", "origin"],
                       input=b"".join(o + b"\n" for o in absent), capture_output=True)
        got.update(read(absent))
    return got


def _head_blobs(root, rels, links=True, rev="HEAD"):
    """({path: bytes}, [path]): the bytes at commit rev (HEAD by default) of each of rels, read from git's objects
    (_blob_bytes), and the paths whose bytes git cannot give: at HEAD, tracked files that this checkout leaves out, and
    at the commit that --changed-only names, the files of taken fuzz targets (_base_provenance).  With links False, a
    path that rev holds as a symbolic link (LINK_MODE) is one of the second, and its blob, the path that the link
    points to, is not read: check_provenance_paths reads no symbolic link, on disk or in git.  The rule held reads each
    path that HEAD holds (links True)."""
    wanted = set(rels)
    listed = _tree_blobs(root, rev, wanted)
    if listed is None:
        return {}, sorted(wanted)
    oids = {rel: oid for rel, (mode, oid) in listed.items() if links or mode != LINK_MODE}
    got = _blob_bytes(root, oids.values())
    blobs = {rel: got[oid] for rel, oid in oids.items() if oid in got}
    return blobs, sorted(wanted - set(blobs))


def release_search(root, tree, hold, files=None):
    """(needles, plan) of the release cut of the tree at root, whose facts lint has loaded and checked (tree), and
    whose hold is hold (facts.hold of tree): the cut's own needles (disclosure.needles) and its own Plan
    (release_tree.plan, which loads the facts a second time, as `oft release-tree` does, without the two checks that
    decide neither which files the release keeps nor what it reads in them).  files: the tree's files as walk lists
    them, which the plan reads for the files of the Buck2 build and of INTERNAL_PATTERNS, None to have it list them.
    facts.BoundedFileError when a holding finding's evidence cannot be read within its cap, as disclosure.needles
    raises it.  disclosure and release_tree are imported here and not at load: each imports this module at load, so an
    import at load is a cycle."""
    from . import disclosure, release_tree
    needles = disclosure.needles(tree, hold)
    return needles, release_tree.plan(tree, hold, whole=False, needles=needles, listed=files)


def _cut_search(root, tree, hold, files=None):
    """(needles, plan, findings) for the search of the rule held over the tree at root (release_search, with files):
    findings is [] when the search can run, and else the findings that say why it cannot -- a holding finding's
    evidence that cannot be read within its cap, or a stop of the cut before its search (release_tree.Plan.stop), in
    the cut's words -- with needles and plan None."""
    try:
        needles, cut = release_search(root, tree, hold, files)
    except facts.BoundedFileError as e:
        return None, None, [Finding("held", root, "a holding finding's evidence cannot be read within its cap, so "
                                                  "what the release may not keep is not known: %s" % e)]
    if cut.stop is not None:
        return None, None, [Finding("held", root, "oft release-tree stops on this tree (%s), so which files the "
                                                  "release keeps is not known" % e) for e in cut.stop[0]]
    return needles, cut, []


def _cut_texts(cut, rendered=True):
    """{path: text} that the cut's search reads in place of a file on disk (release_tree.run): the render of the
    release's facts (cut.public), but each internal path, when rendered, and then each file the cut writes
    (cut.writes) over it."""
    from . import generate
    if not rendered:
        return dict(cut.writes)
    texts = {rel: text for rel, text in generate.render_all(cut.public).items() if not paths.is_internal(rel)}
    texts.update(cut.writes)
    return texts


def check_held(root, tree, changed, unread=frozenset(), since=None, scope=None, compare=None, jobs=None, files=None):
    """held: no file that a change touches (changed, the paths --changed lists) names what the release holds back, where
    the release keeps it, nor a file the change makes the release keep, nor a file the cut writes but a build file.  The
    search of `oft release-tree`, with the cut's own needles and plan (release_search), over those files
    (disclosure.search_files), each file read as the cut reads it -- a file the cut writes as the text it writes (a
    project.yaml without its private_harnesses, AGENTS.md, .github/workflows/pr.yml and the build files of
    release_tree.MARKED_BUILD_FILES (each BUCK, PACKAGE, BUCK_TREE and .bzl file outside projects/<p>/) without their
    marked blocks, the build records, lint-exceptions.yaml and the tables it rewrites,
    tools/oft/templates/cluster-checks.tsv from the corpus check table), a
    generated file as rendered from the release's facts (render_all), any other on disk -- and none that the cut removes
    or a path that is no file.  So a change that would stop the cut ("nothing changed") fails its own pull request,
    where before the cut was the first to read it: a comment that named a held fuzz target in a workflow the release
    keeps stopped the cut of a platform release, after the merge of the pull request that added it.  A finding names
    the file and what it names, in the cut's words (HELD_NAMED).

    It reads nothing in a tree without tools/publish/ (the public repository, or a release), which no cut cuts, nor in
    one whose facts have an error, which the cut refuses and the schema rule fails, nor in one with no release.yaml,
    which the cut cannot cut: facts.load names that file missing, but lint --skeleton clears the facts' errors of a tree
    with no project and no release.yaml (_run).  The needles and the plan are the cut's, so they read what the cut reads
    for them: the facts, the holding findings, and the files the cut rewrites or cuts (the build records' copies of the
    port, the tables, AGENTS.md, .github/workflows/pr.yml, the build files, .gitignore, lint-exceptions.yaml).  It reads
    the files the change touches, of those the per-file rules read (scope, as _run gives it: those that differ from
    since under --changed-only, else every one).  A file that the change does not touch can stop the cut when the
    change makes the release keep it: the rest of a statement folder the change touches, and the proofs folder of a
    fuzz target whose first kept proof it brings (newly_kept, by git's tree at compare, the commit --changed-only
    compares with); the rule reads those too.  A file the cut writes can take its text from a file the release does not
    keep (the corpus check table, dev/stream/data/corpus-checks.tsv), so the rule reads each, whatever the change
    touches: there are few (10 on the real tree, 2026-11-24).  But a build file the cut writes it reads only where the
    change touches it: the cut writes one for each build file with a marked block, which is many.

    Left to the cut: a changed hold can make text in a kept, untouched file name what is held. A new hold or a row
    removed from tools/publish/public-before-hold.tsv can do this. Adding a fuzz target to a project held whole, or a
    line to tools/publish/private-harnesses.txt, changes disclosure.needles. The change's own labelled run finds such
    text through its G7 cut. `oft release-tree` also finds it at the release cut, in an untouched build file too.

    The stops of the cut before its search that the rule reports, in the cut's words, and then reads no file: a stray
    file of a proofs folder, a symbolic link where the cut removes, a file it cannot edit line by line, a table,
    AGENTS.md, .github/workflows/pr.yml, a build file or .gitignore it cannot write, a marker
    line in a file under .github/ other than pr.yml or in a file of the build that holds no marked block (a .buckconfig,
    a .buckroot, another file under buck2/ or workflow_steps/), a kept build file or .buckconfig that names a path that
    the cut removes for what only this repository has or a path under the facts' folders (release_tree.build_file_names,
    FACT_FOLDERS) (release_tree.Plan.stop), and a holding finding's evidence it cannot read within its cap; on each,
    which files the release keeps, or what it looks for, is not known.  Each of those is about a file's text and not
    about the hold.  It does not repeat the cut's two other stops (release_tree.plan, whole=False): a file git tracks at
    an ignored path (tracked_ignored, which lists the whole tree through git) and the rules over the facts as the
    release has them (rules.check of the cut's facts, the schema rules a second time).  Neither decides which files the
    release keeps nor what text it reads in them, so the search runs as the cut's would; lint's own rules check the
    tree's facts, and `oft release-tree` still runs both at the release.  A file it reads that a sparse checkout leaves
    out (unread, left_out: a proof library, in pr.yml's lint checkout of a pull request) is read from git's objects
    (_head_blobs), but a touched one that differs from since, which is lint's paths finding and which the lint job
    checks out; one whose bytes git cannot give is this rule's finding (HELD_LEFT_OUT).  The render runs only when the
    change touches a generated file (some 3.5 s on the real tree).
    jobs: the processes that read the files (forked_map; default: as the per-file rules choose).  files: the tree's
    files as walk lists them, which _run has listed, for the cut's plan (release_search).  No exception clears a
    finding of this rule: the cut reads none."""
    from . import disclosure, release_tree
    if not os.path.isdir(tree.path(PUBLISH_DIR)) or tree.errors or not os.path.isfile(tree.path("release.yaml")):
        return []
    rels = [rel for rel in sorted(set(changed)) if scope is None or rel in scope]
    if not rels:
        return []
    hold = facts.hold(tree)
    out = []
    left = [rel for rel in rels if rel in unread and (since is None or rel not in since)]
    needles, cut, stopped = _cut_search(root, tree, hold, files)
    if stopped:
        return stopped
    again = newly_kept(root, tree, cut, hold, rels, unread, compare)
    # every file the cut writes, too: its text can come from a file the change touches that the release does not keep
    # (tools/oft/templates/cluster-checks.tsv from dev/stream/data/corpus-checks.tsv, cut_pack_data), and there are few;
    # but a build file only where the change touches it, as its text comes from that file alone
    read = rels + again + [rel for rel in sorted(cut.writes)
                           if rel not in rels and rel not in again and not release_tree.is_build_file(rel)]
    # a generated file is read as the cut reads it, rendered from the release's facts (render_all), so the render runs
    # only when the change touches one
    texts = _cut_texts(cut, rendered=any(paths.is_gen(rel) for rel in rels + again))
    # a file the change touches or makes the release keep that this checkout leaves out is read from git's objects
    # (_head_blobs), when the search reads it from disk (no text in its place, not where the cut removes, not ignored
    # or generated: disclosure.reads_blob), but one that differs from since, which lint's rule paths names and the lint
    # job checks out.  The cut skips each entry of release_tree.INTERNAL that is on disk; one this checkout leaves out
    # is not on disk, and the cut removes it all the same, so it is skipped here too.
    skip = {s.rstrip("/") for s in cut.skip} | {f.rstrip("/") for f in release_tree.INTERNAL}
    want = sorted(rel for rel in set(left) | {rel for rel in again if rel in unread}
                  if rel not in texts and disclosure.reads_blob(rel, skip))
    blobs, missing = _head_blobs(root, want) if want else ({}, [])
    out += [Finding("held", rel, HELD_LEFT_OUT) for rel in missing]
    check_rss()   # before the workers fork: each starts with what this process holds
    named = disclosure.search_files(root, needles, read, skip, texts,
                                    jobs or (default_jobs() if len(read) >= PARALLEL_FILES else 1), blobs)
    return out + [Finding("held", rel, HELD_NAMED % label) for rel, label in named]


def check_build_files(tree, files):
    """build-files: in a run with no change list, in a tree that has tools/publish/ (the internal tree, which `oft
    release-tree` cuts), no file of the Buck2 build that the release keeps whatever the hold fails a guard of the cut's
    text (release_tree.kept_build_file_stops, by the cut's own function, build_file_guards): a marked block the cut
    cannot take out, a name of an internal path or of a path under the facts' folders, a marker line in a file that
    holds no marked block.  Each lint run of a change meets them through the cut's plan
    (check_held), but with the base's tools (.github/scripts/pr/lint.sh), which do not know an entry that the change
    adds to the internal class; pr.yml's whole_tree_lint runs the head's tools on the whole tree in every merge group,
    so there the change that makes a path internal meets each kept build file that names it, before it merges.  A
    finding names the file and, in the cut's words, what fails there.  files: the tree's files as walk lists them.  No
    exception clears a finding of this rule: the cut reads none."""
    from . import release_tree
    if not os.path.isdir(tree.path(PUBLISH_DIR)) or tree.errors:
        return []
    return [Finding("build-files", rel, what) for rel, what in release_tree.kept_build_file_stops(tree, files)]


def _text(root, rel, errors="replace"):
    """The text of the file at rel, a relative path inside the tree at root, or None: None where a symbolic link is on
    any part of the path, on a folder before the file as on the file itself, or where the file is not a regular file
    of at most its cap (facts.read_tree_file, the reader of facts.load too), so that what is read is a file of the tree
    and never one a link leads out of it.  Its bytes are decoded as UTF-8 with errors ("strict" raises
    UnicodeDecodeError)."""
    try:
        return facts.read_tree_file(root, rel).decode("utf-8", errors)
    except facts.BoundedFileError:
        return None


def _tree_yaml(root, rel):
    """The YAML of the file at rel, a relative path inside the tree at root, as _text reads it with its bytes UTF-8, or
    None where _text reads nothing, the bytes are not UTF-8 or the YAML does not load.  Where the bytes are not UTF-8
    or the YAML does not load, the schema rule says why (facts.load names the file).  Where _text reads nothing (a
    symbolic link on the path, a file that is not regular or one over its cap), check_paths reports it."""
    try:
        text = _text(root, rel, "strict")
        return None if text is None else yamlio.load(text, rel)
    except (UnicodeDecodeError, yamlio.YamlError):
        return None


def _lps_paths(tree):
    """The pathspecs of the model's files: model.pathspecs of toolchain/lps-core.paths (_text); none where _text reads
    nothing."""
    return model.pathspecs(_text(tree.root, LPS_PATHS) or "")


def check_model(tree, public):
    """model (with --release): each model a checker image is built from is the one the tree names, with its files.
    release.yaml's: the cut of the model at semantics.commit (the files toolchain/lps-core.paths lists, or without it
    package/), as public reads it, hashes to the LPS_TREE_SHA256 toolchain/checker.Dockerfile pins, and model.yaml
    requires that hash of the commit.  Each model a project.yaml or a harness.yaml names (model.named_models: any
    project's or harness's, in an uncut tree and in a release, which keeps the blocks of each file it publishes while
    their model commit is public (OSSV-798); on a pull request lps_pin holds them): its commit is the `commit` of a line
    of model.yaml, since a project or a harness may name only a model that code-owned file carries, and the cut of the
    commit with that line's cut (model.required_cut, which reads a `cut:` file with _text) hashes to the line's sha256,
    which images.yml's build of its checker pins.  Such a finding names the file that names the model; public reads each
    model once, however many files name it.  A file the resolver refuses, and each harness.yaml of a project whose
    project.yaml it refuses, is left out: the schema rule (facts.load records the refusal) or model-field says why, and
    fails the lint."""
    out = _release_model(tree, public)
    answers = {}   # (repository, commit) -> what public answers for it, or the ModelError it raised
    for where, m in model.named_models(tree, skip_refused=True):
        url, commit = m.semantics["repository"], m.commit
        if (url, commit) not in answers:
            try:
                line, specs, want = public.required_cut(url, commit, tree.root,
                                                        read=functools.partial(_text, tree.root))
                got = public.cut_sha256(url, commit, specs) if line and line["commit"] == commit else None
                answers[url, commit] = line, want, got
            except model.ModelError as e:
                answers[url, commit] = e
        if isinstance(answers[url, commit], model.ModelError):
            out.append(Finding("model", where, "could not read the model: %s" % answers[url, commit]))
            continue
        line, want, got = answers[url, commit]
        if not line or line["commit"] != commit:
            out.append(Finding("model", where, "semantics.commit %s is the commit of no line of tools/oft/model.yaml: "
                               "a project or a harness may name only a model that code-owned file carries, so add "
                               "the commit's line there (its cut, its tree and the sha256 of its cut) in a change its "
                               "code owners review" % commit))
        elif got != want:
            out.append(Finding("model", where, "the %s cut of semantics.commit %s hashes to %s, and the line of "
                               "tools/oft/model.yaml for that commit requires %s: the checker built for it pins that "
                               "hash, so these are not the files of the model the line holds"
                               % (model.cut_name(line), commit, got, want)))
    return out


def _release_model(tree, public):
    """check_model's half for release.yaml's model: the one hash toolchain/checker.Dockerfile pins (_text; model.pin,
    as rule release takes it; model.pins tells a Dockerfile with no pin from one with two), and the cut
    toolchain/lps-core.paths lists (_lps_paths)."""
    sem = (tree.release or {}).get("semantics")
    if not sem:
        return []
    text = _text(tree.root, DOCKERFILE) or ""
    pin = model.pin(text)
    if pin is None or not SHA256.fullmatch(pin):
        return [Finding("model", DOCKERFILE, "no ARG LPS_TREE_SHA256=<sha256>: the checker image pins the hash of the "
                        "model's files" if not model.pins(text) else "ARG LPS_TREE_SHA256 is not one sha256: the "
                        "checker image pins one hash of the model's files")]
    specs = _lps_paths(tree) or None
    try:
        got = public.cut_sha256(sem["repository"], sem["commit"], specs)
        want, line = public.required_tree(sem["repository"], sem["commit"])
    except model.ModelError as e:
        return [Finding("model", "release.yaml", "could not read the model: %s" % e)]
    if got == pin == want:
        return []
    return [Finding("model", DOCKERFILE, "LPS_TREE_SHA256 is %s, the %s cut of semantics.commit %s hashes to %s, and "
                    "tools/oft/model.yaml requires %s (the %s cut) of that commit: the three are one hash"
                    % (pin, LPS_PATHS if specs else model.PACKAGE, sem["commit"], got, want, line))]


def check_pins(tree, public):
    """pins (with --release): each commit the release pins in another repository is on a branch or tag of that
    repository, as public reads it: release.yaml's semantics.commit, and each model commit a project.yaml or a
    harness.yaml names (model.named_models, as check_model reads them), in the model's, and the static-asan
    commits of the build records (static_asan_commits) in theorem-labs/static-asan.  Each finding names a file that
    pins the commit; public reads each commit once, however many files pin it."""
    out, read = [], {}   # read: (repository, commit) -> what public answers for it, or the ModelError it raised

    def on_a_ref(url, commit, where, what):
        if (url, commit) not in read:
            try:
                read[url, commit] = bool(public.containing(url, commit))
            except model.ModelError as e:
                read[url, commit] = e
        if isinstance(read[url, commit], model.ModelError):
            out.append(Finding("pins", where, "could not read %s" % read[url, commit]))
        elif not read[url, commit]:
            out.append(Finding("pins", where, "%s is on no branch or tag of %s" % (what, url)))

    sem = (tree.release or {}).get("semantics")
    if sem:
        on_a_ref(sem["repository"], sem["commit"], "release.yaml", "semantics.commit %s" % sem["commit"])
    for where, m in model.named_models(tree, skip_refused=True):
        on_a_ref(m.semantics["repository"], m.commit, where, "semantics.commit %s" % m.commit)
    for what, named in zip(("toolchain.static_asan.commit", "fallback.static_asan.public_commit"),
                           static_asan_commits(tree)):
        for c, wheres in sorted(named.items()):
            on_a_ref(STATIC_ASAN, c, wheres[0], "%s %s, which %d build record(s) name," % (what, c, len(wheres)))
    return out


def check_free_text(tree, projects=None):
    """free-text: a free-text field the rendering has no place for would still be
    published, as YAML; refuse it.  projects: the projects judged (None: every
    one)."""
    out = []
    pb = facts.PHRASEBOOK
    for proj in _projects_of(tree, projects):
        d = proj.data
        t = (d.get("reason_args") or {}).get("text")
        if t is not None and d["status"] != "available":
            shape = pb["projects"][d["status"]]["reasons"].get(d.get("reason"), "")
            if "{text}" not in shape:
                out.append(Finding("free-text", proj.dir, "reason_args.text is not used by the sentence for %s/%s"
                                   % (d["status"], d.get("reason"))))
        for e in proj.entries():
            t = (e.get("reason_args") or {}).get("text")
            if t is not None and "{text}" not in pb["harnesses"].get(e.get("reason", ""), ""):
                out.append(Finding("free-text", proj.dir, "%s: reason_args.text is not used by its sentence" % e["name"]))
    return out


# ------------------------------------------------------ the record of a fork build

# the labels of a fork build's image that name the fork's release: this prefix and repository, tag or commit
FORK_LABEL = "oss-fuzz-theorems.rocq."


def dockerfile_arg(text, name):
    """The default of build argument name in a Dockerfile's text, as images.yml reads it: the value of the one line
    `ARG <name>=<value>`, without the quotes around it; None where there is no such line or more than one.  A stage's
    `ARG <name>` with no default is no such line."""
    found = re.findall(r"^ARG %s=(.*)$" % re.escape(name), text, re.M)
    if len(found) != 1:
        return None
    value = found[0].strip()
    return value[1:-1] if len(value) > 1 and value[0] == value[-1] == '"' else value


def fork_packages(default, version):
    """The OPAM_PACKAGES of a fork build, as images.yml makes it from the Dockerfile's default: rocq-runtime.9.2.0 and
    rocq-core.9.2.0 at the fork's opam version, and coq-core at it right after rocq-core; None when the default lacks
    either, which images.yml refuses.

    This is one of three copies of images.yml's rule (its step "the rocq-opam-released context of the fork build"),
    and lint holds both release.yaml's record and each project's or harness's own record with it (fork_build_pairs).
    The other two are .github/scripts/pr/lps-pin-packages.sh, the script of the lps_pin step that holds the image's
    opam packages, which pr.yml and release-check.yml both run, and the package step of
    tools/oft/ci/project-models/action.yml, which holds each checker image of a project or a harness that a change
    moves to its own record's list the same way.  That action's label step holds the same record's rocq values to the
    image's rocq labels, as the lps_pin label step's script, .github/scripts/pr/lps-pin-labels.sh, holds
    release.yaml's.  images.yml and each copy name 9.2.0, the stock Rocq of toolchain/checker.Dockerfile, so a change
    of that Rocq changes all of them together, and a new copy is named here.  The tests hold each copy to the real
    record (tools/oft/tests/fixtures/fork-build.json): test_fork_pin.ForkPinLint holds this one, for release.yaml's
    record and a project's or a harness's, and test_workflow_verdicts.LpsPinTest holds the two scripts, through
    pr.yml's steps, release-check.yml's lps_pin job equal to pr.yml's, and the action's package and label steps."""
    tokens = default.split() if isinstance(default, str) else []
    if not isinstance(version, str) or "rocq-runtime.9.2.0" not in tokens or "rocq-core.9.2.0" not in tokens:
        return None
    fork = {"rocq-runtime.9.2.0": ["rocq-runtime." + version],
            "rocq-core.9.2.0": ["rocq-core." + version, "coq-core." + version]}
    return " ".join(p for t in tokens for p in fork.get(t, [t]))


def _shown_value(value):
    """A value as a finding names it: a string as it is, `absent` for none, anything else as JSON."""
    return "absent" if value is None else value if isinstance(value, str) else json.dumps(value, sort_keys=True)


def _arg_source(name):
    """The source that a record's copy of the default of build argument name names, in a finding."""
    return "the default of ARG {0} in {1} (its one line ARG {0}=<value>)".format(name, DOCKERFILE)


def _arg(dockerfile, name):
    """(_arg_source(name), the default in dockerfile, a toolchain/checker.Dockerfile's text, as dockerfile_arg reads
    it)."""
    return _arg_source(name), dockerfile_arg(dockerfile, name)


def fork_build_pairs(record, lps, dockerfile, version=None, release=False):
    """[(copy, its value, the source it copies, the source's value)] of each value that record copies, record being
    the record of a build of the checker image from Theorem's fork of Rocq (an images.checker_build: release.yaml's,
    for check_fork_build, or a project's or a harness's own, for check_model_field).  Each copy is held to its source
    and never to another copy, so one wrong value is one pair that differs: the labels name the record's own rocq, and
    the archive URL each derived opam file fetches is the archive of rocq.commit, as rocq.archive.url must be.  The
    caller gives the sources of the model's files: lps, [(key, source, value)], holds contexts.lps.<key> to each; and
    version, (source, value), holds rocq.opam_version, where there is one (a project or a harness has no rocq.version).

    The four values the record copies from the defaults of build arguments of dockerfile, a
    toolchain/checker.Dockerfile's text, are held with release (oft lint --release) alone.  A change of the checker's
    recipe merges before images.yml can build an image from it, and the pin moves in a later change, so on any other
    lint the record still describes the image of the recipe before the change; a release holds them, since the
    publish gate rebuilds the image from the record and the release's Dockerfile."""
    rocq, args, contexts = (_mapping(record.get(k)) for k in ("rocq", "build_args", "contexts"))
    copied, released = _mapping(contexts.get("lps")), _mapping(contexts.get("rocq-opam-released"))
    archive = _mapping(rocq.get("archive"))
    fork_archive = ("the archive GitHub makes of images.checker_build.rocq.commit",
                    "%s/archive/%s.tar.gz" % (rocq.get("repository"), rocq.get("commit")))
    pairs = [("rocq.opam_version", rocq.get("opam_version")) + version] if version else []
    pairs += [("labels", record.get("labels"), "the label set of images.checker_build.rocq's repository, tag and "
               "commit", {FORK_LABEL + k: rocq.get(k) for k in ("repository", "tag", "commit")}),
              ("rocq.archive.url", archive.get("url")) + fork_archive]
    pairs += [("contexts.lps." + key, copied.get(key), source, value) for key, source, value in lps]
    if release:
        packages_source, default = _arg(dockerfile, "OPAM_PACKAGES")
        pairs += [
            ("build_args.ROCQ_OPAM_REPO_SHA", args.get("ROCQ_OPAM_REPO_SHA")) + _arg(dockerfile, "ROCQ_OPAM_REPO_SHA"),
            ("contexts.rocq-opam-released.base.commit", _mapping(released.get("base")).get("commit"))
            + _arg(dockerfile, "ROCQ_OPAM_REPO_SHA"),
            ("build_args.OPAM_BASE", args.get("OPAM_BASE")) + _arg(dockerfile, "OPAM_BASE"),
            ("build_args.OPAM_PACKAGES", args.get("OPAM_PACKAGES"),
             packages_source + " with rocq-runtime and rocq-core at images.checker_build.rocq.opam_version and "
             "coq-core added at it (images.yml's rule)", fork_packages(default, rocq.get("opam_version")))]
    # each opam file of the fork's packages fetches the fork's archive, so no record points one at another archive
    derived = released.get("derived")
    for i, entry in enumerate(derived if isinstance(derived, list) else []):
        entry, at = _mapping(entry), "contexts.rocq-opam-released.derived[%d]." % i
        pairs += [(at + "url", entry.get("url")) + fork_archive,
                  (at + "checksum", entry.get("checksum"),
                   "sha256= followed by images.checker_build.rocq.archive.sha256", "sha256=%s" % archive.get("sha256"))]
    return pairs


def _copies(rule, where, pairs):
    """One finding of rule on where for each pair of fork_build_pairs that differs, naming both values."""
    return [Finding(rule, where, "images.checker_build.%s is %s, and %s is %s: one is a copy of the other"
                    % (copy, _shown_value(value), source, _shown_value(want)))
            for copy, value, source, want in pairs if value != want]


def check_fork_build(tree, release=False):
    """release: the record of a build of the checker image from Theorem's fork of Rocq (release.yaml's
    images.checker_build) repeats values that release.yaml and the tree hold elsewhere, and each copy is the value it
    copies (fork_build_pairs, which holds the copies of the Dockerfile's defaults with release alone).  The model's
    files are release.yaml's semantics.commit, the pathspecs of toolchain/lps-core.paths (_lps_paths) and the hash the
    Dockerfile pins (_text; model.pin, its one value less the blanks after it, as rule model takes it).  One finding
    per pair that differs, naming both values.

    With no record, rocq.version has no `+` part: the schema takes the fork's opam version (9.2+bet-...) for a pin
    with its record, and with none the checker is the official release, which the README names as such."""
    data = _mapping(tree.release)
    record = _mapping(data.get("images")).get("checker_build")
    version = _mapping(data.get("rocq")).get("version")
    if not isinstance(record, dict):
        if isinstance(version, str) and "+" in version:
            return [Finding("release", "release.yaml", "rocq.version is %s, the opam version of a build of Theorem's "
                            "fork of Rocq (its + part), and images holds no checker_build: with no record the checker "
                            "is the official release, and the README says so, so name the version of rocq-core that "
                            "%s's OPAM_PACKAGES pins, or pin the fork's checker with the record images.yml's run "
                            "printed" % (version, DOCKERFILE))]
        return []
    dockerfile = _text(tree.root, DOCKERFILE) or ""
    lps = [("commit", "semantics.commit", _mapping(data.get("semantics")).get("commit")),
           ("paths", "the list of pathspecs of " + LPS_PATHS, _lps_paths(tree)),
           ("tree_sha256", _arg_source("LPS_TREE_SHA256"), model.pin(dockerfile))]
    return _copies("release", "release.yaml", fork_build_pairs(
        record, lps, dockerfile, ("rocq.version", version), release))


# A bare trap macro's body, as the sentences of trap_source_problem and check_trap_checks write it with its parameter
# c: a failed check prints no text, and its macro calls a trap instruction in every build (docs/facts.md, "A check").
BARE_TRAP = "do { if (!(c)) __builtin_trap(); } while (0)"
# The tokens of C11's translation phase 3 in a source after phase 2 (_spliced), and no others, in the order they are
# tried: blanks (spaces and tabs only), a line end (a line feed, with any carriage return directly before it), a
# comment (one space to the preprocessor), a C++ raw string, a string or character literal with its escapes and its
# prefix, the start of a comment or a literal that does not end, a preprocessing number (a digit, or . and a digit,
# then letters, digits, _, . and the signs of e+ e- E+ E- p+ p- P+ P-, so 0xe+CHECK is one number; and ' before a
# letter, a digit or _), a name of ASCII letters, digits and _, a digraph, a punctuator character alone ([ ] ( ) { } .
# - + & * ~ ! / % < > = ^ | ? : ; , #), and any other character alone (other), which is never skipped.  A literal is
# one token, and never a name.  Some of these tokens are read only to be refused, as trap_source_problem's
# allow-list, A1-A13, takes the text (_CSource).
_C_TOKEN = re.compile(r"""
    (?P<blank>[ \t]+)
  | (?P<newline>\r?\n)
  | (?P<comment>/\*.*?\*/|//[^\n]*)
  | (?P<raw>(?:u8|[LuU])?R"(?P<delimiter>[^ ()\\\t\v\f\n]{0,16})\(.*?\)(?P=delimiter)")
  | (?P<literal>(?:u8|[LuU])?(?:"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*'))
  | (?P<open_comment>/\*)
  | (?P<open_raw>(?:u8|[LuU])?R"[^ ()\\\t\v\f\n]{0,16}\()
  | (?P<open_literal>(?:u8|[LuU])?["'])
  | (?P<number>\.?[0-9](?:[eEpP][+-]|'[0-9A-Za-z_]|[0-9A-Za-z_.])*)
  | (?P<name>[A-Za-z_][A-Za-z0-9_]*)
  | (?P<digraph>%:%:|%:|<:|:>|<%|%>)
  | (?P<punct>[\[\](){}.+&*~!/%<>=^|?:;,\#-])
  | (?P<other>.)""", re.X | re.S)
# BARE_TRAP's tokens; its one parameter, c, stands for the definition's own
_BARE_TRAP_TOKENS = [m.group() for m in _C_TOKEN.finditer(BARE_TRAP) if m.lastgroup != "blank"]
# The names of BARE_TRAP's body but its parameter (do, if, __builtin_trap, while): a parameter of that name replaces
# it in the body too (B5), and B6 refuses a #define of one (trap_source_problem gives the reason)
_BARE_TRAP_NAMES = frozenset(x for x in _BARE_TRAP_TOKENS if x.isidentifier()) - {"c"}
_C_UNCLOSED = {"open_comment": "the comment that opens at line %d does not close",
               "open_raw": "the raw string that opens at line %d does not close",
               "open_literal": "the string or character literal that opens at line %d does not close on its line"}
# The nine trigraphs of translation phase 1, ??x by its x, and the character each stands for
_TRIGRAPHS = dict(zip("=/'()!<>-", "#\\^[]|{}~"))
_TRIGRAPH = re.compile(r"\?\?([%s])" % re.escape("".join(_TRIGRAPHS)))
# A carriage return that no line feed follows (A2)
_LONE_CARRIAGE_RETURN = re.compile(r"\r(?!\n)")
# A backslash, then blanks (spaces, tabs, form feeds, vertical tabs), then the line end (A4)
_BACKSLASH_BLANKS = re.compile(r"\\[ \t\f\v]+(?=\r?\n)")
# A plain header name after blanks, the operand of an #include that A6d takes: <...> or "..." of one or more ASCII
# letters, digits and _ - . /, with no // in it (and so no /*, since * is none of them)
_PLAIN_HEADER = re.compile(r'[ \t]*(?:<%(body)s>|"%(body)s")' % {"body": r"(?:[A-Za-z0-9_.-]|/(?!/))+"})
# The names A8 refuses anywhere outside comments and literals
_REFUSED_NAMES = ("_Pragma", "__has_include", "__has_include_next", "__has_embed")
# The directives the reader reads (A12), each by its name
_READ_DIRECTIVES = frozenset(("define", "include"))
# A character of a name, which may not follow a literal directly (A11)
_NAME_CHARACTER = re.compile(r"[A-Za-z0-9_]")
_CToken = collections.namedtuple("_CToken", "kind text start end line")
# A call: the token of its name, the ( that is the next token outside directives, the innermost ( of the code tokens
# that is open at the name (None at parenthesis depth 0), and the index of its name in the code tokens (_CSource.code)
_CCall = collections.namedtuple("_CCall", "name paren opener at")
# Where a call stands among the statements of the code (_statements, for E1-E3).  brace: the innermost { around the
# call that opens no compound statement (E1's brace rule: a { other than a function's body and a block that starts a
# statement), or None.  start: None when the call starts its statement, else (what, token), what keeps it from
# starting one: "first", no token stands before it; "colon", the token before it is a : that ends no label; "token",
# the token before it is another token (a call inside a ( is refused by E1's paren rule before its start is read).
# dead: the nearest constant condition that keeps the call from running (E2, _kills), as (the word the sentence
# names: if, while, for or switch, and its token), or None.  jump: the last jump before the call that leaves its block
# or a block around it, with no label after it (E3), the keyword or the name of the call, or None.
_CPlace = collections.namedtuple("_CPlace", "brace start dead jump")
# What _leading_macros finds for a macro or a function: the line of its #define or of its name, the name token in its
# replacement or body of another such macro or function that leads there (via) or None, whether via is a "macro" or a
# "function", and the text of the token it leads to
_CLead = collections.namedtuple("_CLead", "line via via_what token")
# A block at the file's scope (_statements, for E4's reading of the range's function): the index of its { and of its }
_Top = collections.namedtuple("_Top", "open close")
# A case that starts a statement, while _statements looks for the : that ends its label: the index of the case, how
# many ? after it no : pairs yet, and how many ( were open at it
_Case = collections.namedtuple("_Case", "start questions depth")
# The last ) that _statements saw close a (: its index and that of its (
_Closed = collections.namedtuple("_Closed", "close open")
# A do with no braces open in a block (_CBlock.dos): how many ifs the block had at the do (its while takes off the ifs
# after them), and the index in code of the do
_OpenDo = collections.namedtuple("_OpenDo", "ifs do")
# A name of a macro of the file other than a bare trap macro in the body of a do with no braces (_CSource.do_macros):
# the index in code of the do, and of the name
_DoMacro = collections.namedtuple("_DoMacro", "do name")
# The sentence of C4, and of E1's paren rule, for a call inside a ( of the code, given the line of that (
_INSIDE_PAREN = ("the call stands inside the parenthesis that opens at line %d, so it may be an argument of another "
                 "macro")
# The keywords whose head ends in a ) that the statement of their body follows (E1, E2)
_HEADS = frozenset(("if", "while", "for"))
# The keywords of C11 (6.4.1): none but default is a label's name before a : (E3), so int : 3; is no label; and
# keyword_defined, the first #define of one, is what trap_source_problem's keyword rule reads
_C_KEYWORDS = frozenset((
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern",
    "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed",
    "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "_Alignas",
    "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary", "_Noreturn", "_Static_assert",
    "_Thread_local"))
# The jump statements, and the functions that do not return, after which the rest of a block does not run (E3)
_JUMPS = frozenset(("return", "goto", "break", "continue"))
_NO_RETURN = frozenset(("exit", "_exit", "_Exit", "quick_exit", "longjmp", "siglongjmp", "__builtin_unreachable"))
# The names that declare a function not to return, which _no_return_functions reads (E3), and the names before a ( in
# a declaration that declare no function
_NO_RETURN_MARKS = frozenset(("_Noreturn", "noreturn", "__noreturn__"))
_ATTRIBUTES = frozenset(("__attribute__", "__attribute", "__declspec"))
# The keywords that make code conditional or jump, which no macro of a range may hold but the bare trap (E4), with
# the punctuators ?, && and || (two tokens each) and the names of the functions that do not return (_control_token)
_CONTROL_NAMES = _JUMPS | frozenset(("if", "else", "while", "for", "do", "switch"))
# The names whose call ends the process otherwise than through the bare trap macro (D), and the builtins that are a
# trap instruction themselves
_ENDING_CALLS = frozenset(("abort", "__builtin_abort", "assert"))
_TRAP_BUILTINS = frozenset(("__builtin_trap", "__builtin_debugtrap", "__builtin_verbose_trap"))
# The names a ## may not paste (A13, whose entry in trap_source_problem gives the reason), with every name the file
# #defines and every name that a ( follows (_paste adds those): the names the reader reads by their spelling,
# _REFUSED_NAMES (A8), _BARE_TRAP_NAMES (B6), and the names D, E3 and E4 read (_TRAP_BUILTINS, _ENDING_CALLS,
# _CONTROL_NAMES with _JUMPS, _NO_RETURN, _NO_RETURN_MARKS and _ATTRIBUTES); and defined, a name the preprocessor
# itself reads by its spelling in an #if or an #elif, as it reads __has_include (A8).  A file the reader accepts holds
# neither directive (A12), so a pasted defined does nothing in it, and A13 refuses one anyway, which keeps the rule
# closed.
_SPELLED_NAMES = (frozenset(_REFUSED_NAMES + ("defined",)) | _BARE_TRAP_NAMES | _TRAP_BUILTINS | _ENDING_CALLS
                  | _CONTROL_NAMES | _NO_RETURN | _NO_RETURN_MARKS | _ATTRIBUTES)


class _CDirective(collections.namedtuple("_CDirective", "line last start tokens")):
    """A directive: the physical lines of its # and of its end, the offset of its # in the spliced text, and every
    token of its logical line after the # (comments left out)."""
    __slots__ = ()

    @property
    def first(self):
        """The token after the #, or None in a null directive."""
        return self.tokens[0] if self.tokens else None

    @property
    def word(self):
        """The text of the token after the #: the directive's name, or None in a null directive."""
        return None if self.first is None else self.first.text

    @property
    def after(self):
        """The tokens after the #define's name."""
        return self.tokens[2:]

    @property
    def defined_name(self):
        """The name a #define defines (the token after #define, when it is a name), else None."""
        if self.word != "define" or len(self.tokens) < 2 or self.tokens[1].kind != "name":
            return None
        return self.tokens[1]


def _line_of(text, at):
    """The physical line (1-based) of the offset at in text."""
    return text.count("\n", 0, at) + 1


def _byte_order_mark(text):
    """A1 (trap_source_problem): the first byte-order mark (U+FEFF), anywhere; else None."""
    at = text.find("\ufeff")
    return None if at < 0 else "a byte-order mark (U+FEFF) at line %d" % _line_of(text, at)


def _lone_carriage_return(text):
    """A2 (trap_source_problem): the first carriage return that no line feed follows; else None."""
    m = _LONE_CARRIAGE_RETURN.search(text)
    return None if m is None else "a carriage return without a line feed at line %d" % _line_of(text, m.start())


def _trigraph(text):
    """A3 (trap_source_problem): the first trigraph, anywhere (in a comment or a literal too); else None."""
    m = _TRIGRAPH.search(text)
    if m is None:
        return None
    return ("the trigraph %s at line %d, which a compiler reads as %s or not, by its mode"
            % (m.group(), _line_of(text, m.start()), _TRIGRAPHS[m.group(1)]))


def _backslash_blanks(text):
    """A4 (trap_source_problem): the first backslash that blanks (spaces, tabs, form feeds, vertical tabs) and the line
    end follow; else None."""
    m = _BACKSLASH_BLANKS.search(text)
    return None if m is None else "a backslash followed by blanks at the end of line %d" % _line_of(text, m.start())


def _spliced(text):
    """Translation phase 2: text with each line that ends in a backslash joined to the next one, the offset in it at
    which each physical line starts (a line joined to the one before starts where the backslash was), and the
    physical lines that were joined to the next one.  A carriage return before the line feed is part of the line's
    end."""
    physical = text.split("\n")
    parts, starts, splices, at = [], [], [], 0
    for i, line in enumerate(physical):
        starts.append(at)
        if i + 1 < len(physical):
            if line.endswith(("\\", "\\\r")):
                line = line[:line.rindex("\\")]
                splices.append(i + 1)
            else:
                line += "\n"
        parts.append(line)
        at += len(line)
    return "".join(parts), starts, splices


def _unclosed(tokens):
    """A5 (trap_source_problem): the first comment or literal that does not end (_C_UNCLOSED); else None."""
    t = next((t for t in tokens if t.kind in _C_UNCLOSED), None)
    return None if t is None else _C_UNCLOSED[t.kind] % t.line


def _raw_string(tokens):
    """A6 (trap_source_problem): the first raw string, of any prefix; else None."""
    t = next((t for t in tokens if t.kind == "raw"), None)
    return (None if t is None
            else "a raw string at line %d, which a compiler reads as one or not, by the language and its mode" % t.line)


def _digit_separator(tokens):
    """A6b (trap_source_problem): the first number that holds a '; else None."""
    t = next((t for t in tokens if t.kind == "number" and "'" in t.text), None)
    return None if t is None else ("the number %s at line %d, whose ' a compiler reads as a digit separator or as the "
                                   "start of a character literal, by the language and its mode" % (t.text, t.line))


def _block_comment_in_line_comment(tokens):
    """A6c (trap_source_problem): the first // comment whose text holds /*; else None."""
    t = next((t for t in tokens if t.kind == "comment" and t.text.startswith("//") and "/*" in t.text[1:]), None)
    return (None if t is None
            else "a // comment that holds /* at line %d, which C90 reads as the start of a block comment" % t.line)


def _header_name(s, directives):
    """A6d (trap_source_problem): the first #include that holds anything but #include, one plain header name
    (_PLAIN_HEADER) and blanks and comments after it: one whose operand is not such a name, or that holds a token after
    it; else None.  s: the spliced text of the directives' tokens."""
    for d in directives:
        if d.word != "include":
            continue
        m = _PLAIN_HEADER.match(s, d.first.end)
        if m is None:
            return ('the #include at line %d, whose operand is not one plain header name (<...> or "..." of letters, '
                    "digits and _ - . /, with no //)" % d.first.line)
        end = m.end()
        t = next((t for t in d.tokens if t.start >= end), None)
        if t is not None:
            return "the #include at line %d, which holds %s after its header name" % (d.first.line, t.text)
    return None


def _other_character(s, tokens):
    """A6e (trap_source_problem): the first character outside comments and string and character literals that the
    reader does not take there (an other token of _C_TOKEN); else None.  s: the spliced text of the tokens."""
    t = next((t for t in tokens if t.kind == "other"), None)
    if t is None:
        return None
    if t.text != "\\":
        return "the character U+%04X outside comments and literals at line %d" % (ord(t.text), t.line)
    if s[t.end:t.end + 1] in ("u", "U", "N"):
        return "a universal character name \\%s at line %d" % (s[t.end], t.line)
    return "a backslash outside comments and literals at line %d" % t.line


def _digraph(tokens):
    """A7 (trap_source_problem): the first digraph outside comments and literals (%: %:%: <: :> <% %>); else None."""
    t = next((t for t in tokens if t.kind == "digraph"), None)
    return None if t is None else "the digraph %s at line %d" % (t.text, t.line)


def _refused_name(tokens):
    """A8 (trap_source_problem): the first name of _REFUSED_NAMES outside comments and literals, in code or in a
    directive (a #define's body included); else None."""
    t = next((t for t in tokens if t.kind == "name" and t.text in _REFUSED_NAMES), None)
    return None if t is None else "the name %s at line %d" % (t.text, t.line)


def _splice_outside_define(splices, directives):
    """A10 (trap_source_problem): the first line splice (a physical line that ends in a backslash, _spliced) on no line
    of a #define directive; else None."""
    defined = {k for d in directives if d.word == "define" for k in range(d.line, d.last + 1)}
    k = next((k for k in splices if k not in defined), None)
    return None if k is None else "a line splice outside a #define at line %d" % k


def _literal_form(s, tokens):
    """A11 (trap_source_problem): the first string or character literal with an encoding prefix (L, u, U, u8), or with
    an ASCII letter, digit or _ directly after it in the spliced text; else None.  s: the spliced text of the tokens."""
    for t in tokens:
        if t.kind != "literal":
            continue
        # the text before the opening quote, which the closing quote repeats: the literal's prefix
        prefix = t.text[:t.text.index(t.text[-1])]
        if prefix:
            return ("the string or character literal at line %d has the encoding prefix %s: the reader takes only a "
                    "literal with no prefix" % (t.line, prefix))
        if _NAME_CHARACTER.match(s, t.end):
            return ("the string or character literal at line %d is followed directly by %r, which C++ reads as the "
                    "suffix of one user-defined literal" % (t.line, s[t.end]))
    return None


def _unread_directive(directives):
    """A12 (trap_source_problem): the first directive that is neither a #define nor an #include (_READ_DIRECTIVES),
    anywhere in the file: a directive of another name, one whose first token is no name, and a null directive (a #
    alone on its line); else None."""
    d = next((d for d in directives if d.word not in _READ_DIRECTIVES), None)
    if d is None:
        return None
    if d.first is None:
        return "the null directive at line %d, which the reader does not read" % d.line
    if d.first.kind == "name":
        return "the #%s directive at line %d, which the reader does not read" % (d.word, d.line)
    return "the directive at line %d, whose first token %s is no directive name" % (d.line, d.word)


def _replacement_list(d):
    """The replacement list of the #define d (the tokens after its name, or after its parameter list when it is
    function-like, _function_like) and the names of its parameters: each name of its parameter list, and
    __VA_ARGS__ and __VA_OPT__, which a variadic macro's arguments replace (in another one gcc reads them as names,
    with a warning)."""
    if not _function_like(d):
        return d.after, frozenset()
    a = d.after
    close = next((k for k, t in enumerate(a) if t.text == ")"), len(a))
    return a[close + 1:], frozenset(t.text for t in a[1:close] if t.kind == "name") | {"__VA_ARGS__", "__VA_OPT__"}


def _left_operand(body, k, opener):
    """The left operand of the ## whose first # is body[k], k > 0: (the index of its first token, its text).  It is
    the token directly before the ##, but for a group __VA_OPT__ ( ... ) that ends there, which C23 and C++20 take as
    one operand, as they take a parameter (and gcc 14 runs in C11 and gnu17 too): then the index of __VA_OPT__ and
    that name.  opener: {the index of each ) of body that closes a (: the index of that (}."""
    j = opener.get(k - 1)
    if j is not None and j > 0 and body[j - 1].text == "__VA_OPT__":
        return j - 1, "__VA_OPT__"
    return k - 1, body[k - 1].text


# The punctuators that begin no longer punctuator, so that a ## after one makes no token the reader reads otherwise
# (A13): ( ) [ ] { } ; , ~ ?
_UNJOINED = frozenset("()[]{};,~?")
# The prefixes of a string or character literal: the encoding prefixes (A11), and R and each of them with R after it,
# which make a raw string in the GNU modes (A6): a ## after one can make such a literal (A13), as R ## x does under
# gnu17 with "(a)" for x
_LITERAL_PREFIXES = frozenset(("L", "u", "U", "u8", "R", "LR", "uR", "UR", "u8R"))


def _paste(directives, defines, calls):
    """A13 (trap_source_problem, which gives the reason): the first ## of a #define's replacement list
    (_replacement_list) that stands at its start or at its end, or that is the first ## of a paste chain (x ## y, or
    x ## y ## z) whose left operand (_left_operand) is a parameter of the macro, a punctuator that can begin a longer
    one (all but _UNJOINED), a number, a literal prefix (_LITERAL_PREFIXES), or a name that is a prefix of (or
    equal to) one of _SPELLED_NAMES, of a name of defines (those the file #defines) or of a name that a ( follows in the
    code (the name of each of calls, the calls _CSource._read found, also across a line end or a directive) or inside
    one directive; or any ## whose right operand is a string or character literal; else None.  A ## is two # tokens with
    no space between them (#/**/# and # # are none), paired from the left.  The sentence names the line of the ##."""
    called = {c.name.text for c in calls}.union(t.text for d in directives for t, n in zip(d.tokens, d.tokens[1:])
                                                if t.kind == "name" and n.text == "(")
    names = sorted(_SPELLED_NAMES.union(defines, called))
    macro = "the #define of %s at line %d"   # with the macro's name and the line of the ##
    for d in directives:
        if d.defined_name is None:
            continue
        body, parameters = _replacement_list(d)
        pastes, k = [], 0   # the index of the first # of each ## of body
        while k + 1 < len(body):
            if body[k].text == body[k + 1].text == "#" and body[k].end == body[k + 1].start:
                pastes.append(k)
                k += 2
            else:
                k += 1
        if not pastes:
            continue
        opener, opened = {}, []   # {the index of each ) of body that closes a (: the index of that (}, the ( open here
        for j, t in enumerate(body):
            if t.text == "(":
                opened.append(j)
            elif t.text == ")" and opened:
                opener[j] = opened.pop()
        paired = set(pastes)
        for k in pastes:
            where = macro % (d.defined_name.text, body[k].line)
            if k == 0 or k + 2 == len(body):
                return "the ## at the %s of the replacement list of %s" % ("start" if k == 0 else "end", where)
            whose = "the ## of %s, whose " % where
            if body[k + 2].kind == "literal":   # L ## 'a' makes L'a', a literal with a prefix (A11)
                return whose + "right operand %s is a string or character literal, and a ## with a literal on its " \
                    "right can make a literal with a prefix" % body[k + 2].text
            at, left = _left_operand(body, k, opener)
            if at - 2 in paired:
                continue   # the ## goes on a chain, whose first ## is judged
            operand = whose + "left operand %s " % left
            if left in parameters:
                return operand + "is a parameter"
            if body[at].kind == "punct" and left not in _UNJOINED:   # & ## & makes &&, E4's; < ## % makes <%, a {
                return operand + "is a punctuator, which ## can join into another one"
            if body[at].kind == "number":   # 0 ## x0 makes the number 0x0, which E2 reads, of a name it does not
                return operand + "is a number, which ## can join into another one"
            if left in _LITERAL_PREFIXES:   # u ## x makes u"a" with "a" for x (A11), R ## x a raw string (A6)
                return operand + "is a literal prefix, which ## can join with a literal"
            if body[at].kind != "name":
                continue
            i = bisect.bisect_left(names, left)   # the first name not before left: it begins with left if one does
            if i < len(names) and names[i].startswith(left):
                return operand + "can make a name the reader reads by its spelling"
    return None


class _CSource:
    """A C or C++ source text as the preprocessor reads a plain one, with no macro expanded and no condition evaluated
    (trap_source_problem): the tokens of C11's translation phase 3 and no others (_C_TOKEN), each with the physical
    line it starts on, comments left out; then each logical line whose first token is # is a directive.

    unreadable says why the text is not plain C, '<construct> at line N' of the first rule of trap_source_problem's
    allow-list, A1-A13, that the text breaks, in that list's order (A6b, A6c, A6d and A6e after A6, and A13 last),
    each found by a predicate of its own; or None.  The reader is an allow-list: what that list does not take is
    refused.  The other attributes describe a plain text only.  The tokens stop at the first comment or literal that
    does not end (A5).  directives: [_CDirective], each directive of the file (each a #define or an #include, A12).
    defines: {name: [_CDirective]}, every #define of the file.  first_include: the offset of the # of the first
    #include (_included_above), or None.  unbalanced_directive: the first directive whose own parentheses do not
    balance (_unbalanced_directive), or None.  unbalanced_code: the ( or ) that keeps the parentheses of the code
    tokens (on each logical line that is no directive; a comment or a literal is one token, so a ( or ) of its text is
    none) from balancing, the first ) that closes no ( before it, else the first ( that no ) after it closes; or None.
    A macro the file does not #define, such as one of a header it includes, may open the ( that such a ) closes
    (BEGIN, defined there as IGNORE( ), and a call before the ) is then that macro's argument, which it may drop; or it
    may close such a (.  Either way the file's parentheses count otherwise than a build's (C4).
    unbalanced_directive_braces and unbalanced_code_braces: the same for the { and } of the directives and of the code
    tokens (C4).  The braces pair only as the file shows them: a { or } that a header's macro supplies is refused only
    when the file's braces then do not balance, and a header's #define SKIP } if (0) {, which keeps them balanced, is
    the facts review's.  code: every code token (each token of a logical line that is no directive, comments left
    out), in the order of the file.  A plain text also has the indexes _index builds for the checks each call of a
    range runs (body_name_defined, keyword_defined, starts, next_other, call_lines, code_lines, no_return, closer,
    places, functions, tops, top_starts, do_macros, do_macro_names), and bare_trap_reasons, leads and control_uses,
    which _bare_trap_reason, _leading_macros and _control_uses fill."""

    def __init__(self, text):
        self.directives, self.defines, self._calls, self.code = [], {}, [], []
        self.first_include = self.unbalanced_directive = self.unbalanced_code = None
        self.unbalanced_directive_braces = self.unbalanced_code_braces = None
        self.unreadable = (_byte_order_mark(text) or _lone_carriage_return(text) or _trigraph(text)
                           or _backslash_blanks(text))
        if self.unreadable is not None:
            return
        s, starts, splices = _spliced(text)
        tokens = []
        for m in _C_TOKEN.finditer(s):
            if m.lastgroup == "blank":
                continue
            tokens.append(_CToken(m.lastgroup, m.group(), m.start(), m.end(), bisect.bisect_right(starts, m.start())))
            if m.lastgroup in _C_UNCLOSED:
                # A5 refuses the text at this token: a scan from each later opener that does not close would read
                # to the end of the text again, a time that grows with the square of its length
                break
        self.unreadable = _unclosed(tokens)
        if self.unreadable is not None:
            return
        self._read([t for t in tokens if t.kind != "comment"], len(starts))
        self.unreadable = (_raw_string(tokens) or _digit_separator(tokens) or _block_comment_in_line_comment(tokens)
                           or _header_name(s, self.directives) or _other_character(s, tokens)
                           or _digraph(tokens) or _refused_name(tokens)
                           or _splice_outside_define(splices, self.directives) or _literal_form(s, tokens)
                           or _unread_directive(self.directives) or _paste(self.directives, self.defines, self._calls))
        if self.unreadable is None:
            self._index()

    def _read(self, tokens, end):
        """Take in the tokens of the text, comments left out, logical line by logical line; end: its last physical
        line.  A code token that is a name and the next code token, when it is (, make a call; the ( and ) of the
        code tokens open and close a parenthesis, and a ) that closes none is left alone (the first such ), else the
        first ( still open at the end, is unbalanced_code).  Each code token goes to code."""
        lines, logical = [], []   # lines: (the tokens of a logical line, the physical line it ends on)
        for t in tokens:
            if t.kind != "newline":
                logical.append(t)
            elif logical:
                lines.append((logical, t.line))
                logical = []
        if logical:
            lines.append((logical, end))
        # the ( open here, and the last code token when it is a name, with the ( open at it and its index in code
        parens, name = [], None
        for logical, last in lines:
            if logical[0].text == "#":
                self._directive(logical, last)
                continue
            for t in logical:
                if name is not None and t.text == "(":
                    self._calls.append(_CCall(name[0], t, name[1], name[2]))
                name = (t, parens[-1] if parens else None, len(self.code)) if t.kind == "name" else None
                self.code.append(t)
                if t.text == "(":
                    parens.append(t)
                elif t.text == ")":
                    if parens:
                        parens.pop()
                    elif self.unbalanced_code is None:
                        self.unbalanced_code = t
        if self.unbalanced_code is None and parens:
            self.unbalanced_code = parens[0]

    def _directive(self, logical, last):
        """Take in a directive, the tokens of its logical line, which ends on the physical line last."""
        d = _CDirective(logical[0].line, last, logical[0].start, logical[1:])
        self.directives.append(d)
        if d.defined_name is not None:
            self.defines.setdefault(d.defined_name.text, []).append(d)
        elif d.word == "include" and self.first_include is None:
            self.first_include = d.start

    def _index(self):
        """Index a plain text once, so that each check a call of a range runs (B6, C2, C3, C4, D, E1-E4) is a look-up
        or a binary search, and a file of many calls is read in linear time."""
        self.unbalanced_directive = _unbalanced_directive(self.directives)
        self.unbalanced_directive_braces = _unbalanced_directive(self.directives, "{", "}")
        self.unbalanced_code_braces = _unmatched(self.code, "{", "}")
        # B6 (trap_source_problem gives the reason): the first #define of a name of BARE_TRAP's body but its parameter
        # (do, if, while, __builtin_trap)
        self.body_name_defined = _first_define(self, _BARE_TRAP_NAMES)
        # the first #define of a C keyword, which _trap_problem refuses (trap_source_problem gives the rule)
        self.keyword_defined = _first_define(self, _C_KEYWORDS)
        # the offset of each directive's #, in the order of the file
        self.starts = [d.start for d in self.directives]
        # for each index of directives, and its end, the first directive from there on that is no #define of a name
        self.next_other = [None] * (len(self.directives) + 1)
        for i in range(len(self.directives) - 1, -1, -1):
            d = self.directives[i]
            self.next_other[i] = d if d.defined_name is None else self.next_other[i + 1]
        # the line of each call's name, in the order of the file
        self.call_lines = [c.name.line for c in self._calls]
        # {name: _not_bare_trap's reason}, which _bare_trap_reason fills: each name is judged once
        self.bare_trap_reasons = {}
        # {"ends", "control" or "noreturn": _leading_macros's macros of that kind}, which _leading_macros fills
        self.leads = {}
        # the line of each code token, in the order of the file (D and E4 read the code tokens of a range)
        self.code_lines = [t.line for t in self.code]
        # the names whose call does not return (E3, and E4 in a replacement list): _NO_RETURN and the functions the
        # file declares not to return
        self.no_return = _NO_RETURN | _no_return_functions(self)
        # {index of each ( of code that a ) closes: the index of that )}, {index of each call's name: its _CPlace},
        # {name of each function the file defines: [(its name token, the bounds of its body in code)]} (D), and
        # [(index of the {, index of the }) of each block at the file's scope, a function's body among them], in the
        # order of the file (E4), and [each _DoMacro], in the order of the file (E2)
        self.closer, self.places, self.functions, self.tops, self.do_macros = _statements(self)
        self.top_starts = [top.open for top in self.tops]
        self.do_macro_names = [m.name for m in self.do_macros]
        # the index in code of each name of a macro that can make a call conditional, which _control_uses fills (E4)
        self.control_uses = None

    def calls(self, first, last):
        """The calls (_CCall) whose name stands on one of the physical lines first..last, in the order of the file:
        each identifier outside directives whose next token outside directives is (; a binary search over their
        lines (call_lines)."""
        return self._calls[bisect.bisect_left(self.call_lines, first):bisect.bisect_right(self.call_lines, last)]

    def span(self, first, last):
        """The indexes in code of the code tokens on the physical lines first..last: a range (lo, hi) found by a
        binary search over code_lines."""
        return bisect.bisect_left(self.code_lines, first), bisect.bisect_right(self.code_lines, last)


def _function_like(d):
    """Whether a #define is of a function-like macro: its name followed by ( with no space between."""
    return bool(d.after) and d.after[0].text == "(" and d.after[0].start == d.defined_name.end


def _parameter(d):
    """The parameter of a function-like #define with exactly one, or None."""
    a = d.after
    return a[1].text if len(a) > 2 and a[1].kind == "name" and a[2].text == ")" else None


def _bare_trap_parameter(d):
    """B4: the parameter p of a #define of a function-like macro (_function_like) with exactly one parameter
    (_parameter) and the body do { if ( ! ( p ) ) __builtin_trap ( ) ; } while ( 0 ), token for token; else None."""
    p = _parameter(d) if _function_like(d) else None
    if p is None or [t.text for t in d.after[3:]] != [p if x == "c" else x for x in _BARE_TRAP_TOKENS]:
        return None
    return p


def _first_define(src, names):
    """The first #define of the file src of one of names, or None."""
    return min((d for n in names for d in src.defines.get(n, ())), key=lambda d: d.start, default=None)


def _below_definition(src, call):
    """C1: whether the token of a call's name stands after every #define of that name: a macro is in force from its
    #define down, and above it the name is whatever the file declared there."""
    return all(d.defined_name.start < call.start for d in src.defines.get(call.text, ()))


def _included_above(src, token):
    """Whether an #include stands above the token (its # before the token in the file, _CSource.first_include): the
    file it reads can #define a macro there, above a call the token names."""
    return src.first_include is not None and src.first_include < token.start


def _directive_between(src, d, last):
    """C2: the first directive after the #define d that starts on a line up to last, but a #define of a name (another
    name than d's and than those of the bare trap's body: B1 and B6 keep those out); else None.  Directives stand in
    the order of the file, so it is the first directive after d that is no #define of a name (_CSource.next_other),
    when that starts on a line up to last."""
    x = src.next_other[bisect.bisect_right(src.starts, d.start)]
    return x if x is not None and x.line <= last else None


def _directive_in_call(src, call):
    """C3: the first directive between a call's name and its (, which keeps the preprocessor from reading the two as
    a call of the macro; else None.  It is the first directive after the call's name (a binary search over
    _CSource.starts), when it starts before the (."""
    i = bisect.bisect_right(src.starts, call.name.start)
    return src.directives[i] if i < len(src.directives) and src.directives[i].start < call.paren.start else None


def _unmatched(tokens, opening="(", closing=")"):
    """The first closing token (a ) by default) of tokens that closes no opening one (a () before it, else the first
    opening one that no closing one after it closes; None when tokens hold as many of each and no such closing one."""
    opened = []   # the opening tokens open here
    for t in tokens:
        if t.text == opening:
            opened.append(t)
        elif t.text == closing:
            if not opened:
                return t
            opened.pop()
    return opened[0] if opened else None


def _unbalanced_directive(directives, opening="(", closing=")"):
    """C4: the first directive of the file whose own parentheses (or the pair opening and closing, { and } for its
    braces) do not balance (_unmatched over the tokens after a #define's name, and over every token after the # of
    another directive); else None.  In a file the reader accepts, whose directives are #defines and #includes (A12)
    and whose #includes hold no ( ) { or } (A6d), that directive is a #define: one whose expansion leaves a ( open
    can open a call of another macro whose argument a call after it then is, and one whose braces do not balance
    makes the file's blocks other than a build's."""
    return next((d for d in directives
                 if _unmatched(d.after if d.defined_name is not None else d.tokens, opening, closing) is not None),
                None)


def _no_return_functions(src):
    """E3 (trap_source_problem, which states the rule, the one declaration form it reads and the forms that are the
    facts review's): the names of the functions that the file src declares not to return, read in its code tokens in
    one pass.

    It reads the declaration form <specifiers> name ( ... ), at the file's scope or as a statement of a block (a
    declaration is the code tokens up to a ;, { or } outside every (), with the mark in the specifiers, in [[ ]] before
    the name, or in an attribute in the specifiers or after the ) (_Noreturn void die(void);, [[noreturn]] void
    die(void);, void die(void) __attribute__((noreturn));).  A marked declaration declares each name that a ( outside
    every ( of it follows, but __attribute__, __attribute and __declspec.

    A mark is _Noreturn, noreturn (the macro of stdnoreturn.h, and the name of __attribute__((noreturn)) and
    [[noreturn]]), __noreturn__, or the name of a macro the file #defines whose replacement leads to one
    (_leading_macros, "noreturn", which reads each replacement with _no_return_mark).  It counts outside every ( of the
    declaration, or inside the ( that an __attribute__, __attribute or __declspec outside every ( opens, and nowhere
    else, so a parameter named noreturn (int gate(int noreturn)) marks nothing.  A name of _NO_RETURN_MARKS that the
    file #defines is no mark by itself: it counts only through its own replacement, as any macro of the file does
    (noreturn void die(void); marks die under #define noreturn _Noreturn, and not under #define noreturn x).  Outside
    an attribute's (, a name of _NO_RETURN_MARKS that a ( follows is the name of a function, declared or called, and
    marks nothing (int noreturn(int value), y = noreturn(x)); inside one it is the attribute
    (__attribute__((noreturn())));  _Noreturn is a keyword (C11 6.4.1) and never a name, so it marks with a ( after it
    too (void _Noreturn (die)(void), quit(void); marks quit).  A macro of the file that leads to a mark counts with a (
    after it, as a call of that macro (void die(void) NORETURN(); under #define NORETURN() __attribute__((noreturn))).
    In a block, where noreturn and __noreturn__ can be ordinary names, a bare one marks nothing: each counts there only
    inside [[ ]] or an attribute's (, or as a macro of the file that leads to a mark, so the statement noreturn =
    f(1); declares nothing.  _Noreturn and a macro of the file that leads to a mark count in a block as at the file's
    scope (a block-scope _Noreturn void die(void); declares die).  A declaration below a call counts too."""
    code, markers = src.code, {name for _, name in _leading_macros(src, "noreturn")}
    found, names, marked = set(), [], False
    depth = 0         # the ( open in the declaration
    attribute = 0     # 1 while the ( that an __attribute__ or __declspec outside every ( opens is open, else 0
    square = 0        # the [ open in the declaration
    brackets = None   # while a [[ is open, the [ open before it; else None
    blocks = 0        # the { open outside every (: 0 at the file's scope
    for j, t in enumerate(code):
        x = t.text
        if x == "(":
            if depth == 0 and j and code[j - 1].kind == "name":
                if code[j - 1].text in _ATTRIBUTES:
                    attribute = 1
                else:
                    names.append(code[j - 1].text)
            depth += 1
        elif x == ")":
            depth = max(depth - 1, 0)
            if depth < attribute:
                attribute = 0
        elif x == "[":
            if brackets is None and j + 1 < len(code) and code[j + 1].text == "[":
                brackets = square
            square += 1
        elif x == "]":
            square = max(square - 1, 0)
            if brackets is not None and square <= brackets:
                brackets = None
        elif x in (";", "{", "}") and depth == 0:
            if marked:
                found.update(names)
            names, marked, square, brackets = [], False, 0, None
            blocks = blocks + 1 if x == "{" else max(blocks - 1, 0) if x == "}" else blocks
        elif t.kind == "name" and (depth == 0 or attribute) and (
                x in markers or x in _NO_RETURN_MARKS and x not in src.defines
                and (attribute or x == "_Noreturn" or not (j + 1 < len(code) and code[j + 1].text == "("))
                and (not blocks or attribute or brackets is not None or x == "_Noreturn")):
            marked = True
    return found


# One integer literal, as E2 reads its value: its digits after any 0x or 0b, then any suffix of u and l
_INTEGER = re.compile(r"(?:0[xX]([0-9A-Fa-f]+)|0[bB]([01]+)|([0-9]+))[uUlL]*")


def _integer_zero(t, src):
    """E2: whether t, an integer literal or the name of an object-like macro that the file #defines once as one
    integer literal, is 0; None for any other token."""
    defs = src.defines.get(t.text, ()) if t.kind == "name" else ()
    if len(defs) == 1 and not _function_like(defs[0]) and len(defs[0].after) == 1:
        t = defs[0].after[0]
    m = _INTEGER.fullmatch(t.text) if t.kind == "number" else None
    return None if m is None else not (m.group(1) or m.group(2) or m.group(3)).strip("0")


def _kills(condition, branch, src):
    """E2 (trap_source_problem, which states the rule and its reason): whether condition, (whether it holds a name the
    rule does not take, how many tokens, its first token), keeps branch from running: "then" (the body of an if, a
    while or a for), "else" (the body of an else) or "switch" (the body of a switch), by E2's reading of a constant
    condition (one integer literal by its value, _integer_zero)."""
    named, count, first = condition
    if named or count == 0:
        return False
    zero = _integer_zero(first, src) if count == 1 and branch != "switch" else None
    return True if zero is None else zero == (branch == "then")


def _constant_macros(src, object_like):
    """E2 (trap_source_problem): the names of the constant function-like macros of the file src, those it #defines
    exactly once whose replacement list holds only numbers, character and string literals, punctuators and names of
    object-like macros of the file (object_like), and no parameter (_replacement_list).  Each #define is read once."""
    out = set()
    for name, defs in src.defines.items():
        if len(defs) == 1 and _function_like(defs[0]):
            body, params = _replacement_list(defs[0])
            if all(t.kind in ("number", "literal", "punct")
                   or (t.kind == "name" and t.text in object_like and t.text not in params) for t in body):
                out.add(name)
    return out


class _Tokens:
    """The tokens of a condition as E2 reads them: whether one is a name other than that of an object-like macro the
    file #defines or of a call of a constant function-like macro of the file (named), how many there are (a ( inside
    counts as two), and the first."""
    __slots__ = ("named", "count", "first")

    def __init__(self):
        self.named, self.count, self.first = False, 0, None

    def add(self, t, named=False, count=1):
        if not self.count:
            self.first = t
        self.count += count
        self.named = self.named or named

    def condition(self):
        return self.named, self.count, self.first


class _Group:
    """A ( open in _statements: its index; the index of its head's keyword (if, while, for, switch) or None; and its
    tokens (whole), its ;s and the tokens after the first ; and before the second (middle, a for's condition); and
    whether it is the argument list of a call of a constant function-like macro of the file (constant,
    _constant_macros), whose names do not reach the ( around it."""
    __slots__ = ("open", "keyword", "whole", "semicolons", "middle", "constant")

    def __init__(self, open_, keyword, constant=False):
        self.open, self.keyword, self.constant = open_, keyword, constant
        self.whole, self.semicolons, self.middle = _Tokens(), 0, _Tokens()

    def name(self):
        """Take in a name that a block inside this ( holds (in a statement expression, say): it marks the tokens
        that the name stands among as named."""
        self.whole.named = True
        if self.semicolons == 1:
            self.middle.named = True


class _CBlock:
    """A block open in _statements: the nearest constant condition over it (dead); the index of its last jump (E3);
    base, how many ( were open at its {; ifs, each if of it that no else pairs yet, as (its keyword, its condition,
    the nearest constant condition over the if); dos, an _OpenDo for each do with no braces open in it; whether it is
    the body of a do; for a function's body, its name (function); the index of its { (start, which tops reads for each
    block at the file's scope); brace, the innermost { of it or of a block around it that opens no compound statement
    (E1), or None; and group, the _Group of the innermost ( open at its { or at the { of a block around it, so that a
    name in it reaches that ( (E2), or None."""
    __slots__ = ("dead", "jump", "base", "ifs", "dos", "do", "function", "start", "brace", "group")

    def __init__(self, dead, jump, base, do=False, function=None, start=None, brace=None, group=None):
        self.dead, self.jump, self.base, self.do, self.function, self.start = dead, jump, base, do, function, start
        self.ifs, self.dos, self.brace, self.group = [], [], brace, group


def _statements(src):
    """The index of the statements of the code tokens (_CSource.code) that E1-E4 read, built in one pass over them
    (trap_source_problem states each rule and its reason): ({index of each ( that a ) closes: the index of that )},
    {index of the name of each call of a macro the file #defines: its _CPlace}, {name of each function the file
    defines: [(its name token, the indexes of the first and the last token of its body + 1)]}, [the _Top of each block
    at the file's scope, in the order of the file], [each _DoMacro, in the order of the file]).

    The pass keeps each ( open (_Group) and each block open (_CBlock): a block is the code between a { and the } that
    closes it, and the file's scope is one too.  It marks where a statement starts, each label and each { that opens a
    compound statement as E1 reads them; it gives each call its _CPlace: brace (E1), start (E1), dead, the nearest
    constant condition over it (E2, _kills; through a head's ), an else, a label, a do or a block), and jump, the last
    jump before it that leaves its block or a block around it with no label after it (E3).  A ( keeps what its tokens
    are, those of each ( inside it included, so each token is read once; a name in a block opened inside a ( counts
    as a name of that ( too (_CBlock.group), and a constant function-like macro's argument list keeps its names to
    itself (_Group.constant).  Each if waits on its block's list (_CBlock.ifs) for the else that pairs with it (E2),
    and the while of a do with no braces takes off the list the ifs of the do's body (_CBlock.dos).  A ) or a } that
    closes nothing is left alone, and the file's scope runs no statement, so a name there (the function a declaration
    declares) is no jump."""
    code = src.code
    object_like = {n for n, ds in src.defines.items() if any(not _function_like(d) for d in ds)}
    constant = _constant_macros(src, object_like)

    def is_named(k):
        """E2: whether code[k] is a name other than that of an object-like macro of the file, or of a constant
        function-like macro of the file that a ( follows (its call)."""
        x = code[k].text
        return code[k].kind == "name" and x not in object_like and not (
            x in constant and k + 1 < len(code) and code[k + 1].text == "(")

    no_return = src.no_return
    closer, places, functions, tops = {}, {}, {}, []
    labels = {}   # {index of a : that ends a label: index of the label's first token}
    # {index of a : after a name of a macro of the file where a label would stand: index of that name}; no label
    # (E1, E3), but the constant condition over the statement it starts goes on past it (E2), as past a label's
    colons = {}
    # [each _DoMacro], in the order of the file (E2, _do_macro)
    do_macros = []
    # {index of a ) that ends the head of an if, while or for, or of a switch; or of an else: the nearest constant
    # condition over the statement after it, as (the word the sentence names, its token)}
    heads, switches, elses = {}, {}, {}
    dead = [None] * len(code)   # that of the statement each token starts, through a ), an else or a label
    parens, blocks = [], [_CBlock(None, None, 0)]
    case = None   # after a case that starts a statement: its _Case
    began = False   # whether the token before starts a statement
    done_do = closed = None   # the index of the } of the last do's block; the _Closed of the last )
    last_label = -1   # the index of the : of the last label

    def leaves(k, block):
        """Take the token at k, a jump, as the last that leaves block, unless the block is the file's scope, or the
        jump is the body of a head or of else or do."""
        q = code[k - 1].text if k else None
        if block is not blocks[0] and k - 1 not in heads and q not in ("else", "do"):
            block.jump = k

    for j, t in enumerate(code):
        block, x, p = blocks[-1], t.text, j - 1
        inside = len(parens) > block.base
        dead[j] = (heads[p] if p in heads else switches[p] if p in switches else elses[p] if p in elses
                   else dead[labels[p]] if p in labels else dead[colons[p]] if p in colons
                   else dead[p] if j and code[p].text == "do" else None)
        begins = j > 0 and not inside and (code[p].text in (";", "{", "}", "else", "do") or p in heads or p in labels)
        if case is not None and len(parens) == case.depth and x in ("?", ":", ";", "{", "}"):
            if x == "?":
                case = case._replace(questions=case.questions + 1)
            elif x == ":" and case.questions:
                case = case._replace(questions=case.questions - 1)
            else:
                if x == ":":
                    labels[j], last_label = case.start, j
                case = None
        elif (x == ":" and began and code[p].kind == "name" and block.brace is None
              and (code[p].text not in _C_KEYWORDS or code[p].text == "default")):
            if code[p].text in src.defines:   # a macro of the file can be any token, enum E among them: no label
                colons[j] = p
            else:
                labels[j], last_label = p, j
        elif x == "case" and begins and block.brace is None:
            case = _Case(j, 0, len(parens))
        if t.kind == "name" and x in _JUMPS:
            leaves(j, block)
        elif x == "else" and not inside:
            keyword, condition, outer = block.ifs.pop() if block.ifs else (None, None, None)
            elses[j] = (("if", keyword) if keyword is not None and _kills(condition, "else", src) else None) or outer
        elif x == "do" and not inside and j + 1 < len(code) and code[j + 1].text != "{":
            block.dos.append(_OpenDo(len(block.ifs), j))   # a do with no braces: its body is one statement
        elif x == "while" and not inside and block.dos and code[p].text in (";", "}") and done_do != p:
            # that do's while, after the ; or the } that ends its body (a body that names a macro of the file is
            # _do_macro's): no else after it pairs with an if of the do's body
            del block.ifs[block.dos.pop().ifs:]
        if t.kind == "name" and _other_macro(src, x) and (do := next((b.dos[-1].do for b in reversed(blocks)
                                                                        if b.dos), None)) is not None:
            do_macros.append(_DoMacro(do, j))   # the innermost open do, of this block or of a block around it
        if x == "(":
            if p >= 0 and code[p].kind == "name":
                if code[p].text in src.defines:   # a call of a macro of the file, whose place _run_problem reads
                    # a call inside a ( is E1's paren rule's (_run_problem), so its start here is the token before it
                    start = (None if began else ("first", None) if p == 0
                             else ("colon" if code[p - 1].text == ":" else "token", code[p - 1]))
                    jump = code[block.jump] if block.jump is not None and block.jump > last_label else None
                    places[p] = _CPlace(block.brace, start, dead[p] or block.dead, jump)
                if code[p].text in no_return:
                    leaves(p, block)
            heading = p >= 0 and (code[p].text in _HEADS or code[p].text == "switch") and done_do != p - 1
            parens.append(_Group(j, p if heading else None, p >= 0 and code[p].text in constant))
        elif x == ")" and parens:
            g = parens.pop()
            closer[g.open], closed = j, _Closed(j, g.open)
            if g.keyword is not None:
                word = code[g.keyword]
                condition = (g.middle if word.text == "for" and g.semicolons == 2 else g.whole).condition()
                if word.text == "switch":
                    switches[j] = (("switch", word) if _kills(condition, "switch", src) else None) or dead[g.keyword]
                else:
                    heads[j] = ((word.text, word) if _kills(condition, "then", src) else None) or dead[g.keyword]
                    if word.text == "if":
                        block.ifs.append((word, condition, dead[g.keyword]))
            if len(parens) > block.base:
                outer = parens[-1]
                for tokens in (outer.whole,) + ((outer.middle,) if outer.semicolons == 1 else ()):
                    tokens.add(code[g.open], g.whole.named and not g.constant, 2)
            elif g.whole.named and not g.constant and block.group is not None:
                block.group.name()
        elif x == "{":
            body = len(blocks) == 1 and closed is not None and closed.close == p   # a function's body
            function = (code[closed.open - 1] if body and closed.open > 0 and code[closed.open - 1].kind == "name"
                        else None)
            do = p >= 0 and code[p].text == "do"
            compound = begins or p in switches or body
            blocks.append(_CBlock(dead[j] or block.dead, block.jump, len(parens), do, function, j,
                                  block.brace if compound else t, parens[-1] if inside else block.group))
        elif x == "}":
            if len(blocks) > 1:
                b = blocks.pop()
                done_do = j if b.do else done_do
                if b.function is not None:
                    functions.setdefault(b.function.text, []).append((b.function, b.start + 1, j))
                if len(blocks) == 1:
                    tops.append(_Top(b.start, j))
        elif inside:
            g = parens[-1]
            if x == ";":
                g.semicolons += 1
            else:
                named = is_named(j)
                g.whole.add(t, named)
                if g.semicolons == 1:
                    g.middle.add(t, named)
        elif block.group is not None and is_named(j):
            block.group.name()   # a name in a block inside a ( (E2)
        began = begins
    return closer, places, functions, tops, do_macros


def _not_bare_trap(src, name):
    """Why name, which a range calls, is no bare trap macro of the file src, as the sentence "the range calls NAME,
    and <reason>"; None when it is one.  The reader fails closed: name is one only when each of these holds, and the
    reason is the first that does not, in this order (B): B1 the file #defines it exactly once (every #define counts);
    B4 it is function-like (its name followed by ( with no space), with exactly one parameter p, and its body is do {
    if ( ! ( p ) ) __builtin_trap ( ) ; } while ( 0 ), token for token; B5 p is none of the body's other names (do,
    if, while, __builtin_trap); B6 the file #defines none of those four names, anywhere.  _bare_trap_reason asks it once
    for each name (its time grows with the #define's length).  A #define of another C keyword is _trap_problem's to
    judge (trap_source_problem)."""
    defs = src.defines.get(name, ())
    macro = "the range calls %s, and " % name
    if len(defs) != 1:
        return macro + "%s is defined %d times" % (name, len(defs))
    d, = defs
    if (p := _bare_trap_parameter(d)) is None:
        return macro + "%s is defined otherwise than as %s" % (name, BARE_TRAP)
    if p in _BARE_TRAP_NAMES:
        return macro + "%s's parameter %s is also a name of its body, so the macro calls no trap" % (name, p)
    if (body := src.body_name_defined) is not None:
        return macro + "the file #defines %s at line %d, a name the bare trap's body uses" % (
            body.defined_name.text, body.line)
    return None


def _bare_trap_reason(src, name):
    """_not_bare_trap's reason for name in the plain file src, judged the first time a name is asked and kept in
    src.bare_trap_reasons."""
    if name not in src.bare_trap_reasons:
        src.bare_trap_reasons[name] = _not_bare_trap(src, name)
    return src.bare_trap_reasons[name]


def _other_macro(src, name):
    """Whether name is a macro the plain file src #defines other than a bare trap macro (_bare_trap_reason)."""
    return name in src.defines and _bare_trap_reason(src, name) is not None


def _call_problem(src, call, last, every_build=True):
    """Why call, of a bare trap macro of the file src (_not_bare_trap gives None for its name), in a range that ends
    on line last, is no call that the preprocessor expands as that macro in every build, as the sentence "the range
    calls NAME at line L, and <reason>"; None when it is one.  The reader fails closed: the call is one only when each
    of these holds, and the reason is the first that does not, in this order (C): C1 the call's name stands below the
    macro's #define; C2 no directive stands between the #define and the line last but a #define of another name; C3
    no directive stands between the call's name and its (; C4 the call stands at parenthesis depth 0 in every build:
    no ( of the code tokens, counted from the start of the file, is open at it (inside one, it may be another macro's
    argument, which that macro drops or makes a string of; a do { ... } while (0) stands inside parentheses otherwise
    only in a GNU statement expression), each directive of the file balances its own parentheses (a #define those
    after its name), and so do the code tokens of the whole file (a ) that closes no ( of the code closes one that a
    macro the file does not #define opens, maybe before the call); and each directive balances its own braces, and
    so do the code tokens of the whole file (a { that a macro opens and a } of the file closes, or the reverse, makes
    the reader close another block than a build does, so E1 and E3 would read the wrong block).

    every_build=False checks C1 and C3 only, and C1 only where no #include stands above the call's name
    (_included_above: the file it reads can #define the macro above the call): the call then calls the bare trap macro
    in some build (calls_bare_trap)."""
    name = call.name.text
    d, = src.defines[name]   # one, since the macro is a bare trap macro (B1)
    at = "the range calls %s at line %d, and " % (name, call.name.line)
    if not _below_definition(src, call.name) and (every_build or not _included_above(src, call.name)):
        return at + "the call stands above its #define at line %d, where %s is not yet that macro" % (d.line, name)
    if every_build and (x := _directive_between(src, d, last)) is not None:
        return at + "the #%s at line %d stands between its #define at line %d and the end of the range" % (
            x.word, x.line, d.line)
    if (x := _directive_in_call(src, call)) is not None:
        return at + "the #%s at line %d stands between its name and its (" % (x.word, x.line)
    if not every_build:
        return None
    if call.opener is not None:
        return at + _INSIDE_PAREN % call.opener.line
    for word, directive, code, opening in (
            ("parentheses", src.unbalanced_directive, src.unbalanced_code, "("),
            ("braces", src.unbalanced_directive_braces, src.unbalanced_code_braces, "{")):
        if (x := directive) is not None:
            what = "#define of %s" % x.defined_name.text if x.defined_name is not None else "#" + x.word
            return at + "the %s of the %s at line %d do not balance" % (word, what, x.line)
        if (x := code) is not None:
            return at + "the %s of the file do not balance: the %s at line %d %s" % (
                word, x.text, x.line, "is still open at the end of the file" if x.text == opening
                else "closes no " + opening)
    return None


def _bare_trap_call(src, first, last):
    """The name of the first call on the physical lines first..last that calls a bare trap macro in some build (B,
    _not_bare_trap, then C1 and C3, _call_problem with every_build=False, which skips C1 below an #include), or None;
    None in a file that is not plain."""
    if src.unreadable is not None:
        return None
    for c in src.calls(first, last):
        name = c.name.text
        if _bare_trap_reason(src, name) is None and _call_problem(src, c, last, every_build=False) is None:
            return name
    return None


def _ending_token(body, k, src, own=None):
    """D: the text of body[k] when it is a name of _TRAP_BUILTINS or _ENDING_CALLS; else None.  (own, the macro
    whose replacement body is, is _no_return_mark's.)"""
    t = body[k]
    return t.text if t.kind == "name" and (t.text in _TRAP_BUILTINS or t.text in _ENDING_CALLS) else None


def _control_token(body, k, src, own=None):
    """E4: the text of body[k] when it is a keyword of _CONTROL_NAMES or ?, the first of the two tokens of && or ||
    (two & or two | in a row, with or without a blank between), or the name of a function that does not return, E3's
    (_CSource.no_return: _NO_RETURN and the functions the file declares not to return); else None.  (own, the macro
    whose replacement body is, is _no_return_mark's.)"""
    t = body[k]
    if (t.kind == "name" and (t.text in _CONTROL_NAMES or t.text in src.no_return)) or t.text == "?":
        return t.text
    if t.text in ("&", "|") and k + 1 < len(body) and body[k + 1].text == t.text:
        return t.text * 2
    return None


def _no_return_mark(body, k, src, own=None):
    """E3: the text of body[k] when it is a no-return mark in the replacement list body of the macro own (None for
    another body); else None.  It is one when it is a name of _NO_RETURN_MARKS that the file src does not #define, or
    that is own itself, since C does not expand a macro's own name again inside its replacement (C11 6.10.3.4p2;
    #define noreturn __attribute__((noreturn)) leads to a mark).  A name the file #defines otherwise is no mark by
    itself: _leading_macros follows its replacement, as any macro's.  Such a name after a . or a -> is a member and no
    mark (#define IS_NR(f) ((f)->noreturn)), and one that a ( follows is a call and no mark (#define CALL_NR(x)
    noreturn(x)), but for _Noreturn, a keyword and never a name (C11 6.4.1), and for a name after a ( or a , which
    may stand inside an __attribute__'s parentheses (__attribute__((noreturn())), where noreturn( is the attribute):
    the reader does not track those parentheses in a replacement list, so it keeps that name as a mark and fails
    closed."""
    t = body[k]
    if t.kind != "name" or t.text not in _NO_RETURN_MARKS or (t.text in src.defines and t.text != own):
        return None
    before = body[k - 1].text if k else None
    if before == "." or (before == ">" and k > 1 and body[k - 2].text == "-" and body[k - 2].end == body[k - 1].start):
        return None
    if t.text != "_Noreturn" and before not in ("(", ",") and k + 1 < len(body) and body[k + 1].text == "(":
        return None
    return t.text


def _leading_macros(src, kind):
    """The macros of the file src whose replacement leads to a token of kind, "ends" (_ending_token, D), "control"
    (_control_token, E4) or "noreturn" (_no_return_mark, E3), and for "ends" the functions the file defines
    (_CSource.functions) whose body leads to one: {("macro" or "function", name): its _CLead}, found once for each
    kind and kept in src.leads.  A replacement list (_replacement_list) or a body leads to such a token when it holds
    one, or the name of a macro, or for "ends" of a function, that leads to one.  Nothing leads anywhere through the
    name of a bare trap macro: for "ends", a call of it ends the process through that macro, never another way, in a
    range or in a body or replacement list; for "control", that macro is one whole statement, so it makes no other
    code conditional.  Each replacement list and body is read once, and each is reached once from those that name it
    (a name is found once, so a chain of names that comes back to itself ends), so the time is linear in the size of
    the file, however long a chain of names is."""
    if kind in src.leads:
        return src.leads[kind]
    base = {"ends": _ending_token, "control": _control_token, "noreturn": _no_return_mark}[kind]
    nodes = [("macro", name, d.line, _replacement_list(d)[0]) for name, defs in src.defines.items() for d in defs]
    if kind == "ends":
        nodes += [("function", name, t.line, src.code[lo:hi]) for name, defs in src.functions.items()
                  for t, lo, hi in defs]
    found, todo = {}, []
    holders = {}   # {(kind, name): [(a macro or function whose replacement or body holds the name, its line, token)]}
    for what, name, line, body in nodes:
        holder = (what, name)
        if holder in found:
            continue
        for k, t in enumerate(body):
            if (token := base(body, k, src, name if what == "macro" else None)) is not None:
                found[holder] = _CLead(line, None, None, token)
                todo.append(holder)
                break
            if t.kind != "name":
                continue
            if _other_macro(src, t.text):
                holders.setdefault(("macro", t.text), []).append((holder, line, t))
            if kind == "ends" and t.text in src.functions:
                holders.setdefault(("function", t.text), []).append((holder, line, t))
    while todo:
        held = todo.pop()
        for holder, line, t in holders.pop(held, ()):
            if holder not in found:
                found[holder] = _CLead(line, t, held[0], found[held].token)
                todo.append(holder)
    src.leads[kind] = found
    return found


def _use(t, what, lead, subject="the range"):
    """The sentence of D or E4 for the token t, the name of a macro or a function (what) of _leading_macros, whose
    entry is lead (_CLead); subject names where t stands (the range, or for E4 the range's function before it)."""
    use = "%s also %s %s at line %d, a %s whose %s holds %s (its %s at line %d)" % (
        subject, "uses" if what == "macro" else "calls", t.text, t.line, what,
        "replacement" if what == "macro" else "body", lead.token if lead.via is None else lead.via.text,
        "#define" if what == "macro" else "definition", lead.line)
    if lead.via is None:
        return use
    return use + ", and %s's %s leads to %s" % (
        lead.via.text, "replacement" if lead.via_what == "macro" else "body", lead.token)


def _other_end(src, first, last):
    """D: why the code tokens on the physical lines first..last of the plain file src (_CSource.span) can end the
    process otherwise than through a bare trap macro, at the first token in the order of the file that is a name of
    _TRAP_BUILTINS, a call of a name of _ENDING_CALLS (the name, and ( as the next code token, as _CSource.calls reads a
    call), the name of a macro the file #defines, other than a bare trap macro, whose replacement leads to one of those
    names (_leading_macros, "ends", with or without a ( after the name), or a call of a function the file defines
    whose body leads to one; else None."""
    code, (lo, hi) = src.code, src.span(first, last)
    for j in range(lo, hi):
        t = code[j]
        if t.kind != "name":
            continue
        call = j + 1 < len(code) and code[j + 1].text == "("
        if t.text in _TRAP_BUILTINS:
            return "the range also holds %s at line %d" % (t.text, t.line)
        if t.text in _ENDING_CALLS and call:
            return "the range also calls %s at line %d" % (t.text, t.line)
        if _other_macro(src, t.text) and (lead := _leading_macros(src, "ends").get(("macro", t.text))) is not None:
            return _use(t, "macro", lead)
        if call and t.text in src.functions and (
                lead := _leading_macros(src, "ends").get(("function", t.text))) is not None:
            return _use(t, "function", lead)
    return None


def _control_uses(src):
    """E4: the index in code of each name, in the order of the file, of a macro the file #defines whose replacement
    leads to a keyword of _CONTROL_NAMES, ?, && or ||, or the name of a function that does not return (_control_token;
    _leading_macros, "control"), outside the arguments of a call of a bare trap macro, which are the check's own.  A
    bare trap macro's name is none of them.  Found in one pass over the code the first time E4 asks, and kept in
    src.control_uses."""
    if src.control_uses is None:
        code, leads, uses, j = src.code, _leading_macros(src, "control"), [], 0
        while j < len(code):
            t = code[j]
            if t.kind == "name" and _other_macro(src, t.text):
                if ("macro", t.text) in leads:
                    uses.append(j)
            elif t.kind == "name" and t.text in src.defines and (end := src.closer.get(j + 1)) is not None:
                j = end + 1   # past the arguments of a call of a bare trap macro
                continue
            j += 1
        src.control_uses = uses
    return src.control_uses


def _first_in_function(src, indexes, lo, hi):
    """The place in indexes (indexes in code, in the order of the file) of the first one from lo, the index in code of
    the first token of a range of the plain file src, or from the { of the block at the file's scope (a function's body)
    that holds that token when one does (_CSource.tops), to hi, the range's end (lo and hi as _CSource.span gives them),
    else None.  E2 (_do_macro) and E4 (_control_macro) read a range so, with its function's lines before it.  Two binary
    searches."""
    k = bisect.bisect_right(src.top_starts, lo) - 1
    start = src.tops[k].open + 1 if k >= 0 and src.tops[k].close >= lo else lo
    i = bisect.bisect_left(indexes, start)
    return i if i < len(indexes) and indexes[i] < hi else None


def _control_macro(src, first, last):
    """E4: why a macro that the range first..last of the plain file src, or its function before it, names can make a
    call conditional or end its block, at the first such name (_control_uses) from the start of the range's function
    to the range's end (_first_in_function); else None.  A use above the range reaches the calls in it: #define BAIL
    return 0, then BAIL; on the line above CHECK(b); CHECK(x);."""
    uses = _control_uses(src)
    lo, hi = src.span(first, last)
    i = _first_in_function(src, uses, lo, hi)
    if i is None:
        return None
    t = src.code[uses[i]]
    return _use(t, "macro", _leading_macros(src, "control")[("macro", t.text)],
                "the range" if uses[i] >= lo else "the range's function, before the range,")


def _do_macro(src, first, last):
    """E2 (trap_source_problem, which gives the reason): the first _DoMacro (_CSource.do_macros) from the start of the
    range's function to the range's end (_first_in_function), as a sentence; else None."""
    i = _first_in_function(src, src.do_macro_names, *src.span(first, last))
    if i is None:
        return None
    m = src.do_macros[i]
    name = src.code[m.name]
    return ("the do with no braces at line %d names %s, a macro of the file, in its body at line %d, so the reader "
            "cannot tell where the do's body ends" % (src.code[m.do].line, name.text, name.line))


def _run_problem(src, call, calls, first, last):
    """D, then E4, E1, E2 and E3 (trap_source_problem) for the range first..last of the plain file src, as the sentence
    "the range calls NAME at line L, and <reason>"; None when each holds.  call: the first call of the range that
    passes B and C, which D and E4 name; calls: each call of the range that passes B, in the order of the file, which
    E1, E2 and E3 judge, each rule for every call before the next rule, with their places in the code
    (_CSource.places).  E1 judges each call in turn: first that no ( of the code is open at it (C4's test,
    _CCall.opener, with C4's sentence), then that each { around it opens a compound statement (_CPlace.brace), then
    that it starts its statement."""
    def at(c):
        return "the range calls %s at line %d, and " % (c.name.text, c.name.line)

    why = _other_end(src, first, last) or _control_macro(src, first, last)
    if why is not None:
        return at(call) + why
    for c in calls:
        place = src.places[c.at]
        if c.opener is not None:   # the paren rule: no call of the macro inside a ( the file shows
            return at(c) + _INSIDE_PAREN % c.opener.line
        if place.brace is not None:   # the brace rule: each { around the call opens a compound statement
            return at(c) + "the call stands inside the { at line %d, which opens no compound statement" % (
                place.brace.line)
        if place.start is not None:
            what, t = place.start
            return at(c) + "the call does not start its statement: " + (
                "no token stands before it" if what == "first"
                else "the : before it at line %d ends no label" % t.line if what == "colon"
                else "the token %s at line %d stands before it" % (t.text, t.line))
    if (why := _do_macro(src, first, last)) is not None:
        return at(calls[0]) + why
    for c in calls:
        if (dead := src.places[c.at].dead) is not None:
            word, t = dead
            return at(c) + "the call stands under the constant condition of the %s at line %d" % (word, t.line)
    for c in calls:
        if (t := src.places[c.at].jump) is not None:
            return at(c) + ("the call stands after the %s at line %d, in a block that holds both, so the call may "
                            "never run" % (t.text if t.text in _JUMPS else "call of " + t.text, t.line))
    return None


def _trap_problem(src, first, last):
    """trap_source_problem of the read file src: A, then the calls of the range of names the file #defines, in the
    order of the file.  In a file that #defines a C keyword (keyword_defined), a call that passes B (_not_bare_trap)
    gets the keyword sentence as its B reason and is not judged by C.  When a call passes B and C (_call_problem), the
    reason of D and E for the first such call (_run_problem), or None; else the C reason of the first call that passes
    B; else, when no call passes B, the B reason of the first call; else, with no such call, that the range calls no
    bare trap macro."""
    if src.unreadable is not None:
        return "the file cannot be read as plain C: %s" % src.unreadable
    expansion = macro = None   # the C reason of the first call that passes B, and the B reason of the first call
    bare, passed = [], None    # each call that passes B, and the first that passes C too
    for call in src.calls(first, last):
        name = call.name.text
        if name not in src.defines:
            continue
        why = _bare_trap_reason(src, name)
        if why is None and (k := src.keyword_defined) is not None:   # trap_source_problem's keyword rule
            why = "the range calls %s, and the file #defines %s at line %d, a keyword, which the reader reads by its " \
                  "spelling" % (name, k.defined_name.text, k.line)
        if why is not None:
            macro = macro or why
            continue
        bare.append(call)
        if passed is None:
            why = _call_problem(src, call, last)
            if why is None:
                passed = call
            expansion = expansion or why
    if passed is not None:
        return _run_problem(src, passed, bare, first, last)
    return expansion or macro or "the range calls no macro defined once as %s" % BARE_TRAP


def trap_source_problem(text, first, last):
    """None when the lines first..last (1-based, inclusive) of the C or C++ source text show the source part of the
    evidence of live: code (docs/facts.md, "A check"), else one sentence that says why not.

    The reader fails closed: it reads a plain source form only, with no macro expanded and no condition evaluated,
    and refuses a file or a range that holds anything else.  The conditions, in the order they are checked; the first
    that fails gives the sentence.

    A, the file is plain C (_CSource), else "the file cannot be read as plain C: <construct> at line N".  The reader
    is an allow-list: it takes the tokens of C11's translation phase 3 and no others (_C_TOKEN: blanks are spaces and
    tabs, a line ends in a line feed, a name is of ASCII letters, digits and _), each only in the forms the rules
    below leave, and refuses everything else.  This is the one list of those rules, each with its reason, in the
    order they are checked (A6b, A6c, A6d and A6e after A6, A13 last); each has a predicate of its own:
      A1  no byte-order mark, anywhere: gcc skips one at the very start of a file and reads one anywhere else as a
          character of a name (C11's Annex D takes U+FEFF), so that U+FEFF and CHECK are one name to gcc (outside
          comments and literals A6e would refuse one too, as an other token; A1 names it, anywhere);
      A2  no carriage return that no line feed follows (a CR LF line end is one line end): gcc ends a line there,
          in a // comment too, so what follows is code to gcc and the rest of the comment to the reader (for // x, a
          lone carriage return and CHECK(x == 1); on one line, gcc -E -std=c11 and -std=gnu17 expand the call);
      A3  no trigraph, anywhere (in a comment or a literal too): translation phase 1, before any other, replaces it
          by its character only in a compiler's ISO mode, which the text does not show;
      A4  no backslash that blanks (spaces, tabs, form feeds, vertical tabs) and the line end follow: gcc and clang
          join the next line to it, as they join a backslash at the end of a line;
      A5  no comment or literal that does not end: the reader stops at it, where gcc reads on (it reads a quote that
          does not close as a character alone, with a warning, and the next line as tokens again);
      A6  no raw string, of any prefix (one that does not end is A5's): C++ reverts a line splice inside one, and gcc
          reads R"(...)" in a C file as one in its GNU modes but as the name R and a string in its ISO modes;
      A6b no number that holds a ': C23 and C++14 read it as a digit separator, C17 and C++11 as the start of a
          character literal;
      A6c no // comment whose text holds /*: C90 has no // comments, so it reads // as two slashes and that /* as
          the start of a block comment;
      A6d an #include holds #include, then one plain header name, <...> or "..." of one or more letters, digits and
          _ - . / with no // in it, and nothing else but blanks and comments after it (so no macro name as its
          operand): a compiler reads a header name as one token, with no comment and no escape in it, so a
          comment, a quote or a raw string the reader reads in it or after it can hide code (gcc reads #include
          <x/*y> as the file x/*y, where the reader reads a comment, and #include <.//stddef.h> R"( as that file
          and, in its GNU modes, a raw string that hides the lines below it, where the reader reads a // comment);
          the reader's tokens of a plain header name lie inside it and end at its closing > or ", where the
          compiler's one token ends, so after it the two read the same tokens; and a macro name as the operand
          stands for another macro's text;
      A6e outside comments and literals, only ASCII letters, digits and _, spaces, tabs, line ends (a carriage return
          directly before a line feed included) and the punctuator characters [ ] ( ) { } . - + & * ~ ! / % < > =
          ^ | ? : ; , #: gcc reads a character above U+007F as part of a name by C11's Annex D (U+00B7, U+200D and
          the combining marks), a universal character name (\\u, \\U, and gcc 14's named \\N{...}) as that
          character, and $ as part of a name, so a call the reader sees can be another macro's name to the
          compiler; it reads a form feed or a vertical tab as a blank; and a backslash is a stray character to it
          but at the end of a line, where phase 2 takes it (_spliced; A4, A10);
      A7  no digraph (%: %:%: <: :> <% %>) outside comments and literals: the reader does not read it as the
          punctuator it is (%:if opens a group);
      A8  none of the names _Pragma, __has_include, __has_include_next and __has_embed anywhere outside comments and
          literals, in code or in a directive (a #define's body included): _Pragma makes a pragma of a string
          literal, in a macro too, and a pragma can end a macro (pop_macro) or do what else the reader does not
          follow; the other three take a header name, which a compiler reads as one token, so a comment or a quote
          the reader reads in it can hide code (gcc reads <a/*b> as one header name in __has_include /**/
          (<a/*b>), and in HI(<a/*b>) under #define HI __has_include);
      A10 no line splice but on the lines of a #define, the one place where the reader takes one: a splice makes one
          logical line of two physical ones, so that a name, a comment or a literal runs on over a line the range's
          physical lines count apart;
      A11 only a string or character literal with no encoding prefix (L, u, U, u8), whose reading is the language's
          and its mode's (u8'x' is one character constant in C23 and C++17, and before them the name u8 and 'x'),
          and with no ASCII letter, digit or _ directly after it, which C++ reads with the literal as one
          user-defined literal (C++11 [lex.pptoken]: "" _check(x) calls the macro _check, ""_check(x) does not);
      A12 no directive but #define and #include, anywhere in the file: the null directive, a directive whose first
          token is no name (a line marker, # 1 "a.c", among them), and #if, #ifdef, #ifndef, #elif, #elifdef,
          #elifndef, #else, #endif, #undef, #pragma, #line, #error, #warning, #embed, #include_next, #import,
          #assert and every other directive are refused, since the reader follows only those two and evaluates no
          condition, and any other can do what it does not follow: a conditional directive makes code depend on a
          condition, and its branches count their parentheses otherwise than any build; #undef ends a macro; a
          #pragma can end one too (pop_macro), or do what else the reader does not follow; #line and a line marker
          give the code after them other lines than the file's; #embed reads a file into the text, and
          #include_next and #import read one by rules of their own; and #assert makes a predicate that #if tests
          (B and C rely on a file with no conditional directive and no #undef);
      A13 no ## at the start or the end of a #define's replacement list, which has no operand on that side (gcc refuses
          it in a #define it reads), and none that begins a paste chain there (x ## y ## z begins at its first ##) whose
          left operand is a parameter (__VA_ARGS__ and a __VA_OPT__ group too), which can be anything or nothing (gcc
          builds _Pragma and __has_include from CAT(_Pra, gma) and CAT(__has_, include) under #define CAT(a, b) a ## b),
          or a name that is a prefix of one of _SPELLED_NAMES (_Pragma, __has_include, __has_include_next and
          __has_embed, A8's; the names of BARE_TRAP's body; the names D, E3 and E4 read by their spelling, which their
          entries below list, with __noreturn__, __attribute and __declspec, which E3 reads (_no_return_functions); and
          defined, for the reason _SPELLED_NAMES gives), of a name the file #defines, or of a name that a ( follows in
          the code, also with a line end, a comment or a directive between them, or inside one directive (a function the
          file defines, declares or calls, whose name D, E3 and E4 read: #define BOOM bo ## om() calls boom, whose body
          may abort): a pasted name's spelling begins with that operand's, and a rule that reads a name by its spelling
          (A8, B6, D, E3, E4, the calls a range makes) does not see a pasted one (under #define BAIL re ## turn, BAIL;
          is a return that E4 would not see); and none whose left operand is a punctuator that can begin a longer one
          (all but ( ) [ ] { } ; , ~ ?), which ## can join into a punctuator the reader reads otherwise (& ## & makes
          &&, which E4 reads; < ## % makes the digraph <%, which is {, and : ## > makes :>, which is ], so a #define's
          braces would not balance as the reader counts them); and none whose left operand is a number, which ## can
          join with a name into another number (under #define Z() 0 ## x0, if (Z()) holds the constant 0x0, which E2
          reads, where E2 sees a name it does not judge); and none whose left operand is a literal prefix, L, u, U or
          u8, or R or one of these with R after it, and no ## whose right operand is a string or character literal,
          which ## can join with a prefix into a literal that A11 or A6 refuses written out (L ## 'a' makes L'a', u8 ##
          "a" makes u8"a", and R ## x makes a raw string under gnu17 with "(a)" for x); a punctuator that begins no
          longer one or a literal as the left operand pastes no such token, and a name that is no such prefix cannot
          paste one of them.
    The plain text is read as translation phases 2 and 3 read it: a splice joins the next line, each character
    keeping its physical line; a comment is a space; a string or character literal (with its escapes) is one token,
    which never matches a name.  A directive is a logical line whose first token is #.  The reader reads the text as
    C: for live: code, check_trap_checks gives it only a .c file, which the build compiles as C, and refuses a source
    copy of any other name unread.

    Then each call in the range of a name the file #defines (a token outside directives that names it, on a line of
    the range, whose next token outside directives is (), in the order of the file, is judged: B (_not_bare_trap), the
    name is a bare trap macro (defined exactly once, as a function-like macro with one parameter and BARE_TRAP's body
    token for token, the parameter none of the body's other names, in a file that #defines none of them, since such a
    #define changes what that body expands to wherever it stands), and the file #defines no C keyword (_trap_problem:
    the reader reads each keyword by its spelling, as it reads else in if (c) x; else CHECK(b); under #define else
    struct S, and calls_bare_trap does not ask it, since a #define of a keyword that B6 does not name changes nothing
    of what the macro does);
    then, for a call whose name passes B, C (_call_problem), the preprocessor expands the call as that macro in every
    build (below its #define, no directive between the #define and the range's end but a #define of another name, no
    directive between its name and its (, at parenthesis depth 0 in every build, in a file whose directives each balance
    their ( and ) and their { and }, and so does its code).  When no call passes B and C, the sentence is the C reason
    of the first call whose name passes B (so DBG(CHECK(x)) is refused for where CHECK's call stands, whatever DBG is);
    when no call's name passes B, the B reason of the first call; with no such call, that the range calls no bare trap
    macro.  A name with no #define in the file (a function, or a macro of a header the file includes) is not followed.

    When a call passes B and C, the range must also pass D and E (_run_problem), which read the code tokens (those of
    the lines that are no directive, comments left out), in this order: D, then E4, E1, E2 and E3.  D reads the
    range's tokens; E4 reads them and those of the range's function before it, and comes before E1 so that its
    sentence names the macro, not the token before the call.  Each reason is "the range calls NAME at line L, and
    <reason>": for D and E4, L is the line of the first call that passes B and C; E1, E2 and E3 judge every call of
    the range whose name passes B, C or not, in the order of the file, each rule for every call before the next rule,
    and L is the line of the call that fails (E2's do rule, _do_macro, judges the range, not one call: L is the line of
    the first call that passes B).  The reason they share: the binary part accepts the range when any conditional branch
    whose row names one of its lines reaches a trap.  So the range may give the binary no branch to a trap but the
    macro's, and each call of the macro in it must have a branch of its own: a call that cannot run, or that another
    macro can make conditional, has none.  The rules are a fixed list: they refuse the forms they name, and they do not
    prove that each call can run.  They read the file alone, each fails closed, and anything outside them is the facts
    review's (docs/facts.md, "A check"): any other way the range can end the process (a trap through a header's macro or
    function, raise, exit) or keep a call from running: a jump under a condition that always holds, or a jump that is a
    do's body, as in if (1) return; CHECK(b);, while (1) return 1; CHECK(b); and do return 1; while (0); CHECK(b);,
    whose jump E3 does not count as the body of a head; a loop that never ends (for (;;) ; CHECK(b);); an inner block or
    a switch whose every path jumps ({ return; } CHECK(b);); a label that no goto names (return; L: CHECK(b);); a call
    before the first label of a switch body; and a jump inside a statement expression (y = ({ return 0; 1; });
    CHECK(b);).  Anything a macro of a header or of the compile command supplies (any brace or parenthesis, whether it
    pairs with a macro's or with the file's, a jump such as return or break, a label, or a redefined C keyword), and a
    call of a function that does not return but that E3 does not read as declared so (one that loops forever), is the
    facts review's.  A condition that the compiler folds to false and the reader cannot see (a const variable, an enum
    constant, sizeof, x && 0) is left to the binary part and to the facts review.  A call that the compiler removes
    because its condition is always true can never fail, so it makes no false claim.
      D   the range ends the process only through that macro (_other_end): it holds no name of _TRAP_BUILTINS
          (__builtin_trap, __builtin_debugtrap, __builtin_verbose_trap), no call of abort, __builtin_abort or assert
          (the name, and ( as the next code token), no name of a macro the file #defines, other than a bare trap
          macro, whose replacement leads to one of those names (with or without a ( after the name), and no call of
          a function the file defines whose body leads to one, through the file's other #defines and functions too
          (_leading_macros, "ends"; a call of a bare trap macro is never another way, in the range or in a body or
          replacement list it reads).  Another trap on the range's lines gives the binary a branch to a trap that is not
          the check's (the CI/CD lane's if (x == 2) __builtin_trap(); beside a call of CHECK).  D reads one call form,
          name (, and one definition form of a function of the file, <specifiers> name ( ... ) {; a K&R definition, a
          parenthesised declarator (void (die)(void) { abort(); }), a definition of a function that returns a function
          pointer, a definition whose name or whole text a macro makes (void NAME(void) { under #define NAME die), a
          function defined inside another (GNU C's nested functions; D reads the definitions at the file's scope), and a
          parenthesised callee ((abort)();) are the facts review's.  The sentence names the first such token in the
          order of the file;
      E1  each call stands inside no ( that the file shows, in a compound statement, and starts its statement
          (_statements).  First, no ( of the code tokens is open at it, counted from the start of the file (C4's
          test, _CCall.opener, for every call, with C4's sentence "the call stands inside the parenthesis that opens at
          line N, so it may be an argument of another macro").  The macro's replacement is a statement, so a call of
          it can stand in an expression only inside a GNU statement expression ({ ... }), where a &&, || or ?: around
          it, or another macro, can keep it from running: each such call is refused.  Second, each { around it, at any
          depth, opens a compound statement: a function's body (a { at the file's scope after a )) or a block that
          starts a statement (after ;, {, }, a label's or a case's :, else, do, or the ) of an if's, a while's, a
          for's or a switch's head); else "the call stands inside the { at line N, which opens no compound
          statement", naming the innermost such {.  Any other { (an initializer's, a compound literal's, a statement
          expression's, a struct body's) can stand in an expression whose ( a macro of a header opens (LP { ... } RP
          under #define LP ( there) or in a clang block ^{ ... }(), and each block inside it keeps it.  Third, the
          code token before its name is ;, {, }, else, do, a : that ends a label, or the ) that ends the head of an
          if, while or for.  A label is a name and a :, or a case, its expression and the first : after it outside
          its ( that no ? pairs with, at the start of a statement in a block that opens a compound statement, and the
          name is no keyword but default and no macro of the file, which can stand for any tokens (the : of ?:, a
          bit-field's int : 3 in a struct body, a designator's { y: 1 } and EN : int { A }; under #define EN enum E
          are none).  Any other token can make the call part of another statement, or the body of a macro
          the reader does not follow (NEVER CHECK(b); with NEVER from a header);
      E2  no call stands under a constant condition that keeps it from running (_kills), at any depth below it
          (directly, through another head, an else, a label or a do, or inside blocks): as the body of an if or its
          else, a while, a for (its condition is the part between its two ;) or a switch.  An else pairs with the last
          if of its block that no else pairs yet, and the while of a do ends the do's body (a while after the ; or the }
          that ends it; a do whose body is not a { } block and names a macro of the file other than a bare trap macro,
          in the range or its function's lines before it, is refused, since the reader does not expand the macro and
          cannot tell where the body ends: _do_macro), so an else after a do statement pairs with the if that owns the
          do (if (1) do if (c) g = 1; while (a); else CHECK(b); is refused).  A condition is constant when its tokens
          are only numbers, character and string literals, punctuators, names of object-like macros the file #defines,
          and calls of a function-like macro that the file #defines once whose replacement list holds only such tokens
          and no parameter (_constant_macros; its arguments are left out, so if (F(b)) under #define F(x) 0 is
          constant). For an if, a while and a for, one integer literal, alone or as the one token of an object-like
          macro of the file, decides by its value: 0 stops the body, and another value stops an else; an empty
          condition, as in for (;;), is not 0 (C11 6.8.5.3); and any other constant condition (!"a", 1 + 1 == 3, 'a',
          F(1)) stops each branch.  A switch's body stops under any constant condition.  A do's condition is not judged:
          its body runs at least once, so its condition cannot keep a call in it from running.  A condition that holds
          any other name (a function-like macro whose replacement holds its parameter or another name among them) is not
          judged.  The sentence says "constant condition";
      E3  no call follows, in its block or in a block around it, a jump that leaves that block: a return, goto, break
          or continue, or a call of exit, _exit, _Exit, quick_exit, longjmp, siglongjmp, __builtin_unreachable or a
          function the file declares no-return (_no_return_functions: _Noreturn, noreturn, __noreturn__, [[noreturn]],
          an attribute such as __attribute__((noreturn)), or a macro of the file that leads to one), that is not the
          body of an if, else, while, for or do (a jump the reader cannot place counts), with no label (as E1 reads
          one; a case, a default or a named label, whether or not a goto names it) between the jump and the call: E3
          stops at any label.  A jump inside an inner block leaves only that block.  A call after such a jump may never
          run.  E3 reads one declaration form, <specifiers> name ( ... ), with the mark in the specifiers, in [[ ]]
          before it or in an attribute in the specifiers or after its ) (_no_return_functions), and one call form,
          name (.  Every other declaration form (a parenthesised declarator, a function type from a typedef or typeof,
          an attribute after the name, a declared name from a macro, a struct body in the specifiers, a pointer declared
          noreturn, a mark that reaches the declaration only through an argument of a function-like macro, as
          ATTR(noreturn) void die(void); under #define ATTR(x) __attribute__((x)), and a bare noreturn of stdnoreturn.h
          or a bare __noreturn__ in a block) and every other call form (a parenthesised callee, a call built in a macro
          argument) is the facts review's;
      E4  the range, and the range's function before it (from the { of the block at the file's scope that holds the
          range's first code token, _CSource.tops), names no macro the file #defines, other than a bare trap macro,
          whose replacement leads to if, else, while, for, do, switch, return, goto, break, continue, ?, && or ||, or
          to the name of a function that does not return (exit, _exit, _Exit, quick_exit, longjmp, siglongjmp,
          __builtin_unreachable or a function the file declares no-return, as E3 names them), through the file's other
          #defines too (_leading_macros, "control"; never through a bare trap macro), outside the arguments of a call
          of a bare trap macro (_control_uses).  Such a macro can make a call conditional, or end its block (WHEN(b)
          CHECK(b); under #define WHEN(c) if (c), DIE; CHECK(b); under #define DIE exit(1), and BAIL; on the line above
          the range under #define BAIL return 0).  The sentence says "the range's function, before the range," for a
          use above the range.
    None when the range passes D and E."""
    return _trap_problem(_CSource(text), first, last)


def calls_bare_trap(text, first, last):
    """Whether one of the lines first..last (1-based, inclusive) of the C or C++ source text calls a bare trap macro
    in some build: the file is plain C, as trap_source_problem's allow-list, A1-A13, takes it, and a call on them has
    B, C1 and C3 (_bare_trap_call; C1 only where no #include stands above the call), whatever else holds (C2, C4, D,
    E).  False in a file that is not plain.  It reads a file of any name: the .c rule is check_trap_checks' for live:
    code alone."""
    return _bare_trap_call(_CSource(text), first, last) is not None


def check_trap_checks(tree, unread, projects=None):
    """schema: a trap check's live says what its source copy shows (docs/facts.md, "A check").

    live: code says that the check prints no text before its trap and was found in the binary by its code, so the
    file its where names must show the source part of that evidence, as far as a program can read it, and the reader
    fails closed, in this order: the file is a .c file, which the build compiles as C (a .C, .cc, .cpp or .h file, or
    any other, is refused unread: "<file> is not a .c file"); then the file and the range pass trap_source_problem's
    A to E.  A copy that cannot be read whole (not a regular file, or over its cap) shows none of it.  live: true
    says that the check's text was found in the binary's bytes, so its range may not call a bare trap macro in a plain
    file, which prints none (calls_bare_trap), in a file of any name.

    rules.py reports a code check with another stops_with, a where whose range names no line (facts.where_range
    refuses it) or that names no source file, and a source file that is missing, so they are left alone here, as is a
    file that a sparse checkout leaves out (unread, left_out); but the .c rule needs no read, so it judges a listed
    source file that is missing or left out too.  Only the fuzz targets of projects are judged (None: every
    project)."""
    out = []
    needs = "checks[%d]: live: code needs a trap macro in its source copy (docs/facts.md, \"A check\"): %s"
    for h in _harnesses_of(tree, projects):
        if h.whole_program():   # a whole program has no checks (facts.harness_fields)
            continue
        read = {}   # {source copy: its _CSource, or None when it cannot be read whole}
        where = os.path.join(h.dir, "harness.yaml")
        for i, c in enumerate(h.data["checks"]):
            live = c["live"]
            if c["stops_with"] != "trap" or (live is not True and live != "code"):
                continue
            try:
                f, first, last = facts.where_range(c["where"])
            except ValueError:
                continue
            rel = os.path.join(h.dir, f)
            if f not in h.data["source"]["files"]:
                continue
            if live == "code" and not f.endswith(".c"):
                out.append(Finding("schema", where, needs % (
                    i, "%s is not a .c file, and only a file the build compiles as C is read" % f)))
                continue
            if rel in unread or not os.path.isfile(tree.path(rel)):
                continue
            if rel not in read:
                text = _text(tree.root, rel)
                read[rel] = None if text is None else _CSource(text)
            src = read[rel]
            if live == "code":
                problem = ("its source copy could not be read whole" if src is None
                           else _trap_problem(src, first, last))
                if problem is not None:
                    out.append(Finding("schema", where, needs % (i, problem)))
                continue
            name = None if src is None else _bare_trap_call(src, first, last)
            if name is not None:
                out.append(Finding("schema", where, "checks[%d]: live: true, but the range calls %s, a macro defined "
                                   "as %s, which prints no text: record live: code with its evidence, or unknown"
                                   % (i, name, BARE_TRAP)))
    return out


# --------------------------------------------------------------- exceptions

EXCEPTIONS = "tools/oft/lint-exceptions.yaml"
# The entry kinds (`rule`) apply_exceptions reads; apply_pending reads the `licence-pending` ones.  The lint job
# judges a pull request's tree with the base's tools, so a pull request that adds the lint of a new kind together with
# its entries must pass a lint that does not know that kind.
EXCEPTION_RULES = ("proofs", "private-data", "cluster-word")
# a cluster-word entry that is neither a line entry nor a folder entry of its form, once (_cluster_entry)
CLUSTER_ENTRY = ("an exception for cluster-word %s must name its path, its line's key and a count of at least 1, or a "
                 "folder (a path ending in /) alone, with a reason, once")
# an entry that clears fewer findings than its count (1 for an exact entry and a folder entry): its rule, its path
# (path:line for an exact entry) and its count (_settle_exceptions, _clear_folders)
UNUSED_EXCEPTION = "an exception for %s %s that is not used %d time(s)"
_CLUSTER_KEY = re.compile(r"[0-9a-f]{16}")


def read_exceptions(root):
    """The mapping of EXCEPTIONS (its `exceptions` and any other key), read as a file of the tree (_text): {} where
    _text reads nothing (no such file, a symbolic link on its path, a file that is not regular or over its cap).  Bytes
    that are not UTF-8 raise UnicodeDecodeError, and YAML that does not load raises yamlio.YamlError naming the file,
    whose message may show a line of it: a line of this tree's own file, never of one a link leads to.  _run reads it
    once."""
    text = _text(root, EXCEPTIONS, "strict")
    if text is None:
        return {}
    return yamlio.load(text, where=os.path.join(root, EXCEPTIONS))


def load_exceptions(root):
    """The entries of EXCEPTIONS (read_exceptions)."""
    return read_exceptions(root).get("exceptions") or []


# The key of tools/oft/lint-exceptions.yaml that a release writes (tools/publish/platform's `platform tree`, and a
# project publication's overlay_oft.merged_exceptions): the fuzz targets, each `<project>/<harness>`, whose folder its
# tree took from the public repository: a held project's, each kept unit, whose model is not public, and each unit that
# a platform release leaves out (--exclude-unit), but the held entries and each unit whose proofs folder a platform
# release takes from the internal tree (--held-proofs-from-source).  Their proof
# files and build records are public main's, so check_sources leaves them alone in a cut tree.  check_provenance_paths
# judges only the lines of such a file that the change since the commit that --changed-only names adds or alters.  The
# internal tree never has the key.
TAKEN_KEY = "taken_from_public"
# The key of tools/oft/lint-exceptions.yaml that the step that makes a cut tree writes: `oft release-tree`
# (release_tree.cut_lint_exceptions) and a platform release (tools/publish/platform, `platform tree`).  It names the
# fuzz targets, each `<project>/<harness>`, whose proofs folder the cut removed, sorted, but the held entries and each
# name that the cut's disclosure needles hold.  A platform release names only the fuzz targets whose names are public
# already (tools/publish/overlay.py, removed_by_cut).  check_provenance_paths reads the key in a cut tree.
# tools/publish/verify computes it again.  The internal tree never has the key.
REMOVED_KEY = "removed_by_cut"


def _read_fuzz_targets(exception_file, key, rules):
    """(the fuzz targets that the key `key` of exception_file names, as a frozenset; the findings about the key).
    exception_file: the mapping that read_exceptions gives.  A tree without the key names no fuzz target.  A key that
    is no list of texts of the form <project>/<harness> is one finding, rule provenance-path at EXCEPTIONS, and names
    no fuzz target.  rules: the words of the finding that name the rules that read the key."""
    if key not in exception_file:
        return frozenset(), []
    names = exception_file[key]
    if isinstance(names, list) and all(isinstance(n, str) and _UNIT.fullmatch(n) for n in names):
        return frozenset(names), []
    return frozenset(), [Finding(PROVENANCE_RULE, EXCEPTIONS, "%s must be a list of fuzz targets, each a text of the "
                                 "form <project>/<harness>: %s read it as an empty list" % (key, rules))]


def read_taken(exception_file):
    """(the fuzz targets that the key TAKEN_KEY of exception_file names, as a frozenset; the findings about the key),
    as _read_fuzz_targets reads them.  A tree without the key took no fuzz target."""
    return _read_fuzz_targets(exception_file, TAKEN_KEY, "the rules sources and provenance-path")


def read_removed(exception_file):
    """(the fuzz targets that the key REMOVED_KEY of exception_file names, as a frozenset; the findings about the key),
    as _read_fuzz_targets reads them.  A tree without the key lists no fuzz target that the cut removed."""
    return _read_fuzz_targets(exception_file, REMOVED_KEY, "the rule provenance-path")


# A licence-pending entry of lint-exceptions.yaml: a fuzz target whose proof files' licence lines its own series applies
# later (apply_pending), written as the file's other entries are:
#   - unit: <project>/<fuzz target>
#     rule: licence-pending
#     due: 'YYYY-MM-DD'
#     series: pending            (or '#<number>', the internal pull request of the unit's series)
#     reason: its licence lines are applied in its own series
# An entry whose series is '#<number>' may name a unit that has no licence finding yet, while its due date has not
# passed: the pull request it names is the one that brings the unit's files, and the findings arrive with them.
# After the due date that entry is a finding, as any other entry is.
PENDING = "licence-pending"
_PENDING_KEYS = {"unit", "rule", "due", "series", "reason"}
_UNIT = re.compile(r"[A-Za-z0-9][A-Za-z0-9._+-]*/[A-Za-z0-9][A-Za-z0-9._+-]*")
_SERIES = re.compile(r"pending|#[1-9][0-9]*")
_DUE = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}")


def utc_today():
    """Today's date in UTC: the date a licence-pending entry's due date is compared with."""
    return datetime.datetime.now(datetime.timezone.utc).date()


def _due(text):
    """The date a licence-pending entry's due names, written YYYY-MM-DD, or None."""
    if not isinstance(text, str) or _DUE.fullmatch(text) is None:
        return None
    try:
        return datetime.date.fromisoformat(text)
    except ValueError:
        return None


def finding_unit(f):
    """The fuzz target, "<project>/<harness>", of the file a finding names, or None."""
    return layout.unit_of(f.where.rsplit(":", 1)[0])


def pending_by_unit(pending):
    """[(fuzz target, how many of the pending findings name its files)], sorted by fuzz target: what `oft lint` prints
    of the pending findings unless it is asked for each one (--list-pending)."""
    return sorted(collections.Counter(finding_unit(f) for f in pending).items())


# the message of an expired licence-pending entry (apply_pending)
_EXPIRED = re.compile(r"unit \S+: its licence series \S+ was due \S+")


def is_expired(f):
    """Whether finding f is an expired licence-pending entry's."""
    return f.rule == "paths" and f.where == EXCEPTIONS and _EXPIRED.fullmatch(f.msg) is not None


def _base_exceptions(root):
    """The entries of the base commit's tools/oft/lint-exceptions.yaml, as a list, for base_pending_entries and
    _base_entries: root is a git checkout of that commit (pr.yml's sparse one serves), and its HEAD's file is read
    through git, not from the checkout's files.  Empty when that file cannot be read there."""
    r = subprocess.run(["git", "-C", root, "show", "HEAD:" + EXCEPTIONS], capture_output=True)
    if r.returncode:
        return []
    data = yamlio.load(r.stdout.decode("utf-8"), EXCEPTIONS)
    return (data.get("exceptions") if isinstance(data, dict) else None) or []


def _pending_of(listed):
    """The licence-pending entries of listed, a list of entries of tools/oft/lint-exceptions.yaml, as {unit: entry}."""
    return {e.get("unit"): e for e in listed if isinstance(e, dict) and e.get("rule") == PENDING}


def base_pending_entries(root):
    """The licence-pending entries of the base commit, {unit: entry}: root is a git checkout of that commit (pr.yml's
    sparse one serves), and its HEAD's tools/oft/lint-exceptions.yaml is read through git, not from the checkout's
    files (_base_exceptions).  None of them when that file cannot be read there, so every entry counts as new.  Its
    caller is _write_inputs, for the input files of the per-project mode.
    _run reads the base's file through _base_entries, which gives these entries and those of rule provenance-path."""
    return _pending_of(_base_exceptions(root))


# What _base_entries gives check_provenance_paths of the base: listed, the (path, line) of each entry of rule
# provenance-path of the base's tools/oft/lint-exceptions.yaml, in the file's order (a dict used as an ordered set), and
# root, the checkout of the base commit that --pending-base names, whose HEAD gives the base's copy of a proof file.
ProvenanceBase = collections.namedtuple("ProvenanceBase", "listed root")


def _base_entries(changed, pending_base):
    """The base commit's tools/oft/lint-exceptions.yaml in the checkout pending_base (_base_exceptions), read once, for
    a run that judges a change (changed) and names that checkout: (its licence-pending entries, {unit: entry}, for
    apply_pending; the ProvenanceBase of its entries of rule provenance-path and pending_base, for
    check_provenance_paths).  (None, None) for any other run.  The entries are none when that file cannot be read
    there, so every entry counts as new."""
    if changed is None or not pending_base:
        return None, None
    listed = _base_exceptions(pending_base)
    return _pending_of(listed), ProvenanceBase(dict.fromkeys(
        (e["path"], e["line"]) for e in listed if isinstance(e, dict) and e.get("rule") == PROVENANCE_RULE
        and isinstance(e.get("path"), str) and isinstance(e.get("line"), str)), pending_base)


def apply_pending(found, entries, scope=None, today=None, pending=None, base=None, present=None, changed=None,
                  expired=None, unread=frozenset()):
    """The licence findings of a fuzz target that a licence-pending entry of lint-exceptions.yaml lists do not fail:
    they go to pending, a list, when one is given, and not to the result.  There is one exception: a copy of the notice
    whose bytes are not the pin (_notice_copy, scan_pinned) fails and is never held, since its one correct value is the
    pinned bytes, which no series of licence lines gives it.  It still counts as its unit's licence finding.  The entry
    stays until the series that applies the unit's licence lines removes it, and the list only shrinks.  An entry is
    itself a finding:
      - when it is not exact: other keys than unit, rule, due, series and reason, a unit that is not
        <project>/<fuzz target>, a due date that is not a date written YYYY-MM-DD, a series that is neither `pending`
        nor #<number>, an empty reason, or a second entry for its unit (its unit's findings then fail);
      - after its due date (today: by default utc_today()), so nothing stays pending without a new decision; but it
        fails only a lint with no change to judge (changed None: a local or a release run), a change that touches
        its unit (layout.unit_of, in either layout), and a change of lint-exceptions.yaml that adds or edits this
        entry (compared with base; without base, any change of the file), and goes to expired, a list, when one is
        given, for any other change, which it does not fail: a series that deletes its own entry fails on no other;
      - when its unit has no licence finding, but only when the per-file rules read every file (scope None), the
        unit has a Rocq file in the tree (present: the units that have one; None: every unit), so an entry may wait
        for a unit whose proofs have not come yet, and none of the unit's files is left out of a sparse checkout
        (unread: those units, left_out); and not while an entry whose series is the pull request that
        brings the unit's files ('#<number>') is within its due date, since those findings arrive with that pull
        request.  After the due date the rule applies to it as it does to any other entry;
      - with base (_base_entries: the base commit's entries, in a pull request's lint), when the base does not
        list its unit and the pull request changes a file of a fuzz target's proofs folder (changed): a proof pull
        request adds no entry, for any unit; a tools pull request adds one, and review judges it."""
    today = utc_today() if today is None else today
    units, malformed = pending_units(list(enumerate(entries)))
    named, edits_exceptions, proof_change = change_units(changed, base)
    late = late_units(units, today)
    kept, held, made = _settle_pending(found, units, malformed, scope, proof_change, base, present, unread)
    touched = pending_touched(late, named, edits_exceptions, base)
    dated, overdue = _settle_late(late, licence_units(found), scope, touched, present, unread)
    if pending is not None:
        pending += held
    if expired is not None:
        expired += [f for _, f in overdue]
    return kept + [f for _, f in sorted(made + dated, key=lambda m: m[0])]


def pending_units(entries):
    """({unit: entry} of the exact licence-pending entries among entries, [(index, entry)]; [(index, finding)] of each
    entry that is not exact, as apply_pending says: a second entry for a unit is not, so all of a unit's entries
    belong to one part of a run)."""
    units, malformed = {}, []
    for i, e in entries:
        if (set(e) != _PENDING_KEYS or not all(isinstance(e[k], str) and e[k] for k in _PENDING_KEYS)
                or _UNIT.fullmatch(e["unit"]) is None or _SERIES.fullmatch(e["series"]) is None
                or _due(e["due"]) is None or e["unit"] in units):
            malformed.append((i, Finding("paths", EXCEPTIONS, "an exception for licence-pending %s must have exactly "
                                         "unit (<project>/<fuzz target>), rule, due (YYYY-MM-DD), series (pending or "
                                         "#<number>) and reason, once per unit" % e.get("unit"))))
            continue
        units[e["unit"]] = e
    return units, malformed


def late_units(units, today):
    """{unit: entry} of the entries of units (pending_units) whose due date is before today."""
    return {u: e for u, e in units.items() if _due(e["due"]) < today}


def licence_units(findings):
    """The units (finding_unit) that have a licence finding among findings: the licence verdict that a licence-pending
    entry's rule of a unit with no licence finding reads."""
    return {finding_unit(f) for f in findings if f.rule == "licence"} - {None}


def change_units(changed, base):
    """What apply_pending reads of a change, read once for every entry: (the units the changed paths name
    (layout.unit_of, in either layout), None with no change; whether the change edits lint-exceptions.yaml;
    proof_change, whether the change, with base, changes a file of a fuzz target's proofs folder)."""
    if changed is None:
        return None, False, False
    return ({layout.unit_of(rel) for rel in changed}, EXCEPTIONS in changed,
            base is not None and any(PROOFS_FOLDER.match(rel) for rel in changed))


def pending_touched(units, named, edits_exceptions, base):
    """Those of the entries units (pending_units) whose late entry the change (change_units) fails: each one whose
    unit a changed path names, and each one the change adds or edits, compared with base; None for every one, with no
    change, or with a change of lint-exceptions.yaml and no base to compare with."""
    if named is None or (edits_exceptions and base is None):
        return None
    return {u for u, e in units.items() if u in named or (edits_exceptions and base.get(u) != e)}


def _settle_pending(found, units, malformed, scope, proof_change, base, present, unread):
    """apply_pending's rules that read no date, on found, with its entries (pending_units) and what the change gave
    (change_units), each read before: a per-project run reads them from its input file, as the change and the base
    gave them where the file was written.  base: the units the base's entries list (read only with proof_change).
    (kept, the pending licence findings, the entries' findings as [(order, finding)]), order placing each where
    apply_pending puts it: by unit, then each entry that is not exact by its index.  The rules that read the date are
    _settle_late's."""
    kept, held, with_licence = [], [], set()
    for f in found:
        unit = finding_unit(f) if f.rule == "licence" else None
        if unit is not None:
            with_licence.add(unit)
            # a copy of the notice whose bytes are not the pin fails at once, though it counts for its unit (_stale)
            if unit in units and not _notice_copy(f.where):
                held.append(f)
                continue
        kept.append(f)
    made = []
    for unit, e in sorted(units.items()):
        # an entry whose series is the pull request that brings the unit's files waits for it until its due date, so
        # its rule reads the date (_settle_late)
        if e["series"] == "pending":
            made += _stale(unit, e, with_licence, scope, present, unread)
        if proof_change and unit not in base:
            made.append(((0, unit, 2), Finding("paths", EXCEPTIONS, "unit %s: a licence-pending entry that the base "
                                               "does not have, in a pull request that changes proof files: a tools "
                                               "pull request adds an entry, and review judges it" % unit)))
    return kept, held, made + [((1, i), f) for i, f in malformed]


def _settle_late(late, licensed, scope, touched, present, unread):
    """apply_pending's two rules that read the date, on late ({unit: entry} of the exact entries past their due date,
    late_units): each such entry is a finding, which goes to expired when the change does not touch it (touched,
    pending_touched; None: every one); and one whose series is '#<number>', which waits no longer for the pull request
    it names, is held to the rule a `pending` entry is held to at once (_stale), with licensed, the units that have a
    licence finding (licence_units).  (made, expired) as [(order, finding)], order as _settle_pending's.  A run reads
    the date in its cross-project part alone, which runs these for the entries of every part (OSSV-887, R3): so the
    date moves no input file and no project's part."""
    made, expired = [], []
    for unit, e in sorted(late.items()):
        finding = Finding("paths", EXCEPTIONS, "unit %s: its licence series %s was due %s"
                          % (unit, e["series"], e["due"]))
        (made if touched is None or unit in touched else expired).append(((0, unit, 0), finding))
        if e["series"] != "pending":
            made += _stale(unit, e, licensed, scope, present, unread)
    return made, expired


def _stale(unit, e, licensed, scope, present, unread):
    """[(order, finding)] of the licence-pending entry e of unit when its unit has no licence finding (licensed: the
    units that have one), as apply_pending says, and [] otherwise: only when the per-file rules read every file (scope
    None), the unit has a Rocq file (present; None: every unit), and none of its files is left out (unread)."""
    if scope is None and unit not in licensed and (present is None or unit in present) and unit not in unread:
        return [((0, unit, 1), Finding("paths", EXCEPTIONS, "unit %s has no licence finding: its licence series %s "
                                       "removes its licence-pending entry" % (unit, e["series"])))]
    return []


def apply_exceptions(findings, exceptions, own, scope=None, unread=frozenset(), internal_tree=False):
    """A private-data finding in an upstream copy (a host path in its authors' comments, say) or in a port record's
    copied project.yaml (the project's own address, say), or an e-mail address in any other file of a port record's
    copy of the port's project files (port/projects/<project>/: the enrollment author's copyright line, say), or the
    one shape a directory no release carries still reports (internal_only: the stand-in key or token in the tests of
    the stream's own secret scanner), may be
    cleared by a reviewed entry naming (path, rule, key) and how often; an OSS Verify target's source (under one of
    `own`, oss_verify_sources) is not an upstream copy.  A host path or a URL's user information in a copied build
    script stays a finding.

    A `proofs` finding of a notation token may be cleared only by an entry that names it exactly: its path, its
    line, its message and its key (the token's string literal, as the proof has it), with count 1.  A `proofs` entry
    without those, or with another count, is itself a finding, and so is one that matches no finding (the token moved
    or left that line).

    A `cluster-word` finding (cluster_word_line, cluster_word_name) may be cleared in the internal tree
    (internal_tree: it has PUBLISH_DIR, where the rule runs) by a line entry, which names exactly its path, its
    line's key (_key of the whole line: 16 lower-case hex digits), a count of at least 1 and a reason, and clears up
    to count findings of that file's lines with that key; or by a folder entry, which names exactly its path, ending
    in /, and a reason, and clears every finding of a line of a file under that folder, but no name's.  Any other
    `cluster-word` entry is itself a finding, and so is a second one for the same path and key, or for the same
    folder.  An entry of the rule in a tree that is not the internal one is not read: it clears nothing, its form is
    not judged, and it is not reported.

    Nothing else can be cleared.  An entry left unused is a finding, unless its path is outside `scope` (when the
    per-file rules read only some files: the paths that differ from the base, deleted ones among them) or among
    `unread` (the files a sparse checkout leaves out, left_out: no rule read them); a folder entry is reported only
    when the per-file rules read every file (`scope` None) and none under its folder is in `unread`.
    An entry whose rule is not one of EXCEPTION_RULES (a later lint's kind, which may have no path) clears nothing and
    is not reported; a `licence-pending` entry is apply_pending's.

    An entry names its file in either layout and clears the finding on that file in either, and `scope` names a file
    in either (layout.canonical): the entries stay in the old layout's form, since the base's lint judges a pull
    request's tree and matches them by path, and keep clearing their findings once the tree moves.  A message names
    an entry as it is written."""
    kept, made = _settle_exceptions(findings, list(enumerate(exceptions)), own, *canonical_paths(scope, unread),
                                    internal_tree=internal_tree)
    return kept + [f for _, f in made]


def canonical_paths(scope, unread):
    """(scope, unread) as _settle_exceptions takes them: each path in the per-project layout (layout.canonical), and
    scope None (every file) kept so.  A run reads them once for all its parts."""
    return (None if scope is None else {layout.canonical(rel) for rel in scope},
            {layout.canonical(rel) for rel in unread})


def _cluster_entry(e):
    """The kind of the cluster-word entry e: "line" for exactly path, rule, key, count and reason, with a path that does
    not end in /, a key of 16 lower-case hex digits (_CLUSTER_KEY) and an int count (no bool) of at least 1; "folder"
    for exactly path, rule and reason, with a path that ends in /; None for any other.  Path and reason are non-empty
    strings in both."""
    path, reason = e.get("path"), e.get("reason")
    if not (isinstance(path, str) and path and isinstance(reason, str) and reason):
        return None
    if set(e) == {"path", "rule", "reason"} and path.endswith("/"):
        return "folder"
    if (set(e) == {"path", "rule", "key", "count", "reason"} and not path.endswith("/") and isinstance(e["key"], str)
            and _CLUSTER_KEY.fullmatch(e["key"]) and type(e["count"]) is int and e["count"] >= 1):
        return "line"
    return None


def _settle_exceptions(findings, exceptions, own, scope, unread, internal_tree=False):
    """apply_exceptions on findings with exceptions, [(index, entry)], and scope and unread as canonical_paths gives
    them: (kept, the entries' findings as [(order, finding)]), order placing each where apply_exceptions puts it (the
    unused entries that clear a count, the unused folder entries among them, then the unused exact ones, then the ones
    that are not exact, each by its index).  internal_tree: whether the tree is the internal one, where the
    cluster-word entries are read."""
    budget, exact, folders, made = {}, {}, {}, []
    for i, e in exceptions:
        if e.get("rule") not in EXCEPTION_RULES:
            continue
        if e.get("rule") == "proofs":
            if (set(e) != {"path", "rule", "line", "message", "key", "count", "reason"}
                    or type(e["count"]) is not int or e["count"] != 1 or type(e["line"]) is not int
                    or not all(isinstance(e[k], str) and e[k] for k in ("path", "message", "key", "reason"))
                    or ("%s:%d" % (layout.canonical(e["path"]), e["line"]), e["message"], e["key"]) in exact):
                made.append(((2, i), Finding("paths", EXCEPTIONS, "an exception for proofs %s must name exactly its "
                                             "path, line, message and key, with count 1 and a reason, once"
                                             % e.get("path"))))
                continue
            exact[("%s:%d" % (layout.canonical(e["path"]), e["line"]), e["message"], e["key"])] = (i, e)
        elif e.get("rule") == "cluster-word":
            if not internal_tree:
                continue
            kind = _cluster_entry(e)
            path = layout.canonical(e["path"]) if kind else None
            if kind == "folder" and path not in folders:
                folders[path] = (i, e)
            elif kind == "line" and (path, e["rule"], e["key"]) not in budget:
                budget[(path, e["rule"], e["key"])] = (i, e)
            else:
                made.append(((2, i), Finding("paths", EXCEPTIONS, CLUSTER_ENTRY % e.get("path"))))
        else:
            key = (layout.canonical(e["path"]), e["rule"], e["key"])
            budget[key] = (budget[key][0] if key in budget else i, e)
    used = {}
    kept = []
    for f in findings:
        path = f.where.rsplit(":", 1)[0]
        at = layout.canonical(path) + f.where[len(path):]
        if f.rule == "proofs" and f.key is not None and (at, f.msg, f.key) in exact \
                and (at, f.msg, f.key) not in used:
            used[(at, f.msg, f.key)] = 1
            continue
        key = (layout.canonical(path), f.rule, f.key)
        clearable = f.rule == "private-data" and (PORT_PROJECT_YAML.match(path)
                                                   or (PORT_PROJECT_FILE.match(path)
                                                       and f.msg == "an e-mail address")
                                                   or internal_only(path)
                                                   or (verbatim(path) and not oss_verify_source(own, path)))
        # every cluster-word finding that a line entry names, by its file and its line's key, is clearable
        clearable = clearable or f.rule == "cluster-word"
        if clearable and key in budget and used.get(key, 0) < budget[key][1]["count"]:
            used[key] = used.get(key, 0) + 1
            continue
        kept.append(f)
    for key, (i, e) in budget.items():
        if used.get(key, 0) < e["count"] and (scope is None or key[0] in scope) and key[0] not in unread:
            made.append(((0, i), Finding("paths", EXCEPTIONS, UNUSED_EXCEPTION % (e["rule"], e["path"], e["count"]))))
    kept, unused = _clear_folders(kept, folders, scope, unread)
    made += [((0, i), f) for i, f in unused]
    for key, (i, e) in exact.items():
        path = layout.canonical(e["path"])
        if key not in used and (scope is None or path in scope) and path not in unread:
            made.append(((1, i), Finding("paths", EXCEPTIONS,
                                         UNUSED_EXCEPTION % ("proofs", "%s:%d" % (e["path"], e["line"]), 1))))
    return kept, sorted(made, key=lambda m: m[0])


def _clear_folders(kept, folders, scope, unread):
    """The folder entries of _settle_exceptions, folders ({canonical folder: (index, entry)}), on kept, the findings no
    other entry clears, with scope and unread as canonical_paths gives them.  It returns kept less the findings they
    clear, and, when scope is None, the finding of each entry that clears nothing and has no file under it in unread,
    as [(index, finding)]."""
    if not folders:
        return kept, []
    out, used = [], set()
    for f in kept:
        # a folder entry clears the finding of a line (one with a key: a name's has none) of each file under it
        if f.rule == "cluster-word" and f.key is not None:
            path = layout.canonical(f.where.rsplit(":", 1)[0])
            folder = next((d for d in folders if path.startswith(d)), None)
            if folder is not None:
                used.add(folder)
                continue
        out.append(f)
    made = []
    for folder, (i, e) in folders.items():
        # A folder entry that clears nothing is unused only when the per-file rules read every file (scope None): a run
        # that reads only the files that differ from the base can read a file under the folder and not the one that
        # holds the line the entry clears.  It is left to a lint of the whole tree, too, while a sparse checkout leaves
        # out any file under the folder, not only all of them: that file can hold the line it clears, and lint draws no
        # conclusion from a file's absence (left_out).
        if folder not in used and scope is None and not any(rel.startswith(folder) for rel in unread):
            made.append((i, Finding("paths", EXCEPTIONS, UNUSED_EXCEPTION % ("cluster-word", e["path"], 1))))
    return out, made


# the finding for a file that still names the default namespace in a tree whose release.yaml renames it (OSSV-162): a
# lane that keeps generating files with the old name gets told which file and the command that fixes it
OLD_NAMESPACE = ("names the Rocq namespace OssFuzzTheorems, which this release renames to %s: run ./oft "
                 "rename-namespace, or ./oft port-branch for a branch")


def scan_namespace(text, rel, tree):
    """paths.  In a tree whose release.yaml names another namespace than names.NAMESPACE_DEFAULT, a file that holds
    the default one, outside the files the rename leaves alone (nsrename.EXEMPT) and the shared generated files."""
    if (tree.namespace == names.NAMESPACE_DEFAULT or names.NAMESPACE_DEFAULT not in text or nsrename.exempt(rel)
            or paths.is_shared(rel)):
        return []
    return [Finding("paths", rel, OLD_NAMESPACE % tree.namespace)]


# ------------------------------------------------------------ cluster-word

# The rule runs in the internal tree alone (internal_tree: it has PUBLISH_DIR).  A release cut has none, and it drops
# the entries of what it holds back (release_tree.cut_lint_exceptions), so the rule does not run there and its entries
# are not read (apply_exceptions).

# The old name of the build cluster (Dispatch issues OSSV-957 and OSSV-665), written in two pieces so that no line of
# this file holds a part equal to it (_cluster_parts).
CLUSTER_WORD = "fa" "rm"
# Under projects/, a run of this many characters or more with no whitespace is not read (cluster_word_line): encoded
# data (a proof's byte strings, a hash list), whose letters spell the name by chance.
CLUSTER_WORD_LONG_RUN = 512
CLUSTER_WORD_WHY = 'the old name of the build cluster; write "build cluster" or "cluster" (Dispatch issue OSSV-665)'
# the four letters in any case: a text without them holds no line to split (scan_cluster_word)
_CLUSTER_GATE = re.compile(CLUSTER_WORD, re.I)
# a run of ASCII letters, and its parts: capitals before a capital that a lower-case letter follows, a capital (or
# none) with the lower-case letters after it, or capitals.  A part says the name when its lower-case form is the name
# or the name with an s.
_LETTER_RUN = re.compile(r"[A-Za-z]+")
_WORD_PART = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+")
_CLUSTER_PARTS = (CLUSTER_WORD, CLUSTER_WORD + "s")
# a run id of the old form, <name>/<YYYYMMDD>t<HHMMSS>z-<6 hex digits>, with no letter or digit on either side: a log
# of a past run keeps it as the run printed it, so it is not read
_CLUSTER_RUN_ID = re.compile(r"(?<![A-Za-z0-9])%s/\d{8}t\d{6}z-[0-9a-f]{6}(?![0-9A-Za-z])" % CLUSTER_WORD)
_LONG_RUN = re.compile(r"\S{%d,}" % CLUSTER_WORD_LONG_RUN)


def _cluster_parts(text):
    """The parts of text that say CLUSTER_WORD, in their order (_LETTER_RUN, _WORD_PART, _CLUSTER_PARTS)."""
    return [part for run in _LETTER_RUN.findall(text) for part in _WORD_PART.findall(run)
            if part.lower() in _CLUSTER_PARTS]


def _said(parts):
    return ", ".join('"%s"' % part for part in parts)


def cluster_word_line(rel, no, line):
    """cluster-word.  [the finding of line no of the file at rel] when a part of the line says CLUSTER_WORD
    (_cluster_parts), else []: one finding that names each such part, its key the _key of the whole line, as
    text.split("\\n") gives it, which a line entry of lint-exceptions.yaml names.  A run id of the old form
    (_CLUSTER_RUN_ID) is not read, nor, under projects/, a run of CLUSTER_WORD_LONG_RUN characters or more with no
    whitespace.  It does not test the tree: the callers of scan_cluster_word do (internal_tree)."""
    text = _LONG_RUN.sub(" ", line) if rel.startswith("projects/") else line
    parts = _cluster_parts(_CLUSTER_RUN_ID.sub(" ", text))
    if not parts:
        return []
    return [Finding("cluster-word", "%s:%d" % (rel, no), "says %s, %s" % (_said(parts), CLUSTER_WORD_WHY),
                    key=_key(line))]


def scan_cluster_word(text, rel):
    """cluster-word.  cluster_word_line of each line of rel, whose text is text, after a search of the whole text for
    the name's letters in any case (_CLUSTER_GATE, as _SHAPE_GATES gates the private-data shapes): only a file that
    holds them is split into lines, and only a line that holds them is split into parts."""
    if _CLUSTER_GATE.search(text) is None:
        return []
    return [f for no, line in enumerate(text.split("\n"), 1) if _CLUSTER_GATE.search(line)
            for f in cluster_word_line(rel, no, line)]


def cluster_word_name(rel):
    """cluster-word.  [the finding of the path rel] when a part of the whole path says CLUSTER_WORD, else []: a name
    holds no run id, and no run of it is left unread for its length."""
    parts = _cluster_parts(rel) if _CLUSTER_GATE.search(rel) else []
    return [Finding("cluster-word", rel, "its name says %s, %s" % (_said(parts), CLUSTER_WORD_WHY))] if parts else []


# --------------------------------------------------------------------- run

def rule_texts(rel, text, own, *, strip=None):
    """What two per-file rules read of rel, whose text is text: (blanked, the text with its string literals blanked
    for a proof file that may hold an address or a link, else None; the text the link rule reads (scan_links), None
    where it reads none; the text the read-from rule reads (scan_read_from), None where it reads none).  own:
    oss_verify_sources.  scan_file reads rel so, and write_inputs asks the same of a project's files.  strip: as
    scan_wall_clock takes it."""
    src = verbatim(rel, text)
    proof_v = proof_rocq(rel)
    # In a proof, a string literal holds encoded data whose random byte runs can take the shape of an address or a
    # link: the e-mail and link checks read the file with string literals blanked (comments are still read).  Each
    # search runs only where it can match: a URL holds `://`, an image of GHCR its prefix, an address `@`.
    blanked = None
    if proof_v and ("://" in text and URL.search(text) or GHCR_PREFIX in text and GHCR.search(text)
                    or _email_in(text)):
        blanked = (_Strip(text) if strip is None else strip)(comments=False)
    # the link rule judges a link by what a reader's browser would open; no reader opens this directory's text
    # (internal_only), and its lock file pins every package by its URL
    links = None
    if (not src or oss_verify_source(own, rel)) and not internal_only(rel):
        links = text if blanked is None else blanked
    # a build record's copy of someone else's text ships as it is and describes the donor's image, not this fuzz
    # target's: the recipe slice and the licence texts (`src`), and the port's own files (port_record)
    read_from = text if proof_v and not src and not port_record(rel) else None
    return blanked, links, read_from


# Rocq compiles a file that holds a NUL byte (in a comment, say), so a Rocq file the proof rules cannot read is refused,
# not skipped (scan_file, check_dependency_modules)
UNREAD_ROCQ = ("a Rocq file that is not read as text (it holds a NUL byte, or it is not a regular file of at most its "
               "cap) is not allowed")


def scan_file(root, rel, tree, known, own, targets=None, contracts=None, third_party=None, private=None,
              internal_tree=False):
    """(the findings of the per-file text rules on rel, whether it is a text file, whether it is a proof file that
    carries no licence line: bare_licence, which no rule reads and a whole-tree run counts).  A binary file, or one
    that is not a regular file of at most its cap, is not read.  known: the links the facts record (fact_urls); own:
    the source directories of the fuzz targets OSS Verify builds (oss_verify_sources); tree: the facts, which say
    which project.yaml and build records may name the port's internal copy (_internal_port_lines), which source
    copies may name it too (_internal_port_source) and which lines may name a private project's own library
    (_own_library); targets: the fuzz targets whose build record lists every licence text that a file made from the
    upstream proofs ships with (the function that lists them), or None to leave the records unchecked (scan_licence); contracts:
    the symbol facts of the fuzz targets whose contract files are read (contract_symbols), or None to leave the
    contract files unchecked (scan_contract); third_party: the rows of the table of third-party proof files
    (load_third_party), or None for none; private: the projects that are `release: private`, each with whether it has
    a NOTICE (private_projects, scan_licence); internal_tree: whether the tree is the internal one (it has PUBLISH_DIR),
    where cluster-word reads rel (scan_cluster_word).  A text of PINNED_VERBATIM or a copy of the notice (_notice_copy)
    is held to its pin whether it is read as text or not (scan_pinned)."""
    path = os.path.join(root, rel)
    pinned = scan_pinned(path, rel)
    text = read_text(path, facts.file_cap(rel))
    if text is None:
        # a Rocq file the proof rules cannot read is refused, not skipped (UNREAD_ROCQ)
        if proof_rocq(rel) or rel.endswith(".v") and rel.startswith("projects/"):
            return [Finding("proofs", rel, UNREAD_ROCQ)], False, False
        # nor is a build file oft check builds from that this rule cannot read (build_file_problems)
        if BUILD_FILE.fullmatch(rel):
            return [Finding("proofs", rel, "a build file oft check builds from that is not read as text (it holds a "
                                           "NUL byte, or it is not a regular file of at most its cap) is not "
                                           "allowed")], False, False
        return pinned, False, False
    out = pinned + scan_namespace(text, rel, tree)
    if internal_tree:
        out += scan_cluster_word(text, rel)
    src = verbatim(rel, text)
    inside = internal_only(rel)
    own_source = oss_verify_source(own, rel)
    port_text = port_record(rel)
    proof_v = proof_rocq(rel)
    shape = SHAPE_ROCQ.fullmatch(rel) is not None
    # the text stripped, in each variant a rule asks for, lexed once for them all
    strip = _Strip(text)
    blanked, link_text, read_from_text = rule_texts(rel, text, own, strip=strip)
    # A third-party proof file's row of THIRD_PARTY decides, in one step, whether the file is under the row's licence
    # and which of its lines the private-data rule reads (_row_licence).  Every other rule reads it as any proof's.
    row = third_party.get(layout.canonical(rel)) if third_party and proof_v else None
    row_found, shapes_text, email_text, licence = _row_licence(root, rel, path, text, blanked, row)
    if proof_v and blanked is None:
        # rule_texts found no address in the text, so the e-mail check finds none in it (or in it with some lines
        # blanked, _row_licence): it reads nothing
        email_text = ""
    library = _own_library(tree, rel, text)
    out += scan_shapes(shapes_text, rel, source=src and not own_source, internal=inside, email_text=email_text,
                       internal_port_lines=_internal_port_lines(tree, rel, text),
                       host_paths=not rel.startswith(CHANGE_LEDGERS), own_library=library,
                       internal_port_source=_internal_port_source(tree, rel))
    if link_text is not None:
        out += scan_links(link_text, rel, known, strict=link_strict(rel) and not port_text and not own_source,
                          own_library=library)
    if PORT_MANIFEST.match(rel):
        out += scan_port_manifest(text, rel)
    bare = False
    if proof_v:
        out += scan_proof(text, rel, strip=strip) + row_found
        if licence is not _REFUSED:
            out += scan_licence(text, rel, targets, licence, private)
        # a bare file of a private project with a NOTICE is a licence finding (scan_licence), not a count (bare_licence)
        unit = layout.unit_of(rel)
        bare = bare_licence(text) and not (private or {}).get(unit.split("/")[0] if unit else None)
        if read_from_text is not None:
            out += scan_read_from(read_from_text, rel, tree)
        builds = None if contracts is None or not CONTRACT_FILE.match(rel) else contracts.get(unit)
        if builds:
            out += scan_contract(text, rel, builds, strip=strip)
    elif shape:
        out += scan_proof(text, rel, "a shape file", strip=strip)
    elif rel.startswith("projects/") and rel.endswith(".v"):
        out += scan_project_rocq(text, rel, strip=strip)
    if BUILD_FILE.fullmatch(rel):
        out += scan_build_file(text, rel)
    if not (proof_v or shape) and wall_clock_scanned(rel):
        out += scan_wall_clock(text, rel, strip=strip)
    return out, True, bare


_FORKED = None  # the function of forked_map in one of its workers, set by _forked_init

# Memory.  Each process of lint watches its own resident memory, and a run stops (ResourceStop) when one holds more
# than --max-rss-gib (run's max_rss_gib), so that lint never takes the memory its neighbours run in; the default
# number of processes is what the available memory holds at WORKER_GIB each.  WORKER_GIB is measured on a whole lint
# of the line of 30 October (223,000 files): a text-rule worker peaks at 0.25 GiB, so 1 GiB leaves room.
MAX_RSS_GIB = 4
WORKER_GIB = 1
MAX_RSS_EXIT = 3   # the exit status of a process that passes its bound, and of `oft lint` when the run stops so
WATCH_SECONDS = 0.2
_MAX_RSS = None   # bytes: the bound of each process of the current run (_rss_bound sets it; forked workers inherit it)


@contextlib.contextmanager
def _rss_bound(gib):
    """_MAX_RSS bound to gib GiB (None: no bound) while the block runs, and set back after it: the memory bound of a
    run, and of a write of input files."""
    global _MAX_RSS
    previous, _MAX_RSS = _MAX_RSS, None if gib is None else int(gib * 2 ** 30)
    try:
        yield
    finally:
        _MAX_RSS = previous


class ResourceStop(Exception):
    """lint stopped with no verdict: one of its processes passed --max-rss-gib, or a worker process ended without its
    result (the system's out-of-memory killer, say)."""


def rss():
    """This process's resident memory, in bytes (VmRSS of /proc/self/status), or 0 where the system has none."""
    try:
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) * 1024
    except OSError:
        pass
    return 0


def _over(held, limit):
    return "process %d holds %.2f GiB, over --max-rss-gib %.4g" % (os.getpid(), held / 2 ** 30, limit / 2 ** 30)


def check_rss():
    """In lint's own process: stop the run (ResourceStop) when the process holds more than its bound."""
    held = rss()
    if _MAX_RSS is not None and held > _MAX_RSS:
        raise ResourceStop("oft lint: %s; the run stops" % _over(held, _MAX_RSS))


def _watch(limit):
    """In a worker process: a daemon thread that reads the process's resident memory every WATCH_SECONDS and, above
    limit (bytes), says so on stderr and ends the process at once with exit status MAX_RSS_EXIT; its parent then stops
    the other workers and the run (forked_map)."""
    def watch():
        while True:
            held = rss()
            if held > limit:
                os.write(2, ("oft lint: %s: it stops\n" % _over(held, limit)).encode())
                os._exit(MAX_RSS_EXIT)
            time.sleep(WATCH_SECONDS)
    threading.Thread(target=watch, daemon=True).start()


def _forked_init(fn, limit):
    global _FORKED
    _FORKED = fn
    if limit is not None:
        _watch(limit)


def _forked_one(item):
    return _FORKED(item)


# A cgroup's memory.current counts the page cache, which the kernel hands back rather than failing an allocation,
# so memory.max less memory.current is not what the processes in it may take: a pod that has just checked this
# repository out holds nearly its whole limit in cache and so reads as having almost none left (OSSV-470: 0.68 GiB
# of a 16 GiB pod, one process on 16 CPUs, 4,335 s against 758 s).  RECLAIMABLE is what counts as free again:
# inactive_file, the term Kubernetes and cadvisor leave out of a cgroup's working set, so the figure here is the one
# the platform itself judges the pod by; less the shmem in it (tmpfs, /dev/shm), which lies on the same lists but
# which no swap can reclaim.  active_file and slab_reclaimable are reclaimable too and are deliberately left in:
# they are the cache this lint is reading and the directory entries it is walking, and a pool sized over what its
# cgroup holds is killed, which is worse than slow.
#
# memory.current and memory.stat are two files, so two moments, and nothing makes them agree.  Crediting cache the
# cgroup took on after memory.current was read counts the same bytes twice: 8 GiB of anonymous memory that never
# moves and 8 GiB of cache arriving between the two reads read as a whole 16 GiB limit free, twice the pool the
# memory supports, which is the direction that ends in a killed worker (the first review of pull request 2579).
# So memory.stat is read twice, on either side of memory.current, and the credit is the SMALLER of the two, cut
# again to the chosen memory.current less the larger anon either reading saw.  Cache that moves once cannot then
# be credited against a total read without it; cache that moves repeatedly can still leave the bounded excess
# the paragraph below names.
#
# What this deliberately does not do is rebuild memory.current out of the fields of memory.stat.  Two reviews of
# that pull request each found a field such a sum leaves out -- `kernel`, which no kernel printed before Linux
# 5.19, and `sock`, which is not inside `kernel` at all -- and each omission reads as memory that is free when it
# is held: 12 processes where 8 fit, both times.  A kernel may add another field tomorrow.  memory.current is the
# one total the kernel itself keeps, so it is the only total used here.
#
# A reading that is not there subtracts nothing -- the low side, and never silently none at all: memory_reading
# says which reading was missing and default_jobs prints it.
# the fields a credit needs: the cache a cgroup can hand back by its own accounting, and the anonymous memory
# that bounds it.  Every one is needed, since a field that is not there would otherwise be read as a zero.
RECLAIMABLE = ("inactive_file", "shmem", "file", "anon")
MemoryReading = collections.namedtuple("MemoryReading", "available why")


def _gib(n):
    return "%.2f GiB" % (n / 2 ** 30)


def _reclaimable(stat):
    """One reading of a cgroup's memory.stat (at path stat): (the cache the kernel can hand back -- inactive_file,
    no more than the file total beside it, less the shmem no swap can reclaim -- the anonymous memory it says is
    held, which no credit may be taken out of, and how both were read).  (None, None, why) where the file, or a
    field the credit needs, is not there."""
    held = {}
    try:
        with open(stat) as f:
            for line in f:
                field, _, value = line.partition(" ")
                try:
                    held[field] = int(value)
                except ValueError:
                    pass
    except OSError:
        return None, None, "no memory.stat beside it"
    absent = [field for field in RECLAIMABLE if field not in held]
    if absent:
        return None, None, "its memory.stat has no " + " and no ".join(absent)
    return (max(0, min(held["inactive_file"], held["file"]) - held["shmem"]), held["anon"],
            "inactive_file %s of file %s, less shmem %s, beside anon %s"
            % (_gib(held["inactive_file"]), _gib(held["file"]), _gib(held["shmem"]), _gib(held["anon"])))


def memory_reading(proc="/proc", cgroup="/sys/fs/cgroup"):
    """What this process and its workers may take, and where the figure came from: MemoryReading(available, why).
    available is bytes: MemAvailable of proc/meminfo, and no more than the narrowest cgroup (version 2) that holds
    this process allows, at any level -- its memory.max, less its memory.current, plus the cache the kernel can
    hand back (RECLAIMABLE).  A level with a readable finite memory.max and a first memory.current is read five
    times -- memory.stat, memory.max, memory.current, memory.stat, memory.current -- taking the total at the
    larger of its two readings and the cache at the smaller of its two; a level without a usable finite limit or
    first total is skipped before the second stat and current reads.
    available is None when, and only when, proc/meminfo has no MemAvailable.  why is one line, naming MemAvailable
    and the readings of the one cgroup that bound the answer -- not of every level looked at -- and naming a
    reading that was not there in place of the figure it would have given."""
    try:
        with open(os.path.join(proc, "meminfo")) as f:
            avail = next(int(line.split()[1]) * 1024 for line in f if line.startswith("MemAvailable:"))
    except (OSError, StopIteration, ValueError):
        return MemoryReading(None, "%s has no MemAvailable, so how much memory there is is unknown"
                                   % os.path.join(proc, "meminfo"))
    host = "MemAvailable %s" % _gib(avail)
    try:
        with open(os.path.join(proc, "self", "cgroup")) as f:
            parts = [p for p in next(line for line in f if line.startswith("0::"))[3:].strip().split("/") if p]
    except (OSError, StopIteration):
        return MemoryReading(avail, "%s; no cgroup v2 line in %s"
                                    % (host, os.path.join(proc, "self", "cgroup")))
    capped = []
    for i in range(len(parts), -1, -1):
        where = os.path.join(cgroup, *parts[:i])
        before, anon_before, how_before = _reclaimable(os.path.join(where, "memory.stat"))
        try:
            with open(os.path.join(where, "memory.max")) as f:
                text = f.read().strip()
            with open(os.path.join(where, "memory.current")) as f:
                first = int(f.read())
            limit = None if text == "max" else int(text)
        except (OSError, ValueError):
            continue
        if limit is None:
            continue
        after, anon_after, how_after = _reclaimable(os.path.join(where, "memory.stat"))
        try:
            with open(os.path.join(where, "memory.current")) as f:
                current, again = max(first, int(f.read())), True
        except (OSError, ValueError):
            current, again = first, False
        # Each figure at its least favourable reading, because no two of these files can be read at one moment:
        # the five readings of a level run memory.stat, memory.max, memory.current, memory.stat, memory.current,
        # and the total is taken at the larger of its two and the cache at the smaller of its two.  A cgroup that
        # moves once while they are made cannot then have cache credited against a total that was read without
        # it, in either direction.  The credit is never more than the total, since nothing can be handed back
        # that is not held, and never more than what is left of the total once the anonymous memory either
        # reading saw is set aside, since none of that is cache whatever moved when.  A total that could not be
        # read a second time credits nothing, rather than falling back to the one reading this was built to stop
        # trusting alone.
        #
        # What this is not: a guarantee.  Measured over every interleaving of a family of readings, a cgroup
        # that moves once or twice while the five are made never comes out above what it holds; one that moves
        # three times or more can, by no more than the cache that moved (the fifth review of pull request 2579,
        # 5.7 million readings, worst excess 7 GiB on a 16 GiB limit).  The alternative to a bounded credit is
        # no credit, which is the 5.7x this exists to remove.  No clamp to the limit sits under any of it, and
        # no sum of memory.stat's own fields stands in for memory.current (the comment above).
        free = (None if before is None or after is None or not again else
                max(0, min(before, after, current - max(anon_before, anon_after))))
        # A cgroup over its limit may still have cache to hand back, so this floors the figure at none rather
        # than reading a total above the limit as a debt: it is the arithmetic, not a claim that there is nothing.
        here = max(0, limit - current + (free or 0))
        capped.append((here, "cgroup /%s memory.max %s less memory.current %s plus reclaimable %s (%s) = %s"
                             % ("/".join(parts[:i]), _gib(limit), _gib(current),
                                "none" if free is None else _gib(free),
                                "its memory.current could not be read a second time" if not again else
                                how_before if how_before == how_after else
                                "%s before memory.current and %s after it" % (how_before, how_after), _gib(here))))
    if not capped:
        return MemoryReading(avail, "%s; no cgroup memory limit on %s or above it"
                                    % (host, os.path.join(cgroup, *parts)))
    here, why = min(capped, key=lambda cap: cap[0])
    return MemoryReading(min(avail, here), "%s; %s" % (why, host))


def pool_cpus():
    """The default number of a pool's workers in oft lint, and in the tests' loads of the whole tree: what `nproc`
    answers, at most the CPUs this process may run on (facts.cpus).  A runner of the self-hosted pool gives its pod a
    CPU quota on a node of many more CPUs: there the affinity set counts the node's, and the runner image's nproc
    answers the quota; elsewhere nproc answers the affinity set.  Where nproc does not run within 10 s, fails, or
    prints no positive count, facts.cpus.  facts.cpus itself stays the affinity set, since keys.checker hashes
    facts.py: a change there moves every proof unit's key.  The tree's other readings of nproc for a pool are the
    stream tools' unread-tables script, dev/stream/src/ossv/tools_check.py and tools/publish/verify's file_cpus, which
    holds this rule in a copy of its own (verify imports no oft module but the run's --oft tools)."""
    here = facts.cpus()
    try:
        said = subprocess.run(["nproc"], capture_output=True, timeout=10)
    except (OSError, subprocess.SubprocessError):
        return here
    count = re.fullmatch(rb"([1-9][0-9]*)\n?", said.stdout) if said.returncode == 0 else None
    return min(int(count.group(1)), here) if count else here


def default_jobs(explain=False, proc="/proc", cgroup="/sys/fs/cgroup"):
    """The default number of processes of forked_map: the CPUs this process may run on as nproc counts them
    (pool_cpus), but no more than the available memory (memory_reading) holds at WORKER_GIB each, and at least 1.
    With explain, one line on stderr: the number, the CPUs, the memory it was sized from and memory_reading's
    account of where that came from -- MemAvailable and the one cgroup that bound it -- so that a run on one
    process says whether the machine is small or the reading of it was."""
    cpus, reading = pool_cpus(), memory_reading(proc, cgroup)
    avail = reading.available
    jobs = cpus if avail is None else max(1, min(cpus, avail // int(WORKER_GIB * 2 ** 30)))
    if explain:
        print("oft lint: %d process(es) for the per-file rules: %d CPU(s), %s available at %g GiB each; %s"
              % (jobs, cpus, "unknown" if avail is None else _gib(avail), WORKER_GIB, reading.why), file=sys.stderr)
    return jobs


def forked_map(fn, items, jobs, chunksize=16):
    """[fn(item) for item in items], on up to jobs processes, each taking chunksize items at a time (small chunks: a
    file runs from a few bytes to megabytes).  The workers are forked from this process, so each starts with fn and
    what it reads as they are here, never pickled; the results come back in the order of items, so the result is the
    same as one process's.  Each worker watches its own memory (_watch).  A worker that dies (past its bound, or ended
    by the out-of-memory killer) stops the others and fails the run (ResourceStop) instead of hanging it."""
    if jobs <= 1 or len(items) < 2 or "fork" not in multiprocessing.get_all_start_methods():
        return [fn(item) for item in items]
    try:
        with concurrent.futures.ProcessPoolExecutor(min(jobs, len(items)),
                                                    mp_context=multiprocessing.get_context("fork"),
                                                    initializer=_forked_init, initargs=(fn, _MAX_RSS)) as pool:
            return list(pool.map(_forked_one, items, chunksize=chunksize))
    except concurrent.futures.process.BrokenProcessPool as e:
        raise ResourceStop("oft lint: a worker process ended without its result (past --max-rss-gib, as it says "
                           "above, or ended by the system): the run stops") from e


def scan_files(root, tree, known, own, files, jobs, targets=None, contracts=None, third_party=None, private=None,
               internal_tree=False):
    """scan_file for each of files, in their order, on up to jobs processes (forked_map), each starting with the tree
    loaded here."""
    return forked_map(lambda rel: scan_file(root, rel, tree, known, own, targets, contracts, third_party, private,
                                            internal_tree), files, jobs)


class ChangedOnlyError(Exception):
    """--changed-only cannot say which files differ from its base: lint stops rather than read too few."""


def git_changes(root, base):
    """(the paths that git's diff names, the untracked files .gitignore does not exclude): the change since commit
    `base`, each a list with no empty name.  root must be the top of a git checkout: git names every path from there,
    and walk names them from root.  base must name a commit: a word that names a path instead would compare the index
    with the work tree, an empty change after a commit.  A path of the diff that git's index lacks, or that is neither
    on disk nor left out by a sparse checkout (left_out), is a file the base holds and the change deletes (a rename's
    old path among them), and an untracked file that the diff does not name is one that the base does not hold
    (deleted_proof_files, _run)."""
    top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"], capture_output=True)
    if top.returncode != 0 or os.path.realpath(top.stdout.decode().rstrip("\n")) != os.path.realpath(root):
        raise ChangedOnlyError("%s is not the top of a git checkout: git names the files that differ from %s "
                               "relative to the top" % (root, base))
    commit = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "--quiet", base + "^{commit}"],
                            capture_output=True) if not base.startswith("-") else None
    if commit is None or commit.returncode != 0:
        raise ChangedOnlyError("%r names no commit of %s" % (base, root))
    diff = subprocess.run(["git", "-C", root, "diff", "--name-only", "--no-renames", "-z",
                           commit.stdout.decode().strip(), "--"],
                          stdout=subprocess.PIPE, check=True).stdout.decode().split("\0")
    new = subprocess.run(["git", "-C", root, "ls-files", "-z", "--others", "--exclude-standard", "--"],
                         stdout=subprocess.PIPE, check=True).stdout.decode().split("\0")
    return [p for p in diff if p], [p for p in new if p]


def changed_since(root, base):
    """The paths that differ from commit `base`: changed, added, renamed or deleted since it, staged or not, and the
    untracked files .gitignore does not exclude (git_changes)."""
    diff, new = git_changes(root, base)
    return set(diff) | set(new)


def read_by_every_verdict(rel):
    """Whether a change to rel can change the per-file rules' verdict on another file.  Four files are read by every
    verdict: a project's project.yaml and a harness's harness.yaml (facts), a finding's finding.yaml, whose links
    fact_urls records and whose state decides which project.yaml and build records may name the port's internal copy
    (_internal_port_lines, as a project.yaml's private_harnesses and release do), and lint-exceptions.yaml, whose
    entries clear findings in other files (an entry removed there leaves a finding in a file that did not change).  A
    build record decides the licence rule on its own fuzz target's proof files (anthropic_targets), a project's NOTICE
    (PROJECT_NOTICE) the licence rule on its project's proof files (private_projects), the table of third-party proof
    files (THIRD_PARTY) the licence and private-data rules on each file a row names (load_third_party), a licence text
    lint pins (PINNED_VERBATIM), added or removed, the licence rule on each row's file under that licence
    (scan_third_party_text), and a symbol fact (which paths.py classes as facts) the contract-literals rule on its fuzz
    target's contract files (contract_symbols).  The set is wider on purpose, a margin, so that it does not lose a file
    a later rule reads: every file paths.py classes as facts, every build record (which facts.load reads too, and which
    re-reads the whole tree rather than only its fuzz target's files), and every .gitattributes, which changes the
    bytes git checks out for a file whose blob did not change (line ends, encoding).  CHANGELOG.md is the one fact left
    out: no rule reads it but as a file of its own (fact_urls reads projects, harnesses and findings, and facts.load
    does not parse it), so a change to it alone has the per-file rules read that one file."""
    return (rel in (EXCEPTIONS, THIRD_PARTY) or rel in PINNED_VERBATIM or os.path.basename(rel) == ".gitattributes"
            or (rel != "CHANGELOG.md" and any(cls == "facts" for cls, _, _ in paths.classify(rel)))
            or (_FINDING_FILE.match(rel) is not None and rel.endswith("/finding.yaml"))
            or _BUILD_RECORD.match(rel) is not None or paths.match(PROJECT_NOTICE, rel) is not None)


def running_tools(root):
    """The directory of the code running this lint, relative to root, when it is inside root (a local ./oft lint), or
    None (CI runs the base's tools, outside the tree it judges).  A change under it can change any file's verdict."""
    rel = os.path.relpath(os.path.realpath(HERE), os.path.realpath(root))
    return None if rel == ".." or rel.startswith(".." + os.sep) else rel.replace(os.sep, "/")


def _reads_every_file(root, since):
    """The paths of since (changed_since) that make the per-file rules read every file under --changed-only: a file
    that a verdict on another file may read (read_by_every_verdict), or one of the code running this lint
    (running_tools), sorted."""
    tools = running_tools(root)
    return sorted(rel for rel in since if read_by_every_verdict(rel)
                  or (tools is not None and (tools == "." or rel.startswith(tools + "/"))))


# ---------------------------------------------------------------- the two modes

# oft lint in two modes (Dispatch issue OSSV-887, R3).  A step of _run whose findings each read the files of one
# project, and the shared values its input file holds, runs in the per-project mode, for the projects that the run
# names (its subjects); every other step runs in the cross-project mode (plan D1, D7, D9), and so do the per-project
# steps of each project that the steps judge and that is no subject (_run's strays).  The whole run is the
# cross-project part and every subject's part, in one process: it loads the facts once, reads each file once on one
# pool of processes, and gives each finding to the part of the step that made it (run's parts, plan D3).  The modes
# run the same step code.

# beside its own files, each project's part reads the table of third-party proof files (THIRD_PARTY) and the licence
# texts its rows name, directly under LICENSES/ (scan_third_party_text): mode_files
LICENSES = "LICENSES/"
# the old layout's top folders of a fuzz target's proofs, counterexamples and findings, and so of findings/<p>/
# unpatched.yaml: a file under one can make the facts layout old (facts.Tree.layout; patches/ cannot), so rule_files
# leaves out nothing while the tree holds one
_OLD_UNIT_TOPS = tuple(top + "/" for top in layout.CHANGE_NAMES)
# the per-project input file (write_inputs) and the values of release.yaml it holds: the ones the steps of the
# per-project mode read, the namespace (scan_namespace, and the logical names of the proof files), the recipes and
# source archives a source bundle may cite (bundle_pins), and images with builder alone (check_records).  An enrolment
# changes counts and image_libraries, which it leaves out, and opam_stem names no file a release ships (OSSV-798), so
# it is left out too.  v2 holds internal_tree (cluster-word), so an input file of v1, which lacks it, is refused by its
# format and never read as a public tree's.
INPUT_FORMAT = "oft lint project input v2"
INPUT_RELEASE = ("namespace", "recipe", "recipes", "sources")
# the report of a run (oft lint --report, report)
REPORT_FORMAT = "oft lint report v1"
# the lists of each part of a run (run's parts) and of the report: the findings, and the three side lists
PART_LISTS = ("findings", "pending", "donors", "expired")


class Refused(ValueError):
    """A run, or a write of input files, that lint refuses before it judges anything: an argument the mode does not
    take, an input file it cannot take, a name that is no subject of the tree.  `oft lint` and `oft lint-inputs` exit
    2 on it."""


def _refuse_strangers(names, every, root):
    """Refused, naming each of names that is no subject of the tree at root (every: its subjects)."""
    strangers = sorted(set(names) - set(every))
    if strangers:
        raise Refused("%s: no project of the tree at %s (lint.subjects)" % (", ".join(strangers), root))


def canonical_json(data):
    """data as the text of the input file and the report: JSON with its keys sorted, an indent of one, no escape of
    a character that is not ASCII, and a final line break."""
    return json.dumps(data, sort_keys=True, indent=1, ensure_ascii=False) + "\n"


def report(mode, parts):
    """The report of a run whose parts (run's parts) are parts: its mode, "whole", "cross" or "project"; each
    subject's part under projects, and the cross-project part under cross (None when the run has none); each list the
    sorted str() of its findings."""
    def lists(part):
        return {k: sorted(str(f) for f in part[k]) for k in PART_LISTS}
    return {"format": REPORT_FORMAT, "mode": mode,
            "projects": {p: lists(part) for p, part in parts.items() if p is not None},
            "cross": lists(parts[None]) if None in parts else None}


def project_of(rel):
    """The project the tree's file rel belongs to (plan D2): p when layout.canonical(rel) is projects/<p>/<one or more
    parts>, so a file of p's proofs, counterexamples, findings, unpatched.yaml or patches in the old layout too; None
    for notes/<p>.md, proofs/lib/ and every path outside projects/."""
    parts = layout.canonical(rel).split("/")
    return parts[1] if len(parts) > 2 and parts[0] == "projects" and parts[1] else None


def subjects(paths):
    """The projects of a tree whose files are paths (as git ls-tree -r --name-only or walk gives them): each project
    that project_of gives for one of them, sorted.  A directory with no project.yaml, or with one that fails its
    schema, is one."""
    return sorted({p for p in map(project_of, paths) if p is not None})


def mode_files(paths, project=None):
    """The sorted paths of paths (a tree's files, as subjects takes them) that a mode reads: for a project, each of its
    files (project_of) and, where paths holds them, THIRD_PARTY and each file directly under LICENSES/; for None, the
    cross-project mode, every path (plan D8).  These are the files the mode opens, not every path whose change can
    change its findings (rule_files): the input file it reads too is not a file of the tree and is built from the
    files of every project, and the code that runs is not among them.  The tools are among rule_files' paths, as
    every path that is not another project's proof or counterexample file is."""
    if project is None:
        return sorted(paths)
    # project_of(rel) is project only for a path under projects/<project>/ or under <project>/ of an old-layout top
    # folder, the places layout.canonical moves to projects/<project>/: so only those paths are asked
    prefixes = tuple("%s/%s/" % (top, project) for top in ("projects",) + layout.OLD_TOPS)
    return sorted(rel for rel in paths if (rel.startswith(prefixes) and project_of(rel) == project)
                  or rel == THIRD_PARTY or (rel.startswith(LICENSES) and "/" not in rel[len(LICENSES):]))


def rule_files(paths, project=None):
    """The sorted paths of paths (a tree's files, as subjects takes them) whose change can change a mode's findings:
    W4's path rule.  For a project P, every path but the files of another project's fuzz targets that no value of P's
    input file (write_inputs) reads: the files under projects/<Q>/<h>/proofs/ and projects/<Q>/<h>/counterexamples/,
    for each project Q other than P, that read_by_every_verdict does not name.  So mode_files' paths are among them, and
    the files that P's input file is built from: every fact (a source/ file is one, paths.py), lint-exceptions.yaml,
    every finding, and every build record, symbol fact and .gitattributes.  The rule is what it leaves out, the paths
    of paths that are not here, so that a path it does not name, one that a change adds, is in it.  While paths holds
    a path under proofs/, counterexamples/ or findings/ at the top of the tree (an old-layout unpatched.yaml is one),
    it leaves out nothing: the tree's facts layout, which every input file holds, can then change with a file of any
    project.  For None, the cross-project mode, every path."""
    if project is None or any(rel.startswith(_OLD_UNIT_TOPS) for rel in paths):
        return sorted(paths)
    return sorted(rel for rel in paths if not _out_of_rule(rel, project))


def _out_of_rule(rel, project):
    """Whether rel is a file that rule_files leaves out of project's rule: a file under projects/<Q>/<h>/proofs/ or
    projects/<Q>/<h>/counterexamples/ of a fuzz target h of a project Q other than project, that
    read_by_every_verdict does not name."""
    parts = rel.split("/", 4)
    return (len(parts) == 5 and all(parts) and parts[0] == "projects" and parts[1] != project
            and parts[2] not in layout.NOT_A_HARNESS and "/".join(parts[:4]) in layout.barrier_dirs(parts[1], parts[2])
            and not read_by_every_verdict(rel))


def _where_path(where):
    """The file or folder that a finding's where names: where without its line, a trailing :<digits>, so a path that
    holds a colon and no line keeps it."""
    return re.sub(r":[0-9]+$", "", where)


def _step_project(where):
    """The project of the file or folder that a finding of a per-project step names: each such step names its
    project's folder, projects/<p>, or one of its files (project_of), with its line after a colon.  None for any
    other."""
    path = _where_path(where)
    parts = path.split("/")
    if len(parts) == 2 and parts[0] == "projects" and parts[1]:
        return parts[1]
    return project_of(path)


def _entry_project(e):
    """The project an entry of lint-exceptions.yaml belongs to (plan D2): a licence-pending entry's, the project of its
    unit when that is a string of _UNIT's form; another entry's, the project of its path (project_of) when that is a
    string.  None for any other; an entry of a project that is no subject of the run is the cross-project part's."""
    if not isinstance(e, dict):
        return None
    if e.get("rule") == PENDING:
        unit = e.get("unit")
        return unit.split("/")[0] if isinstance(unit, str) and _UNIT.fullmatch(unit) else None
    path = e.get("path")
    return project_of(path) if isinstance(path, str) else None


def _input_release(release):
    """What an input file holds of release.yaml's values (tree.release): INPUT_RELEASE and images with builder
    alone, those it has; None for none."""
    if release is None:
        return None
    out = {k: release[k] for k in INPUT_RELEASE if k in release}
    if isinstance(release.get("images"), dict):
        out["images"] = {k: v for k, v in release["images"].items() if k == "builder"}
    return out


def _input_reads(root, rel, own, index, donor_names):
    """What the per-project mode asks the whole tree's values about rel, a project's file, when the per-file rules
    read it (rule_texts): (the URLs of index, fact_url_index of fact_urls, that admit a link of it, the names of
    donor_names, read_from_donor_names, that its `Read from:` comments name).  A file that is not read as text asks
    nothing."""
    text = read_text(os.path.join(root, rel), facts.file_cap(rel))
    if text is None:
        return frozenset(), frozenset()
    _, links, read_from = rule_texts(rel, text, own)
    admitted = frozenset() if links is None else frozenset(
        k for _, u in link_targets(links, rel) if u for k in admitting(u, index))
    named = frozenset() if read_from is None or "Read from:" not in read_from else (
        frozenset(m.group(1) for m in READ_FROM.finditer(read_from)) & donor_names)
    return admitted, named


def write_inputs(root, out_dir, projects=None, changed=None, pr_kind=None, changed_only=None, pending_base=None,
                 jobs=None):
    """Write <out_dir>/<P>.json, the input file of the per-project mode, for each subject P of the tree at root (or
    each of projects), and return their paths, in the order of the subjects.  It holds each value that a step of P's
    part reads and that is no file of P or of mode_files (plan D5): of the whole tree, release.yaml's values that the
    steps read (_input_release), its facts layout, whether it is the internal tree (it has PUBLISH_DIR, which a copy of
    P's files has not: cluster-word reads it, _run's internal_tree), the URLs of fact_urls that admit a link of P's
    files, the names of read_from_donor_names that their `Read from:` comments name, P's entries of oss_verify_sources,
    private_projects and anthropic_targets (None for every input with pr_kind contributor), P's entries of
    lint-exceptions.yaml in file order, P's paths a sparse checkout leaves out and those of them git holds as symbolic
    links; and what the flags give P's steps: changed with pr_kind and pending_base (apply_pending's proof_change, and
    the units of P the base's entries list), and changed_only (whether the per-file rules read every file, and P's
    paths that differ from it).  So one project's change moves no other project's input file.  It reads no clock: the
    rules of a licence-pending entry that read the date are the cross-project part's (_settle_late), so the date moves
    no input file.  It loads the facts once and reads each text file of the projects once, on jobs processes
    (forked_map) under run's default memory bound.  The tree at root is the one the per-project runs judge: an input
    file written from another tree gives wrong findings and no error.  Refused (a ValueError) for a name of projects
    that is no subject of the tree; IndexUnreadable, which writes nothing, when git will not list the checkout's files
    (walk, left_out)."""
    with _rss_bound(MAX_RSS_GIB):
        return _write_inputs(os.path.abspath(root), out_dir, projects, changed, pr_kind, changed_only, pending_base,
                             jobs)


def _write_inputs(root, out_dir, projects, changed, pr_kind, changed_only, pending_base, jobs):
    since = None if changed_only is None else changed_since(root, changed_only)
    tree = facts.load(root, jobs=pool_cpus())
    files, unread = walk(root), left_out(root)
    owner = {rel: project_of(rel) for rel in set(files) | unread}
    every = sorted(set(owner.values()) - {None})   # the subjects of the tree (subjects)
    named = every if projects is None else sorted(set(projects))
    _refuse_strangers(named, every, root)
    if not named:
        return []
    own = oss_verify_sources(tree)
    donor_names = read_from_donor_names(tree)
    targets = None if pr_kind == "contributor" else anthropic_targets(root)
    private = private_projects(tree)
    links = index_links(root, unread)
    base = base_pending_entries(pending_base) if changed is not None and pending_base else None
    reads_every = None if since is None else bool(_reads_every_file(root, since))
    entries = {p: [] for p in named}
    for e in load_exceptions(root):
        p = _entry_project(e)
        if p in entries:
            entries[p].append(e)
    unread_of, since_of = collections.defaultdict(list), collections.defaultdict(list)
    for rel in sorted(unread):
        unread_of[owner[rel]].append(rel)
    for rel in sorted(since or ()):
        since_of[project_of(rel)].append(rel)
    # the files of the projects whose links and `Read from:` lines the per-file rules read: but an internal path, which
    # they read for secrets alone (_secret_only)
    read = [rel for rel in files if owner[rel] in entries and not _secret_only(rel)]
    index = fact_url_index(fact_urls(tree))
    if jobs is None:
        jobs = default_jobs(explain=True) if len(read) >= PARALLEL_FILES else 1
    check_rss()   # before the workers fork: each starts with what this process holds
    admitted, named_donors = collections.defaultdict(set), collections.defaultdict(set)
    for rel, (urls_of, names_of) in zip(read, forked_map(lambda rel: _input_reads(root, rel, own, index, donor_names),
                                                          read, jobs)):
        admitted[owner[rel]] |= urls_of
        named_donors[owner[rel]] |= names_of
    _, _, proof_change = change_units(changed, base)
    targets_of, base_of = (_units_by_project(units or ()) for units in (targets, base))
    own_of = collections.defaultdict(list)
    for s in sorted(own):   # projects/<p>/<h>/source/
        own_of[s.split("/")[1]].append(s)
    release, tree_layout = _input_release(tree.release), tree.layout
    internal_tree = os.path.isdir(tree.path(PUBLISH_DIR))
    os.makedirs(out_dir, exist_ok=True)
    written = []
    for p in named:
        data = {"format": INPUT_FORMAT, "project": p, "release": release, "layout": tree_layout,
                "internal_tree": internal_tree,
                "fact_urls": sorted(admitted[p]), "donor_names": sorted(named_donors[p]),
                "oss_verify_sources": own_of[p], "private": private.get(p),
                "anthropic_targets": None if targets is None else targets_of[p],
                "exceptions": entries[p], "unread": unread_of[p],
                "unread_links": sorted(links.intersection(unread_of[p])),
                "changed": None if changed is None else {
                    "proof_change": proof_change, "base_units": None if base is None else base_of[p]},
                "changed_only": None if since is None else {"every": reads_every, "since": since_of[p]}}
        path = os.path.join(out_dir, p + ".json")
        with open(path, "w", encoding="utf-8") as f:
            f.write(canonical_json(data))
        written.append(path)
    return written


def _units_by_project(units):
    """{project: its units, sorted} of units ("<project>/<fuzz target>", among other values, which are left out)."""
    out = collections.defaultdict(list)
    for u in sorted(u for u in units if isinstance(u, str)):
        out[u.split("/")[0]].append(u)
    return out


def _strings(v):
    """Whether v is a list of strings."""
    return isinstance(v, list) and all(isinstance(x, str) for x in v)


# each key of an input file, and what its value is
_INPUT_KEYS = {
    "format": lambda v: v == INPUT_FORMAT, "project": lambda v: isinstance(v, str),
    "release": lambda v: v is None or isinstance(v, dict), "layout": lambda v: v in layout.LAYOUTS,
    "fact_urls": _strings, "donor_names": _strings, "oss_verify_sources": _strings,
    "private": lambda v: v is None or isinstance(v, bool), "internal_tree": lambda v: isinstance(v, bool),
    "anthropic_targets": lambda v: v is None or _strings(v),
    "exceptions": lambda v: isinstance(v, list) and all(isinstance(e, dict) for e in v),
    "unread": _strings, "unread_links": _strings,
    "changed": lambda v: v is None or (
        isinstance(v, dict) and set(v) == {"proof_change", "base_units"}
        and isinstance(v["proof_change"], bool) and (v["base_units"] is None or _strings(v["base_units"]))),
    "changed_only": lambda v: v is None or (
        isinstance(v, dict) and set(v) == {"every", "since"} and isinstance(v["every"], bool)
        and _strings(v["since"])),
}


def read_inputs(inputs, projects):
    """{P: the data of its input file, <inputs>/<P>.json} for each P of projects (write_inputs).  Refused (a
    ValueError), naming the file, for one that is missing, is not JSON, or is not of the format or of P; and for input
    files that differ in release, in layout, in internal_tree or in whether anthropic_targets is null, which were
    written from different trees or with different pr_kind, so that no run takes them together."""
    given, where = {}, {}
    for p in sorted(set(projects)):
        path = where[p] = os.path.join(inputs, p + ".json")
        try:
            with open(path, encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError) as e:
            raise Refused("%s: no input file of oft lint's per-project mode: %s" % (path, e)) from e
        if not isinstance(data, dict) or set(data) != set(_INPUT_KEYS):
            raise Refused("%s: not an input file of format %r: its keys are not %s"
                          % (path, INPUT_FORMAT, ", ".join(sorted(_INPUT_KEYS))))
        bad = sorted(k for k, ok in _INPUT_KEYS.items() if not ok(data[k]))
        if bad or data["project"] != p:
            raise Refused("%s: not the input file of format %r of %s: %s"
                          % (path, INPUT_FORMAT, p, ", ".join(bad or ["project"])))
        given[p] = data
    first = min(given)
    for p, data in sorted(given.items()):
        for what, same in (("release", data["release"] == given[first]["release"]),
                           ("layout", data["layout"] == given[first]["layout"]),
                           ("internal_tree", data["internal_tree"] == given[first]["internal_tree"]),
                           ("whether anthropic_targets is null",
                            (data["anthropic_targets"] is None) == (given[first]["anthropic_targets"] is None))):
            if not same:
                raise Refused("%s and %s differ in %s: they were written from different trees or with different "
                              "pr_kind, and one run takes neither with the other" % (where[first], where[p], what))
    return given


class _InputTree(facts.Tree):
    """A loaded tree whose facts layout is the whole tree's, as its input files give it (facts.Tree.layout reads the
    tree at hand, and a copy of one project's files can be in another layout than the whole tree)."""

    @property
    def layout(self):
        return self.input_layout


def _confine(tree, given):
    """Give the loaded tree what the per-project mode reads of the whole tree from its input files, given (read_inputs):
    release.yaml's values, the facts layout, and the donor names that its files' `Read from:` comments name, which
    read_from_donor_names gives from its cache.  Each is the same in every input file of one tree or, for the names, a
    part of the whole tree's that each file asks only of its own."""
    first = given[min(given)]
    tree.release = first["release"]
    tree.__class__ = _InputTree
    tree.input_layout = first["layout"]
    tree._read_from_donor_names = {n for data in given.values() for n in data["donor_names"]}


# What the steps of one part of a run read beyond its files (plan D5): entries, its entries of lint-exceptions.yaml
# but the licence-pending ones, as [(index, entry)]; units and malformed, its licence-pending ones (pending_units);
# proof_change, whether the change changes a proof file (change_units); base, the set of the units the base's
# licence-pending entries list (None: no base); scope, the files the per-file rules read (None: every file);
# canonical, scope and its left-out files as canonical_paths gives them; unread_units, the units of its left-out
# files; late, {unit: entry} of the entries past their due date whose rules that read the date the part runs
# (late_units, _settle_late), and touched, those of their units that the change touched (pending_touched).  The
# cross-project part's late is every part's, a subject's part's is empty: so the date moves no input file and no
# subject's part (OSSV-887, R3).  The whole run and the cross-project mode build a part from the whole tree, the
# clock, the change and git, each read once for all the parts; the per-project mode from its input file.
_Part = collections.namedtuple("_Part", "entries units malformed proof_change base scope canonical unread_units late "
                                        "touched")


def _part(entries, units, malformed, proof_change, base, scope, canonical, unread_units):
    """The _Part of a part with no entry past its due date to judge: _run gives the cross-project part every one."""
    return _Part([(i, e) for i, e in entries if e.get("rule") != PENDING], units, malformed, proof_change, base, scope,
                 canonical, unread_units, {}, set())


def _live_part(entries, proof_change, base, scope, canonical, unread_units):
    """The _Part of entries ([(index, entry)]) in the whole run or the cross-project mode: proof_change, of the change
    read once for every part (change_units); base, the base's licence-pending entries (_base_entries)."""
    units, malformed = pending_units([(i, e) for i, e in entries if e.get("rule") == PENDING])
    return _part(entries, units, malformed, proof_change, None if base is None else set(base), scope, canonical,
                 unread_units)


def _given_part(data):
    """The _Part of a subject in the per-project mode: its input file's data."""
    entries = list(enumerate(data["exceptions"]))
    units, malformed = pending_units([(i, e) for i, e in entries if e.get("rule") == PENDING])
    changed, only = data["changed"], data["changed_only"]
    scope = None if only is None or only["every"] else set(only["since"])
    return _part(entries, units, malformed, changed is not None and changed["proof_change"],
                 None if changed is None or changed["base_units"] is None else set(changed["base_units"]), scope,
                 canonical_paths(scope, data["unread"]), {layout.unit_of(rel) for rel in data["unread"]} - {None})


def _stopped(parts, keys, finding):
    """[finding], the one finding of a run that stops before its steps (IndexUnreadable, no files): in parts, each
    part of keys holds it.  No finding of the tree, it is outside the equality of the modes (plan D9)."""
    if parts is not None:
        parts.update((k, dict({name: [] for name in PART_LISTS}, findings=[finding])) for k in keys)
    return [finding]


def run(root, changed=None, pr_kind=None, base=None, skeleton=False, release=False, changed_only=None, jobs=None,
        public=None, pending=None, today=None, max_rss_gib=MAX_RSS_GIB, pending_base=None, expired=None,
        donors=None, projects=None, cross=False, inputs=None, parts=None):
    """All findings for the tree at root.  skeleton=True accepts a tree with
    no facts at all (no release.yaml, no projects/): the text rules still run
    over every file (unless changed_only narrows them), which is how the
    repository's own tools are checked before a release has been exported
    into it.  Every run compares each build record with its project's pins
    and judges the port patches of each project that ships
    (check_records_every_lint, rule records).  release=True adds what only a
    release must satisfy: no placeholder digest or commit is left, every
    project folder holds its project page (a shared generated file, which
    only a release of the public repository carries), every build record is
    complete and says what the facts say (the rest of records: check_records,
    check_static_asan), and, read from the public repositories through public
    (default: a model.Public, which reads GitHub), the checker image pins the
    model's files (model) and every commit the release pins is public (pins).
    base: the trusted base tree CI
    compares the findings ledger with (check_changes).  changed_only=BASE runs the
    per-file text rules only over the files that differ from commit BASE, or
    over every file when one that a verdict may read differs from it
    (read_by_every_verdict) or the code running this lint does
    (running_tools), and says so on stderr; the rules over the whole tree
    still run, but the byte checks of paths read the files the per-file
    rules read and each
    path under the classifier/ folder of a directory whose proof.yaml they
    read, a deleted one too (that file says whether the path is the program
    it pins), while every path keeps its name checks (check_paths): sound
    since a lint of the whole tree reads every byte in every merge group
    (pr.yml's whole_tree_lint, pull request #2869, which its required job
    judges; decision 3 of Dispatch issue OSSV-1029).  root must then be the
    top of a git checkout and BASE a commit
    of it (ChangedOnlyError).  The per-file text rules read an internal path
    (is_internal), which no release carries, for secrets alone, and
    cluster-word reads it as every other text file
    (scan_internal_secrets).  jobs: how many processes run the text rules
    and check_paths (default: default_jobs(), bounded by the CPUs
    and the memory available, for at least PARALLEL_FILES files to read);
    the findings do not depend on it.  max_rss_gib: the resident memory each
    process of the run may hold (None: no bound); one that holds more stops
    the run (ResourceStop).  The licence findings
    of a fuzz target that a licence-pending entry lists go to pending (a
    list, when given), not to the result (apply_pending), but a copy of the
    notice whose bytes are not the pin (_notice_copy, scan_pinned) is never
    held: it goes to the result and still counts as its unit's licence
    finding; today is the date
    an entry's due date is compared with (default: utc_today()); an expired
    entry that a change does not touch goes to expired (a list, when given);
    and a pull request's lint (changed and pending_base given: a git
    checkout of the base commit, which may be sparse) compares the entries
    with the base commit's (_base_entries).  The exempt donor
    `Read from:` lines of relocated proof files go to donors (a list, when
    given), not to the result (split_donors).

    The two modes (Dispatch issue OSSV-887, R3).  projects, a list of
    subjects of the tree (subjects), runs the per-project mode: the steps
    whose findings read one project's files, for those projects, with the
    values of the whole tree and of the flags from the input files in
    inputs (write_inputs), and no release.yaml, lint-exceptions.yaml, git
    (but walk's) or clock.  It refuses (Refused, a ValueError) changed,
    pr_kind, changed_only and pending_base, whose effect on its steps its
    input files hold, and base, skeleton and today, which change only
    cross-project steps; input files that read_inputs refuses; and a name
    that is no subject.
    cross=True runs the cross-project mode: every other step,
    with every argument, as the whole run, and the per-project steps for each
    project they judge that is no subject (walk lists none of its files: its
    folder is a symbolic link to a folder, say, or git's exclude files leave
    it out), as the whole run judges it.  Among them are the two rules of a
    licence-pending entry that read the date (_settle_late), for the entries
    of every project: an entry past its due date, and the rule of an entry
    whose series is '#<number>' and whose unit has no licence finding, after
    that date.  The whole run reads that unit's licence verdict from its own
    findings; the cross-project mode runs the per-file rules over the unit's
    files for it, and files none of their findings, which are the unit's
    project's.  Neither runs the whole run, which
    is the cross-project part and every subject's part.  parts, a dict, is
    filled with {subject: {"findings", "pending", "donors", "expired"}} and
    None for the cross-project part, each a list of Finding: each finding in
    the part of the step that made it (plan D3), but a per-project step's
    finding of a project that is no subject, which is the cross-project
    part's; and each part the run has, also one with no finding."""
    if projects is not None:
        flags = [name for name, value in (("changed", changed), ("base", base), ("pr_kind", pr_kind),
                                          ("changed_only", changed_only), ("pending_base", pending_base),
                                          ("today", today)) if value is not None]
        flags += ["skeleton"] * bool(skeleton)
        if flags:
            raise Refused("the per-project mode takes no %s: its input files (write_inputs) hold what the flags give "
                          "its steps, and base, skeleton and today change only cross-project steps" % ", ".join(flags))
        if cross or not projects or inputs is None:
            raise Refused("the per-project mode names one or more projects and the directory of their input files, "
                          "and is not the cross-project mode")
    elif inputs is not None:
        raise Refused("input files are the per-project mode's: name its projects")
    with _rss_bound(max_rss_gib):
        return _run(root, changed, pr_kind, base, skeleton, release, changed_only, jobs, public, pending, today,
                    pending_base, expired, donors, projects, cross, inputs, parts)


def _run(root, changed, pr_kind, base, skeleton, release, changed_only, jobs, public, pending, today, pending_base,
         expired, donors, projects, cross, inputs, parts):
    root = os.path.abspath(root)
    given = None if projects is None else read_inputs(inputs, projects)   # first: a refused input file reads nothing
    # since: the paths that differ from changed_only; tracked: those that git's diff names, all but the untracked files
    tracked, since = [], None
    if changed_only is not None:   # first: it may refuse the run
        tracked, untracked = git_changes(root, changed_only)
        since = set(tracked) | set(untracked)
    tree = facts.load(root, jobs=pool_cpus())
    # whether the tree is the internal one, where cluster-word runs: a per-project run reads a copy of its project's
    # files, which has no PUBLISH_DIR, so it takes that from its input files (write_inputs)
    internal_tree = os.path.isdir(tree.path(PUBLISH_DIR)) if given is None else given[min(given)]["internal_tree"]
    # (its part, finding) of each step's findings, in the order the whole run has always given them; a part is None,
    # the cross-project part, or a subject
    found = []
    if given is None:
        if skeleton and not tree.projects and not os.path.exists(tree.path("release.yaml")):
            tree.errors = []
        rules.check(tree)
        found += [(None, Finding("schema", e.split(":", 1)[0], e.split(":", 1)[1].strip() if ":" in e else e))
                  for e in tree.errors]
    else:
        _confine(tree, given)   # and no tree.errors: rules.check reads every project, so they are the cross part's
    # the parts of a run that stops before its steps: the cross-project part, or each project the run names
    stop = [None] if given is None else sorted(given)
    try:
        files = walk(root)
        unread = left_out(root) if given is None else {rel for data in given.values() for rel in data["unread"]}
    except IndexUnreadable as err:
        return _stopped(parts, stop, Finding("paths", root, "git could not list this checkout's files (%s), so "
                                             "nothing was examined" % (str(err) or "no message")))
    owner = {rel: project_of(rel) for rel in set(files) | unread}
    every = {p for p in owner.values() if p is not None}   # the subjects of the tree (subjects)
    if given is not None:
        _refuse_strangers(given, every, root)
    keys = stop + ([] if given is not None or cross else sorted(every))
    covered = set(keys)
    if unread:
        print("oft lint: %d tracked file(s) are left out of this sparse checkout (%s first): the paths rules judge "
              "their names and read no byte of them, the rules held and provenance-path read from git's objects those "
              "they must read, no other rule reads them, and an exception or a licence-pending "
              "entry that names one, or its unit, is left to a lint of the whole tree" % (len(unread), min(unread)),
              file=sys.stderr)
    # a file that differs from the commit --changed-only compares with is read by this lint, so it must be on disk
    changed_unread = sorted(unread & since) if since is not None else []
    if changed_unread:
        found.append((None, Finding("paths", changed_unread[0], "this file differs from %s, and this sparse checkout "
                                    "leaves it out (%d such file(s)): check it out, or lint the whole tree"
                                    % (changed_only, len(changed_unread)))))
    check_rss()
    if not files:
        return _stopped(parts, stop, Finding("paths", root, "no files: nothing examined"))
    mine = [rel for rel in files if owner[rel] in covered]   # the files of the run's parts
    mine_unread = {rel for rel in unread if owner[rel] in covered}
    # the strays: the projects that the per-project steps judge when they judge every one (each project facts.load
    # loads, and the project of each fuzz target with a proof folder or a build record: record_units) and that are no
    # subjects, since walk lists none of their files (their folder is a symbolic link to a folder, say, or git's
    # exclude files leave it out).  They have no part of their own, so the per-project steps' findings of them are the
    # cross part's, and the cross-project mode judges them; the per-project mode, which names subjects alone, never
    # does
    strays = set() if given is not None else (set(tree.projects) | {p for p, _ in record_units(tree)}) - every
    cross_part, per_project = None in covered, covered != {None} or bool(strays)
    # the projects the per-project steps judge: the run's own, the strays in the cross-project mode, and every one
    # (None) in the whole run
    sel = set(given) if given is not None else strays if cross else None

    def add(key, findings):
        found.extend((key, f) for f in findings)

    def by_project(findings):
        # each finding of a per-project step names a file or folder of its project (_step_project), and goes to that
        # project's part, or to the cross part for a stray.  One that names no part of this run (in the per-project
        # mode, another project or none; in the cross-project mode, a subject; in any run, a project that is neither
        # a subject nor a stray) would go to one part in the whole run and to another in a mode, and the modes would
        # differ with no error to show it: so it stops the run
        for f in findings:
            key = _step_project(f.where)
            part = None if key in strays else key
            if part not in covered:
                raise RuntimeError("oft lint: a per-project step gave a finding of %s, which is no part of this run: %s"
                                   % ("no project" if key is None else "project %s" % key, f))
            found.append((part, f))

    scope = None   # the files the per-file rules read in the whole run and the cross-project mode: None for every one
    every_file = []
    if since is not None:
        # a file's verdict reads the facts, the findings and the lint exceptions (the links they record, the sources
        # that are OSS Verify's own, the projects a finding holds back, the findings an entry clears), and is made by
        # the running code: a change to one can change the verdict on a file that did not change, so then every
        # file is read (said on stderr below, where the run has always said it)
        every_file = _reads_every_file(root, since)
        scope = None if every_file else since
    # each part's scope (_Part.scope), known before check_paths, whose byte checks read the files the per-file rules
    # read: the run's in the whole run and the cross-project mode, its input file's in the per-project mode
    if given is None:
        scopes = dict.fromkeys(keys, scope)
    else:
        context = {p: _given_part(data) for p, data in given.items()}
        scopes = {p: part.scope for p, part in context.items()}

    def read(rel):   # whether the per-file rules read rel: every file of its part, or those its part's scope names
        # a path that is no file of the tree (one the change deletes, which check_paths asks of) is its project's
        # (project_of), and a part this run does not have reads nothing
        part_scope = scopes.get(owner[rel] if rel in owner else project_of(rel), ())
        return part_scope is None or rel in part_scope
    links = None if given is None else {rel for data in given.values() for rel in data["unread_links"]}
    # check_paths' processes: --jobs, else default_jobs() for at least PARALLEL_FILES paths (every path gets its name
    # checks, whatever the per-file rules read), with no line on stderr
    paths_jobs = (jobs if jobs is not None else default_jobs() if len(mine) + len(mine_unread) >= PARALLEL_FILES
                  else 1)
    check_rss()   # before check_paths' workers fork: each starts with what this process holds
    found += [(project_of(f.where), f) for f in check_paths(tree, mine, mine_unread, links, internal_tree,
                                                            jobs=paths_jobs, read=read)]
    if cross_part:
        add(None, check_tree_paths(tree, files, unread))
    if per_project:
        by_project(check_proof_folders(tree, sel))
        by_project(check_binary_facts(tree, mine, sel))
        by_project(check_deviation(tree, sel))
        by_project(check_instances(tree, sel))
        by_project(check_whole_program_private(tree, sel))
        libraries = _library_files(set(mine) | mine_unread)
        by_project(check_top_lemmas(tree, libraries, sel))
        by_project(check_dependencies(tree, libraries, sel))
        by_project(check_disclosure(tree, sel))
        by_project(check_enrolled(tree, sel))
    if cross_part:
        add(None, check_model_field(tree, release))
        add(None, check_private_harnesses(tree))
        add(None, check_port_none(tree))
        add(None, check_dependency_modules(tree, files))
    if per_project:
        by_project(check_free_text(tree, sel))
        by_project(check_trap_checks(tree, mine_unread, sel))
    if cross_part:
        add(None, check_fork_build(tree, release))
    third_party, table_found = load_third_party(root)
    if cross_part:
        add(None, table_found)
        add(None, check_notice(tree))
    # the records compared with their pins, and the port patches: every lint, so a stale record fails its own change
    if per_project:
        by_project(check_records_every_lint(tree, sel))
    if release:
        if cross_part:
            add(None, check_placeholders(tree, ["release.yaml"]))
        if per_project:
            by_project(check_placeholders(tree, [os.path.join(p.dir, "project.yaml") for p in _projects_of(tree, sel)]))
            by_project(check_project_pages(tree, sel))
            by_project(check_records(tree, sel))
        if cross_part:
            add(None, check_static_asan(tree))
            reader = public or model.Public()
            try:
                add(None, check_model(tree, reader))
                add(None, check_pins(tree, reader))
            finally:
                if public is None:
                    reader.close()
    if cross_part and changed is not None:
        add(None, check_changes(tree, changed, pr_kind or "maintainer", base))
    if every_file:
        what = every_file[0] if len(every_file) == 1 else "%s and %d more" % (every_file[0], len(every_file) - 1)
        print("oft lint --changed-only: %s changed, and the verdict on a file that did not change can depend on "
              "%s: the per-file rules read every file" % (what, "it" if len(every_file) == 1 else "them"),
              file=sys.stderr)
    if cross_part and changed is not None:
        # what the change touches, of the files the per-file rules read, as the release cut's search reads it
        add(None, check_held(root, tree, changed, unread, since, scope, changed_only, jobs, files))
    if cross_part and changed is None:
        # with no change list, as the whole-tree lint of a merge group runs the head's tools: the guards of the cut's
        # text over every kept build file, which the change's own lint runs with the base's tools
        add(None, check_build_files(tree, files))
    if given is None:
        today = utc_today() if today is None else today
        # the base's lint-exceptions.yaml, read once (_base_entries): its licence-pending entries, and the
        # ProvenanceBase of its entries of rule provenance-path and the base's checkout, for the cross part's
        # provenance-path; each None where the run has no base
        base_entries, base_provenance = _base_entries(changed, pending_base)
        canonical = canonical_paths(scope, unread)
        unread_units = {layout.unit_of(rel) for rel in unread} - {None}
        exception_file = read_exceptions(root)   # read once: each entry's part below, and the cross part's rules
        exceptions = exception_file.get("exceptions") or []
        # the entries of rule provenance-path, which the rule settles itself (EXCEPTION_RULES does not name it)
        provenance_entries = [e for e in exceptions if isinstance(e, dict) and e.get("rule") == PROVENANCE_RULE]
        # each entry in its part, whether the run has that part or not: an entry of a project that is no subject is the
        # cross part's
        entries = collections.defaultdict(list)
        for i, e in enumerate(exceptions):
            p = _entry_project(e)
            entries[p if p in every else None].append((i, e))
        named, edits_exceptions, proof_change = change_units(changed, base_entries)
        context = {k: _live_part(entries[k], proof_change, base_entries, scopes[k], canonical, unread_units)
                   for k in keys}
        # the cross part, the one part that reads the date, runs its rules for the entries of every part
        # (_settle_late): so the date moves no subject's part, nor its input file
        late = {}
        for part_entries in entries.values():
            units, _ = pending_units([(i, e) for i, e in part_entries if e.get("rule") == PENDING])
            late.update(late_units(units, today))
        context[None] = context[None]._replace(
            late=late, touched=pending_touched(late, named, edits_exceptions, base_entries))
        known, own, private = fact_urls(tree), oss_verify_sources(tree), private_projects(tree)
    else:
        known = {u for data in given.values() for u in data["fact_urls"]}
        own = frozenset(s for data in given.values() for s in data["oss_verify_sources"])
        private = {p: data["private"] for p, data in given.items() if data["private"] is not None}
    # the per-file text rules read an internal path for secrets alone, and cluster-word as every other text file
    # (_secret_only, scan_internal_secrets, below); _secret_only asks only of the files they read
    internal, scanned = [], []
    for rel in mine:
        if read(rel):
            (internal if _secret_only(rel) else scanned).append(rel)
    told = jobs   # the number that --jobs gives, or None
    if jobs is None:   # a run told --jobs knows its own number; one that chose it says so, on stderr (default_jobs)
        jobs = default_jobs(explain=True) if len(scanned) >= PARALLEL_FILES else 1
    if cross_part:
        # git's index, read once: held is the paths a provenance line may name (check_provenance_paths): the paths of
        # the index that are on disk (walk lists them) or that a sparse checkout leaves out (left_out).  A file on disk
        # that git does not track is none of them, and neither is a file the working tree deleted or renamed: git keeps
        # its old path in the index until the change is staged (a jj colocated workspace, until it is committed), but
        # CI's checkout of the change does not hold it.  Where root is no git checkout (a fixture, an unpacked release),
        # held is the tree's files; where git would not list its index, INDEX_UNREADABLE.
        indexed = index_files(root)
        if indexed is None:
            held = set(files)
        elif indexed is INDEX_UNREADABLE:
            held = INDEX_UNREADABLE
        else:
            held = indexed & (set(files) | unread)
        # what the change does to the proof files, from the diff alone (never an untracked file): the files the base
        # holds that held lacks.  Where git could not list its index, each proof file of the diff counts as gone, which
        # reads more and misses nothing.
        deleted = deleted_proof_files(tracked, () if held is INDEX_UNREADABLE else held)
        # and, in a run with a scope whose change deletes none, the proof files of the --changed-only commit in which
        # the change edits a line that a verdict on another file can read: a file that did not change can carry a line
        # from one (head_altered_proof_files); and the proof files that the change adds and git's index holds, since
        # the line of an entry can pass in an added source (_head_proof_changes gives both from one listing)
        edited, added = (_head_proof_changes(root, tracked, changed_only) if scope is not None and not deleted
                         else ([], []))
        added = [rel for rel in added if held is not INDEX_UNREADABLE and rel in held]
        check_rss()   # before the workers of the three steps fork: each starts with what this process holds
        # a cut tree has no tools/publish/ (check_port_none reads it so too).  There lint-exceptions.yaml has two keys
        # that name fuzz targets.  The key `taken_from_public` names those whose folder a release took from the public
        # repository: those of a held project, each kept unit, whose model is not public, and each unit that a platform
        # release leaves out (--exclude-unit), but the held entries and each unit whose proofs folder a platform
        # release takes from the internal tree (--held-proofs-from-source) (read_taken).  The rule
        # sources leaves them alone.  provenance-path judges only the lines that the change since the --changed-only
        # commit adds to or alters in a file of one (taken_base).
        # The key `removed_by_cut` names those whose proofs folder the cut removed (read_removed).  provenance-path does
        # not refuse a path in a fuzz target of either list, but in the file's own fuzz target for a file inside one
        # that it judges.  It judges a line whose search reaches a source there by rule (i) (check_provenance_paths).
        # A tree with tools/publish/ reads neither key, and provenance-path reads no hold there: it judges every line
        # with all its sources present
        cut = not os.path.isdir(tree.path(PUBLISH_DIR))
        taken, taken_found = read_taken(exception_file) if cut else (frozenset(), [])
        removed, removed_found = read_removed(exception_file) if cut else (frozenset(), [])
        # the proof files of taken fuzz targets that differ from the commit that --changed-only names (since), each
        # with its provenance_lines at that commit (_base_provenance): provenance-path judges the lines that the change
        # adds or alters, also when the per-file rules read every file (scope None).  A run with no --changed-only has
        # no such commit, and gives none
        taken_base = _base_provenance(root, changed_only, sorted(
            rel for rel in since or () if proof_rocq(rel) and layout.unit_of(rel) in taken))
        add(None, check_model_import(tree, files, scope, jobs))
        # sources and provenance-path read proof files, which can be many more than scanned, the files that jobs was
        # chosen for: each takes told and chooses its own number from the proof files that it reads
        add(None, check_sources(tree, files, scope, pr_kind, told, taken))
        add(None, taken_found)
        add(None, removed_found)
        add(None, check_provenance_paths(tree, files, unread, scope, held, deleted, edited, added, provenance_entries,
                                         base_provenance, cut, taken, removed, taken_base, told))
    contracts = contract_symbols(tree, scanned)
    check_rss()   # before the workers fork: each starts with what this process holds
    n_text = 0
    bare = collections.Counter()
    # the build records name the texts of Anthropic's licence for a proof file's licence lines alone, so a run that
    # reads no proof file, the cross-project mode among them, does not read the records for them
    if given is not None:
        targets = (None if any(data["anthropic_targets"] is None for data in given.values()) else
                   frozenset(u for data in given.values() for u in data["anthropic_targets"]))
    else:
        targets = None if pr_kind == "contributor" or not any(map(proof_rocq, scanned)) else anthropic_targets(root)
    for rel, (file_found, is_text, is_bare) in zip(scanned, scan_files(root, tree, known, own, scanned, jobs, targets,
                                                                       contracts, third_party, private, internal_tree)):
        add(owner[rel], file_found)
        n_text += is_text and owner[rel] is None   # the canary reads the cross-project part's files (plan D9)
        if is_bare:
            bare[layout.unit_of(rel)] += 1
    # The proof files that carry no licence line: a count, not a finding (bare_licence).  Only a whole-tree run says
    # it, since over the changed files alone the number is of those files and not of the tree, which reads as a
    # smaller debt than there is.
    if bare and all(context[k].scope is None for k in keys):
        print(bare_report(bare), file=sys.stderr)
    check_rss()   # before the secret scan's workers fork: each starts with what this process holds
    found += [(owner[_where_path(f.where)], f)
              for f in scan_internal_secrets(root, internal, jobs=jobs, internal_tree=internal_tree)]
    check_rss()
    # The canary: a whole tree always holds a text file, so none read back means the reading itself broke.  Under
    # --changed-only the files to read are the changed ones, and a change of binary files alone (a finding's
    # input.bin) legitimately holds no text, so the canary cannot speak there.  Every real tree holds a text file
    # outside projects/ (release.yaml, tools/), so it is the cross-project part's.  sources and provenance-path, which
    # read the proof files, then read nothing either, and fail beside private-data.
    if cross_part and not n_text and context[None].scope is None:
        add(None, [Finding(rule, root, "no text files: nothing examined")
                   for rule in ("private-data", SOURCES_RULE, PROVENANCE_RULE)])
    # a unit's Rocq files are its project's, so a part reads alike which of its units have one in the run's files or
    # in every file; and the cross part's rules of the late entries judge every part's units (_settle_late)
    present = {layout.unit_of(rel) for rel in files if _PROJECT_PROOF.match(rel)}
    # the units with a licence finding, which the cross part's rule of a late '#<number>' entry reads: the run's own
    # per-file rules give them, but for a unit whose project's part the run does not have (the cross-project mode),
    # whose files it reads for that verdict alone
    licensed = licence_units(f for _, f in found)
    if cross_part and context[None].scope is None:
        absent = {u for u, e in context[None].late.items()
                  if e["series"] != "pending" and u.split("/")[0] not in covered}
        if absent:
            licensed |= _licence_verdicts(root, tree, [rel for rel in files if layout.unit_of(rel) in absent], known,
                                          own, jobs, pr_kind, third_party, private)
    return _settle(found, keys, context, own, present, licensed, parts, pending, donors, expired, internal_tree)


def _licence_verdicts(root, tree, rels, known, own, jobs, pr_kind, third_party, private):
    """licence_units of the per-file rules over rels, files of projects whose parts the run does not have, read as the
    whole run reads them (scan_files, but an internal path, which they read for secrets alone, and not as the internal
    tree: cluster-word gives no licence finding): the licence verdicts that the cross-project mode's rule of a late
    '#<number>' entry reads (_settle_late).  The run files none of their findings, which are those projects' parts'."""
    rels = [rel for rel in rels if not _secret_only(rel)]
    if not rels:
        return set()
    # as _run's: the build records name the texts of Anthropic's licence for a proof file's licence lines alone
    targets = None if pr_kind == "contributor" or not any(map(proof_rocq, rels)) else anthropic_targets(root)
    check_rss()   # before the workers fork: each starts with what this process holds
    return licence_units(f for file_found, _, _ in scan_files(root, tree, known, own, rels, jobs, targets, None,
                                                                 third_party, private)
                         for f in file_found)


def _settle(found, keys, context, own, present, licensed, parts, pending, donors, expired, internal_tree):
    """The findings of a run: apply_exceptions and apply_pending once for each part, on the part's findings and its
    entries (context, _Part), and split_donors; parts filled, the side lists given; and the findings returned.  present:
    the units with a Rocq file among the tree's files; licensed, the units with a licence finding (licence_units),
    which the rules of the late entries read (_settle_late); internal_tree, whether the tree is the internal one, where
    apply_exceptions reads the cluster-word entries.  Each list keeps the order a whole run has always given
    it: a step's finding at its place among found, then the entries' findings of apply_exceptions and of
    apply_pending, each in its order (_settle_exceptions, _settle_pending, _settle_late)."""
    rank = {id(f): (0, i) for i, (_, f) in enumerate(found)}
    of = {k: [] for k in keys}
    for key, f in found:
        of[key].append(f)
    out = {}
    for k in keys:
        c = context[k]
        kept, made = _settle_exceptions(of[k], c.entries, own, *c.canonical, internal_tree=internal_tree)
        rank.update((id(f), (1,) + order) for order, f in made)
        kept, held, made = _settle_pending(kept + [f for _, f in made], c.units, c.malformed, c.scope, c.proof_change,
                                           c.base, present, c.unread_units)
        dated, overdue = _settle_late(c.late, licensed, c.scope, c.touched, present, c.unread_units)
        made += dated
        rank.update((id(f), (2,) + order) for order, f in made + overdue)
        part = out[k] = {"pending": held, "donors": [], "expired": [f for _, f in overdue]}
        part["findings"] = split_donors(kept + [f for _, f in made], part["donors"])
        for name in PART_LISTS:
            part[name].sort(key=lambda f: rank[id(f)])
    if parts is not None:
        parts.update(out)

    def merged(name):
        return sorted((f for part in out.values() for f in part[name]), key=lambda f: rank[id(f)])
    for name, side in (("pending", pending), ("donors", donors), ("expired", expired)):
        if side is not None:
            side += merged(name)
    return merged("findings")
