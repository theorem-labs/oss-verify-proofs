"""The content key of each part of a unit's check, and the passes recorded under those keys.

A unit is a harness <p>/<h>.  A check job checks up to three parts of it: build (its statements and proofs, in the
checker image), counterexamples and findings (both in the runner image).  The key of a part is the SHA-256 of what
that part's check reads, so a part whose key has a recorded pass is not checked again:

    every part      the statement folder projects/<p>/<h>/, but its README.md (generated, and no check reads it) and
                    the proofs, counterexamples and findings the per-project layout puts in it;
                    its own regular Statements.v is read by its Rocq code (rocq.code), except by bytes for a :{{
                    quotation, a comment or string literal open at the end, a NUL byte, a carriage return, bytes
                    that are not valid UTF-8, a file over facts.MAX_BYTES, or imeout outside comments;
                    projects/<p>/project.yaml and every projects/<p>/*/harness.yaml (`oft fetch` unpacks a project's
                    archive only when every harness's builds are in it), each harness.yaml that may name a model by
                    its text less its two blocks (_project; OSSV-775 plan, D6); the checker (NOT_THE_CHECKER says
                    what is not)
    build           the unit's proofs folder, but three parts of its build record that no check reads: its prose
                    (provenance/PROVENANCE.md), its licence evidence with the tooling that makes it
                    (provenance/evidence/licence/), and the index of its evidence directory
                    (provenance/evidence/MANIFEST and MANIFEST.md; where a script writes them, a licence-only change
                    rewrites them);
                    unitpaths.PROOFS_DROP names all three, and the record itself,
                    provenance/PROVENANCE.yaml, which the rules read, stays keyed.  theories/, or for a unit at
                    another model (unitmodel.at_another_model) only its files that compile at every model and
                    theories/dune (unitpaths.theories_drop), so a change to theories/Premises.v re-keys no such unit;
                    toolchain/allowed-axioms.txt (the rest of toolchain/ builds
                    the images, whose digests are keyed); for a unit whose proofs folder holds the marker
                    layout.COMMON_MARKER, the shared proof library common/, whole, read at the change
                    (unitpaths.COMMON: only such a unit's proof theories and proof library depend on it, so a change
                    to it re-keys exactly the units that opt in); every dune file of its
                    build path, the generated barriers
                    among them (_dune_path); of dune-project, what the project's build reads (dune_project); the
                    checker image the unit is checked in (unit_models: its harness.yaml's own when it names its own
                    model, else its project.yaml's, else release.yaml's, as unitmodel.py reads them); whether
                    rocqchk runs; for a whole program whose dependency file names a dependency
                    (proofs/lib/dependencies.yaml, dependencies.py), the component dependency:<path>, that
                    dependency's folder of Rocq files (dev/gateway-model/theories/), read at `change` as the unit's
                    proofs are (dependencies.is_dependency_path), and for any other unit nothing of it
    counterexamples the unit's counterexamples folder; the runner image (runner_image: release.yaml's)
    findings        the unit's findings folder and its project's unpatched.yaml; the runner image

unitpaths.py defines the paths of this table, and what each leaves out (unitpaths.own, unitpaths.drop,
unitpaths.theories_drop).  CI checks each part in a view that holds those paths and the unit's fetched binaries, and
no other file of the tree (tools/oft/ci/check-units.sh), so a check cannot read a file that its key does not hold: a
sibling's harness.yaml that may name a model is in the view as the same filtered text the key digests
(unitpaths.filtered, `python3 -m oft.unitpaths --siblings-to`).  The exception is Statements.v: its comments and
layout remain in the view but not in the key outside the byte-read shapes above, because no keyed check's verdict
depends on them (OSSV-537, R10, the exception to OSSV-276's R46).

A unit's model is in its key by its own files alone (R3 of OSSV-775): its harness's blocks by its statement folder,
which holds its harness.yaml whole, its project's by project.yaml, and the model and checker it is checked at by its
image component and, at another model, by what its theories component leaves out.  No other harness's blocks are in
it: _project digests each harness.yaml whose bytes hold `semantics` or `images` (unitmodel.may_name) as the git blob
id of unitmodel.strip_model of its text, the text less its two blocks and the comment and blank lines directly above
the first of them.  A harness.yaml that holds neither word is there by its object id, as project.yaml is: on a tree
where no harness.yaml holds either word, this filter changes no component, so it needs no VERSION of its own, and
keys.checker, which digests these tools, moves with them.

The proofs, counterexamples and findings are in either layout (layout.py): the proofs folder is proofs/<p>/<h>/ or
projects/<p>/<h>/proofs/, and so on; a unit with one of them in both layouts has no key.  A part's components come
from two commits: `facts`, the commit whose statements are checked, and `change`, the commit whose proofs,
counterexamples and findings, and whose shared proof library common/, are checked (layout.is_change says which files
those are, and dependencies.is_dependency_path which dependency's folder a unit's dependency file has read with
them).  They are one commit for a release; for any other change, pr.yml checks the base's statements with the
change's proofs, counterexamples, findings, common/ and dependencies.

Each path's id is a digest of its entries (the mode, type, id and name of each, as git ls-tree gives them; a file's
own entry) and a digest of the checkout attributes of its files (CHECKOUT_ATTRIBUTES), since a .gitattributes
change alters the bytes a check reads without changing a blob.  An entry's id is its git object id, except the
harness's regular Statements.v outside the byte-read shapes: code: plus the SHA-256 of rocq.code of its strict
UTF-8 text.  contracts.py decodes with surrogateescape for its work keys; R10 keeps invalid UTF-8 by bytes because
these keys reuse check verdicts.  Each file is named by its path inside the path, so a
folder that moves keeps its id, as every proofs, counterexamples and findings folder does when `oft port-layout`
moves it into the per-project layout; the dune file oft generate then writes in a per-project proofs or
counterexamples folder (the barrier, paths.is_gen) is left out of its id, and the unit's build key holds it as a
file of the build path instead (_dune_path).

A build key holds every dune file of the unit's build path: each name of layout.DUNE_FILES in the repository root,
in every folder down to the statement folder, in every folder down to the proofs folder, and in each folder the
statement folder's own dune takes into the statement theory with (include_subdirs qualified) — the unit's proofs,
counterexamples and findings folders, which the harness component drops — in either layout (dune_path_files).  A
file that is not there is a component of its own, "-" under its path, so adding or removing one changes the key;
the barriers `oft generate` writes in a per-project proofs and counterexamples folder are two of them.  `dune
build` of the statements and the proofs reads those files (check.check_statements, check.compile_lib), and a dune
file can turn a failure into a pass, by declaring a theory a build finds before the installed one (dune looks in
the workspace first).  The OSS Verify lead ruled on 2026-10-30 that a pass recorded without a dune file of the
build path is not a pass of a tree that has it: before this, a pass recorded before L2, without the barrier, had
the key of the ported tree that has it.

A counterexamples key and a findings key hold no dune file.  Neither run reads one: both run binaries under qemu
in the runner image (check.check_counterexample, check.check_finding).  What their folders hold that a build does
read is a dune file of their own, and the build path keys that.

The root dune-project is the one path of a build path left out of dune_path_files, because dune_project already
keys every byte of it that a build reads, and keys its absence: the forms that are not package stanzas, the core's,
the meta package's and the project's own stanzas, and the shared proof library's for a project whose proofs package
depends on it (unitpaths.proofs_use_common), read with dune's own lexer, and the file's checkout attributes.
Keying the file whole instead would re-check every build of every project for a comment or for another project's
enrolment, which rewrites dune-project, and would say nothing more about any build.

What a dune file off the build path may hold is still bounded by refusal, not by a key: a plan refuses a hand-written
dune file anywhere in the tree that could declare a shadowing theory or bring in what this reader cannot see
(check_hand_dune), in the tree it checks and in the change, so what is left of them can only fail a build.  The dune
files oft generate writes cannot shadow a theory at all (paths.is_gen): each names only its own unit's theories, and
lint holds them to their rendering.  The facts' rules are in no key either; they can only turn a pass into a failure,
and every `oft check` checks them first, as pr.yml's lint job does.

A plan reads the passes recorded on the branch check-results (oft plan --store), one file per pass:
units/<p>/<h>/<part>/<key>.json.  No workflow of this repository writes or reads that branch."""
import bisect
import hashlib
import os
import re
import subprocess
import sys
import tempfile

import yaml

from . import dependencies, facts, layout, names, paths, rocq, unitmodel, unitpaths

# What each part's key holds by path is in unitpaths.py, which the views that CI checks each part in hold, too.
PARTS = unitpaths.PARTS
# Raised when what a key reads or how it is computed changes, so that no key computed the old way can equal one
# computed the new way.  2: a path's id is its entries and its files' attributes by their paths inside it, not its
# tree id.  3: a build key holds every dune file of the unit's build path, the generated barriers among them
# (_dune_path).  4: the proofs component leaves out the build record's prose and its licence evidence
# (unitpaths.PROOFS_DROP), and a component's drop may name a path under its root, not only an entry of it.
# 5: that drop also leaves out the index of the record's evidence directory (provenance/evidence/MANIFEST and
# MANIFEST.md), which no check opens and which a licence-only change rewrites where a script writes it.  6: the
# harness component holds a regular Statements.v with no byte-read shape by the SHA-256 of its Rocq code
# (statement_ids), and any other by its object id.  7: the build of a unit whose proofs folder holds the marker
# layout.COMMON_MARKER holds the shared proof library, common/, read at the change (component `common`), and the
# dune-project component of a project whose proofs package depends on that library's holds the library's package
# stanza (unitpaths.dune_packages, unitpaths.proofs_use_common).
VERSION = "7"
# The files of tools/, by their paths inside tools/, that a check never opens.  Every other file of tools/ is the
# checker, whose ids are in every key: `python3 -m oft.check` and `python3 -m oft.fetch`, as check-units.sh runs them,
# open no file this matches (test_keys.Checker says so).  oft/generate.py, oft/paths.py,
# oft/templates/proof-dune.tmpl and oft/templates/harness-dune.tmpl are the checker: oft check renders each proof
# library's lib/dune itself, with them, and compares a statement folder's dune file with its rendering.  oft/port.py
# and oft/ci/port-check.sh move a tree to the per-project layout and check the moved tree, and oft/nsrename.py renames
# a tree's Rocq namespace (`oft rename-namespace`); no check opens any of them.  oft/disclosure.py is here because
# only oft/lint.py and oft/release_tree.py import it, and both are here too; oft/model.py and oft/model.yaml
# because only oft/lint.py, whose release rules `model` and `pins` read them, publish/plan.py, for the required tree
# of release.yaml's model (R4), each model commit's line of model.yaml and the branches and tags that hold it,
# publish/overlay.py, for whether each unit's or project's model commit is public (KEPT_OFT), and the workflows
# (lps_pin and images.yml take a model's cut from model.yaml) read them: which model a unit is checked at is its
# checker image's, and unitmodel.py, which is the checker, reads which image
# that is; oft/third-party-proofs.yaml and the schema of its
# rows, oft/schemas/third-party-proofs.yaml, because only oft/lint.py's licence and private-data rules read them;
# oft/migration-pin.yaml because
# only pr.yml's plan step and release-check.yml's read it, from the base, and the pin's own digests leave that file
# out (pr.yml's plan step); oft/ci/pr-steps.sh and oft/ci/pin-digests.sh because they are run by hand on a clone, to
# rehearse a pull request's run and to print the digests a pin names; oft/ci/regenerate-shared.sh because index.yml
# runs it after a merge to render the shared generated files; oft/ci/project-models/ and oft/ci/model-projects.py
# because they are the lps_pin job's action and the plan's comparison of each project.yaml with the base's, which no
# check opens; oft/ci/model-cut.sh because only images.yml's line_model step and weekly.yml's determinism job run it,
# to cut a model and hold the cut to its pin.  oft/symbols.py and oft/elf.py write a build's symbol
# fact (`oft symbols`), oft/classify.py compares two (`oft classify`), oft/contracts.py keys each contract file for
# work (`oft plan --contracts`), oft/prove.py reports a change's functions and contracts from them (`oft prove`),
# oft/check_run.py posts that report as a pull request check (`oft prove --post-check`) and oft/ci/prove-pr runs both
# in prove.yml's job: no check reads one; and oft/change_ledger.py sums what a change cost from its sessions'
# transcripts and git (`oft change-ledger`).  oft/deviation.py reads a fuzz target's deviation record again from its
# build record and the TLS scans of its builds, for oft/lint.py and the enrolment writer; rules.check does not import
# it, so no check opens it.  oft/lps_impact.py is here because it is run by hand on a clone, and
# starts a container that runs `python3 -m oft.check` in an image of its own, so no check loads it.  Three
# directories are here whole: enroll/, the scripts that carry a merged theorem-labs/oss-verify enrollment into these
# facts (tools/enroll/README.md), which enroll.yml and enroll-build.yml run and which `oft release-tree` removes
# from a release; publish/, the tools that publish a release, which the publishing workflow runs; and budgetwit/,
# the generator of budget-premise witness twins, which writes candidate proof text for a person to finish and which
# no check job opens.  No module of tools/oft imports any of them.
NOT_THE_CHECKER = re.compile(
    r"(?:oft/__main__\.py|oft/lint\.py|oft/lint-exceptions\.yaml|oft/third-party-proofs\.yaml"
    r"|oft/schemas/third-party-proofs\.yaml|oft/urls\.py"
    r"|oft/ledger\.py|oft/approvals\.py"
    r"|oft/lps_impact\.py|oft/release_tree\.py|oft/revisions\.py|oft/plan\.py|oft/pack\.py|oft/proof-times\.tsv"
    r"|oft/port\.py|oft/nsrename\.py|oft/disclosure\.py|oft/model\.py|oft/model\.yaml|oft/migration-pin\.yaml"
    r"|oft/README\.md|oft/symbols\.py|oft/elf\.py|oft/classify\.py|oft/contracts\.py|oft/prove\.py|oft/check_run\.py"
    r"|oft/change_ledger\.py|oft/deviation\.py|oft/ci/project-models/.*|oft/ci/model-projects\.py|oft/ci/model-cut\.sh"
    r"|oft/templates/(?!(?:proof|harness)-dune\.tmpl$).*|oft/tests/.*|oft/ci/facts-review-.*|oft/ci/port-check\.sh"
    r"|budgetwit/.*"
    # This line ends the pattern, and tools/publish/tests/test_dry_run.py reads '|publish/.*)' from it to tell a
    # keys.py that already leaves tools/publish/ out whole: keep that text together and last.
    r"|oft/ci/pr-steps\.sh|oft/ci/pin-digests\.sh|oft/ci/regenerate-shared\.sh|oft/ci/prove-pr|enroll/.*|publish/.*)")
STORE_BRANCH = "check-results"


class NoKey(Exception):
    """A key that cannot be computed: a commit or a file git cannot read, or a dune file no key can hold."""


def checkout_command(repo, *args):
    """Read a jj checkout through the shared stdlib-only reader; public Git copies need no dev/ tree."""
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.realpath(__file__)))),
                        "dev", "stream", "src", "ossv", "vcs.py")
    if os.path.isfile(path):
        return [sys.executable, "-I", "-B", path, os.fspath(repo), *args]
    return ["git", "-C", os.fspath(repo), *args]



def dropped(rel, drop):
    """Whether rel, a path inside a component's root, is one of the paths drop leaves out of that component, or lies
    under one (unitpaths.drop gives them; a name with no "/" is an entry of the root itself)."""
    return any(rel == d or rel.startswith(d + "/") for d in drop)


def git(repo, *args, stdin=None):
    """The standard output, as text, of `git -C repo args` with stdin as its input; NoKey, with git's message, when it
    fails.  contracts.py and prove.py read commits with it too."""
    done = subprocess.run(checkout_command(repo, *args), input=stdin, capture_output=True, text=True)
    if done.returncode != 0:
        raise NoKey("git %s: %s" % (" ".join(args), done.stderr.strip()))
    return done.stdout


def digest(lines):
    """The SHA-256, in hex, of lines sorted, each ended by a newline: every key and component id is one."""
    return hashlib.sha256("".join(l + "\n" for l in sorted(lines)).encode()).hexdigest()


def object_ids(repo, specs):
    """{spec: object id, or "-" for a path that does not exist} for each "<commit>:<path>" in specs, in one git."""
    specs = list(dict.fromkeys(specs))
    if not specs:
        return {}
    lines = git(repo, "cat-file", "--batch-check=%(objectname)", stdin="".join(s + "\n" for s in specs)).splitlines()
    if len(lines) != len(specs):
        raise NoKey("git cat-file answered %d of %d paths" % (len(lines), len(specs)))
    return {s: ("-" if l.endswith(" missing") else l) for s, l in zip(specs, lines)}


def blob_bytes(repo, specs, env=None):
    """{spec: (object id, the object's bytes), or None for a path that does not exist} for each "<commit>:<path>" in
    specs, from one `git cat-file --batch`, read as bytes: no line end is translated, as git's text mode (git) would
    translate one, so a blob id computed from them (blob_id) is git's own.  env, when given, is git's environment."""
    specs = list(dict.fromkeys(specs))
    if not specs:
        return {}
    done = subprocess.run(checkout_command(repo, "cat-file", "--batch"), input="".join(s + "\n" for s in specs).encode(),
                          capture_output=True, env=env)
    if done.returncode != 0:
        raise NoKey("git cat-file --batch: %s" % done.stderr.decode("utf-8", "replace").strip())
    out, at, got = done.stdout, 0, {}
    for spec in specs:
        end = out.find(b"\n", at)
        if end < 0:
            raise NoKey("git cat-file --batch answered %d of %d paths" % (len(got), len(specs)))
        header = out[at:end].decode("utf-8", "replace").split(" ")
        at = end + 1
        if header[-1] == "missing":
            got[spec] = None
            continue
        if len(header) != 3 or not header[2].isdigit():
            raise NoKey("%s: git cat-file --batch answered %s" % (spec, " ".join(header)))
        size = int(header[2])
        got[spec], at = (header[0], out[at:at + size]), at + size + 1
    return got


def blob_id(data, like):
    """The git object id of a blob of the bytes data, what `git hash-object` gives, in the object format of the object
    id like: SHA-1 for one of 40 hex digits, SHA-256 for one of 64."""
    return (hashlib.sha1 if len(like) == 40 else hashlib.sha256)(b"blob %d\0" % len(data) + data).hexdigest()


# Adapted from dev/stream/src/ossv/tools_check.py's promisor_remote, object_inventory, FETCH_BATCH and fetch_step: an
# inventory, not a failed read, finds missing blobs on git's May 2024 security builds too (dev/stream/docs/import.md).
def promisor_remote(repo):
    """The clone's promisor remote: origin first among remote.*.promisor=true, else extensions.partialClone; None
    in a full clone."""
    def config(*args):
        done = subprocess.run(checkout_command(repo, "config", *args), capture_output=True, text=True)
        if done.returncode not in (0, 1):
            raise NoKey("git config: %s" % done.stderr.strip())
        return done.stdout.strip()

    listed = config("--type=bool", "--get-regexp", r"^remote\..+\.promisor$")
    remotes = [key[len("remote."):-len(".promisor")] for key, value in
               (line.split(" ", 1) for line in listed.splitlines()) if value == "true"]
    return ("origin" if "origin" in remotes else remotes[0]) if remotes else (
        config("--get", "extensions.partialClone") or None)


def object_inventory(repo, oids, env):
    """The ids in oids that this store holds, from one streamed listing, without a network read."""
    held = set()
    with tempfile.TemporaryFile() as errors:
        with subprocess.Popen(checkout_command(repo, "cat-file", "--batch-all-objects", "--batch-check=%(objectname)"),
                              stdout=subprocess.PIPE, stderr=errors, text=True, env=env) as proc:
            for line in proc.stdout:
                oid = line.rstrip("\n")
                if oid in oids:
                    held.add(oid)
            if proc.wait() != 0:
                errors.seek(0)
                raise NoKey("git cat-file --batch-all-objects: %s" % errors.read().decode("utf-8", "replace").strip())
    return held


FETCH_BATCH = 1000


def statement_blobs(repo, oids):
    """{oid: bytes} for the Statements.v blobs oids; NoKey naming the count and first ids still missing after a
    batched fetch from a partial clone's promisor.  A full clone needs neither an inventory nor a fetch."""
    oids = set(oids)
    if not oids:
        return {}
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    remote = promisor_remote(repo)
    if remote:
        missing = sorted(oids - object_inventory(repo, oids, env))
        if missing:
            for start in range(0, len(missing), FETCH_BATCH):
                subprocess.run(checkout_command(repo, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "--no-tags",
                                "--no-write-fetch-head", "--recurse-submodules=no", "--filter=blob:none", "--stdin",
                                remote), input="".join(oid + "\n" for oid in missing[start:start + FETCH_BATCH]),
                               capture_output=True, text=True, env=env)
            missing = sorted(oids - object_inventory(repo, oids, env))
            if missing:
                raise NoKey("%d Statements.v blobs still missing after fetch from %s: %s"
                            % (len(missing), remote, ", ".join(missing[:5])))
    got = blob_bytes(repo, sorted(oids), env=env)
    absent = [oid for oid, blob in got.items() if blob is None]
    if absent:
        raise NoKey("%d unreadable Statements.v blobs: %s" % (len(absent), ", ".join(absent[:5])))
    return {oid: blob[1] for oid, blob in got.items()}


def not_utf8(data):
    """Whether strict UTF-8 decoding refuses data."""
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return True
    return False


def open_at_end(text):
    """The comment depth and whether a string is still open at the end, as rocq.tokens leaves them."""
    depth, string = 0, False
    for kind, piece, _inside in rocq.tokens(text):
        if kind == "open":
            depth += 1
        elif kind == "close":
            depth -= 1
        elif kind == "string":
            string = piece.count('"') % 2 != 0
    return depth, string


BYTE_READ_SHAPES = (
    ("over facts.MAX_BYTES", lambda data: len(data) > facts.MAX_BYTES),
    ("NUL", lambda data: b"\0" in data),
    ("carriage return", lambda data: b"\r" in data),
    ("not UTF-8", not_utf8),
    ("quotation", lambda data: ":{{" in data.decode("utf-8")),
    ("comment open at the end", lambda data: open_at_end(data.decode("utf-8"))[0] > 0),
    ("string open at the end", lambda data: open_at_end(data.decode("utf-8"))[1]),
    ("imeout outside comments", lambda data: "imeout" in rocq.strip(data.decode("utf-8"), strings=False)),
)


def byte_read_shape(data):
    """The name of the first byte-read shape of data in BYTE_READ_SHAPES, or None."""
    return next((name for name, test in BYTE_READ_SHAPES if test(data)), None)


def statement_ids(attrs, roots):
    """{path: code id} of the regular Statements.v directly in each harness root at attrs.commit.  R10 keeps
    invalid UTF-8 by bytes, unlike contracts.py's surrogateescape decode: these keys reuse verdicts."""
    files = {}
    for root in roots:
        path = root + "/Statements.v"
        entry = attrs.entry.get(path, "").split()
        if len(entry) == 3 and entry[0] in ("100644", "100755") and entry[1] == "blob":
            files[path] = entry[2]
    blobs = statement_blobs(attrs.repo, files.values())
    code_ids = {oid: "code:" + hashlib.sha256(rocq.code(data.decode("utf-8")).encode("utf-8")).hexdigest()
                for oid, data in blobs.items() if byte_read_shape(data) is None}
    return {path: code_ids[oid] for path, oid in files.items() if oid in code_ids}


def ls_tree(repo, *args):
    """[(mode, type, object id, path)] of `git ls-tree -z args`."""
    rows = []
    for rec in git(repo, "ls-tree", "-z", *args).split("\0"):
        if rec:
            meta, path = rec.split("\t", 1)
            mode, kind, oid = meta.split()
            rows.append((mode, kind, oid, path))
    return rows


def not_the_checker(path):
    """Whether path, a path from the repository root, is a file of tools/ that NOT_THE_CHECKER leaves out of the
    checker id."""
    return path.startswith("tools/") and NOT_THE_CHECKER.fullmatch(path[len("tools/"):]) is not None


def checker(repo, commit):
    """The id of the checker in the tools at commit: a digest of the path, blob id and checkout attributes of each
    file of tools/ (a check job copies all of it and puts it on PYTHONPATH) but the files not_the_checker names."""
    rows = [(oid, path) for _mode, _kind, oid, path in ls_tree(repo, "-r", commit, "--", "tools/")
            if not not_the_checker(path)]
    if not any(path.startswith("tools/oft/") for _oid, path in rows):
        raise NoKey("%s has no tools/oft/" % commit)
    attrs = Attributes(repo, commit, ("tools",))
    return digest("%s=%s %s" % (path, oid, attrs.of(path)) for oid, path in rows)


def unit_models(repo, commit, units):
    """(release.yaml's unitmodel.UnitModel, {unit: its UnitModel}) at commit, for each of units, as
    unitmodel.unit_models_at_commit reads them, in a fixed number of gits whatever their number: its harness.yaml's own
    model and checker when it names them, else its project.yaml's, else release.yaml's.  A unit whose harness.yaml the
    commit's tree does not list takes its project's answer: a harness a change enrols, keyed on a base that has it not,
    and a name that is no unit, which keys() refuses by no_unit.  NoKey for a name that is no <project>/<harness> pair
    (unit_name); for what git cannot read at commit, the commit's tree or a harness.yaml it lists whose object is gone
    (unitmodel.GitReadError), never a unit at its project's model; and, naming the file, for a harness.yaml, a
    project.yaml or a release.yaml the resolver refuses: a unit whose harness or project names one block alone has no
    key, never one at another file's checker."""
    units = list(dict.fromkeys(units))
    for u in units:
        unit_name(u)
    try:
        return unitmodel.unit_models_at_commit(repo, commit, units)
    except unitmodel.UnitModelError as e:
        raise NoKey(str(e)) from None


def checker_images(repo, commit, units):
    """{unit: the checker image its build part is checked in} for each of units at commit (unit_models): its
    harness.yaml's own images.checker when it names its own model, else its project.yaml's, else release.yaml's.
    contracts.py keys a contract's environment with it too."""
    return {u: m.checker for u, m in unit_models(repo, commit, units)[1].items()}


def runner_image(repo, commit):
    """The runner image release.yaml at commit pins, which the counterexamples and findings of every project run in:
    a project may name its own checker, never its own runner (OSSV-292's spec v33, part 7)."""
    try:
        return yaml.safe_load(git(repo, "show", "%s:release.yaml" % commit))["images"]["runner"]
    except (NoKey, yaml.YAMLError, TypeError, KeyError) as e:
        raise NoKey("release.yaml at %s names no images.runner (%s)" % (commit, e))


def release_names(repo, commit):
    """(namespace, opam stem) that release.yaml at commit names, by facts.Tree's rule (names.release_names): the
    defaults when it is absent or names neither."""
    spec = "%s:release.yaml" % commit
    if object_ids(repo, [spec])[spec] == "-":
        return names.release_names(None)
    try:
        return names.release_names(yaml.safe_load(git(repo, "show", spec)))
    except yaml.YAMLError as e:
        raise NoKey("release.yaml at %s cannot be read (%s)" % (commit, e)) from None


# The attributes that change the bytes git checks a file out as (gitattributes(5)).
CHECKOUT_ATTRIBUTES = ("text", "eol", "crlf", "filter", "ident", "working-tree-encoding")


class Attributes:
    """Every entry under some paths at one commit (git ls-tree -r -t), and the checkout attributes of each file, as
    git check-attr --source gives them: a .gitattributes change alters the bytes a check reads without changing a
    blob, so a component's id carries a digest of its files' attributes too.  One listing per commit serves every
    component's entries, so a plan starts no git per fuzz target."""

    def __init__(self, repo, commit, paths):
        self.repo = repo
        self.commit = commit
        self.listed = tuple(dict.fromkeys(paths))   # the prefixes this listing covers; id() refuses any other path
        rows = ls_tree(repo, "-r", "-t", commit, "--", *self.listed)
        self.entry = {}      # path: "<mode> <type> <object id>"
        self.children = {}   # folder: [(name, path)] of its entries
        for mode, kind, oid, path in rows:
            self.entry[path] = "%s %s %s" % (mode, kind, oid)
            folder, _, name = path.rpartition("/")
            self.children.setdefault(folder, []).append((name, path))
        files = [path for _mode, kind, _oid, path in rows if kind != "tree"]
        out = git(repo, "check-attr", "-z", "--stdin", "--source=%s" % commit, *CHECKOUT_ATTRIBUTES,
                  stdin="".join(p + "\0" for p in files)).split("\0")
        lines = {}
        for i in range(0, len(out) - 2, 3):
            path, attr, value = out[i:i + 3]
            if value != "unspecified":
                lines.setdefault(path, []).append("%s=%s" % (attr, value))
        self.files = sorted(lines)
        self.lines = lines

    def of(self, path, drop=()):
        """A digest of the lines "<file>:<attribute>=<value>" of path and of every file under it, each file named by
        its path relative to path (path itself, a file, by its file name), the files that drop leaves out left out:
        a folder that moves keeps its digest."""
        lo = bisect.bisect_left(self.files, path)
        hi = bisect.bisect_left(self.files, path + "/\uffff")
        out = []
        for p in self.files[lo:hi]:
            if p == path:
                rel = p.rsplit("/", 1)[-1]
            elif p.startswith(path + "/") and not dropped(p[len(path) + 1:], drop):
                rel = p[len(path) + 1:]
            else:
                continue
            out += ["%s:%s" % (rel, a) for a in self.lines[p]]
        return digest(out)

    def entries(self, root, drop=(), code_ids=None):
        """sha256 over the sorted lines "<mode> <type> <object id>\\t<name>" of root's entries, as `git ls-tree -z
        <commit>:<root>` gives them, less what drop leaves out (root a file: its own entry, under its file name);
        "-" when root does not exist.  It plays the role root's tree id would, and writes nothing into the
        repository."""
        if root not in self.entry:
            return "-"
        if self.entry[root].split()[1] != "tree":
            return digest(["%s\t%s" % (self.entry[root], root.rsplit("/", 1)[-1])])
        return digest(self._entry_lines(root, drop, code_ids))

    def _entry_lines(self, root, drop, code_ids=None):
        """The lines of the folder root's entries that entries() digests, what drop leaves out left out; [] for a
        folder that drop empties.  A drop name with no "/" is an entry of root, left out whole.  One with a "/" is a
        path under root, and the folder it leads through is read again by this rule rather than by its object id, so
        that what is under that folder and is not dropped is still in the digest and what is dropped is in no digest
        at all; the folder's line carries that digest in place of its tree id (64 hex digits, never an object id's
        40).  A folder that drop empties is left out whole, so adding the dropped path to a unit that had none does
        not change the id either.  code_ids maps paths to ids in place of their git object ids."""
        out = []
        for name, path in self.children.get(root, ()):
            if name in drop:
                continue
            mode, kind, oid = self.entry[path].split()
            under = tuple(d[len(name) + 1:] for d in drop if d.startswith(name + "/"))
            if not under or kind != "tree":
                out.append("%s %s %s\t%s" % (mode, kind, (code_ids or {}).get(path, oid), name))
                continue
            lines = self._entry_lines(path, under, code_ids)
            if lines:
                out.append("%s %s %s\t%s" % (mode, kind, digest(lines), name))
        return out

    def id(self, root, drop=(), code_ids=None):
        """root's id: "<entries digest> <attributes digest>", drop left out of both; "-" when root does not exist.
        A root outside the paths this listing was built over is a mistake of the caller, not an absent file, and
        raises: it would read as "-" and give a tree that has the file the key of one that has not.  code_ids maps
        paths to ids for the entry digest only; entry keeps git's object ids for contracts.py."""
        if not any(root == p or root.startswith(p + "/") for p in self.listed):
            raise ValueError("%s: no path of the listing of %s covers it (keys.FACTS_PATHS, keys.CHANGE_PATHS); a "
                             "component may read only what keys() lists" % (root, self.commit))
        entries = self.entries(root, drop, code_ids)
        return entries if entries == "-" else "%s %s" % (entries, self.of(root, drop))

    def either(self, unit, new, old, new_drop=(), old_drop=()):
        """(root, drop) of what a component of unit reads: its new-layout path new, with new_drop, when it exists,
        else its old-layout path old, with old_drop; NoKey when both exist."""
        if new in self.entry and old in self.entry:
            raise NoKey("%s: in both layouts" % unit)
        return (new, new_drop) if new in self.entry else (old, old_drop)


def _project(repo, commit, p, attrs):
    """A digest of unitpaths.project_files of project p at commit, projects/<p>/project.yaml and each
    projects/<p>/*/harness.yaml, with their attributes; a proof re-renders the README, which no check reads.  A
    folder of projects/<p>/ that is no fuzz target's (layout.NOT_A_HARNESS: its patches/ in the per-project layout)
    has no harness.yaml here.  Each file is in it by its object id, but a harness.yaml whose bytes hold `semantics` or
    `images` (unitmodel.may_name; OSSV-775 plan, D4), which is in it by the git blob id of unitpaths.filtered of those
    bytes: its text less its two blocks and the comment and blank lines directly above them (unitmodel.strip_model;
    OSSV-775 plan, D6).  This one id is a component of every part of every unit of p, so it holds no harness's model,
    which each unit's statement folder holds for its own harness.yaml alone, whole; and a harness.yaml that holds
    neither word is in it by its object id, as project.yaml is.  The bytes are git's own, from one `git cat-file
    --batch` (blob_bytes), which gives each object id too.  NoKey, naming the file, for a harness.yaml that holds
    either word and is not UTF-8, or whose blocks strip_model cannot cut."""
    rows = ls_tree(repo, commit, "--", "projects/%s/" % p)
    folders = [path.rsplit("/", 1)[-1] for _mode, kind, _oid, path in rows if kind == "tree"]
    files = unitpaths.project_files(p, folders)
    blobs = blob_bytes(repo, ["%s:%s" % (commit, f) for f in files])
    paths = {}
    for f in files:
        got = blobs["%s:%s" % (commit, f)]
        if got is None:
            paths[f] = "-"
            continue
        oid, data = got
        if f != files[0]:
            try:
                kept = unitpaths.filtered(data, "%s at %s" % (f, commit))
            except ValueError as e:
                raise NoKey(str(e)) from None
            if kept != data:
                oid = blob_id(kept, oid)
        paths[f] = oid
    if paths[files[0]] == "-":
        del paths[files[0]]  # a missing project.yaml is in no digest; a missing harness.yaml is, as "-"
    return digest("%s=%s %s" % (path, oid, attrs.of(path)) for path, oid in paths.items())


def _forms(text, name="dune-project"):
    """unitpaths.forms, or NoKey for a file it cannot read."""
    try:
        return unitpaths.forms(text, name)
    except ValueError as e:
        raise NoKey(str(e)) from None


def dune_project(repo, commit, projects, attrs, opam_stem):
    """{project: id} of what a build of a project's harnesses reads from dune-project at commit
    (unitpaths.dune_project_forms): every form but the package stanzas, and the stanzas of unitpaths.dune_packages,
    named by opam_stem, the stem release.yaml at commit names; the shared proof library's among them only for a
    project whose proofs package depends on it there (unitpaths.proofs_use_common), so that the library's first files,
    which add its stanza, re-key the units of the projects whose fuzz targets opt in and no other.  A stanza another
    project's dune files name and dune-project lacks fails dune for every build; the controls, which run whenever a
    dune file changes, build with every one."""
    ids = object_ids(repo, ["%s:dune-project" % commit])
    if ids["%s:dune-project" % commit] == "-":
        return {p: "-" for p in projects}
    parsed = _forms(git(repo, "show", "%s:dune-project" % commit))
    out = {}
    for p in projects:
        shared, package, _ordered = unitpaths.dune_project_forms(parsed, p, opam_stem)
        wanted = unitpaths.dune_packages(p, opam_stem, unitpaths.proofs_use_common(parsed, p, opam_stem))
        out[p] = digest(shared + [package.get(n, "-") for n in wanted] + [attrs.of("dune-project")])
    return out


# The paths of a commit a key reads, as git ls-tree takes them: every root dune file among them, since a build key
# holds the dune files of the unit's build path (_dune_path), and the rest of that path is under projects/ in the
# new layout and under layout.OLD_TOPS in the old one, which keys() adds for the commit that carries a change's
# proofs, counterexamples and findings; and each dependency's folder (dependencies.ROOTS), which a unit whose
# dependency file names it reads at that commit too (unit_dependencies), so that Attributes.id does not refuse it.
FACTS_PATHS = ("projects", "theories", "toolchain/allowed-axioms.txt") + layout.DUNE_FILES + dependencies.ROOTS
# The paths of the commit that carries a change's proofs, counterexamples and findings that FACTS_PATHS does not
# list: the old layout's top folders and the shared proof library, common/ (layout.is_change names both).
CHANGE_PATHS = layout.OLD_TOPS + (layout.COMMON_DIR,)


def dune_path_files(project, harness):
    """Every path a dune file of the build path of the unit <project>/<harness> can have: each name of
    layout.DUNE_FILES in the repository root, in every folder down to the unit's statement folder, in every folder
    down to its proofs folder, and in each folder the statement folder's own dune takes into the statement theory
    with (include_subdirs qualified) (templates/harness-dune.tmpl): the unit's proofs, counterexamples and findings
    folders, which the harness component drops (layout.CHANGE_NAMES).  Both layouts are listed whatever the tree
    holds, so that the list does not turn on the layout the tree uses or on whether the unit has such a folder at
    all: a path with no file there is a component of its own, "-", and a path of the other layout has none.  In the
    old layout the counterexamples and findings folders lie outside the statement folder, so no build reads a dune
    file of theirs; the key reads them there, as it reads a dune-workspace below the root, which is the safe
    direction.  A dune file deeper than those folders is not here, nor is another unit's: a proofs folder's own id
    holds every file under it that is not its barrier and that unitpaths.PROOFS_DROP does not drop (the build
    record's prose, its licence evidence and its evidence index, which hold no dune file a build reads),
    a counterexamples or findings folder's id holds the rest of
    what is under it for its own part, and what a hand-written one of them may hold is bounded by refusal, not by
    a key (check_hand_dune).  Each unit reads only its own path.  The root dune-project is not here either:
    dune_project keys every byte of it a build reads, and its absence, and keying the file whole would re-check
    every build for a comment or for another project's enrolment."""
    dirs = {""}
    for base in (layout.statement_dir(project, harness),
                 *(layout.proofs_dir(project, harness, lay) for lay in layout.LAYOUTS)):
        parts = base.split("/")
        dirs |= {"/".join(parts[:i + 1]) for i in range(len(parts))}
    for lay in layout.LAYOUTS:
        dirs |= {layout.counterexamples_dir(project, harness, lay), layout.findings_dir(project, harness, lay)}
    return sorted({"%s/%s" % (d, name) if d else name
                   for d in dirs for name in layout.DUNE_FILES} - {"dune-project"})


def _dune_path(project, harness, facts, change, attrs):
    """The id of the dune files of the unit's build path: a digest of the id of each path dune_path_files names,
    under that path, from change for a path a change brings (layout.is_change: the unit's proofs, counterexamples
    and findings folders, the barriers among them) and from facts for the rest, as check_hand_dune reads them and
    as pr.yml composes the tree a check builds.  A path with no file there has the id "-", so adding or removing a
    dune file of the build path changes the key."""
    return digest("%s=%s" % (path, attrs[change if layout.is_change(path) else facts].id(path))
                  for path in dune_path_files(project, harness))


def project_of(path):
    """p when path, a repository path, is a file of project p outside its harness folders that a key of p's units
    reads; else None.  Each such file lies directly in a folder of p's own, projects/<p>/ or the old layout's
    proofs/<p>/ and findings/<p>/ (three path parts, p the second), and is one of:

        projects/<p>/project.yaml       unitpaths.project_files: _project digests it for every part of every unit
        p's unpatched.yaml              layout.unpatched_path, in either layout: every findings part holds it
                                        (unitpaths.own)
        a dune file in such a folder    dune_path_files: each name of layout.DUNE_FILES in projects/<p>/ and
                                        proofs/<p>/ is on the build path of every unit of p (_dune_path)

    A file of p that no key reads, its generated README.md or the opam file an older tree has beside project.yaml, is
    none of them; nor is a file of a harness folder, which its own unit owns (release-check.yml reads the unit from
    the path), and of which every other unit's key holds the harness.yaml alone, less its model blocks (_project), or
    a dune file above p's folders (the root's, projects/dune), which every project's builds read.  release-check.yml
    reads this: a push that changes one of these files owns every harness of p, and one that changes only a file of p
    no key reads owns none."""
    parts = path.split("/")
    if len(parts) != 3 or not parts[1]:
        return None
    p = parts[1]
    # The dune paths of a unit of p that name none of its folders: NUL, which no path git lists holds, stands for the
    # harness, and each path that holds it is left out.  Of the rest, only those of three parts can equal path: the
    # ones in p's own folders, not the root's or projects/'s.
    dune = [rel for rel in dune_path_files(p, "\0") if "\0" not in rel]
    read = [unitpaths.project_files(p, ())[0]] + [layout.unpatched_path(p, lay) for lay in layout.LAYOUTS] + dune
    return p if path in read else None


# The dune files oft generate writes, which lint holds to their rendering, each naming only its own unit's theories,
# are the ones tools/oft/paths.py calls generated (is_gen): its placeholders refuse a segment that is not a name, so
# projects/<p>/bin/dune, which lint never reads (paths.IGNORED_PATTERNS), is hand-written.  Every other dune file is
# hand-written, proofs/lib/dune among them: no key holds proofs/lib/, which no row admits and the per-project layout
# gives no place.
# What a hand-written dune file may hold: none of it can change what a statements or proof build of any harness
# compiles.  A rule's targets are in its own directory, and the only theory it may declare is the tests' own.
# theories/dune declares the core, whose directory is in every build's key, and holds nothing else.
HAND_DUNE_STANZAS = {"rule", "alias", "rocq.theory", "coq.theory", "include_subdirs", "data_only_dirs", "dirs"}
THEORIES_DUNE_STANZAS = {"rocq.theory", "coq.theory"}


def hand_theory(namespace):
    """The theories a hand-written dune file may declare: the tests' own, <namespace>.Tests (names.rocq_tests), and
    those under it."""
    return re.compile(re.escape(names.rocq_tests(namespace)) + r"(?:\.[^\s()]+)?")


def check_hand_dune(repo, facts, change=None):
    """Refuse (NoKey) a hand-written dune file a check's dune reads that could turn a failing build into a passing
    one, which no key would hold: one that declares a theory a build could find before the installed one (dune looks
    in the workspace first), or holds a stanza HAND_DUNE_STANZAS does not name (include, subdir, a library: what it
    brings in cannot be seen here).  Every file with a dune file's name that paths.is_gen does not call generated, but
    dune-project (dune_project): from change for what a change brings (layout.is_change: the proofs, counterexamples
    and findings of either layout) and for a dependency's folder, which the key reads at change too
    (dependencies.is_dependency_path), and from facts elsewhere, each read with the namespace release.yaml names at the
    commit it is read from (hand_theory).  A dependency's dune file that oft check writes is untracked, so ls_tree
    never lists it."""
    for commit, in_change in ((facts, False), (change or facts, True)):
        namespace = release_names(repo, commit)[0]
        allowed_theory = hand_theory(namespace)
        for _mode, _kind, _oid, path in ls_tree(repo, "-r", commit):
            if (path.rsplit("/", 1)[-1] not in layout.DUNE_FILES or path == "dune-project" or paths.is_gen(path)
                    or (layout.is_change(path) or dependencies.is_dependency_path(path)) != in_change):
                continue
            allowed = THEORIES_DUNE_STANZAS if path == "theories/dune" else HAND_DUNE_STANZAS
            for form in _forms(git(repo, "show", "%s:%s" % (commit, path)), path):
                head = re.match(r"\(\s*([^\s()]+)", form)
                if not head or head.group(1) not in allowed:
                    raise NoKey("%s: a hand-written dune file with a %s stanza, which could change what a build "
                                "compiles" % (path, head.group(1) if head else "nameless"))
                if head.group(1) in ("rocq.theory", "coq.theory") and path != "theories/dune":
                    # the stanza's fields as dune reads them, so a comment or a string cannot hold a second name
                    fields = _forms(form[form.index(head.group(1)) + len(head.group(1)):-1], path)
                    declared = [m.group(1) for m in (re.fullmatch(r"\(\s*name\s+([^\s()\"]+)\s*\)", f) for f in fields)
                                if m]
                    if len(declared) != 1 or not allowed_theory.fullmatch(declared[0]):
                        raise NoKey("%s: a hand-written dune file declares the theory %s, which a build could find "
                                    "before the installed one; only %s may be declared outside the generated files"
                                    % (path, " and ".join(declared) or "with no plain (name ...) field",
                                       names.rocq_tests(namespace)))


def unit_name(unit):
    """(project, harness) of the unit name <project>/<harness> (layout.split_unit); NoKey, naming it, for any other
    text: a name that is no such pair names no statement folder, so there is nothing to key, and a lookup refuses
    rather than defaulting (OSSV-457)."""
    try:
        return layout.split_unit(unit)
    except ValueError:
        raise NoKey("no unit %r: a unit name is <project>/<harness>" % unit) from None


def a_harness_folder(unit, entry):
    """Whether unit's statement path is a fuzz target's statement folder at a commit where that path's listing line,
    "<mode> <type> <object id>", is entry (None: the commit has no such path).  It has to be a folder -- a name that
    lands on a file of the project, projects/<p>/README.md or projects/<p>/project.yaml, is a path that exists and
    no unit -- and its name has to be none of the names layout.NOT_A_HARNESS keeps for the project's own folders
    (bin/, patches/, unpatched-bin/), which hold no statement and are no fuzz target's.  NoKey for a name that is
    no <project>/<harness> pair (unit_name)."""
    harness = unit_name(unit)[1]
    return entry is not None and entry.split()[1] == "tree" and harness not in layout.NOT_A_HARNESS


def no_unit(unit, statements, facts, change, attrs):
    """Refuse (NoKey) a unit whose statement folder, projects/<p>/<h> in either layout, is a fuzz target's folder
    (a_harness_folder) at neither of the commits a key is computed over.  A name like that is a typo, a harness
    nobody enrolled, or a path of the project that is no unit, and every component it reads of its own -- its
    harness folder and, for a build, its proofs folder -- is "-", so keys() would answer a well-formed key for a
    unit no tree has, distinct from the real unit's and comparable with it as a string (OSSV-457, found
    2026-11-09: zstd/huf-decompress keyed d1b63d9f8f77, zstd/huf_decompress d3594437b472).  "Not found" and
    "nothing to find" give different answers, so this is a refusal, not a default.

    A harness a change enrols is not this case and still keys: its statement folder is absent at facts, the base,
    and present at change, and its proofs folder is often absent too.  Of the 2,216 units the 13 commits of main
    that add a Statements.v bring, 1,346 read "-" for both components at their base, so neither component alone,
    nor the two together, tells a typo from a new harness; where the folder is does."""
    if not any(a_harness_folder(unit, a.entry.get(statements)) for a in attrs.values()):
        where = facts if facts == change else "%s or %s" % (facts, change)
        raise NoKey("no unit %s: %s is no fuzz target's statement folder at %s" % (unit, statements, where))


def have_unit(repo, commit, units):
    """The units of `units` whose statement folder is a fuzz target's at commit (a_harness_folder), read by one git:
    the units keys() can key with that commit as its facts.  A caller that keys a tree against a base asks this
    first, since a unit the base has not is no key there (no_unit) and no comparison either."""
    want = {layout.statement_dir(*unit_name(u)): u for u in units}
    rows = ls_tree(repo, commit, "--", *sorted(want)) if want else []
    return {want[path] for mode, kind, oid, path in rows
            if path in want and a_harness_folder(want[path], "%s %s %s" % (mode, kind, oid))}


def unit_dependencies(repo, at, units):
    """{unit: the dependencies its dependency file names} at the commit of the listing at (an Attributes), for each of
    units that has one there (dependencies.parse of proofs/lib/dependencies.yaml in either layout), read by one git
    and only when a unit has such a file.  NoKey, naming the file, for one that does not read and for one in both
    layouts."""
    held = {}
    for unit in units:
        unit_name(unit)   # NoKey, naming it, for a name that is no <project>/<harness>
        try:
            lib = dependencies.held_lib(unit, lambda rel: rel in at.entry)
        except dependencies.DependencyError as e:
            raise NoKey(str(e)) from None
        if lib:
            held[unit] = dependencies.path(lib)
    blobs = blob_bytes(repo, ["%s:%s" % (at.commit, rel) for rel in held.values()])
    out = {}
    for unit, rel in held.items():
        try:
            out[unit] = dependencies.parse(blobs["%s:%s" % (at.commit, rel)][1].decode("utf-8"), rel)
        except UnicodeDecodeError as e:
            raise NoKey("%s at %s does not read: %s" % (rel, at.commit, e)) from None
        except dependencies.DependencyError as e:
            raise NoKey("%s at %s does not read: %s" % (rel, at.commit, e.why)) from None
    return out


def keys(repo, wanted, facts, change, tools, rocqchk=False):
    """{(unit, part): (key, {component: id})} for each (unit, part) in wanted, with the statements of commit facts,
    the proofs, counterexamples and findings of commit change, in either layout, and the checker of the tools at
    commit tools.  A component's id is a digest of its entries and a digest of its files' checkout attributes
    (Attributes.id); "-" is a path that does not exist.  A build part's image is its unit's checker at facts
    (unit_models: its harness's own, else its project's, else release.yaml's), and every other part's is release.yaml's
    runner there (runner_image).  The theories component of a build of a unit at another model at facts
    (unitmodel.at_another_model: a harness at its own model is, though its project is not, and a sibling of it at its
    project's model is not) holds only the files of theories/ that compile at every model and theories/dune
    (unitpaths.theories_drop), all of theories/ that such a unit builds; at release.yaml's model it holds all of
    theories/.  A build of a unit whose dependency file at change names a dependency (unit_dependencies) holds that
    dependency's folder at change too (dependency:<path>), and a unit that names none holds nothing of it.  NoKey for a
    unit with what a part of it reads (its proofs, counterexamples or findings, or its project's
    unpatched.yaml) in both layouts at change, for a dependency file that does not read at change, for a unit whose
    harness.yaml, project.yaml or release.yaml the resolver
    refuses at facts (unit_models), and for a name that is a fuzz target's statement folder at neither commit (no_unit,
    by a_harness_folder: a folder under projects/<p>/ whose name is none of layout.NOT_A_HARNESS, so a typo, a harness
    nobody enrolled, a name that lands on a file of the project and one of the project's own reserved folders are each
    refused)."""
    checker_id = checker(repo, tools)
    release, models = unit_models(repo, facts, [u for u, _ in wanted])
    projects = sorted({unit_name(u)[0] for u in models})
    elsewhere = {u for u, m in models.items() if unitmodel.at_another_model(m, release)}
    runner = runner_image(repo, facts)
    attrs = {facts: Attributes(repo, facts, FACTS_PATHS + (CHANGE_PATHS if change == facts else ()))}
    if change != facts:
        attrs[change] = Attributes(repo, change, CHANGE_PATHS + ("projects",) + dependencies.ROOTS)
    project = {p: _project(repo, facts, p, attrs[facts]) for p in projects}
    dune_ids = dune_project(repo, facts, projects, attrs[facts], release_names(repo, facts)[1])
    if any(part == "build" for _u, part in wanted):
        check_hand_dune(repo, facts, change)
    at = attrs[change]
    # the dependencies each build names, in the dependency file of its proofs folder, read at change as that folder is
    deps = unit_dependencies(repo, at, sorted({u for u, part in wanted if part == "build"}))
    code_ids = statement_ids(attrs[facts], {unitpaths.own(u, "build", layout.NEW)["harness"] for u in models})
    out = {}
    for unit, part in wanted:
        p, h = unit_name(unit)
        # component: (commit, root, the paths left out of it).  unitpaths.own gives each path in each layout: one that
        # a change brings (layout.is_change) is read at change, in the layout it has there (Attributes.either: NoKey
        # for both), with what unitpaths.drop leaves out of it in that layout, but the shared proof library, common/,
        # which has the same path in both layouts and is read there whole; a dependency's folder, which a build
        # whose dependency file names it holds (dependencies.is_dependency_path), at change too, whole; every other
        # path, the same in both layouts, is read at facts.  A build of a unit whose proofs folder at the change holds
        # the marker layout.COMMON_MARKER, in either layout, holds common/ (unitpaths.uses_common); the listing names
        # the marker, so no blob is read for it.
        try:
            unit_deps = deps.get(unit, ()) if part == "build" else ()
            common = unitpaths.uses_common(unit, part, lambda rel: rel in at.entry)
            new = unitpaths.own(unit, part, layout.NEW, unit_deps, common)
            old = unitpaths.own(unit, part, layout.OLD, unit_deps, common)
        except ValueError as e:
            raise NoKey(str(e)) from None
        no_unit(unit, new["harness"], facts, change, attrs)
        own = {}
        for name, rel in new.items():
            if layout.is_common(rel):
                own[name] = (change, rel, ())
            elif layout.is_change(rel):
                own[name] = (change,) + at.either(unit, rel, old[name], unitpaths.drop(name, layout.NEW),
                                                 unitpaths.drop(name, layout.OLD))
            elif dependencies.is_dependency_path(rel):
                own[name] = (change, rel, ())
            else:
                drop = unitpaths.drop(name, layout.NEW)
                if name == "theories" and unit in elsewhere:
                    drop = unitpaths.theories_drop(e for e, _path in attrs[facts].children.get(rel, ()))
                own[name] = (facts, rel, drop)
        comp = {"version": VERSION, "unit": unit, "part": part, "checker": checker_id,
                "project": project[p], "image": models[unit].checker if part == "build" else runner}
        for name, (commit, root, drop) in own.items():
            comp[name] = attrs[commit].id(root, drop, code_ids if name == "harness" else None)
        if part == "build":
            comp["dune-path"] = _dune_path(p, h, facts, change, attrs)
            comp["dune-project"] = dune_ids[p]
            comp["rocqchk"] = "yes" if rocqchk else "no"
        out[(unit, part)] = (key_of(comp), comp)
    return out


def key_of(comp):
    """The key of the components comp: a digest of "<name>=<id>" for each of them, in the order keys() builds them.
    It is the one place the formula lives.  A caller that must read a key an older formula wrote gives the
    components that formula held (plan.ruling_20_allows, which takes the version component back and leaves the
    dune-path one out), so the difference is named where the exception lives and this function knows of none."""
    return digest("%s=%s" % kv for kv in comp.items())


def wanted(tree):
    """[(unit, part)] of every part the tree has to check: build for a harness with published builds and a statement
    Statements.v carries (one whose every statement is withdrawn has none, and rules.check refuses one whose every
    statement is withheld), or for a whole program with published builds, with a statement or none, since its check
    compiles its images and its symbols (facts.Harness.whole_program); counterexamples for one with a counterexample,
    findings for one with a finding."""
    out = {("%s/%s" % (h.project.name, h.name), "build") for h in tree.harnesses()
           if h.builds() and (h.whole_program() or any(st.rendered() for st in h.statements.values()))}
    out |= {(sid.rsplit("/", 1)[0], "counterexamples") for sid in tree.counterexamples}
    out |= {(f.unit, "findings") for f in tree.findings.values()}
    return sorted(out)


def recorded(repo, ref):
    """{(unit, part): {key, ...}} of the passes recorded at ref, a commit of the branch check-results."""
    out = {}
    for _mode, _kind, _oid, path in ls_tree(repo, "-r", ref, "--", "units/"):
        m = re.fullmatch(r"units/([^/]+/[^/]+)/([a-z]+)/([0-9a-f]{64})\.json", path)
        if m:
            out.setdefault((m.group(1), m.group(2)), set()).add(m.group(3))
    return out


def record_path(unit, part, key):
    return "units/%s/%s/%s.json" % (unit, part, key)
