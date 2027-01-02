"""The process models the checker images are built from, and the public repositories a release pins commits of: what
`oft lint --release` reads with git (rules `model` and `pins`).

model.yaml says which hash over the model's files a checker image must pin for a model commit, and which files that
hash covers (line_of, line_named, cut_pathspecs: one reading of a line, for release.yaml's model and for a project's
or a harness's own alike; pathspecs, the line rule of a cut file; read_text, the reader of a file of a tree a change
controls, a cut file and each file the project-models action reads, and link_on_path, its check of the folders on the
way; required_tree, required_cut), and cut_sha256 computes that hash as toolchain/checker.Dockerfile does; pins reads
the hash that Dockerfile pins (pin, its one value), and recipe is that Dockerfile less its pin, the one reading
images.yml and the rollback rule take of it.
fetch_history fetches a public repository's branches and tags anonymously; Public does it once per repository, into
a scratch directory.

named_models lists the project.yaml and harness.yaml files of a tree's facts that name their own model (lint's rules
`model` and `pins`), not_the_default words the finding that `ossv-gate publish` refuses a source with for each of them
that names a model other than release.yaml's (R2 of OSSV-775, which OSSV-798 keeps on that route alone, while `oft
release-tree` cuts such a tree; ossv-gate words its refusal the same), and own_files lists those of a tree on disk
(images.yml and the project-models action); they are here, not in facts.py or unitmodel.py, which the checker's key
digests, because keys.NOT_THE_CHECKER lists this file, so a change of them moves no unit's key.
"""
import hashlib
import io
import os
import re
import stat
import subprocess
import tarfile
import tempfile

from . import unitmodel, yamlio

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "model.yaml")
PACKAGE = "package/"
COMMIT = re.compile(r"[0-9a-f]{40}")
# the line of toolchain/checker.Dockerfile that pins the hash of release.yaml's model's cut (cut_sha256), and its value
LPS_TREE_PIN = re.compile(r"^ARG LPS_TREE_SHA256=(.*)$", re.M)
# the size cap of a file read_text reads: facts.MAX_BYTES, lint's cap of a file of the tree, which this module does not
# import (the base's sparse checkout the project-models action runs holds no facts.py)
MAX_BYTES = 5 << 20
# how long one git command may take: a fetch of a public repository takes seconds
TIMEOUT = 600


class ModelError(Exception):
    """A git read that failed, or a commit or a file name these functions cannot judge."""


def load():
    """model.yaml: `lines`, newest first, each a cut (`cut:`, a file of this repository or package/, or `paths:`, the
    pathspecs inline), a commit, its git tree and the sha256 its cut must hash to, and `other`, the cut and sha256 of
    a commit on no line."""
    return yamlio.load_file(DATA)


def _git(git_dir, *args, data=False):
    try:
        r = subprocess.run(["git", "-C", git_dir] + list(args), capture_output=True, timeout=TIMEOUT,
                           env=dict(os.environ, GIT_TERMINAL_PROMPT="0"))
    except subprocess.TimeoutExpired:
        raise ModelError("git %s: no answer in %d s" % (args[0], TIMEOUT)) from None
    if r.returncode:
        raise ModelError("git %s: %s" % (args[0], r.stderr.decode("utf-8", "replace").strip()))
    return r.stdout if data else r.stdout.decode()


def _commit(commit):
    if not isinstance(commit, str) or not COMMIT.fullmatch(commit):
        raise ModelError("%r is not a full commit id" % (commit,))
    return commit


def fetch_history(url, git_dir):
    """Every branch and tag of the repository at url, with all they hold, under refs/pub/heads/ and refs/pub/tags/ of
    git_dir, a bare repository made here (in an empty or missing directory) when it is not one.  A whole fetch, not a
    partial one: a partial repository fetches a missing object from its remote when asked for it, and a public
    repository is small.  Its own configuration turns git's background maintenance off: a detached `git maintenance run
    --auto` after the fetch can still write there while a caller removes its folder."""
    os.makedirs(git_dir, exist_ok=True)
    _git(git_dir, "init", "-q", "--bare")
    _git(git_dir, "config", "gc.auto", "0")
    _git(git_dir, "config", "maintenance.auto", "false")
    _git(git_dir, "fetch", "-q", "--no-tags", "--prune", url, "+refs/heads/*:refs/pub/heads/*",
         "+refs/tags/*:refs/pub/tags/*")


def containing(git_dir, commit):
    """The branches and tags fetch_history fetched that hold commit, as heads/<name> and tags/<name>: [] when none
    does, or the repository does not have the commit."""
    try:
        _git(git_dir, "cat-file", "-e", _commit(commit) + "^{commit}")
    except ModelError:
        return []
    return _git(git_dir, "for-each-ref", "--contains", commit, "--format=%(refname:lstrip=2)", "refs/pub/").split()


def line_named(commit, data):
    """The line of model.yaml's data whose commit is commit, or None: the line line_of gives such a commit, and the
    only one a project's or a harness's own model may take.  data may be any YAML (a model.yaml at another commit);
    what is no line of it is skipped."""
    lines = data.get("lines") if isinstance(data, dict) else None
    return next((l for l in lines if isinstance(l, dict) and l.get("commit") == commit), None) \
        if isinstance(lines, list) else None


def line_of(git_dir, commit, data=None):
    """The line of model.yaml (or data) that commit takes, or None for a commit on no line (it takes `other`).  The
    line whose commit is commit (line_named), when there is one; else the first line whose commit, or a commit with
    whose git tree, is commit or one of its ancestors.  A commit can lie on several lines, the newer models descending
    from the older ones, and the line that names a model is the one that model was hashed for, wherever it is listed:
    so a project's or a harness's own model, which must be a line's commit, takes its own line.  git_dir holds the
    commit and its ancestors (fetch_history); their commits are all it reads, and it reads none for a commit a line
    names."""
    data = data or load()
    _commit(commit)
    named = line_named(commit, data)
    if named is not None:
        return named
    seen = set(_git(git_dir, "rev-list", "--format=%T", commit).split())
    for line in data["lines"]:
        if line["commit"] in seen or line["tree"] in seen:
            return line
    return None


def pins(text):
    """The values of a toolchain/checker.Dockerfile's text's LPS_TREE_PIN lines, in order, each as its line holds it:
    one sha256 in a Dockerfile that pins one.  pin takes the one value; lint's rule `model` reads pins alone to tell a
    Dockerfile with no such line from one with two."""
    return LPS_TREE_PIN.findall(text)


def pin(text):
    """The one value of a toolchain/checker.Dockerfile's text's LPS_TREE_PIN lines (pins), with the blanks after it
    dropped, or None when the text holds not exactly one: what lint's rules `model` and `release`, the rollback rule
    (tools/oft/ci/project-models) and tools/oft/ci/model-cut.sh take for the pin.  A blank before the value stays part
    of it, so `ARG LPS_TREE_SHA256= <sha256>` pins no sha256, as BuildKit takes it.  The pin step of the lps_pin job
    of pr.yml and release-check.yml reads the value with a strict sed (`^ARG LPS_TREE_SHA256=<64 hex>$`), which
    refuses a blank after it too."""
    found = pins(text)
    return found[0].rstrip() if len(found) == 1 else None


def recipe(text):
    """The lines of a toolchain/checker.Dockerfile's text less its LPS_TREE_PIN line, or None for no text (no such
    file): what a checker image is built from, whatever model's cut it pins.  images.yml builds a project's or a
    harness's checker again when it moves, and the rollback rule (tools/oft/ci/project-models) holds an image to this
    change's."""
    return None if text is None else [l for l in text.splitlines() if not LPS_TREE_PIN.match(l)]


def cut_name(line):
    """What a line's cut (or `other`'s) is called in a message: the file `cut:` names, or "inline paths:"."""
    return line.get("cut", "inline paths:")


def pathspecs(text):
    """The git pathspecs a cut file's text lists (a `cut:` file, toolchain/lps-core.paths): its lines that are neither
    blank nor a `#` comment, each as it is; for cut_pathspecs and lint's _lps_paths (rules model and release).  The
    shell readers of toolchain/lps-core.paths (the pin step of the lps_pin job, images.yml's model step, and the build
    toolchain/checker.Dockerfile describes) read it with `grep -v -e '^#' -e '^$'`, which keeps a line of blanks."""
    return [l for l in text.splitlines() if l.strip() and not l.startswith("#")]


def link_on_path(root, rel):
    """Whether a folder on the path of rel, a relative path inside the tree at root, is a symbolic link, which a read
    of rel would follow out of the tree.  read_text checks the folders before a file with it, and refuses a link on the
    file itself with O_NOFOLLOW; the project-models action reads the change's files with read_text.  facts.link_on_path
    is the checker's copy of this rule (lint's _text reads through facts.read_tree_file), since facts.py cannot import
    this module."""
    parts = rel.split("/")
    return any(os.path.islink(os.path.join(root, *parts[:n])) for n in range(1, len(parts)))


def read_text(root, rel, cap=MAX_BYTES):
    """The text of the file at rel, a relative path inside the tree at root, or None: None when a folder on its path
    (link_on_path) or the file itself is a symbolic link, when the file is not a regular file or is over cap bytes
    (MAX_BYTES by default), or when it is not UTF-8.  What it reads is a file of the tree, never one a link leads out
    of it: the reader of a file of a tree a change controls where facts.py's reader is not at hand, a cut file
    (cut_pathspecs's read) and each file the project-models action reads.  It reads the size fstat gives, and past it,
    to cap + 1 bytes in all, only for a file that grew after the open."""
    if link_on_path(root, rel):
        return None
    try:
        fd = os.open(os.path.join(root, rel), os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except (OSError, ValueError):
        return None
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode) or st.st_size > cap:
        os.close(fd)
        return None
    with os.fdopen(fd, "rb") as f:
        data = f.read(st.st_size + 1)
        if len(data) > st.st_size:
            data += f.read(cap - st.st_size)
    if len(data) > cap:
        return None
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return None


def cut_pathspecs(line, root, read=None):
    """The git pathspecs of a line's cut (or of `other`'s), for cut_sha256: its inline `paths:` when it has them, else
    those the file its `cut:` names lists (pathspecs), a file of this repository (toolchain/lps-core.paths); None for
    `cut: package/`, the package/ cut.  A `cut:` that is no relative, normal path inside the tree (not a string,
    absolute, holding a NUL byte, not its own os.path.normpath, or under `..`) is a ModelError before any read.  With
    read, read(the cut) is the file's text, or None; without it, the file is opened under root.  The readers of a
    checkout a change controls pass one, so that no link leads the read out of the tree: lint (its _text) and the
    project-models action (read_text over the change's head).  images.yml's record of the fork build and model-cut.sh
    read main's checkout with the plain open, and so does the rollback rule a file it wrote itself from an attested
    commit.  ModelError when the file is missing or unreadable, never with any text of it: a line that names a file
    the tree lacks has no cut."""
    if "paths" in line:
        return list(line["paths"])
    cut = line["cut"]
    if cut == PACKAGE:
        return None
    # a line of model.yaml names its commit; a caller's own cut, toolchain/lps-core.paths, is named alone
    of = ", the cut of model.yaml's line for %s," % line["commit"] if line.get("commit") else ""
    if not isinstance(cut, str) or "\0" in cut or os.path.isabs(cut) or cut != os.path.normpath(cut) \
            or cut.split("/")[0] == "..":
        raise ModelError("%r%s is no relative path inside the tree" % (cut, of))
    if read is None:
        try:
            with open(os.path.join(root, cut), encoding="utf-8") as f:
                text = f.read()
        except (OSError, UnicodeDecodeError) as e:
            raise ModelError("%s%s cannot be read: %s" % (cut, of, e)) from None
    else:
        text = read(cut)
        if text is None:
            raise ModelError("%s%s is missing or unreadable" % (cut, of))
    return pathspecs(text)


def required_tree(git_dir, commit, data=None):
    """(sha256, cut name) that model.yaml (or data) requires of the model's files at commit: those of its line
    (line_of), else those of `other`."""
    data = data or load()
    held = line_of(git_dir, commit, data) or data["other"]
    return held["sha256"], cut_name(held)


def required_cut(git_dir, commit, root, data=None, read=None):
    """(line or None, pathspecs, sha256) that model.yaml (or data) gives commit: its line (line_of), or None with
    `other`'s cut and hash for a commit on no line; the pathspecs of that cut (cut_pathspecs, a `cut:` file read from
    root, or by read when given; None for package/), and the sha256 the cut must hash to.  The one answer lint (a
    project's or a harness's own model), the workflows' lps_pin and images.yml take for a model commit: hash the
    commit's cut with these pathspecs, and compare."""
    data = data or load()
    line = line_of(git_dir, commit, data)
    held = line or data["other"]
    return line, cut_pathspecs(held, root, read), held["sha256"]


def cut_sha256(git_dir, commit, specs=None):
    """The hash toolchain/checker.Dockerfile pins over the model's cut at commit: the regular files `git archive`
    gives for specs (the pathspecs of a line's cut, cut_pathspecs), or without them those of package/, named from
    inside package/; `sha256sum` of each in C order of its name, then the sha256 of those lines.  A name sha256sum
    would escape (a backslash or a line break in it) is refused."""
    spec = list(specs) if specs else [PACKAGE.rstrip("/")]
    data = _git(git_dir, "archive", "--format=tar", _commit(commit), "--", *spec, data=True)
    files = []
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:", encoding="utf-8", errors="surrogateescape") as tar:
        for m in tar:
            name = m.name
            if not m.isreg() or (not specs and not name.startswith(PACKAGE)):
                continue
            name = name if specs else name[len(PACKAGE):]
            if any(c in name for c in "\\\n\r"):
                raise ModelError("%r: a file name sha256sum escapes" % name)
            files.append((name.encode("utf-8", "surrogateescape"), hashlib.sha256(tar.extractfile(m).read())))
    return hashlib.sha256(b"".join(b"%s  %s\n" % (h.hexdigest().encode(), n) for n, h in sorted(files))).hexdigest()


def named_models(tree, *, skip_refused=False):
    """[(where, unitmodel.UnitModel)] of each project.yaml and harness.yaml the loader read into tree (a facts.Tree)
    that names its own model, both blocks, project by project, each project.yaml (facts.Project.own_model) before its
    harnesses' (facts.Harness.own_harness_model) by name: each whether or not a unit is at it (a project.yaml whose
    every harness names its own still names one).  unitmodel.UnitModelError for a file the resolver refuses, which
    facts.load has recorded; with skip_refused, that file is left out instead, and so is each harness.yaml of a project
    whose project.yaml it refuses (fail closed: facts.Harness.own_harness_model).  lint's rules `model` and `pins`
    read it; it is here, not in facts.py, because keys.NOT_THE_CHECKER lists this file, so a change of it moves no
    unit's key."""
    out = []
    for _n, proj in sorted(tree.projects.items()):
        for read in [proj.own_model] + [har.own_harness_model for _h, har in sorted(proj.harnesses.items())]:
            try:
                m = read()
            except unitmodel.UnitModelError:
                if not skip_refused:
                    raise
                continue
            if m is not None:
                out.append((m.where, m))
    return out


def not_the_default(release_model, named):
    """The finding of each (where, unitmodel.UnitModel) of named, in its order, that is at another model than
    release_model, release.yaml's UnitModel (unitmodel.resolve(release)), as unitmodel.at_another_model says: a file's
    model is its model together with its checker (OSSV-775 plan, D7), and blocks equal to release.yaml's give none.  The
    finding is the one that `ossv-gate publish` refuses a source with (OSSV-775 plan, D8): OSSV-798 keeps that refusal
    on that route alone, and `oft release-tree` cuts such a tree.  It names every field of unitmodel.MODEL_FIELDS on
    both sides, so a file that differs in its version alone shows that, and both checkers.  dev/stream/bin/ossv-gate,
    which imports nothing of tools/oft, words its finding as this does, and its test holds the two texts equal
    (test_ossv_gate_publish_child.py, PublishModels).  It is here, in a module keys.NOT_THE_CHECKER names, and not in
    unitmodel.py, which the checker's key digests, so that rewording it moves no unit's key."""
    def words(m):
        return "%s %s %s at %s" % tuple(m.model()[k] for k in unitmodel.MODEL_FIELDS)

    return ["%s: names the model %s and the checker %s, and ossv-gate publish states release.yaml's alone, %s and %s"
            % (where, words(m), m.checker, words(release_model), release_model.checker)
            for where, m in named if unitmodel.at_another_model(m, release_model)]


def own_files(root):
    """{where: its unitmodel.UnitModel} of each file of the tree at root whose blocks are in force for its own (own):
    every projects/<p>/project.yaml that names its own model (unitmodel.for_tree), whether or not a unit is at it (a
    project whose every harness names its own still names one), and each fuzz target folder's harness.yaml that names
    its own (unitmodel.units_of_tree).  unitmodel.UnitModelError as for_tree and units_of_tree say: a file that names
    one block and not the other is refused by name, and so is every unit of a project whose project.yaml the resolver
    refuses.  images.yml and the project-models action read it; it is here, not in unitmodel.py, because
    keys.NOT_THE_CHECKER lists this file, so a change of it moves no unit's key."""
    files = {m.where: m for m in unitmodel.for_tree(root).values() if m.own}
    files.update((m.where, m) for m in unitmodel.units_of_tree(root).values() if m.own)
    return files


class Public:
    """The public repositories `oft lint --release` reads, each fetched once, anonymously, into a scratch directory
    that close() removes.  A fetch that fails fails every read of its repository."""

    def __init__(self):
        self._tmp = None
        self._dirs = {}   # url -> its git directory, or the ModelError its fetch raised

    def _repository(self, url):
        if url not in self._dirs:
            if self._tmp is None:
                self._tmp = tempfile.TemporaryDirectory(prefix="oft-public-")
            d = os.path.join(self._tmp.name, str(len(self._dirs)))
            try:
                fetch_history(url, d)
                self._dirs[url] = d
            except ModelError as e:
                self._dirs[url] = ModelError("%s: %s" % (url, e))
        if isinstance(self._dirs[url], ModelError):
            raise self._dirs[url]
        return self._dirs[url]

    def containing(self, url, commit):
        return containing(self._repository(url), commit)

    def cut_sha256(self, url, commit, specs):
        return cut_sha256(self._repository(url), commit, specs)

    def required_tree(self, url, commit):
        return required_tree(self._repository(url), commit)

    def required_cut(self, url, commit, root, read=None):
        return required_cut(self._repository(url), commit, root, read=read)

    def close(self):
        if self._tmp is not None:
            self._tmp.cleanup()
            self._tmp = None
