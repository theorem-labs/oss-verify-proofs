"""Shared pieces of the tests: a fresh copy of the fixture tree, rendered, the edits several modules make to it, the
forms a held finding's text takes, test git repositories, the environment of a script a test runs, what the tests of
the workflows share: where the workflows are, the names of the CI route, the readers of a job's steps and of their
shell text, and the events, the cache path and the files of a case the
tests of pr.yml read, and whether an OSS Verify issue pod refuses a Rocq program."""
import ast
import contextlib
import copy
import glob
import hashlib
import html
import importlib.util
import io
import json
import os
import re
import shlex
import shutil
import socket
import subprocess
import tempfile
import textwrap
import urllib.parse

import yaml

from oft import facts, generate, layout, lint, model, names, release_tree, rules, schema, symbols, unitmodel, yamlio

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, "fixtures", "tree")
FINDINGS = os.path.join(HERE, "fixtures", "findings")
RECORD = os.path.join(HERE, "fixtures", "record")
# the toy whole program (OSSV-980) and the records of its unit, which program_tree lays into a tree as PROGRAM_UNIT
PROGRAM = os.path.join(HERE, "fixtures", "program")
PROGRAM_UNIT = "toy/prog"
PROGRAM_DIR = "projects/" + PROGRAM_UNIT
PROGRAM_HARNESS = PROGRAM_DIR + "/harness.yaml"
PROGRAM_PROJECT = "projects/toy/project.yaml"
# the toy's symbol fact of its plain build in a tree, where program_tree lays in the fixture's (PROGRAM's
# symbols/plain.tsv)
PROGRAM_FACT = PROGRAM_DIR + "/symbols/plain.tsv"
# the variants of the unit: bare, with no statement and no proofs/lib/ (a whole program's first facts); lemmas, with
# no statement and a proof library with its list of top lemmas; shapes, lemmas with the dependency file that names
# the model gateway's formal model, the stand-in of the model at dev/gateway-model/theories/ and the unit's shape files
# (shape/*.v), with no statement (OSSV-980, D11, D13: the state in which a unit's shape files land); full, shapes with
# a halting statement and two until-stopped statements
PROGRAM_VARIANTS = ("bare", "lemmas", "shapes", "full")
REPO = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))   # tools/oft/tests -> the repository


def load_whole(root=REPO, **kw):
    """facts.load of a whole tree (this repository's by default), its pool sized as oft lint sizes one
    (lint.pool_cpus): facts.load's own default, the affinity set, counts a node's CPUs in a pod of the self-hosted
    pool, so each test process of a leg would start a pool as large as the node."""
    return facts.load(root, jobs=lint.pool_cpus(), **kw)


# ./theorem, the wrapper at the root of a checkout
THEOREM = os.path.join(REPO, "theorem")
# The checkout's workflows
WORKFLOWS = os.path.join(REPO, ".github", "workflows")
# Why a case skips in a tree without the workflow that it reads.  Each test file looks for the workflow itself, since a
# look at import here would make it an input of every file that imports this one.
NO_WORKFLOW = "no .github/workflows/%s beside tools/oft"
NO_PR_YML = NO_WORKFLOW % "pr.yml"
# The one loader of the workflow files, buck2/python/workflow_yaml.py, which expands the aliases that ci.yml holds and
# yamlio refuses; looked for beside this file's real path, since a test's tree may link this checkout's tools/.
WORKFLOW_YAML = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.realpath(__file__))))), "buck2", "python", "workflow_yaml.py")
_workflow_yaml = []
# the step that starts the stall guard of github.com in a job of pr.yml
GUARD_START = {"name": "the stall guard of github.com (the workflow's env says why)",
               "env": {"GUARD_TOKEN": "${{ github.token }}"},
               "run": 'eval "$STALL_GUARD"'}


def workflow_yaml():
    """The loader of the workflow files, with yamlio's load, load_file and compose: WORKFLOW_YAML, loaded by its path
    at the first call."""
    if not _workflow_yaml:
        spec = importlib.util.spec_from_file_location("workflow_yaml", WORKFLOW_YAML)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        _workflow_yaml.append(module)
    return _workflow_yaml[0]


# Only this runner pool's egress reaches the build cluster's API server.
POOL = "linux-2cpu-ephemeral"
# These tests ship in releases, whose scans refuse private repository paths and machine-like names.
OWNER = "theorem" + "-labs"
ROUTE = OWNER + "/" + "agent" + "-infra" + "/.github/actions/ci-route"
ROUTE_CLASSES = ("wide", "narrow", "statements")
# This repository and the public one, by their GitHub names: this one's is schema's, written there in two parts, so
# that the private-data rule reads no private repository name.
INTERNAL = schema.INTERNAL_PORT_REPOSITORY
PUBLIC = "theorem-labs/oss-verify-proofs"
# (the github context, what it is) over every event, base and repository pr.yml runs on: the first two take the reach
# step's fast filter (FAST_FILTER), and the first is the collecting step's QUEUED, a pull request the merge queue takes
WHERE = (({"event_name": "pull_request", "repository": INTERNAL,
           "event": {"pull_request": {"base": {"ref": "main"}}}}, "a pull request into this main, queued"),
         ({"event_name": "pull_request", "repository": INTERNAL,
           "event": {"pull_request": {"base": {"ref": "release/9.2"}}}}, "a pull request into another base"),
         ({"event_name": "pull_request", "repository": PUBLIC,
           "event": {"pull_request": {"base": {"ref": "main"}}}}, "a pull request on the public repository"),
         ({"event_name": "merge_group", "repository": INTERNAL, "event": {}}, "a merge queue group"),
         ({"event_name": "push", "repository": INTERNAL, "event": {}}, "a push to main"))
# The folder each step of a pr.yml test job that runs Python names in PYTHONPYCACHEPREFIX (tools/oft/README.md,
# "Python's bytecode")
PYCACHE = "${{ runner.temp }}/pycache"
# the collecting step of pr.yml's job required, by its name
COLLECT_STEP = "every job green, and something checked when the plan named anything"
# The files that dev/stream/bin/test_ossv_n6.py's case that installs tools/oft/requirements.txt for each image's
# Python reads, with the pytest that runs it; the files the module reads when it is imported (the tools checkout
# helper, and the build cluster's entry, core and decision module and the modules they import from beside them, which
# its cluster_files reads, the core's BUCKET for RUNS among them); and the files its setUpModule copies into its tools
# checkout (N6_TOOLS: those of cluster_files, the driver and the programs it runs, and the list of the submission-tool
# set): pr.yml's cache_in_main job checks out these, those of dev/stream/bin/ by that directory, and no other file of
# the tree, and runs the case on each push to main that starts it.  Three names are written in two parts: the release's
# name scan reads OSSV and two more words joined by hyphens as the name of a machine.
IMAGE_WHEELS_READS = ("tools/oft/requirements.txt", "dev/stream/bin/ossv-n6-cluster", "dev/stream/bin/test_ossv_n6.py",
                      "dev/stream/conftest.py", "dev/stream/pyproject.toml", "dev/stream/uv.lock",
                      "dev/stream/bin/ossv_tools_fixture.py", "dev/stream/bin/ossv_job_cluster.py",
                      "dev/stream/bin/ossv_tools_decision.py", "dev/stream/bin/ossv_tools_bootstrap.py",
                      "dev/stream/bin/gcs_key.py", "dev/stream/submission-tools.txt",
                      "dev/stream/bin/ossv-vcs", "dev/stream/src/ossv/vcs.py", "dev/stream/src/ossv/__init__.py",
                      "dev/stream/bin/ossv-" + "n6-pod", "dev/stream/bin/ossv-" + "n6-peaks-index",
                      "dev/stream/bin/ossv_n6_cluster_reads.py",
                      "dev/stream/bin/ossv-job", "dev/stream/bin/ossv-job-cluster")
# .github/CODEOWNERS is a path of release_tree.INTERNAL that a release's tree holds too: the release puts public
# main's own file in its tree (`release keep-codeowners`), so the file is no sign of this repository's tree.
KEPT_BY_A_RELEASE = (".github/CODEOWNERS",)


def internal_paths():
    """The sign of this repository's own tree: the paths of release_tree.INTERNAL outside tools/ that this tree holds,
    in INTERNAL's order, other than those of KEPT_BY_A_RELEASE.  `oft release-tree` drops each of them, so a release's
    tree holds none.  Empty everywhere but in this repository's tree."""
    return tuple(rel for rel in release_tree.INTERNAL
                 if not rel.startswith("tools/") and rel not in KEPT_BY_A_RELEASE
                 and os.path.exists(os.path.join(REPO, rel)))


NO_PROJECT_FILES = "a release's test action holds no file of a project: a checkout of the release runs this case"


def released_action():
    """Whether this is a Buck2 test action of a release's tree, whose build file names no file of a project, since the
    cut removes each such entry. run_test.py sets OSSV_WHOLE_TREE in an action of the internal repository's tree."""
    return bool(os.environ.get("OSSV_TEST_ACTION")) and not os.environ.get("OSSV_WHOLE_TREE")


def steps(job):
    return job.get("steps") or []


def uses(step):
    return str(step.get("uses") or "")


def shell_lines(text):
    """The lines of shell text, each line that ends in a backslash joined to the next one."""
    out, pending = [], ""
    for line in str(text).split("\n"):
        if line.endswith("\\"):
            pending += line[:-1] + " "
            continue
        out.append(pending + line)
        pending = ""
    if pending:
        out.append(pending)
    return out


def words(line):
    """The words of one line of shell, with its quotes taken off, its comment left out, and each run of ; & | ( ) < >
    a word of its own; the line split at blanks when it does not lex (a quote it does not close)."""
    lex = shlex.shlex(line, posix=True, punctuation_chars=True)
    lex.whitespace_split = True
    try:
        return list(lex)
    except ValueError:
        return line.split()


def workflow_frontmatter(path):
    """The frontmatter of a gh-aw workflow source at PATH, relative to the repository: the YAML between its first two
    lines `---`."""
    with open(os.path.join(REPO, path), encoding="utf-8") as f:
        found = re.match(r"---\n(.*?)\n---\n", f.read(), re.S)
    assert found, path
    return yamlio.load(found.group(1), where=path)


KEY = "zlib/checksum_fuzzer/stand-in-abort"
FINDING = "findings/" + KEY      # the fixture finding add_findings lays down
# a line of a file outside the tree being linted (or a change's checkout a workflow step reads): lint may not read
# that file, and no finding (or step output) may show this line
OUTSIDE_LINE = "SECRET_LINE_OUTSIDE"
# A step of pr.yml whose whole `run:` is SCRIPT_CALL runs .github/scripts/pr/<name>.sh of the base's checkout, which
# holds that step's text byte for byte (Dispatch issue OSSV-841 moved the long ones there, so that pr.yml stays under
# GitHub's 500 KB limit; the base's, so that a pull request's own copy decides no verdict).  A test of a step's text
# reads the script through with_scripts, so it tests the text the step runs.
SCRIPT_CALL = re.compile(
    r'exec bash --noprofile --norc -eo pipefail "\$GITHUB_WORKSPACE/base/(\.github/scripts/pr/[a-z0-9-]+\.sh)"')
# pr.yml's lint_records step "generated files equal their rendering" calls lint-render.sh so instead (OSSV-612's
# R37): the base's copy where it holds the pin of actions-lock.json, as each copy that compiles review.md does, and
# the head's copy where it holds none, as main's copy before that compile.  A tree's own copy holds the pin, so the
# step runs it as the base's copy of a change into that tree: with_scripts and inline_scripts give the step that
# script's text.
RENDER_CALL = re.compile(
    r"""s=(\.github/scripts/pr/lint-render\.sh) c=head; grep -q '\^actions_sha256=' "base/\$s" && c=base; """
    r'''exec bash --noprofile --norc -eo pipefail "\$c/\$s"''')
# A step of release-check.yml's lps_pin job runs the base's script from workflow_steps/lps-pin/.  SCRIPT_CALL does not
# match it, since its copies in pr-steps.sh and in other tests read pr.yml's calls alone.
LPS_PIN_CALL = re.compile(
    r'exec bash --noprofile --norc -eo pipefail "\$GITHUB_WORKSPACE/base/(workflow_steps/lps-pin/[a-z0-9-]+\.sh)"')
SCRIPT_CALLS = SCRIPT_CALL, RENDER_CALL, LPS_PIN_CALL


def step_script(root, rel):
    """The path of a step's script REL in the tree at ROOT, or None where that tree lacks it.  A test action of this
    repository holds only the scripts that its test file declares, so there one that it lacks stops the test."""
    path = os.path.join(root, rel)
    if os.path.isfile(path):
        return path
    if root == REPO and os.environ.get("OSSV_TEST_ACTION") and not released_action():
        raise FileNotFoundError("%s: a step runs it, so declare its folder in this test file" % rel)
    return None


def with_scripts(doc, root=REPO):
    """DOC, a loaded workflow, with the `run` of each step that is one of SCRIPT_CALLS replaced by its script's text
    (the script under ROOT); a step whose script is not there (step_script) keeps its call."""
    for job in ((doc or {}).get("jobs") or {}).values():
        for step in (job or {}).get("steps") or []:
            run = step.get("run")
            m = next(filter(None, (c.fullmatch(run) for c in SCRIPT_CALLS)), None) if isinstance(run, str) else None
            path = m and step_script(root, m.group(1))
            if path:
                with open(path, encoding="utf-8") as f:
                    step["run"] = f.read()
    return doc


def inline_scripts(text, root=REPO):
    """TEXT, a workflow file's text, with each step's `run:` line that is one of SCRIPT_CALLS written back as the
    `run: |` block of its script's text (the script under ROOT), as the step held it before the move: a test of a
    workflow's whole text reads the text its steps run.  A call whose script is not there (step_script) stays as it
    is."""
    def block(m):
        path = step_script(root, next(filter(None, m.groups()[1:])))
        if path is None:
            return m.group(0)
        with open(path, encoding="utf-8") as f:
            lines = f.read().splitlines(keepends=True)
        return m.group(1) + "run: |\n" + "".join(m.group(1) + "  " + line if line.strip() else line
                                                 for line in lines).removesuffix("\n")
    return re.sub(r"(?m)^( *)run: (?:%s)$" % "|".join(c.pattern for c in SCRIPT_CALLS), block, text)


def unread_reads(doc):
    """The lines of pr.yml's plan job's base step, DOC the loaded workflow, from `# unread-tables reads` to `# end of
    unread-tables reads`, after the step's `set -euo pipefail`: the reads of GitHub's trees API for the unread-tables
    legs, which the step starts in the background and the reach step waits for (docs/checking.md, "unread_tables: the
    reach step's legs").  A test that runs the reach step without the base step runs this before it, in a shell of its
    own, with the reach step's workspace and environment, as GitHub runs the two steps."""
    base = next(s for s in doc["jobs"]["plan"]["steps"] if s.get("id") == "base")
    [block] = re.findall(r"\n *# unread-tables reads\n(.*?\n) *# end of unread-tables reads\n", base["run"], re.S)
    return "set -euo pipefail\n" + block


def sparse_set_words(run, command="sparse-checkout set"):
    """The words after `set` of each line of the script RUN that holds COMMAND, a `git ... sparse-checkout set`, each
    line's as a list: its options and its patterns.  A line that reads its patterns from a here-document (`--stdin
    <<'WORD'`, as pr.yml's plan job writes its base worktree's set) gets the document's lines, up to WORD, in place of
    the `<<WORD` word."""
    out, lines = [], run.splitlines()
    for i, line in enumerate(lines):
        if command not in line:
            continue
        words = shlex.split(line)
        words = words[words.index("set") + 1:]
        for here in [w for w in words if re.fullmatch(r"<<-?\w+", w)]:
            end = here.lstrip("<-")
            body = []
            for later in lines[i + 1:]:
                if later.strip() == end:
                    break
                body.append(later.strip())
            words = [w for w in words if w != here] + [b for b in body if b]
        out.append(words)
    return out


# The script of pr.yml's name scan step (the lint_records job's run of the base's ossv-binscan), whose two lists tests
# read as Python literals: SPARSE, the patterns of the lint checkout without the proof libraries, and CUT_INPUTS, the paths
# under an entry of release_tree.INTERNAL that the step's plan of the cut reads
NAME_SCAN_SCRIPT = os.path.join(REPO, ".github", "scripts", "pr", "lint-binscan.sh")
# The one line of the step's 1-second path, for N paths (its %d), as a regular expression (Dispatch issue OSSV-998:
# decision 5 of its plan, in its architect's wording after the first review)
ONE_SECOND_LINE = (r"the 1-second path: none of the %d path\(s\) this change adds, changes or deletes is carried or "
                   r"read by the release cut's plan, so no cut is made and no file is scanned \(\d+\.\d{3} s since "
                   r"the step started\)")


def name_scan_list(name):
    """The tuple NAME = (...) of NAME_SCAN_SCRIPT, a Python literal at the start of its line; None when the script has
    no such line."""
    with open(NAME_SCAN_SCRIPT, encoding="utf-8") as f:
        m = re.search(r"(?ms)^%s = \((.*?)\)\n" % name, f.read())
    return None if m is None else ast.literal_eval("(" + m.group(1) + ")")


def flagged_files(out):
    """The path of each FLAGGED line of ossv-binscan's output OUT, in its order, without the commit that --git-tree
    labels it with (the name scan step's scan commit, which each run makes anew)."""
    return re.findall(r"(?m)^  FLAGGED [0-9a-f]{12}:(.*)$", out)


def fetches(trace):
    """(git fetch processes, of them those a git process started, a lazy fetch), from the GIT_TRACE2_EVENT file TRACE,
    (0, 0) when there is none: each git process writes one start event, and a git process that starts another writes
    a child_start event.  So git's lazy fetch is in both counts, and a fetch that another program starts (the name scan
    step's own, from Python) is in the first alone."""
    started = lazy = 0
    if os.path.exists(trace):
        with open(trace) as f:
            for line in f:
                event = json.loads(line)
                if "fetch" in event.get("argv", []):
                    started += event["event"] == "start"
                    lazy += event["event"] == "child_start"
    return started, lazy


# Git's automatic maintenance (gc --auto, maintenance run --auto) starts detached after a commit and can still be
# writing into a test repository's .git/objects while the test deletes that repository (seen in CI:
# "Directory not empty: .../tree/.git/objects").  Every git a test starts inherits this process's environment, and
# every test module imports this one, so it is turned off here, after any GIT_CONFIG_* pairs already set.
NO_BACKGROUND_GIT = (("maintenance.auto", "false"), ("gc.auto", "0"))


def add_git_config(env, *pairs):
    """Add (key, value) pairs of git configuration to env, after any GIT_CONFIG_* pairs it holds already."""
    n = int(env.get("GIT_CONFIG_COUNT") or 0)
    for key, value in pairs:
        env["GIT_CONFIG_KEY_%d" % n], env["GIT_CONFIG_VALUE_%d" % n] = key, value
        n += 1
    env["GIT_CONFIG_COUNT"] = str(n)


add_git_config(os.environ, *NO_BACKGROUND_GIT)

# The variables of this process's environment that a test hands on to a script it runs, by name: where the commands
# are, the locale, where temporary files go and the time zone.  Nothing else: a child started from os.environ gets the
# home, the agent settings, the credentials and the review session of whoever runs the tests (XDG_CONFIG_HOME, the
# agent's configuration directory, ANTHROPIC_*, REVIEW_SESSION and the rest), so it reads, and can write, that person's
# files, and passes or fails by what is in them.
CHILD_VARIABLES = ("PATH", "LANG", "LANGUAGE", "LC_ALL", "LC_COLLATE", "LC_CTYPE", "LC_MESSAGES", "LC_NUMERIC",
                   "LC_TIME", "TMPDIR", "TZ")
# A home that is not there, for a child that reads none.
NO_HOME = "/nonexistent/oft-test-home"


def child_environment(home, **variables):
    """The environment of a script a test runs: CHILD_VARIABLES of this process's environment, HOME at home (a
    directory the test owns, or NO_HOME), the review agent's managed settings in a folder under <home> (the folder
    facts-review-served reads in place of the machine's managed settings), git's background maintenance off, as for
    every git a test starts, and `variables` over these."""
    env = {name: os.environ[name] for name in CHILD_VARIABLES if name in os.environ}
    env.update(HOME=home, REVIEW_MANAGED_SETTINGS=os.path.join(home, "etc-claude-code"))
    add_git_config(env, *NO_BACKGROUND_GIT)
    env.update(variables)
    return env


class Tree:
    """A rendered copy of the fixture in a temporary directory."""

    def __init__(self, render=True):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-test-")
        self.root = os.path.join(self._tmp.name, "tree")
        shutil.copytree(FIXTURE, self.root)
        if render:
            assert self.generate() == 0, "the fixture does not render"

    def close(self):
        self._tmp.cleanup()

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.close()

    def path(self, *p):
        return os.path.join(self.root, *p)

    def write(self, rel, text, mode="w"):
        p = self.path(rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, mode) as f:
            f.write(text)

    def read(self, rel):
        with open(self.path(rel), encoding="utf-8") as f:
            return f.read()

    def files(self):
        """The repository-relative path of every file under the tree, sorted; _build/ and .git/ left out."""
        found = []
        for dp, dns, fns in os.walk(self.root):
            dns[:] = [d for d in dns if d not in ("_build", ".git")]
            rel_dir = os.path.relpath(dp, self.root).replace(os.sep, "/")
            found += [f if rel_dir == "." else "%s/%s" % (rel_dir, f) for f in fns]
        return sorted(found)

    def yaml(self, rel):
        return yamlio.load_file(self.path(rel))

    def put_yaml(self, rel, data):
        self.write(rel, yamlio.dump(data))

    def generate(self, check=False):
        buf = io.StringIO()
        rc = generate.run(self.root, check=check, out=buf)
        self.last_output = buf.getvalue()
        return rc

    def lint(self, **kw):
        """lint.run over this tree; with release=True, the public repositories it reads are those of Public unless
        the caller gives its own, so no test reads the network."""
        if kw.get("release"):
            kw.setdefault("public", Public())
        return lint.run(self.root, **kw)


class TreeCopy(Tree):
    """A tree as Tree gives one, in a temporary directory of its own, but a copy of the tree at root (shutil.copytree,
    a symbolic link copied as a link), its git repository with it, rather than of the fixture, and not rendered again.
    A test class makes a tree once and hands each test a copy: what a test writes in its copy, or beside it (`..`),
    reaches no other test, and the tree at root serves the next test as it was made."""

    def __init__(self, root):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-test-")
        self.root = os.path.join(self._tmp.name, "tree")
        shutil.copytree(root, self.root, symlinks=True)


def drop_hook_samples(*git_dirs):
    """Remove the hooks/*.sample of each of git_dirs (a repository's .git, or a bare repository), which git copies in
    from its template when it makes a repository and never runs: each copy of a repository made once for a test class
    then writes 14 files fewer, and gVisor makes each file a copy writes dear."""
    for git_dir in git_dirs:
        for sample in glob.glob(os.path.join(git_dir, "hooks", "*.sample")):
            os.remove(sample)


def ready_for_copies(t, pack=True):
    """Make t, a tree with its git repository that a test class keeps and copies for each test (TreeCopy), cheaper to
    copy: with pack, its objects in one pack, in place of a loose file for each blob and tree; and no hook samples
    (drop_hook_samples).  A caller that removes a loose object of the tree from a copy asks for no pack."""
    if pack:
        git(t.root, "repack", "-a", "-d", "-q")
    drop_hook_samples(t.path(".git"))


def bytecode_env(cache, env=os.environ, **more):
    """The environment of a Python child that keeps the bytecode of what it imports in cache, a test class's bytecode
    cache outside the checkout (PYTHONPYCACHEPREFIX), where the class's later children read it: env without
    PYTHONDONTWRITEBYTECODE, with more over it.  CI sets PYTHONDONTWRITEBYTECODE for every process, and children that
    all keep it each compile what they import afresh; a child that wrote its bytecode beside tools/oft would leave
    tools/oft/__pycache__, which the repository's own lint refuses."""
    out = {k: v for k, v in env.items() if k != "PYTHONDONTWRITEBYTECODE"}
    out.update(more)
    out["PYTHONPYCACHEPREFIX"] = cache
    return out


def bytecode_alias(cache, path, shared):
    """Make the folder of cache, a bytecode cache (PYTHONPYCACHEPREFIX), that holds the bytecode of the sources under
    path, an absolute path, a link to shared, another folder of cache.  Python keys a module's bytecode there by the
    path it imports the module from, and not by the file that path leads to: a tools/ that a child reaches through a
    link, or in a checkout of its own, has a folder of its own in the cache, and the link makes the children of every
    test read and write the one copy in shared."""
    alias = os.path.join(cache, path.lstrip(os.sep))
    os.makedirs(os.path.dirname(alias), exist_ok=True)
    os.symlink(shared, alias)


# what the fixture's toolchain/checker.Dockerfile pins as the model's files (LPS_TREE_SHA256)
FIXTURE_LPS_TREE = "7a" * 32

# The record of the fork build of images.yml run 52240860473 (its artifact checker-fork-scan-1), byte for byte: the run
# that pushed the fork checker of release.yaml's model (sha256:7033a756...).
FORK_BUILD = os.path.join(HERE, "fixtures", "fork-build.json")
# stand-ins of the two tree digests, in the form `theorem check` reads: 64 lower-case hex digits, `/`, the size
CHECKER_TREE = "5e" * 32 + "/3221225472"
RUNNER_TREE = "6f" * 32 + "/1073741824"
# toolchain/checker.Dockerfile's default OPAM_PACKAGES at the commit of that run, which is also the list from which
# images.yml built the stock checker 063f9326 (whose `opam list` and labels are fixtures; each labels fixture's
# org.opencontainers.image.revision is a stand-in, since verify refuses an internal commit id in a released file),
# and which its rule turns into the list of
# the record FORK_BUILD (rocq-runtime and rocq-core at the fork's version, and coq-core added at it right after
# rocq-core)
STOCK_OPAM_PACKAGES = ("conf-g++.1.0 dune.3.23.0 rocq-runtime.9.2.0 rocq-core.9.2.0 rocq-stdlib.9.2.0 rocq-stdpp.1.13.0 "
                       "rocq-stdpp-bitvector.1.13.0 coq-flocq.4.2.2 rocq-read-file.0.0.2")


def fork_build():
    """The record of FORK_BUILD, as data: a copy of its own at each call."""
    with open(FORK_BUILD, encoding="utf-8") as f:
        return json.load(f)


def with_record(text, record):
    """text, a release.yaml's text, with record, the record of a fork build of the checker, as its
    images.checker_build, in the block form release.yaml is written in.  Text, not data: no schema of release.yaml
    reads it here, as none does in the workflows that read it."""
    block = textwrap.indent(yamlio.dump({"checker_build": record}), "  ")
    return text.replace("images:\n", "images:\n" + block, 1)


def assert_rocq_bound(test, t, low, high):
    """The assert of test (a TestCase) that the render of t bounds rocq-core by >= low and < high in dune-project, the
    one file that bounds it: the release ships no opam files (OSSV-798)."""
    test.assertIn("(rocq-core (and (>= %s) (< %s)))" % (low, high), t.read("dune-project"))


# The line that each Rocq wrapper of an OSS Verify issue pod holds in its first 4 KiB: the pod refuses that program's
# compiles.  The line is written in two parts: the release's name scan reads OSSV
# and two more words joined by hyphens as the name of a machine.
ROCQ_REFUSAL_MARKER = b"# OSSV" b"-ROCQ-REFUSE: this Rocq program is refused in an OSS Verify issue pod"


def rocq_refused(program):
    """Why this pod refuses program, or None: None for a program that PATH does not find, and for one whose file
    does not hold ROCQ_REFUSAL_MARKER in its first 4 KiB."""
    found = shutil.which(program)
    if found is None:
        return None
    path = os.path.realpath(found)
    try:
        with open(path, "rb") as f:
            head = f.read(4096)
    except OSError:     # a wrapper is a script that its shell reads, so a file this process cannot read is no wrapper
        return None
    if ROCQ_REFUSAL_MARKER not in head:
        return None
    return ("%s is refused in this OSS Verify issue pod (%s is the pod's refusal wrapper): check a Rocq file with "
            "`build-remote check`, which compiles it off the pod" % (program, path))


class Public:
    """Stands in for the public repositories `oft lint --release` reads (model.Public).  refs, the branches and tags
    that hold a commit, and cut, the hash of the model's cut at a commit, are each one answer for every commit or a
    map by commit ({commit: refs}, {commit: hash}): a commit a map lacks is on no branch or tag, and its cut cannot be
    read.  model.yaml requires the hash required of release.yaml's model, on the line whose cut is line
    (required_tree); a project's own model takes the one of lines, model.yaml's lines in their form, whose commit is
    its commit, and else model.yaml's `other` (required_cut, which reads no history)."""

    def __init__(self, refs=("heads/main",), cut=FIXTURE_LPS_TREE, required=FIXTURE_LPS_TREE,
                 line="toolchain/lps-core.paths", lines=()):
        self.refs = dict(refs) if isinstance(refs, dict) else list(refs)
        self.cut, self.required, self.line, self.lines = cut, required, line, list(lines)
        self.read = []   # (method, url, commit, pathspecs or None) of every read, in order

    def containing(self, url, commit):
        self.read.append(("containing", url, commit, None))
        return list(self.refs.get(commit, ()) if isinstance(self.refs, dict) else self.refs)

    def cut_sha256(self, url, commit, pathspecs):
        self.read.append(("cut_sha256", url, commit, tuple(pathspecs) if pathspecs else None))
        if not isinstance(self.cut, dict):
            return self.cut
        if commit not in self.cut:
            raise model.ModelError("git archive: fatal: not a valid object name %s" % commit)
        return self.cut[commit]

    def required_tree(self, url, commit):
        self.read.append(("required_tree", url, commit, None))
        return self.required, self.line

    def required_cut(self, url, commit, root, read=None):
        self.read.append(("required_cut", url, commit, None))
        line = next((l for l in self.lines if l["commit"] == commit), None)
        held = line or model.load()["other"]
        return line, model.cut_pathspecs(held, root, read), held["sha256"]

    def close(self):
        pass


def rules_of(findings):
    return sorted({f.rule for f in findings})


def recipe_file(n):
    """The file name of recipe number n.  The fixtures build every numbered recipe's file name with this at run time:
    the tests ship in the public cut, whose disclosure search refuses a kept file that names a held project's own
    recipe, so no shipped file may name a recipe file that a real private project could pin (test_release_tree's
    test_no_shipped_file_names_a_recipe_file_a_private_project_could_pin).  release.yaml's first recipe,
    recipe.tar.zst, is the one name written out: no private project may take it while release.yaml lists it."""
    return "recipe-%d.tar.zst" % n


# the fixture's one recipe (release.yaml recipes), and the recipe of a later release
FIXTURE_RECIPE = {"release": "v2026.11.0", "file": "recipe.tar.zst", "bytes": 2000000, "sha256": "5d" * 32}
NEXT_RECIPE = {"release": "v2026.12.0-src", "file": recipe_file(2), "bytes": 3000000, "sha256": "6e" * 32}
# two recipes of their own that `release: private` projects pin (draft assets that release.yaml does not list), in a
# tag no other fact names
OWN_RECIPE = {"release": "v2026.11.7-src", "file": recipe_file(90), "bytes": 4000000, "sha256": "7a" * 32}
OTHER_OWN_RECIPE = {"release": "v2026.11.7-src", "file": recipe_file(91), "bytes": 4100000, "sha256": "7c" * 32}


def build_record(recipe=FIXTURE_RECIPE, proofs=None, archives=None):
    """The text of a build record (PROVENANCE.yaml) that cites `recipe` and, with proofs, says where the proofs came
    from (proofs.origin and proofs.written_here), and with archives (archive_pins), names the project's archives: the
    parts of it oft reads.  Every lint compares the archives with project.yaml's pins (lint.check_records_every_lint),
    so a record with no archives gets a records finding on every lint.  With recipe None it cites none, as a record
    of a port-built project does (the fixture's zlib is port-built: recipe_built_zlib)."""
    doc = {"schema": "oss-verify-proofs build record v1"}
    if recipe is not None:
        doc["recipe"] = {"asset": dict(recipe)}
    if proofs is not None:
        doc["proofs"] = dict(proofs)
    doc.update(archives or {})
    return yamlio.dump(doc)


def archive_pins(root, project):
    """{"binary_asset", "source_asset"} of a build record of project, as the project.yaml of the tree at root pins its
    archives (assets.bin, assets.src and assets.src_manifest): each by file, bytes and SHA-256, and with no release,
    since project.yaml names it (Contract C1)."""
    assets = yamlio.load_file(os.path.join(root, "projects", project, "project.yaml")).get("assets") or {}
    return {"binary_asset": {k: assets["bin"][k] for k in lint.PIN},
            "source_asset": {k: {f: assets[k][f] for f in lint.PIN} for k in ("src", "src_manifest") if k in assets}}


def own_recipe(t, project, recipe, record=None):
    """Make project `release: private`, its binary archive built with `recipe`, a recipe of its own; with record, the
    path of a build record of the project, write that record citing it, with the project's archives."""
    if project == "zlib" and "oss_verify" in t.yaml("projects/zlib/project.yaml")["build"]:
        recipe_built_zlib(t)     # the fixture's zlib is port-built; a recipe of its own needs a recipe-built zlib
    rel = "projects/%s/project.yaml" % project
    p = t.yaml(rel)
    p["release"] = "private"
    p["assets"]["bin"]["recipe"] = dict(recipe)
    t.put_yaml(rel, p)
    if record is not None:
        t.write(record, build_record(recipe, archives=archive_pins(t.root, project)))


# The shared fixture of every reader's case of a harness at its own model (OSSV-775 plan, "The inventory test"), laid
# over the fixture tree, whose units stand in for its names: zlib for the public project pub, whose project.yaml names
# model A (commit A_COMMIT, checker A_CHECKER); zlib/checksum_fuzzer for pub/own, whose harness.yaml names model B
# (B_COMMIT, B_CHECKER); zlib/api-driver for pub/sib, which names none and so is at A; and json/fuzzer-parse_bjdata
# for dflt, whose project names none, at release.yaml's.  test_unitmodel's trees, which need no other fact, use the
# names themselves.
PUB, OWN, SIB, DFLT = "zlib", "zlib/checksum_fuzzer", "zlib/api-driver", "json/fuzzer-parse_bjdata"
PUB_YAML, OWN_YAML, SIB_YAML = ("projects/zlib/project.yaml", "projects/zlib/checksum_fuzzer/harness.yaml",
                                "projects/zlib/api-driver/harness.yaml")
A_COMMIT = "c0dd863a0f8f307beca7f2ee5cb4d7686a875779"
A_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "5" * 64
B_COMMIT = "b0" * 20
B_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "6" * 64


def model_semantics(t, commit, **semantics):
    """release.yaml's semantics block in t at commit, with semantics' fields over it: a model's block in release.yaml's
    form."""
    return {**t.yaml("release.yaml")["semantics"], "commit": commit, **semantics}


def name_project_model(t, project=PUB, commit=A_COMMIT, checker=A_CHECKER, **semantics):
    """Make project in t name its own model in its project.yaml, as any project may (OSSV-775): no `release: private`,
    and the blocks model_semantics(t, commit, **semantics) and images: {checker: checker}."""
    rel = "projects/%s/project.yaml" % project
    t.put_yaml(rel, dict(t.yaml(rel), semantics=model_semantics(t, commit, **semantics), images={"checker": checker}))


def name_harness_model(t, unit=OWN, commit=B_COMMIT, checker=B_CHECKER, blocks=("semantics", "images"), **semantics):
    """Make unit's harness.yaml in t name its own model in the form docs/checking.md gives it: its two blocks, block
    mappings, semantics first, as the file's last entries, with a blank line and a comment line directly above them;
    semantics is model_semantics(t, commit, **semantics) and images.checker is checker.  Only the blocks named are
    written, so one alone can be.  The blocks the file named before go (unitmodel.strip_model), and every other byte
    stays but the file's line breaks at its end, which become one (the .rstrip("\\n") below), so strip_model of the new
    text is the text the file had with no blocks, ended by one line break, when that text ends in no comment line
    (strip_model takes the comment lines directly above the blocks with them).  Its path."""
    rel = "projects/%s/harness.yaml" % unit
    named = {"semantics": model_semantics(t, commit, **semantics), "images": {"checker": checker}}
    text = yaml.safe_dump({k: v for k, v in named.items() if k in blocks}, sort_keys=False, default_flow_style=False)
    t.write(rel, unitmodel.strip_model(t.read(rel), rel).rstrip("\n")
            + "\n\n# this harness's own model and checker, over its project's (OSSV-775)\n" + text)
    return rel


def pub_fixture(t):
    """Lay the shared fixture over t: PUB names model A in its project.yaml, OWN model B in its harness.yaml, and SIB
    and DFLT none."""
    name_project_model(t)
    name_harness_model(t)


def _next_release(t):
    r = t.yaml("release.yaml")
    r["release"] = "2026.12.0"
    r["recipes"].append(dict(NEXT_RECIPE))
    t.put_yaml("release.yaml", r)


def _rebuilt(t, project, src=False):
    """Give a project a binary archive in v2026.12.0 built with NEXT_RECIPE, and with src new source assets in
    v2026.12.0-src."""
    p = t.yaml("projects/%s/project.yaml" % project)
    p["assets"]["bin"] = dict(p["assets"]["bin"], release="v2026.12.0", sha256="9c" * 32, recipe=dict(NEXT_RECIPE))
    if src:
        p["assets"]["src"] = {"release": "v2026.12.0-src", "file": project + "-src.tar.zst", "bytes": 5000,
                              "sha256": "7f" * 32}
        p["assets"]["src_manifest"] = {"release": "v2026.12.0-src", "file": project + "-src.MANIFEST.tsv",
                                       "bytes": 300, "sha256": "8a" * 32}
    t.put_yaml("projects/%s/project.yaml" % project, p)


def later_release(t):
    """The fixture one release on, without copying: json is rebuilt with v2026.12.0-src's recipe and gains source
    assets there, while zlib's archive, source assets and recipe stay in v2026.11.0; each harness with a build record
    cites its project's archive recipe and names its project's archives. zlib is recipe-built here
    (recipe_built_zlib)."""
    recipe_built_zlib(t)
    _next_release(t)
    _rebuilt(t, "json", src=True)
    t.write("proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml",
            build_record(archives=archive_pins(t.root, "zlib")))
    t.write("proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml",
            build_record(NEXT_RECIPE, archives=archive_pins(t.root, "json")))
    assert t.generate() == 0, t.last_output


def recipe_only_rebuild(t, record=True):
    """The fixture one release on, after zlib is rebuilt with a new recipe and no new source: its archive (and its
    build record, with record) cites the recipe of v2026.12.0-src, and its source asset and MANIFEST stay in
    v2026.11.0. zlib is recipe-built here (recipe_built_zlib)."""
    recipe_built_zlib(t)
    _next_release(t)
    _rebuilt(t, "zlib")
    if record:
        t.write("proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml",
                build_record(NEXT_RECIPE, archives=archive_pins(t.root, "zlib")))
    assert t.generate() == 0, t.last_output


def older_shape(t):
    """The fixture in the shape before recipes, as a published tree still has it: release.yaml's one `recipe`, and
    no recipe on any binary archive. zlib is recipe-built here (recipe_built_zlib), as every project was then."""
    recipe_built_zlib(t)
    r = t.yaml("release.yaml")
    r["recipe"] = r.pop("recipes")[0]
    t.put_yaml("release.yaml", r)
    for name in ("zlib", "json"):
        p = t.yaml("projects/%s/project.yaml" % name)
        del p["assets"]["bin"]["recipe"]
        t.put_yaml("projects/%s/project.yaml" % name, p)


# The names a renamed release gives its theories and its opam packages (OSSV-162)
NEW_NAMESPACE, NEW_OPAM_STEM = "OSSVerify", "oss-verify"


def rename_namespace(t, namespace=NEW_NAMESPACE, opam_stem=NEW_OPAM_STEM):
    """The fixture's facts under other names, as `oft rename-namespace` leaves them before it renders: release.yaml
    names them (`namespace`, `opam_stem`), and each harness.yaml states its theory in the new namespace."""
    old = t.yaml("release.yaml").get("namespace", "OssFuzzTheorems")
    edit(t, "release.yaml", lambda r: r.update(namespace=namespace, opam_stem=opam_stem))
    for rel in sorted(glob.glob(t.path("projects", "*", "*", "harness.yaml"))):
        edit(t, os.path.relpath(rel, t.root), lambda y: y.update(rocq=namespace + y["rocq"][len(old):]))


def add_findings(t):
    """Lay fixtures/findings over a fixture copy as its findings/: one patched finding of zlib/checksum_fuzzer,
    findings/zlib/checksum_fuzzer/stand-in-abort, whose input makes both ASan builds abort, so it shows asan_agrees and
    asan_ubsan_agrees false, and the unpatched binaries it runs on."""
    shutil.copytree(FINDINGS, t.path("findings"))


UNPATCHED = "findings/zlib/unpatched.yaml"


def align_unpatched_pins(t, project="zlib"):
    """Set each pin of findings/zlib/unpatched.yaml (the binaries zlib's findings run on) to the build that PROJECT's
    harness.yaml of that fuzz target publishes: an enrolled project with an open finding then publishes no patched
    build, so the statement hold applies (facts.hold)."""
    u = t.yaml(UNPATCHED)
    for harness, pins in u["harnesses"].items():
        for b, rec in t.yaml("projects/%s/%s/harness.yaml" % (project, harness))["builds"].items():
            pins[b].update(bytes=rec["bytes"], sha256=rec["sha256"])
    t.put_yaml(UNPATCHED, u)


def recount(t):
    """Write release.yaml's counts and oss_fuzz.projects as t now has them (rules.counts)."""
    loaded = facts.load(t.root)
    r = t.yaml("release.yaml")
    r["counts"] = rules.counts(loaded)
    r["oss_fuzz"]["projects"] = loaded.oss_fuzz_project_count()
    t.put_yaml("release.yaml", r)


@contextlib.contextmanager
def tree(render=True):
    t = Tree(render)
    try:
        yield t
    finally:
        t.close()


@contextlib.contextmanager
def silent_git_origin():
    """The git:// URL of an origin that takes each connection and never answers.  Its listener is never accept()ed,
    so the kernel completes each connection's handshake from the listener's backlog and nothing ever answers: a git
    fetch from it waits for ever."""
    with socket.create_server(("127.0.0.1", 0)) as server:
        yield "git://127.0.0.1:%d/proofs.git" % server.getsockname()[1]


def edit(t, rel, change):
    """Apply change to the YAML at rel in t."""
    y = t.yaml(rel)
    change(y)
    t.put_yaml(rel, y)


def errors(t, record=False):
    """Every tree error: the loader's and the rules'."""
    loaded = facts.load(t.root, record=record)
    rules.check(loaded)
    return loaded.errors


def program_binary(name):
    """The bytes of the toy's ELF file name (toy.stripped, toy.unstripped), from its hex text in PROGRAM
    (fixtures/program/README.md)."""
    with open(os.path.join(PROGRAM, name + ".hex.txt"), encoding="ascii") as f:
        return bytes.fromhex(f.read().replace("\n", ""))


def _program_records(t):
    """The toy's project (project.yaml, NOTICE) and unit (harness.yaml, symbols/plain.tsv), as PROGRAM holds them."""
    for src, rel in (("project.yaml", PROGRAM_PROJECT), ("NOTICE", "projects/toy/NOTICE"),
                     ("harness.yaml", PROGRAM_HARNESS), ("symbols/plain.tsv", PROGRAM_FACT)):
        os.makedirs(os.path.dirname(t.path(rel)), exist_ok=True)
        shutil.copyfile(os.path.join(PROGRAM, src), t.path(rel))


def _program_binaries(t):
    """Each build's binary where `oft fetch` puts it, projects/toy/bin/prog/<its file> (claims.elf_path): the toy's
    stripped file, whose sha256 the plain build pins."""
    for rec in t.yaml(PROGRAM_HARNESS)["builds"].values():
        t.write("projects/toy/bin/prog/" + rec["file"], program_binary("toy.stripped"), "wb")


def program_lib(t):
    """The toy's proof library in t, lib/ of its proofs folder in the layout t's tree is in (layout.of_tree)."""
    return layout.proof_lib_dir("toy", "prog", layout.of_tree(t.root))


def put_program_fact(t, change):
    """Rewrite the toy's symbol fact in t (PROGRAM_FACT) with change ([Sym] -> [Sym]) made to its rows, sorted as the
    fixture's are, by address and then name."""
    pin, rows = symbols.load(t.path(PROGRAM_FACT))
    symbols.write(t.path(PROGRAM_FACT), sorted(change(rows), key=lambda r: (r.address, r.name)), pin)


# the toy's proof library as PROGRAM holds it: one lemma closed by Qed, and the list of top lemmas that names it
PROGRAM_LIBRARY = ("Closed.v", "top-lemmas.txt")
PROGRAM_LEMMA = "Closed.oss980_closed"


def _program_library(t):
    """The toy's proof library (PROGRAM_LIBRARY, from PROGRAM's proofs/lib/) at program_lib(t)."""
    for name in PROGRAM_LIBRARY:
        with open(os.path.join(PROGRAM, "proofs", "lib", name), encoding="utf-8") as f:
            t.write(program_lib(t) + "/" + name, f.read())


# the stand-in of the model gateway's formal model, as PROGRAM holds it under dev/gateway-model/theories/, which the
# toy's dependency file (PROGRAM's proofs/lib/dependencies.yaml) names (tools/oft/dependencies.py)
PROGRAM_MODEL = "dev/gateway-model/theories"
PROGRAM_MODEL_FILES = ("Trace.v", "TraceProps.v", "Extract.v")
# the toy's shape files, as PROGRAM holds them under shape/: the stand-ins of an until-stopped statement's shape
PROGRAM_SHAPE = PROGRAM_DIR + "/shape"
PROGRAM_SHAPE_FILES = ("Events.v", "Shape.v", "TrustBase.v")


def program_model_files(t):
    """The stand-in of the model at PROGRAM_MODEL (PROGRAM_MODEL_FILES), as PROGRAM holds it, and nothing that names
    it."""
    for name in PROGRAM_MODEL_FILES:
        with open(os.path.join(PROGRAM, PROGRAM_MODEL, name), encoding="utf-8") as f:
            t.write(PROGRAM_MODEL + "/" + name, f.read())


def _program_model(t):
    """The toy's dependency file in its proof library (program_lib(t)), the stand-in model it names at PROGRAM_MODEL
    (program_model_files) and the toy's shape files at PROGRAM_SHAPE, as PROGRAM holds them."""
    with open(os.path.join(PROGRAM, "proofs", "lib", "dependencies.yaml"), encoding="utf-8") as f:
        t.write(program_lib(t) + "/dependencies.yaml", f.read())
    program_model_files(t)
    for name in PROGRAM_SHAPE_FILES:
        with open(os.path.join(PROGRAM, "shape", name), encoding="utf-8") as f:
            t.write(PROGRAM_SHAPE + "/" + name, f.read())


# the halting statement of the variant full (names.statement_name gives its name)
PROGRAM_HALTS = {"kind": "halts", "builds": ["plain"], "reading": "may-fail", "exits": "any", "status": "open"}
# its two until-stopped statements, in its harness.yaml's order: one with no assumes and no also, and the one whose
# Definition section 3(d) of OSSV-976's kind doc renders at version 7
PROGRAM_UNTIL_STOPPED = {
    "plain_until_stopped_toy": {"kind": "until-stopped", "builds": ["plain"], "reading": "may-fail",
                                "property": "GatewayModel.TraceProps.P_toy", "status": "open"},
    "plain_until_stopped_deadline": {"kind": "until-stopped", "builds": ["plain"], "reading": "may-fail",
                                     "property": "GatewayModel.TraceProps.P_deadline",
                                     "assumes": ["openssl_contract", "clock_advances"],
                                     "also": ["no_crash", "own_objects", "within_budget", "closes_each_connection"],
                                     "status": "open"},
}


def _program_statements(t):
    edit(t, PROGRAM_HARNESS, lambda y: y.update(statements=copy.deepcopy(
        dict({"plain_halts_may_fail": PROGRAM_HALTS}, **PROGRAM_UNTIL_STOPPED))))


def program_tree(t, variant="bare"):
    """Lay the toy whole-program unit into the tree t as PROGRAM_UNIT, in one of PROGRAM_VARIANTS: its records, its
    binary, and for the variant the pieces it adds; then write release.yaml's counts and render, so that lint gives
    the variant no finding."""
    if variant not in PROGRAM_VARIANTS:
        raise ValueError("%r is no variant of the toy: %s" % (variant, ", ".join(PROGRAM_VARIANTS)))
    _program_records(t)
    _program_binaries(t)
    if variant in ("lemmas", "shapes", "full"):
        _program_library(t)
    if variant in ("shapes", "full"):
        _program_model(t)
    if variant == "full":
        _program_statements(t)
    recount(t)
    assert t.generate() == 0, t.last_output


def entry_patch(t, project, entry_id, name, text, summary="A stand-in patch for these tests.", upstream="not-a-defect",
                url=None):
    """Give project a patches entry, the last of its entries, named entry_id, whose file <name> in the project's
    patches folder (patches/<project>/, or projects/<project>/patches/ in a tree in the per-project layout) holds
    text."""
    rel = "%s/%s" % (layout.patches_dir(project, layout.of_tree(t.root)), name)
    t.write(rel, text, "wb")
    entry = {"id": entry_id, "summary": summary, "file": name, "upstream": upstream}
    if url is not None:
        entry["url"] = url
    edit(t, "projects/%s/project.yaml" % project, lambda y: y.setdefault("patches", []).append(entry))


def public_patch(t, port_record=True):
    """Make the fixture finding public, reported at a stand-in URL, and give zlib the patches entry that ships its
    patch, as a release does. The fixture's zlib is port-built, so its fuzz target's build record also carries the
    port's copy of its project directory with the patch in its series, which shows that the published build carries
    it (rules._port_records); port_record=False leaves that copy out."""
    finding = t.yaml(FINDING + "/finding.yaml")
    finding.update(state="public", upstream="https://bugs.example.org/stand-in-abort")
    t.put_yaml(FINDING + "/finding.yaml", finding)
    with open(t.path(FINDING, finding["patch"]), "rb") as f:
        data = f.read()
    entry_patch(t, "zlib", "stand-in-abort", finding["patch"], data, summary=finding["summary"],
                upstream="reported", url=finding["upstream"])
    port = (t.yaml("projects/zlib/project.yaml").get("build") or {}).get("oss_verify")
    if port and port_record:
        unit = KEY.rsplit("/", 1)[0]
        p, h = unit.split("/")
        base = os.path.join(layout.provenance_dir(p, h, facts.load(t.root).unit_layout(unit)), "port", port["path"])
        t.write(os.path.join(base, finding["patch"]), data, mode="wb")
        t.write(os.path.join(base, "series"), finding["patch"] + "\n")


def port_built(t, project):
    """Say in project's project.yaml that the OSS Verify port built it, with the source assets (its own, when it has
    them) and the port archive a port build attaches."""
    def change(y):
        y["build"]["oss_verify"] = {"repository": "theorem-labs/oss-verify", "commit": "d" * 40,
                                    "path": "projects/" + project}
        assets = y["assets"]
        assets["bin"].pop("recipe", None)   # the port built the archive, and no recipe did
        assets.setdefault("src", {"release": "v2026.11.0", "file": project + "-src.tar.zst", "bytes": 1000,
                                  "sha256": "3" * 64})
        assets.setdefault("src_manifest", {"release": "v2026.11.0", "file": project + "-src.MANIFEST.tsv",
                                           "bytes": 1000, "sha256": "4" * 64})
        assets["port"] = {"release": "v2026.11.0", "file": project + "-port.tar.zst", "bytes": 1000,
                          "sha256": "9" * 64}
    edit(t, "projects/%s/project.yaml" % project, change)


def _recipe_built_text(text):
    """The fixture's zlib project.yaml text made recipe-built line by line, in its own style (one flow mapping per
    harness and per asset): the API driver's line becomes the held placeholder's, the withheld, port and oss_verify
    lines go, and the recipe's line follows the binary archive's sha256.  None when a line it changes is not there
    once."""
    held = "- {name: api-driver, status: not-included, reason: held, origin: this-repository}\n"
    recipe = "    recipe: {%s}\n" % ", ".join("%s: %s" % kv for kv in FIXTURE_RECIPE.items())
    out, seen = [], {"api": 0, "withheld": 0, "port": 0, "oss_verify": 0, "bin_sha": 0}
    in_bin = False
    for line in text.splitlines(True):
        if line == "- {name: api-driver, status: included, origin: oss-verify}\n":
            seen["api"] += 1
            out.append(held)
            continue
        if line == "withheld: {unpublished: true}\n":
            seen["withheld"] += 1
            continue
        if re.match(r"  port: \{.*\}\n\Z", line):
            seen["port"] += 1
            continue
        if re.match(r"  oss_verify: \{.*\}\n\Z", line):
            seen["oss_verify"] += 1
            continue
        out.append(line)
        if line == "  bin:\n":
            in_bin = True
        elif in_bin and line.startswith("    sha256: "):
            seen["bin_sha"] += 1
            out.append(recipe)
            in_bin = False
        elif in_bin and not line.startswith("    "):
            in_bin = False
    return "".join(out) if all(n == 1 for n in seen.values()) else None


def recipe_built_zlib(t, regenerate=False):
    """The fixture's zlib as a recipe-built project, the shape the tests of recipes read: its binary archive built with
    release.yaml's recipe (FIXTURE_RECIPE), and no build.oss_verify and no port archive. The fixture's zlib is
    port-built, as zlib is on main, because its API driver is the DSL fuzz target that OSS Verify builds (origin
    oss-verify needs build.oss_verify). A recipe-built project has no such driver, so the API driver becomes the held
    placeholder that a project keeps until OSS Verify builds one (origin this-repository, no directory), and
    release.yaml counts it no more. A zlib already recipe-built is left as it is; with regenerate, the pages are
    rendered again. t is a tree in either layout with path, read, write, yaml and put_yaml (a Tree, or
    tools/publish's Checkout). project.yaml keeps the fixture's own line style where its lines are the fixture's
    (_recipe_built_text), so a test that edits its text finds the lines it looks for."""
    rel = "projects/zlib/project.yaml"
    y = t.yaml(rel)
    if "oss_verify" not in y["build"]:
        return
    del y["build"]["oss_verify"]
    del y["assets"]["port"]
    y["assets"]["bin"]["recipe"] = dict(FIXTURE_RECIPE)
    y["harnesses"] = [e if e["name"] != "api-driver" else
                      {"name": "api-driver", "status": "not-included", "reason": "held", "origin": "this-repository"}
                      for e in y["harnesses"]]
    y.pop("withheld", None)     # the fixture's only withheld statement is the API driver's
    text = _recipe_built_text(t.read(rel))
    if text is not None and yamlio.load(text) == y:
        t.write(rel, text)
    else:
        t.put_yaml(rel, y)
    for rel in (layout.unpatched_path("zlib", lay) for lay in layout.LAYOUTS):    # in either layout
        if os.path.exists(t.path(rel)):
            edit(t, rel, lambda u: u["harnesses"].pop("api-driver", None))
    n_builds = len(t.yaml("projects/zlib/api-driver/harness.yaml")["builds"])
    shutil.rmtree(t.path("projects/zlib/api-driver"))
    r = t.yaml("release.yaml")
    r["counts"]["harnesses"] -= 1
    r["counts"]["binaries"] -= n_builds
    t.put_yaml("release.yaml", r)
    if regenerate:
        assert t.generate() == 0, t.last_output


def alias_patch(t, text, project="json"):
    """Give project a patches entry, the last of its entries, under an id no finding has, whose file holds text: a
    release that ships a patch under another name."""
    entry_patch(t, project, "alias", "alias.patch", text, summary="A patch with an unrelated public identifier.")


# who commits in a test repository, set in the repository's own configuration so that the tools' own git commands, in
# it and in every worktree of it, commit the same way; no commit is signed
TEST_GIT_CONFIG = (("user.name", "oft-tests"), ("user.email", "oft-tests" + "@" + "example.invalid"),
                   ("commit.gpgsign", "false"))


def git(root, *args, input=None):
    """`git -C root ARGS` with no global or system configuration; its output, stripped.  A failure fails the test."""
    r = subprocess.run(["git", "-C", root, *args], input=input, capture_output=True, text=True,
                       env=dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1"))
    if r.returncode != 0:
        raise AssertionError("git %s: %s" % (" ".join(args), r.stderr))
    return r.stdout.strip()


def git_commit(root, message="x"):
    """Commit every change under root; the new commit."""
    git(root, "add", "-A")
    git(root, "commit", "-q", "--allow-empty", "-m", message)
    return git(root, "rev-parse", "HEAD")


def git_repo(root):
    """Make root a git repository on branch main with its files in one commit (TEST_GIT_CONFIG in its configuration);
    that commit."""
    git(root, "init", "-q", "-b", "main")
    for key, value in TEST_GIT_CONFIG:
        git(root, "config", key, value)
    return git_commit(root, "the first commit")


# The mixed-model fixture of OSSV-798 (its plan, L1 and the contract case of t2): the fixture tree with three more
# projects, each built by the OSS Verify port, each of whose fuzz targets has one statement, MIXED_STATEMENT, with a
# proof that approvals.yaml lists.  MIXED_PROJECT names model M in its project.yaml, so both its fuzz targets are at M
# (a move of a project); MIXED_HARNESS_UNIT names M in its harness.yaml, as the file's last two entries (OSSV-775's
# form), and its sibling names none and stays at release.yaml's model (a move of one harness); MIXED_DEFAULT names none
# (a project at the default).  M is a model commit that tools/oft/model.yaml lists, a commit of public
# rocq-linux-process-semantics, and its checker has a digest of its own.  The fixture's own fuzz targets (json's and
# zlib's) stay at release.yaml's model too.
MIXED_MODEL_COMMIT = "20f40762d6574cfd7020190e0d027c570b9be9ef"
MIXED_MODEL_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "7980" * 16
MIXED_PROJECT, MIXED_DEFAULT = "alpha", "gamma"
MIXED_PROJECT_UNITS = ("alpha/one", "alpha/two")     # at M, which their project.yaml names
MIXED_HARNESS_UNIT = "beta/one"                     # at M, which its harness.yaml names
MIXED_DEFAULT_UNITS = ("beta/two", "gamma/one")      # at release.yaml's model
MIXED_UNITS = MIXED_PROJECT_UNITS + (MIXED_HARNESS_UNIT,) + MIXED_DEFAULT_UNITS
MIXED_STATEMENT = "plain_halts"


def mixed_model_blocks(release):
    """The two blocks that name M, in release.yaml's form, from release, release.yaml's parsed data (the package's name
    and repository): semantics at MIXED_MODEL_COMMIT, published, and images.checker MIXED_MODEL_CHECKER."""
    return {"semantics": dict(release["semantics"], version="unreleased", commit=MIXED_MODEL_COMMIT, published=True),
            "images": {"checker": MIXED_MODEL_CHECKER}}


def _port_project(t, project, harnesses, blocks=None, harness_blocks=None):
    """Add project to t, built by the OSS Verify port (build.oss_verify), with its four assets and the fuzz targets
    harnesses, each with a plain build and the statement MIXED_STATEMENT.  blocks: the two blocks its project.yaml
    names (mixed_model_blocks), else none; harness_blocks: {harness: the two blocks}, that harness.yaml's last two
    entries."""
    release = t.yaml("release.yaml")
    namespace = names.release_names(release)[0]
    library = {"repository": "https://github.com/example/" + project, "commit": "a" * 40, "version": "1.0",
               "licence": "MIT"}

    def digest(*parts):
        return hashlib.sha256("/".join((project,) + parts).encode()).hexdigest()

    def pin(kind, file):
        return {"release": "v2026.11.0", "file": file, "bytes": 1000, "sha256": digest(kind)}
    data = {"schema": "oss-fuzz-theorems/project/1", "project": project, "description": "A stand-in library",
            "homepage": "https://example.org/" + project, "language": "c", "status": "available",
            "library": dict({"name": project}, **library),
            "harnesses": [{"name": h, "status": "included", "origin": "oss-verify"} for h in harnesses],
            "assets": {"bin": pin("bin", project + "-bin.tar.zst"), "src": pin("src", project + "-src.tar.zst"),
                       "src_manifest": pin("src_manifest", project + "-src.MANIFEST.tsv"),
                       "port": pin("port", project + "-port.tar.zst")},
            "build": {"system": "make", "clang": "20.1.8", "builder": release["images"]["builder"][0],
                      "oss_verify": {"repository": "theorem-labs/oss-verify", "commit": "d" * 40,
                                     "path": "projects/" + project}}}
    data.update(blocks or {})
    t.put_yaml("projects/%s/project.yaml" % project, data)
    for h in harnesses:
        hdata = {"schema": "oss-fuzz-theorems/harness/1", "project": project, "harness": h,
                 "rocq": names.rocq_harness(namespace, project, h), "origin": "oss-verify",
                 "summary": "Parses its input.", "entry": "LLVMFuzzerTestOneInput",
                 "source": {"files": ["source/%s.c" % h],
                            "from": {"repository": "theorem-labs/oss-verify", "commit": "d" * 40,
                                     "path": "projects/%s/%s.c" % (project, h)},
                            "modified": False, "licence": "MIT"},
                 "library": library, "modifications": [],
                 "builds": {"plain": {"file": h + ".plain", "bytes": 1000, "sha256": digest(h, "plain"),
                                      "segments": [1]}},
                 "licence": "MIT", "checks": [],
                 "statements": {MIXED_STATEMENT: {"kind": "halts", "builds": ["plain"], "reading": "budget",
                                                  "exits": [0, 2], "status": "open"}}}
        hdata.update((harness_blocks or {}).get(h, {}))
        t.put_yaml("projects/%s/%s/harness.yaml" % (project, h), hdata)
        t.write("projects/%s/%s/source/%s.c" % (project, h, h), "int LLVMFuzzerTestOneInput(void) { return 0; }\n")


@contextlib.contextmanager
def mixed_models_tree():
    """The fixture tree with the mixed-model projects above (MIXED_UNITS), each fuzz target's MIXED_STATEMENT proved
    in the tree's layout and listed in approvals.yaml, release.yaml's counts recounted, rendered, and committed: a git
    repository (git_repo) whose one commit holds it, so that the resolver reads it at a commit too.  Each proof's
    fingerprint is the one this checkout's loader gives its statement."""
    with tree() as t:
        release = t.yaml("release.yaml")
        by_project = {}
        for unit in MIXED_UNITS:
            p, h = unit.split("/")
            by_project.setdefault(p, []).append(h)
        moved = mixed_model_blocks(release)
        for p, harnesses in sorted(by_project.items()):
            _port_project(t, p, harnesses, blocks=moved if p == MIXED_PROJECT else None,
                          harness_blocks={h: moved for h in harnesses if "%s/%s" % (p, h) == MIXED_HARNESS_UNIT})
        recount(t)
        assert t.generate() == 0, t.last_output
        fingerprints = {s.id: s.fingerprint for s in facts.load(t.root).statements()}
        lay = layout.of_tree(t.root)
        for unit in MIXED_UNITS:
            sid = "%s/%s" % (unit, MIXED_STATEMENT)
            d = layout.proof_dir(*sid.split("/"), lay)
            t.put_yaml(d + "/proof.yaml", {"schema": "oss-fuzz-theorems/proof/1", "proves": sid,
                                           "fingerprint": fingerprints[sid]})
            t.write(d + "/Proof.v", "Theorem holds : True. Proof. exact I. Qed.\n")
        t.put_yaml("approvals.yaml", {"schema": "oss-fuzz-theorems/approvals/1", "fuzz_targets": [
            {"fuzz_target": unit, "statements": [MIXED_STATEMENT], "approved_by": "approver", "date": "2026-11-20",
             "origin": "this-repository"} for unit in MIXED_UNITS]})
        assert t.generate() == 0, t.last_output
        git_repo(t.root)
        yield t

# A holding finding's fix, shaped like the patches of a real one: a `git format-patch` file with its envelope, C code
# with `->`, `&`, `<`, `"` and `'`, and no `index` line (as `git diff` writes some).  It is a stand-in: it describes no
# bug in zlib.
HELD_PATCH = "\n".join([
    "From 3f1c0a9d8e7b6a5c4d3e2f1a0b9c8d7e6f5a4b3c Mon Sep 17 00:00:00 2001",
    "From: A Tester",
    "Date: Sun, 25 Oct 2026 12:00:00 +0000",
    "Subject: [PATCH 1/2] crc32: read the byte the loop stops at, not the one past it",
    "",
    "A stand-in commit message for these tests; it describes no bug in zlib.",
    "---",
    " crc32.c | 4 ++--",
    " 1 file changed, 2 insertions(+), 2 deletions(-)",
    "",
    "diff --git a/crc32.c b/crc32.c",
    "--- a/crc32.c",
    "+++ b/crc32.c",
    "@@ -101,7 +101,7 @@ local z_crc_t crc32_little(z_crc_t crc, const unsigned char *buf, z_size_t len)",
    "     register z_crc_t c;",
    "     register const z_crc_t *buf4;",
    " ",
    "-    while (len && ((ptrdiff_t)buf & 3) && buf[1] != '\\0')"
    " { /* read the byte after this crc32 input buffer ends */",
    "+    while (len && ((ptrdiff_t)buf & 3) && *buf != '\\0') { /* read the byte this crc32 input buffer ends at */",
    "         c = crc_table[0][(c ^ *buf++) & 0xff] ^ (c >> 8);",
    "         len--;",
    "     }",
    "@@ -140,6 +140,6 @@ local z_crc_t crc32_little(z_crc_t crc, const unsigned char *buf, z_size_t len)",
    " ",
    "     buf4 = (const z_crc_t *)(const void *)buf;",
    "-    if (state->next -> avail < 4 && \"stand-in\" != 0) /* reject only the unavailable stand-in checksum bytes */",
    "+    if (state->next -> avail <= 4 && \"stand-in\" != 0) /* reject each unavailable stand-in checksum byte */",
    "         return 0;",
    "     while (len >= 32) {",
    "         DOLIT32;",
    "-- ",
    "2.43.0",
    ""])
# the payload of a holding finding's input, after the driver's 6-byte header, with `<`, `&` and quotes.  A stand-in: it
# is no input of any finding
HELD_PAYLOAD = ("Q := $(join stand-in,in-stand) <&>\n"
                "all: ; @echo 'stand-in payload preserves the unpublished driver bytes before this release'"
                " && exit \"0\"\n")


def _diff(patch):
    """patch from its `diff --git` line on, without the envelope and the signature: as `git diff` prints it."""
    body = patch[patch.index("diff --git"):]
    return body[:body.index("-- \n")]


def patch_copies(patch):
    """{how: bytes}: the forms a copy of patch takes as people and tools write it.  Each holds every hunk of patch."""
    diff = _diff(patch)
    stamped = diff.replace("--- a/crc32.c\n", "--- a/crc32.c\t2026-10-25 12:00:00.000000000 +0000\n").replace(
        "+++ b/crc32.c\n", "+++ b/crc32.c\t2026-10-26 09:30:00.000000000 +0000\n")
    prefixed = diff.replace("a/crc32.c", "a/zlib-1.3.1/crc32.c").replace("b/crc32.c", "b/zlib-1.3.1/crc32.c")
    return {
        "exact": patch.encode(),
        "another envelope": patch.replace("3f1c0a9d", "0badc0de").replace("Sun, 25 Oct", "Mon, 26 Oct").replace(
            "[PATCH 1/2]", "[PATCH]").replace("2.43.0", "2.39.5").encode(),
        "no envelope (git diff)": diff.encode(),
        "git show": ("commit 0badc0de0badc0de0badc0de0badc0de0badc0de\nAuthor: A Tester\n"
                     "Date:   Sun Oct 25 12:00:00 2026 +0000\n\n    crc32: a stand-in\n\n" + diff).encode(),
        "an index line": diff.replace("--- a/", "index 0123456..89abcde 100644\n--- a/", 1).encode(),
        "header timestamps": stamped.encode(),
        "another path prefix": prefixed.encode(),
        "header case": diff.replace("crc32.c", "CRC32.c").encode(),
        "only the hunks": diff[diff.index("@@"):].encode(),
        "tabs for spaces": diff.replace("        ", "\t").encode(),
        "CR CR LF": diff.replace("\n", "\r\r\n").encode(),
        "HTML <pre>": ("<pre>%s</pre>\n" % html.escape(patch)).encode(),
        "HTML, only > escaped": patch.replace(">", "&gt;").encode(),
        "HTML escaped twice": html.escape(html.escape(diff)).encode(),
        "percent escapes": ("https://bugs.example.org/new?details=%s\n" % urllib.parse.quote(diff)).encode(),
        "UTF-16-LE": diff.encode("utf-16-le"),
        "UTF-32-LE": stamped.encode("utf-32-le"),
        "UTF-32-BE": prefixed.encode("utf-32-be"),
        "UTF-32 with a byte order mark": diff.encode("utf-32"),
        "a Markdown code block": ("The fix:\n\n" + "".join("    " + line for line in stamped.splitlines(True))
                                  ).encode(),
        "a YAML block scalar": ("fix:\n  text: |\n" + "".join("      " + line for line in prefixed.splitlines(True))
                                ).encode(),
    }


def folded(text, width, indent=""):
    """text broken at spaces into lines of at most width characters, each after indent."""
    lines, line = [], ""
    for word in text.split(" "):
        if line and len(line) + 1 + len(word) > width:
            lines.append(line)
            line = word
        else:
            line = word if not line else line + " " + word
    return "".join("%s%s\n" % (indent, w) for w in lines + [line])


def add_build_record(t, unit="zlib/checksum_fuzzer"):
    """Give a fuzz target the complete build record of fixtures/record (its PROVENANCE.yaml and the licence texts
    it names), with the binaries, the archives and the recipe the tree's facts pin for it.  The record goes in the
    fuzz target's proofs folder, in the layout its facts are in (layout.py)."""
    p, h = unit.split("/")
    rel = layout.record_path(p, h, facts.load(t.root).unit_layout(unit))
    shutil.copytree(RECORD, t.path(os.path.dirname(rel)), dirs_exist_ok=True)
    r = t.yaml(rel)
    builds = t.yaml("projects/%s/harness.yaml" % unit)["builds"]
    r["entry_point"].update(project=p, harness=h)
    r["binaries"] = [{"build": b, "file": v["file"], "bytes": v["bytes"], "sha256": v["sha256"]}
                     for b, v in builds.items() if not v.get("withheld")]
    assets = t.yaml("projects/%s/project.yaml" % p).get("assets") or {}
    r.update(archive_pins(t.root, p))
    port = (t.yaml("projects/%s/project.yaml" % p).get("build") or {}).get("oss_verify")
    if port:
        # the OSS Verify port built the binaries, and no recipe did: the record names the port and its archive
        # (facts.py writes the same), and no recipe
        r.pop("recipe", None)
        r["port"] = dict(port, asset={k: assets["port"][k] for k in ("file", "bytes", "sha256")})
    elif "recipe" in assets["bin"]:
        r["recipe"]["asset"] = dict(assets["bin"]["recipe"])
    t.put_yaml(rel, r)
    return rel


# GitHub's expressions, for every test here that reads a workflow key's value: the subset the workflows use
# ('...' strings with '' for a quote, numbers, null, true, false, context paths, the object filter `*` in a path,
# format(), contains(), toJSON(), join(), the status functions a caller passes in, parentheses, !, ==, !=, && and ||).
# `a && b` gives b when a is true and a otherwise, `a || b` gives a when a is true and b otherwise, and a comparison of
# two unlike types casts both to a number (null and '' are 0, any other string is NaN, so null equals no action name);
# strings compare without regard to case, and an object or an array equals only itself.  `x.*` is an array of x's
# elements (an array's items, an object's values, nothing for any other value), and a name after it is read from each
# element that is an object holding it (`github.event.commits.*.added`: each commit's list of added files).
# contains(search, item) is whether the array search holds item, or the text search holds the text item, without
# regard to case; toJSON(value) is the value as JSON, indented as GitHub's; fromJSON(text) is the value of the JSON
# text, and a text that is no JSON, an empty one too, fails the expression; join(array, separator) is the text of each
# element of the array, separator (by default ',') between them, and of any other value its own text.  value[key] is
# an array's element at the number key, an object's value at the text key, and null past an array's end, at a key
# that the object lacks, or on any other value, null too; value.name after a call or a [key] is value['name']
# (`fromJSON(needs.plan.outputs.facts).cpu`).  One reading of these rules for the whole package, so a
# correction to them lands once.
# https://docs.github.com/en/actions/reference/workflows-and-actions/expressions
_TOKEN = re.compile(r"\s*(\|\||&&|==|!=|!|\(|\)|\[|\]|,|'(?:[^']|'')*'"
                    r"|[A-Za-z_][A-Za-z0-9_-]*(?:\.(?:[A-Za-z0-9_-]+|\*))*|-?\d+(?:\.\d+)?|\.[A-Za-z_][A-Za-z0-9_-]*)")
_WORDS = {"null": None, "true": True, "false": False}


def _tokens(text):
    out, at = [], 0
    while at < len(text):
        m = _TOKEN.match(text, at)
        if m is None:
            if not text[at:].strip():
                break
            raise ValueError("cannot read %r from %r" % (text[at:], text))
        out.append(m.group(1))
        at = m.end()
    return out


def gh_truthy(value):
    return not (value is None or value is False or value == "" or value == 0)


def _number(value):
    if value is None or value is False:
        return 0.0
    if value is True:
        return 1.0
    if isinstance(value, (int, float)):
        return float(value)
    try:
        return float(value.strip() or 0)
    except ValueError:
        return float("nan")


def _equal(a, b):
    if isinstance(a, str) and isinstance(b, str):
        return a.lower() == b.lower()
    if a is None and b is None:
        return True
    if isinstance(a, bool) and isinstance(b, bool):
        return a is b
    if isinstance(a, (dict, list)) or isinstance(b, (dict, list)):
        return a is b                      # an object or an array equals only itself, so one is never null
    return _number(a) == _number(b)        # NaN == NaN is false here as it is for GitHub


def gh_text(value):
    """The value as GitHub writes it into a key's text."""
    if value is None:
        return ""
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, float) and value.is_integer():
        return str(int(value))
    return str(value)


def _format(args):
    out, fmt, at = "", gh_text(args[0]), 0
    while at < len(fmt):
        m = re.compile(r"\{\{|\}\}|\{(\d+)\}").match(fmt, at)
        if m is None:
            out, at = out + fmt[at], at + 1
            continue
        out += fmt[at] if m.group(1) is None else gh_text(args[int(m.group(1)) + 1])
        at = m.end()
    return out


def _contains(search, item):
    if isinstance(search, list):
        return any(_equal(element, item) for element in search)
    return gh_text(item).lower() in gh_text(search).lower()


class _Reader:
    """The parse tree of an expression's tokens, by GitHub's precedence: ||, then &&, then == and !=, then !, then a
    primary (a parenthesised expression, a literal, a function call or a context path) with any [key] or .name after
    it.  The nodes: ("or", [parts]) and ("and", [parts]), a chain `a && b && c` one node of three parts; ("not", node);
    ("==" | "!=", left, right), a chain read from the left; ("index", node, key), a .name as the key 'name'; ("call",
    name, [args]); ("name", dotted path); ("literal", value), a '...' string with '' read as ', null, true and false as
    None, True and False, a number as a float.  A text that ends where a value is due raises IndexError, and any other
    text it cannot read ValueError."""

    def __init__(self, tokens):
        self.tokens, self.at = tokens, 0

    def tree(self):
        got = self._or()
        if self.at != len(self.tokens):
            raise ValueError("left over: %s" % " ".join(self.tokens[self.at:]))
        return got

    def _take(self, token):
        if self.at < len(self.tokens) and self.tokens[self.at] == token:
            self.at += 1
            return True
        return False

    def _chain(self, kind, token, part):
        parts = [part()]
        while self._take(token):
            parts.append(part())
        return parts[0] if len(parts) == 1 else (kind, parts)

    def _or(self):
        return self._chain("or", "||", self._and)

    def _and(self):
        return self._chain("and", "&&", self._comparison)

    def _comparison(self):
        got = self._unary()
        while self.at < len(self.tokens) and self.tokens[self.at] in ("==", "!="):
            op, self.at = self.tokens[self.at], self.at + 1
            got = (op, got, self._unary())
        return got

    def _unary(self):
        if self._take("!"):
            return ("not", self._unary())
        got = self._primary()
        while True:
            if self._take("["):
                got = ("index", got, self._or())
                if not self._take("]"):
                    raise ValueError("no ] in %s" % " ".join(self.tokens))
            elif self.at < len(self.tokens) and self.tokens[self.at].startswith("."):
                got, self.at = ("index", got, ("literal", self.tokens[self.at][1:])), self.at + 1
            else:
                break
        return got

    def _primary(self):
        token, self.at = self.tokens[self.at], self.at + 1
        if token == "(":
            got = self._or()
            if not self._take(")"):
                raise ValueError("no ) in %s" % " ".join(self.tokens))
            return got
        if token.startswith("'"):
            return ("literal", token[1:-1].replace("''", "'"))
        if token in _WORDS:
            return ("literal", _WORDS[token])
        if re.fullmatch(r"-?\d+(?:\.\d+)?", token):
            return ("literal", float(token))
        if self._take("("):
            args = []
            if not self._take(")"):
                args.append(self._or())
                while self._take(","):
                    args.append(self._or())
                if not self._take(")"):
                    raise ValueError("no ) after %s(" % token)
            return ("call", token, args)
        return ("name", token)


def gh_tree(text):
    """The parse tree of one if: value, with or without the ${{ }} around the whole of it, its white space and folded
    lines read as gh_value reads them: _Reader's nodes, which _Expression evaluates, so that a test that reads the form
    of an if: (test_cache_mode) reads it by the grammar that gives its value.  ValueError for a text it cannot read."""
    if not isinstance(text, str):
        raise ValueError("%r is no text" % (text,))
    text = " ".join(text.split())
    whole = re.fullmatch(r"\$\{\{(.*)\}\}", text, re.S)
    try:
        return _Reader(_tokens(whole.group(1) if whole else text)).tree()
    except IndexError:
        raise ValueError("%r ends where a value is due" % text) from None


class _Expression:
    """One ${{ }} expression over a scope of contexts ({"github": …, "needs": …}); a name the scope does not hold
    is null, as GitHub's is.  `functions` gives the value of each function the expression calls, beside format(),
    contains(), toJSON(), fromJSON() and join().  It evaluates _Reader's tree: every operand of || and && and every
    argument, from the left, so that a function's stand-in is called on either side of them."""

    def __init__(self, text, scope, functions):
        self.tree, self.scope, self.functions = _Reader(_tokens(text)).tree(), scope, functions

    def value(self):
        return self._value(self.tree)

    def _value(self, node):
        kind = node[0]
        if kind in ("or", "and"):
            values = [self._value(part) for part in node[1]]
            got = values[0]
            for other in values[1:]:
                if kind == "or":
                    got = got if gh_truthy(got) else other
                else:
                    got = other if gh_truthy(got) else got
            return got
        if kind in ("==", "!="):
            same = _equal(self._value(node[1]), self._value(node[2]))
            return same if kind == "==" else not same
        if kind == "not":
            return not gh_truthy(self._value(node[1]))
        if kind == "literal":
            return node[1]
        if kind == "index":
            got, key = self._value(node[1]), self._value(node[2])
            if isinstance(got, list) and type(key) in (int, float) and float(key).is_integer() and 0 <= key < len(got):
                return got[int(key)]
            if isinstance(got, dict) and isinstance(key, str):
                return got.get(key)
            return None
        if kind == "call":
            name, args = node[1], [self._value(arg) for arg in node[2]]
            if name == "format":
                return _format(args)
            if name == "contains":
                return _contains(*args)
            if name == "toJSON":
                return json.dumps(*args, indent=2, ensure_ascii=False)
            if name == "fromJSON":
                return json.loads(gh_text(args[0]))
            if name == "join":
                separator = gh_text(args[1]) if len(args) > 1 else ","
                return separator.join(map(gh_text, args[0])) if isinstance(args[0], list) else gh_text(args[0])
            if name not in self.functions:
                raise ValueError("no stand-in for %s()" % name)
            return self.functions[name](*args)
        got, filtered = self.scope, False
        for part in node[1].split("."):
            if part == "*":
                got = [element for value in (got if filtered else [got])
                       for element in (value if isinstance(value, list)
                                       else list(value.values()) if isinstance(value, dict) else [])]
                filtered = True
            elif filtered:
                got = [value[part] for value in got if isinstance(value, dict) and part in value]
            else:
                got = got.get(part) if isinstance(got, dict) else None
        return got


def gh_value(text, scope, functions=None):
    """The value of a workflow key over a scope of contexts: the expression's own value when the key is one ${{ }}
    and nothing else (so a key that reads as a boolean stays one), else the key's text with each expression's value
    written into it, which is what a concurrency group's name is.  A key that holds no expression, a YAML boolean
    among them, is its own value."""
    if isinstance(text, bool) or text is None:
        return text
    text = " ".join(str(text).split())
    functions = functions or {}
    whole = re.fullmatch(r"\$\{\{(.*)\}\}", text, re.S)
    if whole:
        return _Expression(whole.group(1), scope, functions).value()
    return re.sub(r"\$\{\{(.*?)\}\}",
                  lambda m: gh_text(_Expression(m.group(1), scope, functions).value()), text)


# GitHub's functions the workflows' expressions call, beside format(), which gh_value has; gh_evaluate gives the status
# functions
GH_FUNCTIONS = {
    "toJSON": lambda value: json.dumps(value, indent=2),
    "fromJSON": lambda text: json.loads(gh_text(text)),
    "contains": lambda hay, needle: (any(gh_text(x).lower() == gh_text(needle).lower() for x in hay)
                                     if isinstance(hay, list)
                                     else gh_text(needle).lower() in gh_text(hay).lower()),
    "startsWith": lambda text, start: gh_text(text).lower().startswith(gh_text(start).lower()),
    "endsWith": lambda text, end: gh_text(text).lower().endswith(gh_text(end).lower()),
}


def gh_evaluate(text, scope, ok=True, cancelled=False):
    """The value of the expression TEXT (${{ ... }}) over SCOPE, for a job or step whose needs or earlier steps all
    passed (OK) or not, in a run that was CANCELLED or not."""
    functions = dict(GH_FUNCTIONS, success=lambda: ok and not cancelled, failure=lambda: not ok and not cancelled,
                     always=lambda: True, cancelled=lambda: cancelled)
    return gh_value(text, scope, functions)


def gh_render(value, scope, ok=True):
    """A workflow value as GitHub gives it: one expression's own value, or the text with each expression's value
    written in, every other character (a script's line ends among them) kept."""
    if not isinstance(value, str):
        return value
    whole = re.fullmatch(r"\s*\$\{\{(.*)\}\}\s*", value, re.S)
    if whole and "${{" not in whole.group(1) and "}}" not in whole.group(1):
        return gh_evaluate("${{" + whole.group(1) + "}}", scope, ok)
    return re.sub(r"\$\{\{(.*?)\}\}",
                  lambda m: gh_text(gh_evaluate("${{" + m.group(1) + "}}", scope, ok)), value, flags=re.S)


# Where a workflow holds an expression, and which contexts an expression reads, for every test here that asks either:
# one reading of these rules for the package, by actions/runner at 55f52e57985ab40b2bce0e5747564787525abaae.
# - An expression is the text in each ${{ }} of a string value and of a mapping key: the template reader keeps an
#   expression key where the mapping allows a context, as env: does (src/Sdk/DTObjectTemplating/ObjectTemplating/
#   TemplateReader.cs:185-196).  A ${{ }} ends at the first }} outside a string in single quotes, in which '' is a
#   quote (TemplateReader.cs:514-527).  GitHub refuses a file with a ${{ that never closes; this reader's own choice is
#   to run such a ${{ to the string's end, so that a read inside it still fails the guards.
# - The value of an `if` key is a condition: the whole value when it holds no ${{, and the text of the one string
#   literal when the whole value is ${{ '<literal>' }}, which the workflow parser turns into that plain string
#   (src/Sdk/WorkflowParser/ObjectTemplating/TemplateReader.cs:582-589) and the converter then parses as the condition
#   (src/Sdk/WorkflowParser/Conversion/WorkflowTemplateConverter.cs:1807-1811, 1818).  The key is `if` exactly: GitHub
#   compares the keys of its schema with StringComparer.Ordinal (src/Sdk/DTObjectTemplating/ObjectTemplating/Schema/
#   MappingDefinition.cs:69), so `If:` is no condition.
# - An expression reads by its tokens (docs.github.com, "Expressions"), so the text of a string reads nothing, and a
#   text the grammar does not know is reported, not skipped.
def workflow_walk(node, path=""):
    """Every mapping key and every string value of node, a workflow as yamlio loads it, each with its path, written as
    jobs.prove.steps[6].env.APP: ("key", path, key), the path the key's own, and ("value", path, text)."""
    if isinstance(node, dict):
        for key, value in node.items():
            at = "%s.%s" % (path, key) if path else str(key)
            yield "key", at, key
            yield from workflow_walk(value, at)
    elif isinstance(node, list):
        for n, value in enumerate(node):
            yield from workflow_walk(value, "%s[%d]" % (path, n))
    elif isinstance(node, str):
        yield "value", path, node


# one token of a GitHub Actions expression: spaces; a string in single quotes, in which '' is a quote; a number, with
# its - and as hex or with an exponent; an identifier, which is a literal, a function, a context or a property; an
# operator
EXPRESSION_TOKEN = re.compile(
    r"(?P<space>\s+)|(?P<string>'(?:[^']|'')*')"
    r"|(?P<number>-?(?:0[xX][0-9A-Fa-f]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][-+]?[0-9]+)?))"
    r"|(?P<name>[A-Za-z_][A-Za-z0-9_-]*)|(?P<operator><=|>=|==|!=|&&|\|\||[()\[\].,!<>*])")
# a ${{ }} of a string, ended as the runner ends it (above)
BRACED = re.compile(r"\$\{\{((?:'[^']*(?:'|\Z)|[^'])*?)(?:\}\}|\Z)")


def expression_tokens(expression):
    """(the tokens of expression but its spaces, as (kind, text) by EXPRESSION_TOKEN, the text from the first character
    the grammar does not know, or '')."""
    tokens, at = [], 0
    while at < len(expression):
        m = EXPRESSION_TOKEN.match(expression, at)
        if not m:
            break
        if m.lastgroup != "space":
            tokens.append((m.lastgroup, m.group()))
        at = m.end()
    return tokens, expression[at:]


def workflow_expressions(workflow):
    """Each expression of workflow, a workflow as yamlio loads it, as (path, expression), by the rules above: each
    ${{ }} of every key and every string value, and the condition of each `if`."""
    key = None
    for kind, path, text in workflow_walk(workflow):
        text = str(text)
        if kind == "key":
            key = (path, text)
        elif key == (path, "if"):
            if "${{" not in text:
                yield path, text
                continue
            whole = re.fullmatch(r"\$\{\{(.*)\}\}", text, re.S)
            tokens, rest = expression_tokens(whole.group(1)) if whole else ([], text)
            if not rest and [kind for kind, _ in tokens] == ["string"]:
                yield path, tokens[0][1][1:-1].replace("''", "'")
                continue
        for m in BRACED.finditer(text):
            yield path, m.group(1).strip()


def expression_contexts(expression):
    """What expression, a GitHub Actions expression without its ${{ }}, reads, by its tokens, in its order:
    ("context", name, property) for each identifier that is not true, false or null in any letter case, does not follow
    a . (a property) and does not come before a ( (a function); property is the name it reads first, in `a.b` or
    `a['b']` (with '' read as '), and None when it reads the context whole (`toJSON(a)`, `a.*`, `a[b]`).  Then
    ("unparsed", rest, None) from the first character the grammar does not know, which a test then fails rather than
    let slip through.  A string's text reads nothing."""
    tokens, rest = expression_tokens(expression)
    for n, (kind, text) in enumerate(tokens):
        if (kind == "name" and text.lower() not in ("true", "false", "null") and tokens[n - 1:n] != [("operator", ".")]
                and tokens[n + 1:n + 2] != [("operator", "(")]):
            after = tokens[n + 1:n + 4]
            if after[:1] == [("operator", ".")] and after[1:2] and after[1][0] == "name":
                prop = after[1][1]
            elif (after[:1] == [("operator", "[")] and after[1:2] and after[1][0] == "string"
                  and after[2:3] == [("operator", "]")]):
                prop = after[1][1][1:-1].replace("''", "'")
            else:
                prop = None
            yield "context", text, prop
    if rest:
        yield "unparsed", rest, None
