"""pr.yml's check of the binary archives a change touches (Dispatch issue OSSV-717 R4, D15, D35): the plan job's
archive step routes the change with the base's archive_check.py route (D17: by its paths; --scope group on a merge
queue group's run, which checks every project's archive on a shared change, and --scope pr on every other, which names
the change's first shared path instead: archive_every), archive_head routes it with the merge commit's own route where
those tools judge, and archive_join, which runs no code of either tree, checks both routes and joins them into the
projects listed, those of them whose -bin pin the change keeps (archive_kept, D21) and the legs that fetch their
archives; a job archive-drafts, a matrix of fetch-drafts.yml calls with the prefix `archive`, downloads them with the
write token, as fetch-drafts does for check; a job archive_check, with a read token and a matrix over the same legs,
downloads its own leg's artifacts alone, holds each archive of its leg to its pin's sha256, and gives its verdicts:
each runs a set of tools' archive_check.py check over a tree of the head's input files of each project of its leg
and that project's archive, with --pin-kept for a project whose pin is kept (R4's exception: a held fuzz target's
folder in the archive the project pins is printed, not refused); required fails when archive_join did not pass, or a
project was listed and archive_check did not pass, and its summary names archive_every's path, for which the merge
queue group checks every project's archive; pr-steps.sh judges every archive job.

Which tools judge (D26): on a run that is no merge queue group's, the ones the plan step names
(steps.plan.outputs.tools: the base's, or the change's own for the change the migration pin names); in a merge queue
group, the merge commit's own (head/), whose route archive_join joins with the base's --every route when the base's
tools hold the check (the projects are the union, kept only where the base's route says kept and the merge commit's
does not say changed). archive_join's archive_judge names the judging tools of archive_check; archive_base says whether
each leg gives the base's tools' verdict first, in a step of its own that runs no code of the change, so that the
judging tools' verdict after it can add a failure and never remove one: in a merge queue group whose change touches a
file of the check (a route's `tools`). required wants archive_check to pass, and names each verdict. The tests run the
steps and jobs as a runner runs them (JobRun): each
`run:` with bash, its env and its ${{ }} expressions evaluated as GitHub evaluates them (helpers.gh_value), a matrix
job as GitHub runs it (a leg for each value its matrix expands to over the needs context), actions/checkout as a clone
of a local repository standing for GitHub, actions/download-artifact from the artifacts the run's legs uploaded, and
actions/setup-python as this test's own Python. They read pr.yml and fetch-drafts.yml with test_workflow_verdicts'
own helpers.

    cd tools && python3 -B -m unittest oft.tests.test_pr_archive_check -v
"""
import ast
import base64
import fnmatch
import gzip
import hashlib
import json
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

from oft.tests import helpers
from oft.tests.helpers import REPO
from oft.tests.test_git_guard_workflows import START as GUARD_START
from oft.tests.test_pr_scripts import takes
from oft.tests.test_workflow_verdicts import HAVE_WORKFLOWS, NO_WORKFLOWS, WORKFLOWS, load, load_action

REPOSITORY = "acme/proofs"
RUN_ID = "4242"
PR_STEPS = os.path.join(REPO, "tools", "oft", "ci", "pr-steps.sh")
FETCH_DRAFTS = "./.github/workflows/fetch-drafts.yml"
# archive_join's outputs (D35 (5)): the projects listed, the legs that fetch their archives, the projects whose -bin pin
# the change keeps, and the change's first shared path on a run that is no merge queue group's
ARCHIVE_OUTPUTS = ("archive_projects", "archive_legs", "archive_kept", "archive_every")
# those outputs of a run that checks no archive and names no shared path
NO_ARCHIVE = {"archive_projects": "[]", "archive_legs": "[]", "archive_kept": "[]", "archive_every": ""}
# archive_join's outputs that say which tools judge (D26): archive_judge, the judging tools of archive_check (head in a
# merge queue group, else the plan's tools), and archive_base, `true` when each leg of archive_check gives the base's
# tools' verdict first
JUDGE_OUTPUTS = ("archive_judge", "archive_base")
# the plan job's outputs that archive_head and archive_join read (D35 (3)), and the keys job's (its fork step's)
ROUTE_INPUTS = ("archive_judge", "archive_scope", "archive_names", "archive_base_route_1", "archive_base_route_2",
                "archive_base_route_3", "archive_base_route_4")
KEYS_ROUTE_INPUTS = ("fork",)
# a path of archive_check.py's CHECK_FILES: the check's own code, whose change inputs prints as `=tools`
CHECK_CODE = "tools/enroll/ci/archive_check.py"
# c4's fixtures (tools/enroll/tests/test_ci.py, archive_tree and the captured shapes beside it), R11's scanner, and the
# two tools ArchiveCheckJob runs from this checkout, the judging tools' archive_check.py (its `tree`) and the publishing
# tools' plan.py (its `licence`, R11's row): the internal repository's alone.  The release removes tools/enroll/,
# tools/publish/ and dev/stream/ (release_tree.INTERNAL), so each test that needs one of them skips without it.
TEST_CI = os.path.join(REPO, "tools", "enroll", "tests", "test_ci.py")
ENROLL_TESTS = os.path.dirname(TEST_CI)
ARCHIVE_CHECK = os.path.join(REPO, "tools", "enroll", "ci", "archive_check.py")
PUBLISH_PLAN = os.path.join(REPO, "tools", "publish", "plan.py")
BINSCAN = os.path.join(REPO, "dev", "stream", "bin", "ossv-binscan")
HAVE_C4 = (os.path.isfile(TEST_CI) and os.path.isfile(ARCHIVE_CHECK) and os.path.isfile(PUBLISH_PLAN)
           and os.path.isfile(BINSCAN))
NO_C4 = ("no tools/enroll/tests/test_ci.py, tools/enroll/ci/archive_check.py, tools/publish/plan.py or "
         "dev/stream/bin/ossv-binscan: tools/oft alone")
TOOLS_AT_HAND = all(shutil.which(t) for t in ("git", "jq", "zstd"))
NO_TOOLS = "git, jq or zstd is not installed"

# GitHub's functions the workflows' expressions call, beside format(), which helpers.gh_value has; the status functions
# are given by evaluate()
FUNCTIONS = {
    "toJSON": lambda value: json.dumps(value, indent=2),
    "fromJSON": lambda text: json.loads(helpers.gh_text(text)),
    "contains": lambda hay, needle: (any(helpers.gh_text(x).lower() == helpers.gh_text(needle).lower() for x in hay)
                                     if isinstance(hay, list)
                                     else helpers.gh_text(needle).lower() in helpers.gh_text(hay).lower()),
    "startsWith": lambda text, start: helpers.gh_text(text).lower().startswith(helpers.gh_text(start).lower()),
    "endsWith": lambda text, end: helpers.gh_text(text).lower().endswith(helpers.gh_text(end).lower()),
}
STATUS_CALL = re.compile(r"\b(?:success|failure|always|cancelled)\s*\(")
EXPRESSION = re.compile(r"\$\{\{(.*?)\}\}", re.S)


def evaluate(text, scope, ok=True):
    """The value of the expression TEXT (${{ ... }}) over SCOPE, for a job or step whose needs or earlier steps all
    passed (OK) or not."""
    functions = dict(FUNCTIONS, success=lambda: ok, failure=lambda: not ok, always=lambda: True,
                     cancelled=lambda: False)
    return helpers.gh_value(text, scope, functions)


def render(value, scope, ok=True):
    """A workflow value as GitHub gives it: one expression's own value, or the text with each expression's value
    written in, every other character (a script's line ends among them) kept."""
    if not isinstance(value, str):
        return value
    whole = re.fullmatch(r"\s*\$\{\{(.*)\}\}\s*", value, re.S)
    if whole and "${{" not in whole.group(1) and "}}" not in whole.group(1):
        return evaluate("${{" + whole.group(1) + "}}", scope, ok)
    return EXPRESSION.sub(lambda m: helpers.gh_text(evaluate("${{" + m.group(1) + "}}", scope, ok)), value)


def runs(condition, scope, ok=True):
    """Whether GitHub runs a job or step with the `if:` CONDITION: with no status function in it, only when OK (the
    implied success()), and then when the condition holds."""
    if condition is None:
        return ok
    text = condition if isinstance(condition, str) else helpers.gh_text(condition)
    if "${{" not in text:
        text = "${{ " + text + " }}"
    if not STATUS_CALL.search(text) and not ok:
        return False
    return helpers.gh_truthy(evaluate(text, scope, ok))


def pull_request(base, head, fork=False):
    """The github context of a pull request into main, of a branch of this repository or of a fork, whose merge
    commit is HEAD."""
    return {"event_name": "pull_request", "repository": REPOSITORY, "sha": head, "ref": "refs/pull/7/merge",
            "head_ref": "a-change", "base_ref": "main", "run_id": RUN_ID, "run_attempt": "1", "token": "t",
            "server_url": "https://github.com", "repository_owner": "acme",
            "event": {"pull_request": {
                "number": 7, "draft": False, "labels": [], "author_association": "NONE" if fork else "MEMBER",
                "base": {"ref": "main", "sha": base},
                "head": {"sha": head, "ref": "a-change",
                         "repo": {"full_name": "someone/proofs" if fork else REPOSITORY}}}}}


def merge_group(base, head):
    """The github context of a merge queue group of pull request #7 into main, whose own commit is HEAD and whose
    base, the commit the queue builds it on, is BASE."""
    ref = "refs/heads/gh-readonly-queue/main/pr-7-%s" % base
    return {"event_name": "merge_group", "repository": REPOSITORY, "sha": head, "ref": ref, "head_ref": "",
            "base_ref": "", "run_id": RUN_ID, "run_attempt": "1", "token": "t", "server_url": "https://github.com",
            "repository_owner": "acme",
            "event": {"merge_group": {"base_sha": base, "head_sha": head, "base_ref": "refs/heads/main",
                                      "head_ref": ref}}}


def push(base, head):
    """The github context of a push to main of HEAD, whose parent BASE was main before it."""
    return {"event_name": "push", "repository": REPOSITORY, "sha": head, "ref": "refs/heads/main", "head_ref": "",
            "base_ref": "", "run_id": RUN_ID, "run_attempt": "1", "token": "t", "server_url": "https://github.com",
            "repository_owner": "acme", "event": {"before": base, "after": head}}


def github_of(event, base, head):
    """The github context of EVENT's run (pull_request, merge_group or push) whose base is BASE and commit HEAD."""
    return {"pull_request": pull_request, "merge_group": merge_group, "push": push}[event](base, head)


def git(cwd, *args, env=None):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t" + "@" + "example.invalid",
                           "-c", "init.defaultBranch=main", *args], cwd=cwd, check=True, capture_output=True,
                          text=True, env=env).stdout.strip()


def lines_file(path):
    """{name: value} of a GITHUB_OUTPUT or GITHUB_ENV file: name=value lines and name<<DELIMITER blocks."""
    out = {}
    if not os.path.exists(path):
        return out
    with open(path, encoding="utf-8") as f:
        text = f.read().split("\n")
    i = 0
    while i < len(text):
        line = text[i]
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_-]*)<<(.+)", line)
        if m:
            end = text.index(m.group(2), i + 1)
            out[m.group(1)] = "\n".join(text[i + 1:end])
            i = end + 1
            continue
        if "=" in line:
            k, v = line.split("=", 1)
            out[k] = v
        i += 1
    return out


# python as actions/setup-python gives it: this test's own Python, which has PyYAML; each run logged (its directory,
# arguments and PYTHONPATH, a JSON line) to PYTHON_LOG; `python -m pip` installs nothing (the test has no network)
# and exits STAND_IN_PIP_EXIT (0 when unset)
PYTHON = """#!%s
import json, os, sys
with open(os.environ["PYTHON_LOG"], "a") as f:
    f.write(json.dumps({"cwd": os.getcwd(), "argv": sys.argv[1:],
                        "pythonpath": os.environ.get("PYTHONPATH", "")}) + "\\n")
if sys.argv[1:3] == ["-m", "pip"]:
    sys.exit(int(os.environ.get("STAND_IN_PIP_EXIT") or "0"))
os.execv(sys.executable, [sys.executable] + sys.argv[1:])
""" % sys.executable
# gh, which no step these tests run may need: it reaches no network here
GH = '#!/bin/sh\necho "gh $*" >> "$GH_LOG"\necho "gh: no network in this test" >&2\nexit 1\n'


class JobRun:
    """One job of a workflow, run as a runner runs it, in the workspace WS with RUNNER_TEMP TEMP: its steps in order,
    each `if:` with success() as the steps before it went; each `run:` with bash (or the step's shell), the workflow's,
    the job's and the step's env evaluated over SCOPE ({github, needs, ...}) and their expressions written in; its
    outputs, GITHUB_ENV and GITHUB_PATH as GitHub reads them, and what it wrote to GITHUB_STEP_SUMMARY in `summary`.
    `uses:` steps: actions/checkout as a fetch of ORIGIN, the local repository standing for GitHub (path, ref,
    sparse-checkout and its cone mode), recorded in `checkouts`; with `filter: blob:none` a blobless fetch, so the
    checkout holds only the blobs its sparse patterns name, and with `persist-credentials: false` its origin then
    unreachable, so a later fetch of a blob it left out fails, as with no token on GitHub; actions/setup-python,
    nothing; actions/download-artifact from ARTIFACTS ({artifact name: {file: bytes}}: name, pattern, path,
    merge-multiple); a composite action of this repository's .github/actions/ (the change's copy). Any other action
    fails the run, naming it. git's https URLs of the repository reach ORIGIN, and gh reaches nothing. The stall
    guard's start (GUARD_START) does not run: it changes only how git reaches github.com, which ORIGIN stands for."""

    def __init__(self, test, workflow, job_name, scope, ws, origin=None, artifacts=None, path_extra=()):
        test.assertIn(job_name, workflow["jobs"], "the workflow has no job %s" % job_name)
        self.test, self.doc, self.job = test, workflow, workflow["jobs"][job_name]
        self.ws, self.origin, self.artifacts = ws, origin, artifacts or {}
        self.temp = os.path.join(ws, "_temp")
        self.bin = os.path.join(ws, "_bin")
        for d in (self.temp, self.bin):
            os.makedirs(d, exist_ok=True)
        for name, text in (("python", PYTHON), ("python3", PYTHON), ("gh", GH)):
            with open(os.path.join(self.bin, name), "w") as f:
                f.write(text)
            os.chmod(os.path.join(self.bin, name), 0o755)
        self.scope = dict(scope, runner={"temp": self.temp, "os": "Linux"}, steps={})
        self.scope["github"] = dict(scope["github"], workspace=ws)
        self.python_log = os.path.join(self.temp, "python.log")
        self.checkouts = []
        self.out = []
        self.summary = []
        self.added_env = {}
        self.n = 0
        home = os.path.join(ws, "_home")
        os.makedirs(home, exist_ok=True)
        github = self.scope["github"]
        env = {k: os.environ[k] for k in helpers.CHILD_VARIABLES if k in os.environ}
        env.update(PATH=os.pathsep.join([*path_extra, self.bin, os.environ["PATH"]]), HOME=home,
                   GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", PYTHON_LOG=self.python_log,
                   GH_LOG=os.path.join(self.temp, "gh.log"), CI="true", GITHUB_ACTIONS="true",
                   GITHUB_WORKSPACE=ws, RUNNER_TEMP=self.temp, GITHUB_EVENT_NAME=github["event_name"],
                   GITHUB_REPOSITORY=github["repository"], GITHUB_SHA=github["sha"], GITHUB_REF=github["ref"],
                   GITHUB_RUN_ID=github["run_id"], GITHUB_RUN_ATTEMPT=github["run_attempt"],
                   GITHUB_SERVER_URL=github["server_url"], GITHUB_HEAD_REF=github["head_ref"],
                   GITHUB_BASE_REF=github["base_ref"], GITHUB_REPOSITORY_OWNER=github["repository_owner"])
        if origin:
            url = "https://github.com/" + github["repository"]
            helpers.add_git_config(env, ("url.%s.insteadOf" % origin, url),
                                   ("url.%s.insteadOf" % origin, url + ".git"), ("protocol.file.allow", "always"))
        self.env = env

    def layered_env(self, scope, *layers):
        env = {}
        for layer in layers:
            for k, v in (layer or {}).items():
                env[k] = helpers.gh_text(render(v, dict(scope, env=dict(env))))
        return env

    def run(self, ids=None, seed=None):
        """(exit status, output) of the job's steps, or of those whose id IDS holds, with SEED ({step id: outputs}) as
        the outputs of the steps before them. A failed step fails the job, and a later step runs only when its if:
        calls always() or failure()."""
        self.scope["steps"] = {k: {"outputs": dict(v), "outcome": "success", "conclusion": "success"}
                               for k, v in (seed or {}).items()}
        base = self.layered_env(self.scope, self.doc.get("env"), self.job.get("env"))
        ok, rc = True, 0
        for s in self.job["steps"]:
            if ids is not None and s.get("id") not in ids:
                continue
            if s == GUARD_START:
                continue
            scope = dict(self.scope, env=dict(base, **self.added_env))
            if not runs(s.get("if"), scope, ok):
                continue
            code, outputs = self.step(s, scope)
            if s.get("id"):
                result = "success" if code == 0 else "failure"
                self.scope["steps"][s["id"]] = {"outputs": outputs, "outcome": result, "conclusion": result}
            if code and not s.get("continue-on-error"):
                ok, rc = False, rc or code
        return rc, "".join(self.out)

    def step(self, s, scope):
        env = dict(scope["env"], **self.layered_env(scope, s.get("env")))
        uses = s.get("uses")
        if not uses:
            shell = s.get("shell") or ((self.job.get("defaults") or {}).get("run") or {}).get("shell") \
                or ((self.doc.get("defaults") or {}).get("run") or {}).get("shell")
            return self.shell(render(s["run"], dict(scope, env=env)), env, s.get("working-directory"), shell)
        given = {k: render(v, dict(scope, env=env)) for k, v in (s.get("with") or {}).items()}
        if uses.startswith("actions/checkout@"):
            return self.checkout(given)
        if uses.startswith("actions/setup-python@"):
            return 0, {}
        if uses.startswith("actions/download-artifact@"):
            return self.download(given)
        if ".github/actions/" in uses:
            return self.composite(uses, given, dict(scope, env=env))
        self.test.fail("the job runs %s, which these tests cannot stand in for" % uses)

    def shell(self, script, env, workdir=None, shell=None):
        self.n += 1
        files = {k: os.path.join(self.temp, "_%s_%d" % (k.lower(), self.n))
                 for k in ("GITHUB_OUTPUT", "GITHUB_ENV", "GITHUB_PATH", "GITHUB_STEP_SUMMARY")}
        for path in files.values():
            open(path, "w").close()
        path = os.path.join(self.temp, "_step_%d" % self.n)
        with open(path, "w") as f:
            f.write(script)
        command = {"sh": ["sh", "-e", path], "python": [sys.executable, path]}.get(
            shell, ["bash", "--noprofile", "--norc", "-eo", "pipefail", path])
        full = dict(self.env, **env, **files)
        r = subprocess.run(command, cwd=os.path.join(self.ws, workdir or ""), env=full, capture_output=True,
                           text=True)
        self.out.append(r.stdout + r.stderr)
        self.added_env.update(lines_file(files["GITHUB_ENV"]))
        with open(files["GITHUB_STEP_SUMMARY"], encoding="utf-8") as f:
            self.summary.append(f.read())
        with open(files["GITHUB_PATH"]) as f:
            extra = [line for line in f.read().splitlines() if line]
        if extra:
            self.env["PATH"] = os.pathsep.join(extra + [self.env["PATH"]])
        return r.returncode, lines_file(files["GITHUB_OUTPUT"])

    def checkout(self, given):
        if not self.origin:
            self.test.fail("the job checks out a repository, and this run has none")
        path = os.path.join(self.ws, helpers.gh_text(given.get("path") or ""))
        ref = helpers.gh_text(given.get("ref") or self.scope["github"]["sha"])
        blobless = helpers.gh_text(given.get("filter") or "") == "blob:none"
        token_kept = helpers.gh_text(given.get("persist-credentials", True)).lower() != "false"
        os.makedirs(path, exist_ok=True)
        try:
            if not os.path.isdir(os.path.join(path, ".git")):
                git(path, "init", "-q", env=self.env)
                git(path, "remote", "add", "origin", self.origin, env=self.env)
            else:
                git(path, "remote", "set-url", "origin", self.origin, env=self.env)
            # actions/checkout sets gc.auto 0 in the clone. maintenance.auto false stops older git starting maintenance
            # anyway. Maintenance that a step's fetch starts can prune the folder that the step's next `git worktree add`
            # has made and not yet locked. The clone's own config holds them, since this run's environment does not
            # carry helpers.NO_BACKGROUND_GIT, and a step that exports GIT_CONFIG_COUNT replaces its pairs.
            for key, value in helpers.NO_BACKGROUND_GIT:
                git(path, "config", "--local", key, value, env=self.env)
            # ORIGIN allows a filter (uploadpack.allowFilter): a blobless fetch brings commits and trees, and the
            # checkout below fetches the blobs of the paths its sparse patterns name, and no other
            git(path, "fetch", "-q", *(["--filter=blob:none"] if blobless else []), "origin",
                "+refs/heads/*:refs/remotes/origin/*", env=self.env)
            sparse = [p for p in helpers.gh_text(given.get("sparse-checkout") or "").split() if p]
            if sparse:
                cone = helpers.gh_text(given.get("sparse-checkout-cone-mode", True)).lower() != "false"
                git(path, "sparse-checkout", "set", "--cone" if cone else "--no-cone", *sparse, env=self.env)
            git(path, "checkout", "-q", "--detach", ref, env=self.env)
            if not token_kept:
                # the checkout's token is gone: no later fetch reaches the repository
                git(path, "remote", "set-url", "origin", os.path.join(self.ws, "_no_token"), env=self.env)
        except subprocess.CalledProcessError as e:
            self.out.append("checkout of %s into %s failed: %s\n" % (ref, path, e.stderr))
            return 1, {}
        self.checkouts.append((os.path.realpath(path), git(path, "rev-parse", "HEAD", env=self.env)))
        return 0, {}

    def download(self, given):
        name, pattern = given.get("name"), given.get("pattern")
        merge = helpers.gh_text(given.get("merge-multiple", False)).lower() == "true"
        where = os.path.join(self.ws, helpers.gh_text(given.get("path") or ""))
        # minimatch, as download-artifact matches: a set {a,b} is one of its words (place-drafts' several drafts)
        braces = re.fullmatch(r"([^{}]*)\{([^{}]*)\}([^{}]*)", pattern or "")
        patterns = [braces.group(1) + w + braces.group(3) for w in braces.group(2).split(",")] if braces else [pattern]
        chosen = [(n, files) for n, files in sorted(self.artifacts.items())
                  if (name and n == name)
                  or (not name and (not pattern or any(fnmatch.fnmatchcase(n, p) for p in patterns)))]
        if name and not chosen:
            self.out.append("no artifact %s\n" % name)
            return 1, {}
        # download-artifact v8.0.2 (the repository's pin; its src/download-artifact.ts:190-194) puts an artifact in PATH
        # itself when it is downloaded by name, with merge-multiple, or when it is the one artifact the pattern matched,
        # and each of several in PATH/<artifact name>
        for n, files in chosen:
            dest = where if name or merge or len(chosen) == 1 else os.path.join(where, n)
            os.makedirs(dest, exist_ok=True)
            for f, data in files.items():
                with open(os.path.join(dest, f), "wb") as out:
                    out.write(data)
        return 0, {}

    def composite(self, uses, given, scope):
        action = load_action(".github/actions/" + uses.split(".github/actions/", 1)[1].split("@")[0].strip("/"))
        declared = action.get("inputs") or {}
        inputs = {k: helpers.gh_text((spec or {}).get("default", "")) for k, spec in declared.items()}
        inputs.update({k: helpers.gh_text(v) for k, v in given.items()})
        inner = dict(scope, inputs=inputs, steps={})
        for s in action["runs"]["steps"]:
            if not runs(s.get("if"), inner):
                continue
            env = dict(scope["env"], **self.layered_env(inner, s.get("env")))
            if s.get("uses"):
                # an action the composite uses (place-drafts' download-artifact), with the composite's inputs and steps
                code, outputs = self.step(s, dict(inner, env=dict(scope["env"])))
            else:
                code, outputs = self.shell(render(s["run"], dict(inner, env=env)), env, s.get("working-directory"),
                                           s.get("shell"))
            if s.get("id"):
                inner["steps"][s["id"]] = {"outputs": outputs}
            if code:
                return code, {}
        outputs = action.get("outputs") or {}
        return 0, {k: helpers.gh_text(render(spec["value"], inner)) for k, spec in outputs.items()}


def json_lines(path):
    """The JSON lines of the log at PATH, in order; [] when there is no such file."""
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def python_runs(job):
    """[{cwd, argv, pythonpath}] of each run of python in JOB, in order; [] when none ran."""
    return json_lines(job.python_log)


def plan_outputs(**given):
    """needs.plan.outputs of a pull request's run that plans no harness, as the plan job gives them, but as GIVEN: the
    base's tools judge and the base routes nothing (the archive outputs are archive_join's: joined)."""
    out = {"plan": "[]", "units": "0", "tools": "base", "checked_elsewhere": "false", "checked_elsewhere_note": "",
           "base": "b" * 40, "draft_legs": "[]", "routed": "true", "lint_changed_only": "true",
           "lint_files_left_out": "true", "repository_lint": "false", "tests": "false",
           "enroll_publish_tests": "false", "controls": "false", "lps_pin": "false", "theories": "false",
           "checker_repin": "false", "runner_repin": "false", "stream_tools": "false",
           "cluster_tests": "false", "cluster_legs": "[]", "made_from": "false", "made_from_proofs": "[]",
           "public_rows": "false", "outside_inputs": "false", "corpus_rows": "false", "checker": "", "hold": "none",
           "gateway_scripts": "false", "private_ids": "false",
           "do_not_merge": "false", "archive_judge": "base", "archive_scope": "pr", "archive_names": "[]", "fork": "",
           "planned": "0", **route_outputs("base")}
    out.update(given)
    return out


def joined(**given):
    """needs.archive_join.outputs of a run that lists no archive and whose base's tools judge, but as GIVEN."""
    return {**NO_ARCHIVE, "archive_judge": "base", "archive_base": "false", **given}


def archive_needs(plan=None, join=None, **results):
    """The needs of an archive job: the plan's outputs as PLAN gives them (plan_outputs), which the keys job's are too,
    archive_join's as JOIN gives them (joined), and each job's result success but as RESULTS ({job, `__` for `-`: its
    result}) gives it."""
    outputs = plan_outputs(**(plan or {}))
    needs = {"plan": {"result": "success", "outputs": outputs},
             "keys": {"result": "success", "outputs": outputs},
             "archive-drafts": {"result": "success", "outputs": {}},
             "archive_facts": {"result": "success", "outputs": {}},
             "archive_join": {"result": "success", "outputs": joined(**(join or {}))}}
    for name, result in results.items():
        needs[name.replace("__", "-")]["result"] = result
    return needs


def legs(*groups):
    """archive_join's archive_legs of a leg for each of GROUPS, each leg pinning the archives of its group's projects."""
    return json.dumps([{"index": i, "pins": [{"release": "enroll-%s-0123456789ab" % p, "file": p + "-bin.tar.zst",
                                              "sha256": "0b" * 32} for p in group]} for i, group in enumerate(groups)])


def leg(*projects):
    """archive_join's archive_legs of one leg that pins PROJECTS' archives."""
    return legs(projects)


def required_run(test, wf, given, github, job_run=JobRun):
    """(exit status, output, the run) of WF's job required, run whole (JOB_RUN) for the run of GITHUB that plans no
    harness: each need skipped with no outputs, but plan, lint, rekey and release_window passed and queue_run having
    checked nothing, then each need as GIVEN ({need: its result, its outputs or both}) gives it; lint_records ended as
    lint did, keys as the plan did (it starts after a plan that passed alone), with the plan's outputs where GIVEN
    gives it none (plan_outputs holds both jobs'), and main's ratchet (unread_tables), the call of the model gateway's
    jobs (gateway_model, where WF has that job: the public repository's pr.yml, the cut of this one, does not) and
    archive_facts passed wherever their if: starts them, unless GIVEN gives their result."""
    jobs = wf["jobs"]
    needs = {n: {"result": "skipped", "outputs": {}} for n in needs_of(jobs["required"])}
    for n in ("plan", "lint", "rekey", "release_window"):
        needs[n]["result"] = "success"
    needs["queue_run"]["outputs"] = {"checked": ""}
    for n, ended in given.items():
        needs[n].update(ended)
    if "result" not in given.get("lint_records", {}):
        needs["lint_records"]["result"] = needs["lint"]["result"]
    if "keys" in needs:
        if "result" not in given.get("keys", {}):
            needs["keys"]["result"] = "success" if needs["plan"]["result"] == "success" else "skipped"
        if "outputs" not in given.get("keys", {}):
            needs["keys"]["outputs"] = needs["plan"]["outputs"]
    for n in ("unread_tables", "gateway_model", "archive_facts"):
        if n in jobs and "result" not in given.get(n, {}):
            needs[n]["result"] = "success" if job_starts(jobs[n], needs, github) else "skipped"
    ws = tempfile.mkdtemp(prefix="oft-required-")
    test.addCleanup(shutil.rmtree, ws)
    run = job_run(test, wf, "required", {"github": github, "needs": needs}, ws)
    rc, out = run.run()
    return rc, out, run


def run_required(test, wf, projects="[]", drafts="skipped", check="skipped", **given):
    """(exit status, output, the run) of the job required of WF (pr.yml), run whole (every step whose if: holds, in
    order, but for the stall guard's start, as JobRun runs a job) for a pull request into main of a branch of this
    repository that plans no harness: archive_join listing
    the archives of PROJECTS (in one leg, zlib's), archive-drafts and archive_check ending DRAFTS and CHECK, and the
    needs context as GIVEN changes it (<job>_result, `__` for `-`, a need's result; a name of ARCHIVE_OUTPUTS or
    JUDGE_OUTPUTS an output of archive_join; any other name a plan output)."""
    test.assertLessEqual({"archive-drafts", "archive_check", "archive_join"}, set(wf["jobs"]["required"]["needs"]))
    archive = set(ARCHIVE_OUTPUTS) | set(JUDGE_OUTPUTS)
    ended = {"plan": {"outputs": plan_outputs(**{k: v for k, v in given.items()
                                                 if not k.endswith("_result") and k not in archive})},
             "archive_join": {"result": "success", "outputs": joined(**{
                 "archive_projects": projects, "archive_legs": "[]" if projects == "[]" else leg("zlib"),
                 **{k: v for k, v in given.items() if k in archive}})}}
    for k, v in given.items():
        if k.endswith("_result"):
            ended.setdefault(k[:-len("_result")].replace("__", "-"), {})["result"] = v
    ended.setdefault("archive-drafts", {})["result"] = drafts
    ended.setdefault("archive_check", {})["result"] = check
    return required_run(test, wf, ended, pull_request("b" * 40, "c" * 40))


def job_legs(test, wf, job_name, scope, where, origin=None, artifacts=None, only=None):
    """[(exit status, output, the run)] of each leg of WF's job JOB_NAME, a matrix GitHub expands over SCOPE ({github,
    needs}), each leg run whole as a runner runs it (JobRun), in a workspace of its own under WHERE, with SCOPE and the
    leg's matrix, ORIGIN and ARTIFACTS; with ONLY, the legs ONLY(leg) holds alone."""
    matrix = (wf["jobs"][job_name].get("strategy") or {}).get("matrix")
    test.assertIsInstance(matrix, dict, "%s is no matrix" % job_name)
    (key, expr), = matrix.items()
    runs = []
    for one in evaluate(expr, scope):
        if only is not None and not only(one):
            continue
        ws = tempfile.mkdtemp(prefix="ws-", dir=where)
        job = JobRun(test, wf, job_name, dict(scope, matrix={key: one}), ws, origin=origin, artifacts=artifacts)
        rc, out = job.run()
        runs.append((rc, out, job))
    return runs


def verdict_steps(wf):
    """The steps of WF's job archive_check that run archive_check.py check, in order: the base's tools' verdict, then
    the judging tools'."""
    return [s for s in wf["jobs"]["archive_check"]["steps"] if "archive_check.py check" in (s.get("run") or "")]


def judges(wf, outputs):
    """The tools whose verdict each leg of WF's job archive_check gives, in order (`base` where its base's tools'
    verdict step runs, then its env TOOLS, as GitHub gives it, where its judging tools' step runs), or None where GitHub
    does not start the job, in a run whose archive_join gave OUTPUTS (its other outputs joined') and whose plan and
    archive-drafts passed."""
    needs = archive_needs(join=outputs)
    job = wf["jobs"]["archive_check"]
    if not job_starts(job, {n: needs[n] for n in job["needs"]}):
        return None
    scope = {"github": pull_request("b" * 40, "c" * 40), "needs": needs}
    base, judging = verdict_steps(wf)
    return (["base"] if runs(base.get("if"), scope) else []) \
        + ([helpers.gh_text(render(job["env"]["TOOLS"], scope))] if runs(judging.get("if"), scope) else [])


def judged_by(wf, run):
    """archive_join's outputs JUDGE_OUTPUTS of WF (pr.yml) after RUN, a run of that job (JobRun); each "" when RUN is
    None (GitHub did not start the job)."""
    given = job_outputs(wf, "archive_join", run) if run is not None else {}
    return {name: given.get(name, "") for name in JUDGE_OUTPUTS}


def judge_commit(test, wf, judge, base, sha):
    """The commit whose tools a leg of WF's job archive_check checks out and runs for its judging tools' verdict: its
    judge step's output, in a merge queue group's run whose own commit is SHA, whose plan named the base BASE and whose
    archive_join named the judging tools JUDGE (archive_judge)."""
    (key, _expr), = wf["jobs"]["archive_check"]["strategy"]["matrix"].items()
    ws = tempfile.mkdtemp(prefix="oft-judge-")
    test.addCleanup(shutil.rmtree, ws)
    needs = archive_needs(plan=dict(base=base), join=dict(archive_judge=judge, archive_projects='["zlib"]',
                                                          archive_legs=leg("zlib")))
    run = JobRun(test, wf, "archive_check", {"github": merge_group(base, sha), "needs": needs,
                                             "matrix": {key: json.loads(leg("zlib"))[0]}}, ws)
    rc, out = run.run(ids={"judge"})
    test.assertEqual(rc, 0, out)
    return run.scope["steps"]["judge"]["outputs"].get("commit")


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
class Jobs(unittest.TestCase):
    """The jobs as pr.yml writes them: who holds the write token, what each needs and when each runs, required's
    verdict, fetch-drafts.yml's prefix and pr-steps.sh."""

    def setUp(self):
        self.wf = load("pr.yml")
        self.jobs = self.wf["jobs"]

    def test_archive_join_outputs_the_projects_the_legs_and_the_kept_pins(self):
        # the archive outputs that the later jobs read are archive_join's (D35 (6)), and the plan job declares none
        outputs = self.jobs["archive_join"]["outputs"]
        for name in ARCHIVE_OUTPUTS + JUDGE_OUTPUTS:
            self.assertIn(name, outputs)
            self.assertRegex(str(outputs[name]), r"^\$\{\{\s*steps\.[A-Za-z0-9_-]+\.outputs\.%s\s*\}\}$" % name)
        self.assertEqual(set(ARCHIVE_OUTPUTS) & set(self.jobs["plan"]["outputs"]), set())

    def test_only_the_two_calls_of_fetch_drafts_have_contents_write(self):
        # the trust boundary (tools/oft/README.md, "The trust boundary"): the write token goes to fetch-drafts.yml's
        # calls alone, which run no script of the tree (fetch-drafts.yml's header says so)
        writers = {n for n, j in self.jobs.items() if (j.get("permissions") or {}).get("contents") == "write"}
        self.assertEqual(writers, {"fetch-drafts", "archive-drafts"})
        for name in writers:
            self.assertEqual(self.jobs[name].get("uses"), FETCH_DRAFTS, name)

    def test_archive_drafts_fetches_the_archive_legs_with_the_write_token_alone(self):
        self.assertIn("archive-drafts", self.jobs)
        job = self.jobs["archive-drafts"]
        self.assertEqual(job.get("uses"), FETCH_DRAFTS)
        self.assertEqual(job.get("permissions"), {"contents": "write"})
        self.assertEqual(sorted(job["needs"]), ["archive_facts", "archive_join", "plan"])
        self.assertEqual(helpers.gh_text((job.get("with") or {}).get("prefix")), "archive")
        # it runs when plan, archive_join and archive_facts passed and the join listed an archive, on no draft:
        # whatever the label (the check is cheap and no proof's), and whether or not the checks of record are
        # elsewhere; it waits for no lint (Dispatch issue OSSV-1029, P1), and a failed or skipped archive_facts, the
        # copyleft rules of the plan's tools over the head's facts, stops the download (P3)
        for plan in ("success", "failure", "cancelled"):
            for join in ("success", "failure", "skipped"):
                for legs in ("[]", leg("zlib")):
                    for hold in ("none", "label", "draft"):
                        for elsewhere in ("false", "true"):
                            for facts in ("success", "failure", "skipped"):
                                needs = {"plan": {"result": plan, "outputs": plan_outputs(
                                             hold=hold, checked_elsewhere=elsewhere)},
                                         "archive_join": {"result": join, "outputs": joined(
                                             archive_legs=legs,
                                             archive_projects="[]" if legs == "[]" else '["zlib"]')},
                                         "archive_facts": {"result": facts, "outputs": {}}}
                                with self.subTest(plan=plan, join=join, legs=legs, hold=hold, elsewhere=elsewhere,
                                                  archive_facts=facts):
                                    self.assertEqual(job_starts(job, needs),
                                                     plan == "success" and hold != "draft" and join == "success"
                                                     and legs != "[]" and facts == "success")

    def test_archive_facts_reads_the_contents_alone_and_runs_wherever_the_plan_lists_a_project(self):
        # P3 of Dispatch issue OSSV-1029's plan: it needs the plan alone and holds contents: read and no other
        # permission; it runs once the plan passed and listed a project (archive_names), whatever the hold (a draft
        # too, as archive_head) and the judge; it uploads nothing and saves no cache (checkout and setup-python alone)
        job = self.jobs["archive_facts"]
        self.assertEqual((needs_of(job), job.get("permissions")), (["plan"], {"contents": "read"}))
        self.assertNotIn("uses", job)
        self.assertEqual(sorted({str(s["uses"]).split("@")[0] for s in job["steps"] if "uses" in s}),
                         ["actions/checkout", "actions/setup-python"])
        for plan in ("success", "failure", "cancelled"):
            for names in ("[]", '["zlib"]'):
                for hold in ("none", "label", "draft"):
                    for judge in ("base", "head"):
                        needs = {"plan": {"result": plan, "outputs": plan_outputs(hold=hold, archive_names=names,
                                                                                  archive_judge=judge)}}
                        with self.subTest(plan=plan, archive_names=names, hold=hold, archive_judge=judge):
                            self.assertEqual(job_starts(job, needs), plan == "success" and names != "[]")

    def test_required_wants_archive_facts_exactly_where_the_plan_lists_a_project(self):
        # a draft too, since archive_facts runs on one: passed where archive_names lists a project, skipped where it
        # lists none, and any other result fails required, naming the job
        draft = dict(hold="draft", lint_result="skipped", rekey_result="skipped")
        for names, facts, want in (("[]", "skipped", 0), ('["zlib"]', "success", 0), ("[]", "success", 1),
                                   ('["zlib"]', "skipped", 1), ('["zlib"]', "failure", 1), ('["zlib"]', "cancelled", 1)):
            for case, given in (("a run", {}), ("a draft", draft)):
                with self.subTest(archive_names=names, archive_facts=facts, case=case):
                    rc, out = self.required("[]", archive_names=names, archive_facts_result=facts, **given)
                    self.assertEqual(rc, want, out)
                    if want:
                        self.assertTrue([e for e in out.splitlines() if e.startswith("::error::")
                                         and "archive_facts" in e], out)

    def test_after_a_failed_lint_each_verdict_step_after_the_collecting_step_names_its_job_s_failure(self):
        # P6 of Dispatch issue OSSV-1029: the collecting step ends at a failed lint, and the verdict steps after it
        # still run, as the runner runs them (JobRun, each step's if: as GitHub reads it), each naming its own job's
        # failure: the archive step archive_facts', and rule D11's, corpus_rows', release_window's and gateway_scripts'
        # (on the internal tree, marked by tools/publish/withheld.yaml: the public repository's pr.yml, the cut of this
        # one, has no gateway_scripts job, and the cut removes tools/publish/)
        gateway = os.path.isfile(os.path.join(REPO, "tools", "publish", "withheld.yaml"))
        rc, out = self.required("[]", lint_result="failure", archive_names='["zlib"]', archive_facts_result="failure",
                                rekey_result="failure", corpus_rows="true", corpus_rows_result="failure",
                                release_window_result="failure",
                                **(dict(gateway_scripts="true", gateway_scripts_result="failure") if gateway else {}))
        self.assertEqual(rc, 1, out)
        errors = [line for line in out.splitlines() if line.startswith("::error::")]
        for said in ("lint failed",
                     "archive_facts, lint's schema and records rules by the plan's tools over the head's facts: "
                     "failure, not success",
                     "the re-key guard (job rekey, rule D11) did not pass (failure): its log says why",
                     "the rows check (job corpus_rows) did not pass (failure) for a change that touches "
                     "dev/stream/data/corpus-checks.tsv: its log says why",
                     "the release-window rule (job release_window) did not pass (failure): its log says why") + ((
                     "the change touches what the gateway's scripts read, and the gateway_scripts job did not pass "
                     "(failure): its log says why",) if gateway else ()):
            self.assertIn("::error::" + said, errors, out)

    def test_after_a_failed_plan_no_verdict_step_after_the_collecting_step_names_a_job_that_only_skipped(self):
        # P2 of Dispatch issue OSSV-1029: the plan job's paths step refuses a path after the steps hold, base, pr_head
        # and plan set their outputs, so the plan fails with those outputs alone and every other job skips; the
        # verdict steps after the collecting step (the archive step, rule D11's, corpus_rows', release_window's and
        # gateway_scripts') skip too (their if:), and the condition-judged jobs' step names the plan's failure (the review
        # of #4597, round 2)
        left = {"hold": "none", "do_not_merge": "false", "base": "b" * 40, "routed": "true", "pr_head": "c" * 40,
                "planned": "0", "tools": "base"}
        given = {n: {"result": "skipped"} for n in needs_of(self.jobs["required"])}
        given["plan"] = {"result": "failure", "outputs": {k: left.get(k, "") for k in self.jobs["plan"]["outputs"]}}
        rc, out, _run = required_run(self, self.wf, given, pull_request("b" * 40, "c" * 40))
        self.assertEqual(rc, 1, out)
        errors = [line for line in out.splitlines() if line.startswith("::error::")]
        self.assertIn("::error::the plan failed", errors, out)
        self.assertTrue([e for e in errors if e.startswith("::error::the plan failed (failure): ")], out)
        for job in ("archive_join", "rekey", "corpus_rows", "release_window", "gateway_scripts"):
            self.assertEqual([e for e in errors if job in e], [], out)

    def test_archive_check_reads_the_contents_alone_after_the_archives(self):
        self.assertIn("archive_check", self.jobs)
        job = self.jobs["archive_check"]
        self.assertEqual(job.get("permissions"), {"contents": "read"})
        self.assertEqual(sorted(job["needs"]), ["archive-drafts", "archive_join", "plan"])
        # it runs once archive-drafts fetched the archives of the projects archive_join listed, on no draft, and never
        # otherwise
        for plan, drafts in (("success", "success"), ("success", "failure"), ("success", "cancelled"),
                             ("success", "skipped"), ("failure", "skipped")):
            for projects in ("[]", '["zlib"]'):
                for hold in ("none", "label", "draft"):
                    for elsewhere in ("false", "true"):
                        needs = archive_needs(plan=dict(hold=hold, checked_elsewhere=elsewhere),
                                              join=dict(archive_projects=projects,
                                                        archive_legs="[]" if projects == "[]" else leg("zlib")),
                                              archive__drafts=drafts)
                        needs["plan"]["result"] = plan
                        with self.subTest(plan=plan, drafts=drafts, projects=projects, hold=hold,
                                          elsewhere=elsewhere):
                            self.assertEqual(job_starts(job, needs),
                                             drafts == "success" and projects != "[]" and hold != "draft")

    def required(self, projects="[]", drafts="skipped", check="skipped", **given):
        """(exit status, output) of required, run whole for this run (run_required)."""
        return run_required(self, self.wf, projects, drafts, check, **given)[:2]

    def test_required_needs_the_archive_jobs(self):
        # archive-drafts and archive_check, whose legs give both verdicts
        self.assertLessEqual({"archive-drafts", "archive_check"}, set(self.jobs["required"]["needs"]))

    def test_required_passes_a_change_that_lists_no_archive(self):
        rc, out = self.required("[]")
        self.assertEqual(rc, 0, out)

    def test_required_fails_an_empty_archive_projects(self):
        # a join that passes writes archive_projects as a JSON list, so an empty value is no answer: required fails
        # with an error, and does not read it as a list of no archive
        rc, out = self.required("")
        self.assertEqual(rc, 1, out)
        self.assertTrue([e for e in out.splitlines() if e.startswith("::error::")], out)

    def test_required_fails_when_a_project_was_listed_and_archive_check_did_not_pass(self):
        rc, out = self.required('["zlib"]', "success", "success")
        self.assertEqual(rc, 0, out)
        for drafts, check in (("success", "failure"), ("success", "cancelled"), ("success", "skipped"),
                              ("failure", "skipped"), ("skipped", "skipped")):
            with self.subTest(drafts=drafts, check=check):
                rc, out = self.required('["zlib"]', drafts, check)
                self.assertEqual(rc, 1, out)
                self.assertIn("archive_check", out)

    def test_required_wants_archive_check_whatever_the_hold_or_the_checks_of_record(self):
        # the archive jobs carry no hold or checked_elsewhere term: a check held for the label, and parts checked
        # elsewhere, still want archive_check to have passed
        for name, given in (("no label check", dict(hold="label")),
                            ("checked elsewhere", dict(checked_elsewhere="true", units="3", planned="3",
                                                       checked_elsewhere_note="the check of record: a VM run"))):
            for check, want in (("success", 0), ("failure", 1)):
                with self.subTest(case=name, check=check):
                    rc, out = self.required('["zlib"]', "success", check, **given)
                    self.assertEqual(rc, want, out)

    def test_a_draft_skips_both_jobs_and_its_draft_loop_lists_them(self):
        # the draft loop lists every archive job after the join: archive-drafts and archive_check, each of which fails
        # the step where it ran and failed or was cancelled, and passes it where it ran and passed
        draft = dict(hold="draft", lint_result="skipped", rekey_result="skipped")
        rc, out = self.required('["zlib"]', "skipped", "skipped", **draft)
        self.assertEqual(rc, 0, out)
        self.assertIn("lint skipped: a draft", out)
        for job, drafts, check in (("archive-drafts", "success", "skipped"),
                                   ("archive_check", "skipped", "success")):
            with self.subTest(ran=job):
                rc, out = self.required('["zlib"]', drafts, check, **draft)
                self.assertEqual(rc, 0, out)
                self.assertIn("lint skipped: a draft", out)
        for job, drafts, check in (("archive-drafts", "failure", "skipped"),
                                   ("archive_check", "skipped", "cancelled")):
            with self.subTest(ran=job, passed=False):
                rc, out = self.required('["zlib"]', drafts, check, **draft)
                self.assertEqual(rc, 1, out)
                self.assertIn("::error::a draft, yet %s ran" % job, out)

    def test_required_names_a_shared_path_for_which_the_merge_queue_group_checks_every_project(self):
        # a run that is no merge queue group's, of a change that touches a path the check of every project's archive
        # reads (the plan's archive_every): its summary and its log say once that the merge queue group checks every
        # project's binary archive because of that path, whether the paths routed a project or not, on a draft too, and
        # its verdict is the one without the path; with no such path, neither says it
        path = "tools/publish/withheld.yaml"
        draft = dict(hold="draft", lint_result="skipped", rekey_result="skipped")
        for name, args, given, want in (("no project", ("[]",), {}, 0),
                                        ("a project checked", ('["zlib"]', "success", "success"), {}, 0),
                                        ("a project that failed", ('["zlib"]', "success", "failure"), {}, 1),
                                        ("a draft", ('["zlib"]',), draft, 0)):
            for every in (path, ""):
                with self.subTest(case=name, archive_every=every):
                    rc, out, job = run_required(self, self.wf, *args, archive_every=every, **given)
                    self.assertEqual(rc, want, out)
                    summary = "".join(job.summary)
                    if every:
                        [said] = [line for line in out.splitlines() if path in line]
                        self.assertIn("merge queue group", said)
                        self.assertIn("every project", said)
                        self.assertEqual([line for line in summary.splitlines() if path in line], [said])
                    else:
                        self.assertNotIn("every project", out)
                        self.assertNotIn("every project", summary)

    def test_required_reads_the_matrix_result(self):
        # archive_check is a matrix over archive_join's archive_legs, leg for leg as archive-drafts' matrix, and
        # required reads its result as GitHub gives a matrix job's: success when every leg passed, failure when one
        # failed, and cancelled when one was cancelled and none failed
        planned = legs(("libdiginet",), ("zlib",))
        needs = archive_needs(join=dict(archive_projects='["libdiginet", "zlib"]', archive_legs=planned))
        (key, expr), = self.jobs["archive_check"]["strategy"]["matrix"].items()
        (drafts_key, drafts_expr), = self.jobs["archive-drafts"]["strategy"]["matrix"].items()
        self.assertEqual(key, drafts_key)
        self.assertEqual(evaluate(expr, {"needs": needs}), evaluate(drafts_expr, {"needs": needs}))
        self.assertEqual(evaluate(expr, {"needs": needs}), json.loads(planned))
        for results in (("success", "success"), ("success", "failure"), ("failure", "success"),
                        ("success", "cancelled"), ("cancelled", "failure")):
            result = next((r for r in ("failure", "cancelled") if r in results), "success")
            with self.subTest(legs=results):
                rc, out = self.required('["libdiginet", "zlib"]', "success", result)
                self.assertEqual(rc, 0 if result == "success" else 1, out)

    def test_pr_steps_records_and_judges_both_jobs(self):
        # and, since D35 (6), archive_head and archive_join, and archive_facts (OSSV-1029's P3): each is judged, decided
        # and recorded, and the join's outputs, and the plan's archive_names, have a stand-in that plans no archive (an
        # output with no stand-in reads as '', and '' != '[]' would start archive-drafts, or archive_facts, in the
        # rehearsal)
        with open(PR_STEPS, encoding="utf-8") as f:
            text = f.read()
        judged = re.findall(r'^JUDGED_PR\+?="([^"]*)"$', text, re.M)
        self.assertTrue(judged)
        # pr-steps.sh writes the list as one assignment and += lines
        self.assertLessEqual({"archive-drafts", "archive_check", "archive_head", "archive_facts", "archive_join"},
                             set(" ".join(judged).split()))
        self.assertLessEqual({"archive_head", "archive_facts", "archive_join"}, set(self.jobs["required"]["needs"]))
        # a result for every job required needs, which its collecting step reads
        recorded = set(re.findall(r"^\s*record ([A-Za-z0-9_-]+) ", text, re.M))
        # and each job of the loop over the jobs the rehearsal never runs, which records "$job"
        loop = re.search(r"^for job in ((?:[^;\n]|\\\n)*); do\n((?:(?!done$).*\n)*?)done$", text, re.M)
        self.assertIsNotNone(loop)
        never_run = set(loop.group(1).replace("\\\n", " ").split())
        if re.search(r'^\s*record "\$job" ', loop.group(2), re.M):
            recorded |= never_run
        for job in self.jobs["required"]["needs"]:
            self.assertIn(job, recorded)
        decided = set(re.findall(r"^decide ([A-Za-z0-9_-]+)$", text, re.M))
        if re.search(r'^\s*decide "\$job"$', loop.group(2), re.M):
            decided |= never_run
        self.assertLessEqual({"archive_head", "archive_facts", "archive_join"}, decided)
        # judge.py's source, the heredoc that holds STAND_INS, parsed, and the value it gives STAND_INS
        at = text.index("STAND_INS = ")
        source = text[text.rindex("<<'PY'\n", 0, at) + len("<<'PY'\n"):text.index("\nPY\n", at)]
        [stand_ins] = [ast.literal_eval(node.value) for node in ast.parse(source).body if isinstance(node, ast.Assign)
                       and [getattr(t, "id", None) for t in node.targets] == ["STAND_INS"]]
        self.assertTrue([step for step, outputs in (stand_ins.get("archive_join") or {}).items()
                         if outputs.get("archive_projects") == "[]" and outputs.get("archive_legs") == "[]"], stand_ins)
        [names_step] = [step for step, outputs in (stand_ins.get("plan") or {}).items() if "archive_names" in outputs]
        self.assertEqual(stand_ins["plan"][names_step]["archive_names"], "[]", stand_ins)

    # Which tools judge (D26): each leg of archive_check gives the base's tools' verdict first exactly where
    # archive_base is true, then the judging tools' (archive_judge); required wants the job to pass, and names each
    # verdict

    def checked(self, check="success", **given):
        """(exit status, output, the run) of required for a merge queue group's plan that listed zlib, archive_judge
        head and archive_base true unless GIVEN says otherwise, archive-drafts having passed and archive_check ending
        CHECK."""
        given = dict(dict(archive_judge="head", archive_base="true"), **given)
        return run_required(self, self.wf, '["zlib"]', "success", check, **given)

    def test_required_wants_archive_check_to_pass_and_names_each_verdict(self):
        # archive_base true: each leg gives the base's tools' verdict, then the merge commit's; false: the judging
        # tools' alone, the base's on a pull request's run or the merge commit's in a group. With archive_check passed
        # the summary names each verdict's tools; a failed, cancelled or skipped archive_check fails required with an
        # error that names archive_check and each verdict's tools
        for base_judges, judge, named in (("true", "head", ("the base's tools", "the merge commit's tools")),
                                          ("false", "head", ("the merge commit's tools",)),
                                          ("false", "base", ("the base's tools",))):
            with self.subTest(archive_base=base_judges, archive_judge=judge):
                rc, out, job = self.checked(archive_base=base_judges, archive_judge=judge)
                self.assertEqual(rc, 0, out)
                [said] = [line for line in "".join(job.summary).splitlines() if "binary archives checked" in line]
                self.assertEqual([n for n in ("the base's tools", "the merge commit's tools") if n in said],
                                 list(named), said)
                for check in ("failure", "cancelled", "skipped"):
                    with self.subTest(archive_check=check):
                        rc, out, _job = self.checked(check=check, archive_base=base_judges, archive_judge=judge)
                        self.assertEqual(rc, 1, out)
                        [error] = [e for e in out.splitlines() if e.startswith("::error::archive_join listed")]
                        self.assertRegex(error, r"\barchive_check\b.*did not pass")
                        self.assertEqual([n for n in ("the base's tools", "the merge commit's tools") if n in error],
                                         list(named), error)

    def test_an_archive_base_or_archive_judge_that_is_no_answer_fails_required(self):
        # an archive_base that is neither true nor false, or an archive_judge that is neither base nor head
        for name, given in (("archive_base", dict(archive_base="")), ("archive_base", dict(archive_base="yes")),
                            ("archive_judge", dict(archive_judge="")), ("archive_judge", dict(archive_judge="Head"))):
            with self.subTest(**{name: given[name]}):
                rc, out, _job = self.checked(**given)
                self.assertEqual(rc, 1, out)
                self.assertTrue([e for e in out.splitlines() if e.startswith("::error::") and name in e], out)

    def test_archive_check_is_a_read_token_matrix_whose_base_verdict_runs_where_archive_base_is_true(self):
        # one job, contents: read, a matrix over archive_join's archive_legs whose legs all run to the end; its judge
        # step reads TOOLS (archive_join's archive_judge) from the job's env and the base commit from the plan, and the
        # kept pins come from archive_join. Each leg checks out the base's tools (no if:, as every checkout of base/
        # after its guard, test_pr_scripts.BaseFromPlan), gives the base's tools' verdict exactly where archive_base is
        # true, and the judging tools' verdict wherever it starts
        job = self.jobs["archive_check"]
        self.assertNotIn("uses", job)
        self.assertEqual(job.get("permissions"), {"contents": "read"})
        self.assertEqual(sorted(job["needs"]), ["archive-drafts", "archive_join", "plan"])
        self.assertEqual(" ".join(str(job["strategy"]["matrix"]["leg"]).split()),
                         "${{ fromJSON(needs.archive_join.outputs.archive_legs) }}")
        self.assertIs(job["strategy"].get("fail-fast"), False)
        [judge] = [s for s in job["steps"] if s.get("id") == "judge"]
        self.assertEqual(judge["env"], {"BASE": "${{ needs.plan.outputs.base }}"})
        self.assertEqual(job["env"]["TOOLS"], "${{ needs.archive_join.outputs.archive_judge }}")
        self.assertEqual(job["env"]["KEPT"], "${{ needs.archive_join.outputs.archive_kept }}")
        [base_checkout] = [s for s in job["steps"] if step_key(s) == "actions/checkout base"]
        base, _judging = verdict_steps(self.wf)
        self.assertEqual(base_checkout["with"]["ref"], "${{ needs.plan.outputs.base }}")
        self.assertNotIn("if", base_checkout)
        self.assertEqual(base.get("if"), "needs.archive_join.outputs.archive_base == 'true'")
        for judging in ("base", "head"):
            for base_judges, want in (("true", ["base", judging]), ("false", [judging]), ("", [judging])):
                with self.subTest(archive_judge=judging, archive_base=base_judges):
                    self.assertEqual(judges(self.wf, joined(archive_projects='["zlib"]', archive_legs=leg("zlib"),
                                                            archive_judge=judging, archive_base=base_judges)), want)
        self.assertIsNone(judges(self.wf, joined(archive_base="true")))

    def test_the_two_verdicts_are_one_text_but_for_their_tools_the_base_first(self):
        # the base's tools' verdict and the judging tools' are one run text but for the tools' checkout (base/,
        # judge/; their trees under RUNNER_TEMP too) and the words that name them; the base's step runs where
        # archive_base is true, before the judging tools' step, which has no if: (the implied success()), so that it
        # runs only once every step before it passed: the judging tools can add a failure and never remove one. The
        # base's checkout is the judging tools' but for its path and its ref (the plan's base); neither has an if:
        job = self.jobs["archive_check"]
        base, judging = verdict_steps(self.wf)
        self.assertEqual(" ".join(str(base.get("if")).split()), "needs.archive_join.outputs.archive_base == 'true'")
        self.assertNotIn("if", judging)
        self.assertNotIn("continue-on-error", base)
        self.assertLess(job["steps"].index(base), job["steps"].index(judging))
        self.assertEqual(base["run"].replace("base/", "judge/").replace('by="the base\'s tools"',
                                                                       'by="the ${TOOLS}\'s tools"'), judging["run"])
        self.assertNotEqual(base["run"], judging["run"])
        [base_checkout] = [s for s in job["steps"] if step_key(s) == "actions/checkout base"]
        [judge_checkout] = [s for s in job["steps"] if step_key(s) == "actions/checkout judge"]
        self.assertEqual(dict(base_checkout["with"], path="judge", ref=judge_checkout["with"]["ref"]),
                         judge_checkout["with"])
        self.assertNotIn("if", judge_checkout)

    def test_the_group_line_and_the_base_step_are_all_that_the_event_decides_in_the_archive_route(self):
        # D26 (6): in the archive route (the plan job's base and archive steps, archive-drafts, archive_check, and
        # required's step that reads them) the event decides two things alone: EVENT_BASE
        # with the base step, whose pull-request path reads the merge commit's first parent (PinKeptGroup runs both
        # paths: test_the_pull_request_and_merge_group_base_paths_give_the_same_base_commit), and the archive step's
        # GROUP line. Nothing else there reads the event's name (github.event_name, GITHUB_EVENT_NAME), the event
        # (github.event), or KIND and EVENT_BASE, which the workflow's env makes of it
        reads = re.compile(r"event_name|GITHUB_EVENT_NAME|github\.event\b|\bKIND\b|\bEVENT_BASE\b")
        steps = {s.get("id"): s for s in self.jobs["plan"]["steps"]}
        archive = steps["archive"]
        self.assertEqual(archive["env"]["GROUP"], "${{ github.event_name == 'merge_group' }}")
        self.assertEqual(reads.findall(json.dumps({k: v for k, v in archive["env"].items() if k != "GROUP"})), [])
        self.assertEqual(reads.findall(archive["run"]), [])
        for name in ("archive-drafts", "archive_check"):
            with self.subTest(job=name):
                self.assertEqual(reads.findall(json.dumps(self.jobs[name])), [])
        [step] = [s for s in self.jobs["required"]["steps"]
                  if "ARCHIVE_CHECK_RESULT" in (s.get("env") or {})]
        self.assertEqual(reads.findall(json.dumps(step)), [])
        self.assertIn("BASE_TOO", step["env"])


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
class FetchDraftsPrefix(unittest.TestCase):
    """fetch-drafts.yml's input prefix names the artifacts of a leg, <prefix>-<run>-<file>-<attempt>, so that the
    fetch-drafts legs (drafts, the default, which the other callers keep) and the archive-drafts legs (archive) of one
    run never write one artifact name; the name check takes those two prefixes and no other."""

    PIN = [{"release": "enroll-libreac-0123456789ab", "file": "libreac-bin.tar.zst",
            "sha256": hashlib.sha256(b"archive").hexdigest()}]

    def fetch(self, **inputs):
        """The fetch job's steps up to and with its step fetch, for PIN, with a gh that downloads the archive:
        (exit status, output, the step's outputs)."""
        wf = load("fetch-drafts.yml")
        declared = wf["on"]["workflow_call"]["inputs"]
        given = {k: helpers.gh_text((spec or {}).get("default", "")) for k, spec in declared.items()}
        given.update(pins=json.dumps(self.PIN), **inputs)
        ws = tempfile.mkdtemp(prefix="oft-fetch-drafts-")
        self.addCleanup(shutil.rmtree, ws)
        bin_dir = os.path.join(ws, "fake")
        os.mkdir(bin_dir)
        with open(os.path.join(bin_dir, "gh"), "w") as f:
            # gh release download TAG --repo R --pattern FILE --dir DIR
            f.write('#!/usr/bin/env bash\nprintf archive > "$9/$7"\n')
        os.chmod(os.path.join(bin_dir, "gh"), 0o755)
        steps = wf["jobs"]["fetch"]["steps"]
        last = [s.get("id") for s in steps].index("fetch")
        job = dict(wf["jobs"]["fetch"], steps=[s for s in steps[:last + 1] if "run" in s])
        doc = dict(wf, jobs={"fetch": job})
        run = JobRun(self, doc, "fetch", {"github": pull_request("b" * 40, "c" * 40), "inputs": given}, ws,
                     path_extra=(bin_dir,))
        rc, out = run.run()
        return rc, out, run.scope["steps"].get("fetch", {}).get("outputs", {})

    def test_the_prefix_is_drafts_unless_a_caller_says_archive(self):
        declared = load("fetch-drafts.yml")["on"]["workflow_call"]["inputs"]
        self.assertIn("prefix", declared)
        self.assertEqual(declared["prefix"].get("default"), "drafts")
        self.assertEqual(declared["prefix"].get("type"), "string")
        self.assertFalse(declared["prefix"].get("required", False))
        rc, out, outputs = self.fetch()
        self.assertEqual(rc, 0, out)
        self.assertEqual(outputs.get("name0"), "drafts-%s-libreac-bin.tar.zst-1" % RUN_ID)
        for prefix in ("drafts", "archive"):
            with self.subTest(prefix=prefix):
                rc, out, outputs = self.fetch(prefix=prefix)
                self.assertEqual(rc, 0, out)
                self.assertEqual(outputs.get("name0"), "%s-%s-libreac-bin.tar.zst-1" % (prefix, RUN_ID))

    def test_the_name_check_takes_drafts_and_archive_alone(self):
        for prefix in ("", "archives", "other", "drafts-x", "ARCHIVE", "archive/x", "../archive", "archive x"):
            with self.subTest(prefix=prefix):
                rc, out, outputs = self.fetch(prefix=prefix)
                self.assertEqual(rc, 1, out)
                self.assertNotIn("name0", outputs)

    def test_the_other_callers_pass_no_prefix(self):
        callers = []
        for name in sorted(f for f in os.listdir(WORKFLOWS) if f.endswith((".yml", ".yaml"))):
            for job_name, job in ((load(name) or {}).get("jobs") or {}).items():
                if job.get("uses") == FETCH_DRAFTS:
                    callers.append((name, job_name, (job.get("with") or {}).get("prefix")))
        self.assertIn(("pr.yml", "archive-drafts", "archive"), callers)
        others = [c for c in callers if c[:2] != ("pr.yml", "archive-drafts")]
        self.assertIn(("pr.yml", "fetch-drafts", None), others)
        self.assertGreaterEqual(len(others), 2, callers)
        self.assertEqual([c for c in others if c[2] is not None], [])


def bin_pin(project, other_sha=False):
    """The pin of PROJECT's binary archive in the routes of these tests (route, pin_item): a draft release of PROJECT,
    its <p>-bin.tar.zst and the sha256 of a text of its name; with OTHER_SHA, another sha256 of that release and
    file."""
    return {"release": "enroll-%s-0123456789ab" % project, "file": project + "-bin.tar.zst",
            "sha256": hashlib.sha256((project + (" another bin" if other_sha else " bin")).encode()).hexdigest()}


def archive_step_ids(test, wf, job="plan"):
    """The ids of JOB's steps (in WF, pr.yml) whose outputs archive_head's and archive_join's inputs are: the plan
    job's ROUTE_INPUTS, each after its plan step (PLAN_TOOLS_ONLY), whose tools the archive step reads, and the keys
    job's KEYS_ROUTE_INPUTS, each after its drafts step."""
    inputs, after = (ROUTE_INPUTS, "plan") if job == "plan" else (KEYS_ROUTE_INPUTS, "drafts")
    outputs, ids = wf["jobs"][job]["outputs"], set()
    for name in inputs:
        test.assertIn(name, outputs)
        m = re.fullmatch(r"\$\{\{\s*steps\.([A-Za-z0-9_-]+)\.outputs\.%s\s*\}\}" % name, str(outputs[name]))
        test.assertIsNotNone(m, outputs[name])
        ids.add(m.group(1))
    order = [s.get("id") for s in wf["jobs"][job]["steps"]]
    for i in ids:
        test.assertGreater(order.index(i), order.index(after), "after the %s step" % after)
    return ids



@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
class PlanStep(unittest.TestCase):
    """The archive route (D35), run as GitHub runs it, each job as a Linux runner runs it in a workspace of its own
    (route_chain): the plan job's checkout of head/, its base step and its archive step, the keys job's fork step after
    its drafts step, then archive_head and archive_join. Its rows hold what the route alone holds: which copy's
    archive_check.py routes (in the plan job the plan step's tools, the base's or the change's own; in a merge queue
    group the base's there
    and the merge commit's in archive_head, over a checkout of its own), with which arguments (head/'s base and head
    commits, and the scope of the step's GROUP: --scope group, with --every for the base's route, in a merge queue
    group's run, and --scope pr in any other), and the failures of the plan step and of archive_head. archive_join's
    rules over the two routes are ArchiveJoin's. Each copy's archive_check.py is route_origin's stand-in
    (ROUTE_CHECK), which prints the route that the row gives that copy (route_files) and logs which copy ran it, and
    with what arguments."""

    @classmethod
    def setUpClass(cls):
        # route_origin's commits, which each run_plan reads: a run only fetches from them, so one repository serves
        # every test of the class
        cls.origin_root = tempfile.mkdtemp(prefix="oft-plan-archive-origin-")
        cls.commits = route_origin(cls.origin_root)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.origin_root)

    def setUp(self):
        self.wf = load("pr.yml")
        self.root = tempfile.mkdtemp(prefix="oft-plan-archive-")
        self.addCleanup(shutil.rmtree, self.root)

    def run_plan(self, tools="base", base=None, head=None, event="pull_request", group=None, exits=None, pip_exit=0):
        """(exit status, output, archive_join's outputs ARCHIVE_OUTPUTS, the stand-ins' log) of the archive route for
        EVENT's run of route_origin's commits (self.commits): the plan job's checkout of head/, its base step and the
        steps that give archive_head and archive_join their inputs (archive_step_ids), the plan step having named the
        tools TOOLS, then archive_head and archive_join, each where GitHub starts it after the jobs before it
        (route_chain). The base's copy of the route prints BASE and the merge commit's HEAD (route_files: a route, or
        None for a route of no project); a copy that EXITS ({copy: its exit status}) names exits so, as a route that
        fails does; with GROUP, the step's GROUP is that text, as a run that measures every project sets it; PIP_EXIT
        is the exit status of the stand-in `python -m pip`. The exit status is 1 when one of the three jobs failed, the
        output theirs in turn, and the outputs "" where the join did not run. self.written: the outputs the plan's
        archive step and the join's step wrote; self.judged: archive_join's JUDGE_OUTPUTS; self.done: route_chain's;
        self.base and self.head: the commits."""
        root = tempfile.mkdtemp(dir=self.root)
        commits = self.commits
        self.base, self.head = commits["base"], commits["head"]
        env = dict(route_files(root, base, head), STAND_IN_PIP_EXIT=str(pip_exit),
                   **{"STAND_IN_%s_EXIT" % copy.upper(): str(code) for copy, code in (exits or {}).items()})
        wf, ids = self.wf, {"base"} | archive_step_ids(self, self.wf)
        if group is not None:
            plan = wf["jobs"]["plan"]
            steps = [dict(s, env=dict(s["env"], GROUP=group)) if s.get("id") in ids and "GROUP" in (s.get("env") or {})
                     else s for s in plan["steps"]]
            self.assertNotEqual(steps, plan["steps"], "no archive step has an env GROUP")
            wf = dict(wf, jobs=dict(wf["jobs"], plan=dict(plan, steps=steps)))
        done = self.done = route_chain(self, wf, root, event, commits, env, ids,
                                       seed={"plan": {"tools": tools, "deferred": "false"}})
        joined_run = done["archive_join"][3]
        outputs = {name: done["archive_join"][2].get(name, "") for name in ARCHIVE_OUTPUTS}
        self.judged = judged_by(wf, joined_run)
        self.written = dict(done["plan"][3].scope["steps"].get("archive", {}).get("outputs", {}))
        if joined_run:
            self.written.update(joined_run.scope["steps"].get("join", {}).get("outputs", {}))
        failed = [n for n in done if done[n][0] == "failure"]
        return 1 if failed else 0, "".join(done[n][1] for n in done), outputs, json_lines(env["STAND_IN_LOG"])

    def route_runs(self, calls):
        """{the copy that ran it (base or head): its arguments} of each run of archive_check.py in CALLS, the
        stand-ins' log: one run each at most."""
        runs = [(c["copy"], c["argv"]) for c in calls]
        self.assertEqual(len(dict(runs)), len(runs), runs)
        return dict(runs)

    def pins(self, archive_legs):
        """The pins of every leg of ARCHIVE_LEGS, leg after leg, as archive-drafts gives them to fetch-drafts.yml: its
        matrix over archive_join's output and each leg's `pins`, each leg checked."""
        job = self.wf["jobs"]["archive-drafts"]
        matrix = job["strategy"]["matrix"]
        self.assertEqual(len(matrix), 1, matrix)
        (key, expr), = matrix.items()
        legs = evaluate(expr, {"needs": {"archive_join": {"outputs": {"archive_legs": archive_legs}}}})
        self.assertIsInstance(legs, list)
        self.assertLessEqual(len(legs), 256)
        out = []
        for one in legs:
            pins = json.loads(helpers.gh_text(render(job["with"]["pins"], {"matrix": {key: one}})))
            self.assertTrue(1 <= len(pins) <= 6, pins)
            out.extend(pins)
        return out

    def test_a_failing_base_route_fails_the_plan_step(self):
        # the base's route exits 1 (its inputs or its list failed: test_ci.ArchiveCheckRoute), in a pull request's run
        # and in a merge queue group's: the plan's archive step fails, with the route's own line in its log and an error
        # that names the base's route, and writes no piece of a route; no job after it runs, so no archive is planned
        # from the merge commit's route alone, and a change that makes the old tools' route fail cannot route itself
        for event in ("pull_request", "merge_group"):
            with self.subTest(event=event):
                rc, out, _outputs, calls = self.run_plan(event=event, base=route([["zlib", "changed"]]),
                                                         head=route([["zlib", "changed"]]), exits={"base": 1})
                self.assertEqual(rc, 1, out)
                self.assertIn("the stand-in archive_check.py of the base's tools exits 1", out.splitlines())
                errors = [e for e in out.splitlines() if e.startswith("::error::")]
                self.assertTrue([e for e in errors if "the base's archive_check.py route" in e], out)
                self.assertEqual([e for e in errors if "merge commit" in e], [], out)
                self.assertEqual(list(self.route_runs(calls)), ["base"])
                self.assertEqual([self.done[n][0] for n in ("archive_head", "archive_join")], ["skipped", "skipped"])
                self.assertEqual([k for k in self.written if k.startswith("archive_base_route")], [], self.written)

    def test_a_failing_install_of_the_merge_commits_packages_fails_the_step(self):
        # a merge queue group's archive_head installs the merge commit's tools/oft/requirements.txt, hash-pinned,
        # before its route runs: a pip that exits non-zero fails archive_head there, so that no code of the merge
        # commit's tools runs and no route is written; archive_join fails, naming archive_head's result, and writes
        # none of its outputs
        rc, out, _outputs, calls = self.run_plan(event="merge_group", base=route([["zlib", "changed"]]),
                                                 head=route([["zlib", "changed"]]), pip_exit=1)
        self.assertNotEqual(rc, 0, out)
        result, _said, written, run = self.done["archive_head"]
        self.assertEqual([c["argv"][:3] for c in python_runs(run)], [["-m", "pip", "install"]])
        self.assertEqual([c for c in calls if c["copy"] == "head"], [])
        self.assertEqual((result, [k for k, v in written.items() if v]), ("failure", []))
        self.assertEqual(self.done["archive_join"][0], "failure")
        self.assertTrue([e for e in out.splitlines() if e.startswith("::error::") and "archive_head" in e
                         and "failure" in e], out)
        for output in ARCHIVE_OUTPUTS:
            self.assertNotIn(output, self.written)

    def test_a_route_of_no_project_plans_no_archive(self):
        # the base's route routes no project: the three lists [] and no shared path; the route read head/'s base and
        # head commits, with a pull request's scope
        rc, out, outputs, calls = self.run_plan(base=route())
        self.assertEqual(rc, 0, out)
        self.assertEqual(outputs, NO_ARCHIVE)
        [routed] = calls
        self.assertEqual((routed["copy"], routed["tool"], routed["argv"][0]), ("base", "archive_check.py", "route"))
        plan = self.done["plan"][3]
        repo = os.path.realpath(os.path.join(routed["cwd"], routed["argv"][1]))
        self.assertEqual(repo, os.path.realpath(os.path.join(plan.ws, "head")))
        self.assertEqual([git(repo, "rev-parse", a + "^{commit}", env=plan.env) for a in routed["argv"][2:4]],
                         [self.base, self.head])
        self.assertEqual(routed["argv"][4:], ["--scope", "pr"])

    def test_the_step_runs_the_judging_tools(self):
        # the tools the plan step named: the base's, or the change's own for the change the migration pin names; the
        # route of that copy alone runs
        for tools in ("base", "head"):
            with self.subTest(tools=tools):
                rc, out, outputs, calls = self.run_plan(tools=tools, base=route([["zlib", "changed"]]),
                                                        head=route([["zlib", "changed"]]))
                self.assertEqual(rc, 0, out)
                self.assertEqual(list(self.route_runs(calls)), [tools])
                self.assertEqual(json.loads(outputs["archive_projects"]), ["zlib"])

    def test_tools_other_than_base_or_head_fail_the_join(self):
        # the plan step names the base's tools or the change's own: on a pull request (a merge queue group's run
        # judges with head whatever it names), any other value, none among them, runs no route; the plan's archive
        # step writes it as archive_judge, and archive_join fails with an error that names it and writes none of its
        # outputs
        for tools in ("", "other"):
            with self.subTest(tools=tools):
                rc, out, _outputs, calls = self.run_plan(tools=tools, base=route([["zlib", "changed"]]))
                self.assertEqual(rc, 1, out)
                self.assertTrue([e for e in out.splitlines()
                                 if e.startswith(f"::error::the plan answered archive_judge '{tools}'")], out)
                self.assertEqual(calls, [])
                self.assertEqual(self.written.get("archive_judge"), tools)
                for output in ARCHIVE_OUTPUTS:
                    self.assertNotIn(output, self.written)

    def test_archive_kept_lists_the_projects_whose_pin_is_kept(self):
        # the route says whether the change keeps each project's -bin pin: archive_projects lists them all, as
        # before, and archive_kept the kept ones, for which archive_check passes --pin-kept (R4's exception)
        for kept in ([], ["zlib"], ["libdiginet", "zlib"]):
            with self.subTest(kept=kept):
                base = route([[p, "kept" if p in kept else "changed"] for p in ("libdiginet", "zlib")])
                rc, out, outputs, _calls = self.run_plan(base=base)
                self.assertEqual(rc, 0, out)
                self.assertEqual(json.loads(outputs["archive_projects"]), ["libdiginet", "zlib"])
                self.assertEqual(json.loads(outputs["archive_kept"]), kept)
                self.assertEqual(len(self.pins(outputs["archive_legs"])), 2)

    def test_route_runs_with_the_scope_of_the_event(self):
        # a merge queue group's run routes with --scope group (a shared change checks every project there), a pull
        # request's and a push's with --scope pr (a shared change checks none of its own, and names its path); the scope
        # is the step's GROUP alone, so a run that sets GROUP to true (the scratch measurement of every project) routes
        # a pull request with --scope group, and as a merge queue group routes (D26, D35): the plan job runs the base's
        # route with --every, which pins every project (test_ci.ArchiveCheckRoute), and archive_head the merge commit's,
        # with the same other arguments. archive_head installs the merge commit's tools/oft/requirements.txt,
        # hash-pinned, before its route runs; no run of python in the plan job runs a file of head/. A run with --scope
        # pr routes with the plan step's tools (the base's here) in the plan job alone, and installs nothing
        for event, group, scope in (("pull_request", None, "pr"), ("merge_group", None, "group"), ("push", None, "pr"),
                                    ("pull_request", "true", "group"), ("merge_group", "false", "pr")):
            with self.subTest(event=event, group=group):
                rc, out, outputs, calls = self.run_plan(
                    event=event, group=group, head=route([["zlib", "kept"]]),
                    base=route([["zlib", "kept"]], pins=EVERY_PINS if scope == "group" else None))
                self.assertEqual(rc, 0, out)
                runs = self.route_runs(calls)
                plan, head = self.done["plan"][3], self.done["archive_head"][3]
                # the base step on a change that is not a release (a pull request's KIND here): this base holds no
                # tools/publish/pr_checkout.py, so the step runs none and keeps every file but the proof libraries,
                # saying so; then the archive step's route
                fallback = "::notice::the base's pr_checkout.py has no patterns plan"
                self.assertEqual(fallback in out, event == "pull_request", out)
                self.assertEqual([c["argv"][0] for c in python_runs(plan)], [os.path.join("base", CHECK_CODE)])
                self.assertFalse([c for c in python_runs(plan) if ran_from(c, os.path.join(plan.ws, "head"))])
                if scope == "group":
                    [pip, routed] = python_runs(head)
                    self.assertEqual(pip["argv"][:3], ["-m", "pip", "install"])
                    self.assertIn("--require-hashes", pip["argv"])
                    listed = os.path.join(pip["cwd"], pip["argv"][pip["argv"].index("-r") + 1])
                    self.assertTrue(os.path.samefile(listed, os.path.join(head.ws, "head", "tools", "oft",
                                                                          "requirements.txt")), pip)
                    self.assertEqual(routed["argv"][0], os.path.join("head", CHECK_CODE))
                else:
                    self.assertIsNone(head)
                self.assertEqual(sorted(runs), ["base", "head"] if scope == "group" else ["base"])
                self.assertEqual((runs["base"][0], runs["base"][4:]),
                                 ("route", ["--scope", scope] + (["--every"] if scope == "group" else [])))
                if scope == "group":
                    self.assertEqual(runs["head"], runs["base"][:6])
                self.assertEqual({n: outputs[n] for n in ("archive_projects", "archive_kept", "archive_every")},
                                 {"archive_projects": '["zlib"]', "archive_kept": '["zlib"]', "archive_every": ""})
                self.assertEqual(self.pins(outputs["archive_legs"]), [bin_pin("zlib")])

    def test_the_routes_every_gives_archive_every(self):
        # with --scope pr, a shared change gives the route's every, its first shared path: the step outputs the path
        # as archive_every, apart from the projects, and lists the projects the route routes (a hold's own project);
        # with none, it plans no archive
        path = "tools/publish/withheld.yaml"
        for projects in ([], ["libdiginet"]):
            with self.subTest(projects=projects):
                rc, out, outputs, _calls = self.run_plan(base=route([[p, "kept"] for p in projects], every=path))
                self.assertEqual(rc, 0, out)
                self.assertEqual(outputs["archive_every"], path)
                self.assertEqual([json.loads(outputs[n]) for n in ("archive_projects", "archive_kept")],
                                 [projects, projects])
                if projects:
                    self.assertEqual(self.pins(outputs["archive_legs"]), [bin_pin(p) for p in projects])
                else:
                    self.assertEqual(outputs["archive_legs"], "[]")
                self.assertTrue([line for line in out.splitlines() if path in line and "every project" in line], out)

    def test_the_base_steps_fetch_in_the_checkout_starts_no_maintenance(self):
        # the base step's `git worktree add` follows its fetch into head/. On git 2.56.1, maintenance that the fetch
        # starts prunes .git/worktrees/base, made and not yet locked (control run 49229266096), which failed this
        # class's test_the_routes_every_gives_archive_every in pr.yml's run 49215737927
        github = github_of("pull_request", self.commits["base"], self.commits["head"])
        job = JobRun(self, self.wf, "plan", {"github": github}, tempfile.mkdtemp(dir=self.root),
                     origin=self.commits["origin"])
        checkout_head(self, self.wf, job)
        trace = os.path.join(job.temp, "trace.jsonl")
        code, _ = job.shell('git -C head fetch --no-tags --depth=1 origin "%s"' % self.commits["base"],
                            {"GIT_TRACE2_EVENT": trace})
        self.assertEqual(code, 0, "".join(job.out))
        with open(trace) as f:
            events = [json.loads(line) for line in f]
        self.assertTrue([e for e in events if e["event"] == "start" and "fetch" in e["argv"]], events)
        self.assertEqual([e["argv"] for e in events if e["event"] == "child_start"
                          and ({"maintenance", "gc"} & set(e["argv"]))], [])

    # Which tools judge (D26)

    def assertPlanToolsAlone(self, event):
        """EVENT's run (no merge queue group's) routes and judges with the tools the plan step named, the base's or
        (the migration pin) the change's own: their route alone, with --scope pr, and archive_check with those tools;
        a change of the check's own code (the route's `tools`) brings in no base's tools on it."""
        for tools in ("base", "head"):
            for shared in ("", CHECK_CODE):
                with self.subTest(tools=tools, shared=shared):
                    given = route([["zlib", "kept"]], every=shared, tools=shared)
                    rc, out, outputs, calls = self.run_plan(event=event, tools=tools, base=given, head=given)
                    self.assertEqual(rc, 0, out)
                    runs = self.route_runs(calls)
                    self.assertEqual(list(runs), [tools])
                    self.assertEqual(runs[tools][4:], ["--scope", "pr"])
                    self.assertEqual(json.loads(outputs["archive_projects"]), ["zlib"])
                    self.assertEqual(self.judged, {"archive_judge": tools, "archive_base": "false"})
                    self.assertEqual(judges(self.wf, dict(outputs, **self.judged)), [tools])

    def test_a_pull_request_run_judges_with_the_plan_tools_alone(self):
        self.assertPlanToolsAlone("pull_request")

    def test_a_push_judges_with_the_plan_tools_alone(self):
        self.assertPlanToolsAlone("push")

    def test_a_merge_group_judges_with_the_merge_commits_tools(self):
        # a merge queue group's run routes with the merge commit's own tools (head/, the group's commit), in
        # archive_head, and, as the base's tools hold the check, with the base's own route too, in the plan job, with
        # the same arguments and --every, each over the head/ of its own job; the legs hold zlib's pin, the one project
        # routed, of the two routes, and archive_check judges with the merge commit's tools whatever tools the plan step
        # named (the migration pin's head among them): its legs check out the group's commit. With no `tools` in either
        # route the base's tools judge nothing more (archive_base false)
        for tools in ("base", "head"):
            with self.subTest(tools=tools):
                rc, out, outputs, calls = self.run_plan(event="merge_group", tools=tools,
                                                        base=route([["zlib", "changed"]], pins=EVERY_PINS),
                                                        head=route([["zlib", "changed"]]))
                self.assertEqual(rc, 0, out)
                runs = self.route_runs(calls)
                self.assertEqual(sorted(runs), ["base", "head"])
                self.assertEqual(runs["base"], runs["head"] + ["--every"])
                self.assertEqual(runs["head"][4:], ["--scope", "group"])
                self.assertEqual([c["copy"] for c in calls], ["base", "head"])
                for c, job in zip(calls, ("plan", "archive_head")):
                    self.assertEqual(os.path.realpath(os.path.join(c["cwd"], c["argv"][1])),
                                     os.path.realpath(os.path.join(self.done[job][3].ws, "head")))
                self.assertEqual(json.loads(outputs["archive_projects"]), ["zlib"])
                self.assertEqual(self.pins(outputs["archive_legs"]), [bin_pin("zlib")])
                self.assertEqual(self.judged, {"archive_judge": "head", "archive_base": "false"})
                self.assertEqual(judges(self.wf, dict(outputs, **self.judged)), ["head"])
                judge = self.judged["archive_judge"]
                self.assertEqual(judge_commit(self, self.wf, judge, self.base, self.head), self.head)
                self.assertEqual(judge_commit(self, self.wf, "base", self.base, self.head), self.base)

    # The pins of a merge queue group whose base's tools hold the check (D27 (2)): two routes' pins, the base's --every
    # route's and the merge commit's of the projects it routes, the legs holding their union; every other run reads one
    # route, the judging tools'

    def test_outside_a_merge_group_one_route_is_read(self):
        # a pull request's run, and a push's, route and pin with the tools the plan step named alone (the base's, or
        # the change's own under the migration pin), though the change touches the check (the route's every and
        # tools): the other copy's route, which here would fail and give another pin, is not run, and the legs hold the
        # judging tools' pin
        shared = dict(every=CHECK_CODE, tools=CHECK_CODE)
        for event in ("pull_request", "push"):
            for tools, other in (("base", "head"), ("head", "base")):
                with self.subTest(event=event, tools=tools):
                    rc, out, outputs, calls = self.run_plan(
                        event=event, tools=tools, exits={other: 1},
                        **{tools: route([["zlib", "changed"]], **shared),
                           other: route([["zlib", "changed"]], pins=[pin_item("zlib", other_sha=True)])})
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(list(self.route_runs(calls)), [tools])
                    self.assertEqual(self.pins(outputs["archive_legs"]), [bin_pin("zlib")])


def judging_origin(root):
    """A repository at ROOT/origin that stands for GitHub (it serves a blobless fetch, and a fetch of a commit by its
    id), with one commit, on its branch `base`: the judging tools, this checkout's tools/oft, tools/publish and
    tools/enroll less their tests, with the bootstrap that archive_check.py starts through, its decision module and the
    list of the tools it bundles (dev/stream/bin/ossv_tools_bootstrap.py, THE PROLOGUE), and the shared actions pr.yml's
    base step wants on a base (.github/actions/plan-drafts and place-drafts). (its path, that commit)."""
    origin = os.path.join(root, "origin")
    os.mkdir(origin)
    git(origin, "init", "-q")
    git(origin, "config", "uploadpack.allowFilter", "true")
    git(origin, "config", "uploadpack.allowAnySHA1InWant", "true")
    for part in ("oft", "publish", "enroll"):
        shutil.copytree(os.path.join(REPO, "tools", part), os.path.join(origin, "tools", part),
                        ignore=shutil.ignore_patterns("tests", "__pycache__", "*.pyc"))
    os.makedirs(os.path.join(origin, "dev", "stream", "bin"))
    for rel in ("dev/stream/bin/ossv_tools_bootstrap.py", "dev/stream/bin/ossv_tools_decision.py",
                "dev/stream/submission-tools.txt"):
        shutil.copy2(os.path.join(REPO, rel), os.path.join(origin, rel))
    for action in ("plan-drafts", "place-drafts"):
        shutil.copytree(os.path.join(REPO, ".github", "actions", action),
                        os.path.join(origin, ".github", "actions", action))
    git(origin, "add", "-A")
    git(origin, "commit", "-qm", "the base: the judging tools")
    git(origin, "branch", "base")
    # one pack of the tools' objects, as a server keeps them: each blobless checkout of the tools (a leg's judge/, the
    # plan job's head/ and base/, archive_head's head/) fetches their 190 blobs lazily, and from loose objects
    # upload-pack compresses and deltas each anew on every fetch. Packed, it sends them as they are: measured in the
    # pod, the judge/ checkout's `git checkout` took 1.5 s from the loose objects and 0.45 s from the pack, and the
    # archive classes run 20 to 50 such checkouts each. The objects, and so every commit and checkout, are the same.
    git(origin, "repack", "-adq")
    return origin, git(origin, "rev-parse", "HEAD")


def check_calls(job):
    """[(script, TREE, project, ARCHIVE, whether --pin-kept followed)] of each `archive_check.py check` the run JOB's
    python ran, its paths real ones."""
    out = []
    for call in python_runs(job):
        argv = call["argv"]
        while argv and argv[0].startswith("-"):   # the interpreter's own options (-B, -u, ...)
            argv = argv[1:]
        if len(argv) in (5, 6) and argv[0].endswith("archive_check.py") and argv[1] == "check" \
                and argv[5:] in ([], ["--pin-kept"]):
            script, tree, project, archive = argv[0], argv[2], argv[3], argv[4]
            out.append((os.path.realpath(os.path.join(call["cwd"], script)),
                        os.path.realpath(os.path.join(call["cwd"], tree)), project,
                        os.path.realpath(os.path.join(call["cwd"], archive)), argv[5:] == ["--pin-kept"]))
    return out


# the last block of a module of the tools, which each module these cases change holds once
LAST_BLOCK = 'if __name__ == "__main__":\n'


def before_last(test, text, block):
    """TEXT, the source of a module that holds LAST_BLOCK once (TEST checks it), with BLOCK before that line."""
    test.assertEqual(text.count(LAST_BLOCK), 1)
    return text.replace(LAST_BLOCK, block + LAST_BLOCK)


class ArchiveCheckRuns:
    """The fixtures and runs of ArchiveCheckJob, ArchiveCheckLegs and ArchiveCheckPins: the job archive_check, run
    whole as a runner runs it (JobRun) over c4's fixtures (tools/enroll/tests/test_ci.py, archive_tree), once for each
    leg of its matrix: ORIGIN stands for this repository, its base commit holding the judging tools (judging_origin),
    and a head commit of the fixtures' facts on it; the run's artifacts are each fixture's archive as archive-drafts'
    leg uploads it (archive-<run>-<file>-<attempt>), beside a fetch-drafts leg's artifact of the same file with other
    bytes, which this job must not read. Each leg runs the judging tools' archive_check.py check, after the base's
    tools' where archive_base is true, over a tree of the head's input files of each project of its leg
    (archive_check.py tree, by the same tools) and that project's archive, with --pin-kept for a project the join's
    archive_kept lists, and its verdicts are the check's: for the licence rule, R11's over the same archive. Together
    these tests take 55 s in the pod, nearly all of it the legs' own runs of the judging tools (each leg's checkouts,
    tree and check about 2.5 s, most of it git's processes and Python compiling the tools of a fresh checkout, as on a
    runner), close to a class's 60 s on CI's runner. So they are three classes, each class's tests one part of what
    the job holds."""

    @classmethod
    def setUpClass(cls):
        # test_ci and the modules it imports put their folders on sys.path: the path is as it was after the class
        cls.path = list(sys.path)
        sys.path.insert(0, ENROLL_TESTS)
        import test_ci  # noqa: E402  (tools/enroll/tests/: c4's fixtures)
        cls.c4 = test_ci
        cls.root = tempfile.mkdtemp(prefix="oft-archive-check-")
        cls.origin, cls.base = judging_origin(cls.root)
        cls.n = 0
        # the other bytes of a zstd tar that an artifact of a leg's file holds in place of the pinned archive: a
        # fetch-drafts leg's (run_legs) and another job's (pinned_leg); each the same in every run, so made once
        cls.other = test_ci.tar_zst([("other", None), ("other/other.plain", b"\x7fELF of another leg\n")])
        cls.other_job = test_ci.tar_zst([("other", None), ("other/other.plain", b"\x7fELF of another job\n")])
        # pinned_leg's fixture a and its head commit, made by its first run in a test (pinned_case)
        cls.pinned = None

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root)
        sys.path[:] = cls.path

    def setUp(self):
        self.d = tempfile.mkdtemp(prefix="case-", dir=self.root)
        self.wf = load("pr.yml")

    def fixture(self, project, shapes, rows, **kw):
        return self.c4.archive_tree(pathlib.Path(tempfile.mkdtemp(dir=self.d)), project, shapes, rows, **kw)

    def zlib(self, **kw):
        c4 = self.c4
        return self.fixture("zlib", {h: c4.captured_shape("zlib", h) for h in c4.ZLIB},
                            c4.licence_rows("zlib", c4.ZLIB_FOLDERS), statuses={c4.NOT_INCLUDED: "not-included"}, **kw)

    def licence_ref(self, **kw):
        c4 = self.c4
        return self.fixture("demo", {"gzio_fuzzer": c4.captured_shape("zlib", "gzio_fuzzer")},
                            c4.licence_rows("demo", c4.LICENCE_REF_FOLDERS), **kw)

    def diginet(self):
        """Fixture e, pinning an archive in the shape of the one main pins."""
        c4 = self.c4
        rows = [line.split("\t") for line in c4.captured("libdiginet", "rows.tsv").splitlines()]
        t = self.fixture("libdiginet", {h: c4.captured_shape("libdiginet", h) for h in c4.DIGINET}, rows)
        members = []
        for line in c4.captured("libdiginet", "members.txt").splitlines():
            parts = line.rstrip("/").split("/")
            body = (None if line.endswith("/") else c4.stand_in_text(*parts[1:]) if parts[0] == "LICENSES"
                    else t.binaries[line])
            members.append((line.rstrip("/"), body))
        return t, t.write(members)

    def head_commit(self, *cases, base=None, failing=False):
        """ORIGIN's head commit for the fixtures CASES ([(T, ARCHIVE)]), on BASE (self.base when None): that base and
        each T's facts tree, its project.yaml pinning ARCHIVE, and the licence table with the rows of each T's table;
        its archive_check.py the judging tools', but FAILING's where FAILING."""
        type(self).n += 1
        git(self.origin, "checkout", "-q", "-B", "case-%d" % self.n, base or self.base)
        header, rows = None, set()
        for t, archive in cases:
            data = pathlib.Path(archive).read_bytes()
            self.c4.edit_yaml(t.tree / "projects" / t.project / "project.yaml", lambda y: y["assets"]["bin"].update(
                bytes=len(data), sha256=hashlib.sha256(data).hexdigest()))
            for rel in _files(t.tree):
                os.makedirs(os.path.dirname(os.path.join(self.origin, rel)), exist_ok=True)
                shutil.copyfile(os.path.join(t.tree, rel), os.path.join(self.origin, rel))
            header, *lines = (t.tree / self.c4.LICENCE_TSV).read_text().splitlines()
            rows.update(lines)
        with open(os.path.join(self.origin, self.c4.LICENCE_TSV), "w") as f:
            f.write("\n".join([header] + sorted(rows, key=lambda line: line.split("\t")[:2])) + "\n")
        self.write_check_code(failing)
        git(self.origin, "add", "-A")
        git(self.origin, "commit", "-qm", "the facts of %s" % " ".join(t.project for t, _archive in cases))
        return git(self.origin, "rev-parse", "HEAD")

    # a copy of the tools whose every check fails before any rule, naming itself, written before archive_check.py's
    # last block (before_last); tree and the other commands run as the judging tools' do
    FAILING = '''
_main_of_the_judging_tools = main


def main(argv):
    if argv[:1] == ["check"]:
        print("archive_check.py: this copy of the tools fails every check")
        return 1
    return _main_of_the_judging_tools(argv)


'''

    def write_check_code(self, failing):
        """ORIGIN's worktree's archive_check.py: the judging tools' (self.base's), or with FAILING its copy that fails
        every check."""
        honest = git(self.origin, "show", "%s:%s" % (self.base, CHECK_CODE)) + "\n"
        failing_code = before_last(self, honest, self.FAILING)
        with open(os.path.join(self.origin, CHECK_CODE), "w") as f:
            f.write(failing_code if failing else honest)

    def failing_base(self):
        """A commit of ORIGIN on self.base whose archive_check.py is the copy that fails every check."""
        type(self).n += 1
        git(self.origin, "checkout", "-q", "-B", "failing-%d" % self.n, self.base)
        self.write_check_code(True)
        git(self.origin, "commit", "-qam", "the base's tools fail every check")
        return git(self.origin, "rev-parse", "HEAD")

    def run_legs(self, cases, groups, tools="base", kept=()):
        """([(exit status, output, the run)] of each leg of the job archive_check, the head commit), archive_join of a
        pull request's run having listed the projects of CASES ([(T, ARCHIVE)]) in one leg for each of GROUPS (tuples
        of projects), each pin the sha256 of its ARCHIVE, the projects KEPT as those whose pin the change keeps
        (archive_kept, a JSON list; a text that is no list as it is), and named the tools TOOLS, which judge it
        (archive_judge). Every leg's run has the artifacts of the whole run: each fixture's archive as archive-drafts'
        leg uploads it, and a fetch-drafts leg's of the same file with other bytes."""
        head = self.head_commit(*cases)
        artifacts = {}
        for t, archive in cases:
            name = "%s-bin.tar.zst" % t.project
            artifacts["archive-%s-%s-1" % (RUN_ID, name)] = {name: pathlib.Path(archive).read_bytes()}
            artifacts["drafts-%s-%s-1" % (RUN_ID, name)] = {name: self.other}
        return job_legs(self, self.wf, "archive_check", {"github": pull_request(self.base, head),
                                                         "needs": self.legs_needs(cases, groups, tools, kept)},
                        self.d, origin=self.origin, artifacts=artifacts), head

    def legs_needs(self, cases, groups, tools="base", kept=()):
        """The needs context of run_legs' run for CASES, GROUPS, TOOLS and KEPT."""
        sha = {t.project: hashlib.sha256(pathlib.Path(archive).read_bytes()).hexdigest() for t, archive in cases}
        pinned = [{"index": i, "pins": [dict(json.loads(leg(p))[0]["pins"][0], sha256=sha[p]) for p in group]}
                  for i, group in enumerate(groups)]
        return archive_needs(plan=dict(tools=tools, base=self.base), join=dict(
            archive_projects=json.dumps(sorted(t.project for t, _archive in cases)), archive_legs=json.dumps(pinned),
            archive_judge=tools, archive_kept=kept if isinstance(kept, str) else json.dumps(sorted(kept))))

    def run_job(self, t, archive, tools="base"):
        """(exit status, output, the run, the head commit) of the job archive_check for fixture T and ARCHIVE, the
        plan having listed T's project, in one leg, and named the tools TOOLS."""
        [(rc, out, job)], head = self.run_legs([(t, archive)], [(t.project,)], tools)
        return rc, out, job, head

    def r11(self, t, archive):
        """The fields of the two R11 rows of the release gate over ARCHIVE with T's table: the asset scan's per-file.tsv
        (dev/stream/bin/ossv-binscan --tar), then `plan.py licence` with a plan that pins it and gives the bin_harnesses
        of T's tree (c4's gate_bin_harnesses)."""
        scan = tempfile.mkdtemp(dir=self.d)
        r = subprocess.run([sys.executable, "-B", BINSCAN, os.path.join(scan, "scan"), "--tar", str(archive)],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        plan_json = os.path.join(scan, "plan.json")
        with open(plan_json, "w") as f:
            json.dump({"assets": [{"kind": "bin", "project": t.project, "file": "%s-bin.tar.zst" % t.project,
                                   "scan": True}], "bin_harnesses": self.c4.gate_bin_harnesses(t.tree)}, f)
        r = subprocess.run([sys.executable, "-B", PUBLISH_PLAN, "licence",
                            "--plan", plan_json, "--per-file", os.path.join(scan, "scan", "per-file.tsv"),
                            "--table", os.path.join(t.tree, "tools", "publish", "licence-components-bin.tsv")],
                           capture_output=True, text=True)
        return r11_rows(self, r.stdout, r.stderr)


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class ArchiveCheckJob(ArchiveCheckRuns, unittest.TestCase):
    """Each leg's check (ArchiveCheckRuns): it runs the judging tools, the base's or the merge commit's, over a tree of
    the head's input paths of its project alone, and its verdicts are R11's over c4's fixtures."""

    def test_the_check_runs_the_judging_tools_over_the_heads_input_paths(self):
        for tools in ("base", "head"):
            with self.subTest(tools=tools):
                t = self.zlib()
                rc, out, job, head = self.run_job(t, t.archive, tools)
                self.assertEqual(rc, 0, out)
                calls = check_calls(job)
                self.assertEqual(len(calls), 1, out)
                [(script, tree, project, archive, pin_kept)] = calls
                self.assertFalse(pin_kept)
                self.assertEqual(project, "zlib")
                # the script is the judging tools' own: in a checkout of the commit the plan step named
                judging = self.base if tools == "base" else head
                homes = [path for path, commit in job.checkouts if commit == judging
                         and script.startswith(path + os.sep)]
                self.assertTrue(homes, (script, job.checkouts))
                # the tree is the head's input files of the project, as `tree` writes them, and nothing else
                whole = os.path.join(tempfile.mkdtemp(dir=self.d), "tree")
                made = subprocess.run([sys.executable, "-B", ARCHIVE_CHECK,
                                       "tree", self.origin, head, "zlib", whole], capture_output=True, text=True)
                self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
                self.assertEqual(_files(tree), _files(whole))
                for rel in _files(tree):
                    self.assertEqual(pathlib.Path(tree, rel).read_bytes(),
                                     subprocess.run(["git", "-C", self.origin, "show", "%s:%s" % (head, rel)],
                                                    capture_output=True, check=True).stdout, rel)
                # the archive is the one archive-drafts' leg uploaded, not the fetch-drafts leg's of the same name
                self.assertEqual(pathlib.Path(archive).read_bytes(), pathlib.Path(t.archive).read_bytes())
                # the head's checkout is the runner's: blobless, with the blobs of its sparse patterns alone, and no
                # token, so that no later step can fetch a blob it left out, here as on GitHub
                checkout = os.path.join(job.ws, "head")
                inside, outside = (git(checkout, "rev-parse", "HEAD:" + rel, env=job.env)
                                   for rel in ("projects/zlib/project.yaml", "projects/zlib/README.md"))
                local = dict(job.env, GIT_NO_LAZY_FETCH="1")
                for oid, there in ((inside, True), (outside, False)):
                    held = subprocess.run(["git", "-C", checkout, "cat-file", "-e", oid], env=local,
                                          capture_output=True)
                    self.assertEqual(held.returncode == 0, there, (oid, held.stderr))
                fetched = subprocess.run(["git", "-C", checkout, "cat-file", "blob", outside], env=job.env,
                                         capture_output=True, text=True)
                self.assertNotEqual(fetched.returncode, 0, fetched.stdout)

    def test_the_checks_verdicts_equal_r11_s_over_c4_s_fixtures(self):
        # archives the member rule passes: the job's two R11 rows are the release gate's, and the job passes when both
        # rows pass, or when the project is release: private; an archive with a member more fails, naming it
        zlib, demo, private = self.zlib(), self.licence_ref(), self.licence_ref(release="private")
        diginet, released = self.diginet()
        for name, t, archive, private_project in (("zlib, complete", zlib, zlib.archive, False),
                                                  ("a component with no text", demo, demo.archive, False),
                                                  ("the same, release: private", private, private.archive, True),
                                                  ("libdiginet as main pins it", diginet, released, False)):
            with self.subTest(archive=name):
                rc, out, job, _head = self.run_job(t, archive)
                gated = self.r11(t, archive)
                self.assertEqual(r11_rows(self, out), gated)
                self.assertEqual(rc == 0, all(row[2] == "PASS" for row in gated) or private_project, out)
        t = self.zlib()
        driver = (self.c4.NOT_INCLUDED + "/api-driver.plain", b"\x7fELF\n")
        extra = t.write(self.c4.before_licences(t.members, [(self.c4.NOT_INCLUDED, None), driver]))
        rc, out, job, _head = self.run_job(t, extra)
        self.assertNotEqual(rc, 0, out)
        self.assertIn(self.c4.NOT_INCLUDED, out)


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class ArchiveCheckLegs(ArchiveCheckRuns, unittest.TestCase):
    """What each leg checks beside its verdict (ArchiveCheckRuns): each leg downloads and checks its own leg's
    archives alone, and archive_kept's --pin-kept goes to the projects it lists alone, a list that is no JSON list of
    names failing the leg."""

    def test_each_leg_checks_only_its_own_archives(self):
        # two legs: zlib's archive alone, and the archives of libdiginet and of a release: private project (the pattern
        # of one file, and a brace set of two). Each leg downloads its own leg's artifacts, though the run holds the
        # other leg's, and checks its own projects, each over its own archive
        zlib, private = self.zlib(), self.licence_ref(release="private")
        diginet, released = self.diginet()
        archives = {"zlib": zlib.archive, "demo": private.archive, "libdiginet": released}
        groups = [("zlib",), ("demo", "libdiginet")]
        runs, _head = self.run_legs([(zlib, zlib.archive), (private, private.archive), (diginet, released)], groups)
        self.assertEqual(len(runs), len(groups))
        for (rc, out, job), group in zip(runs, groups):
            with self.subTest(leg=group):
                self.assertEqual(rc, 0, out)
                downloaded = [os.path.basename(f) for f in _files(os.path.join(job.temp, "archive-artifacts"))]
                self.assertEqual(sorted(downloaded), sorted(p + "-bin.tar.zst" for p in group))
                calls = check_calls(job)
                self.assertEqual(sorted(project for _script, _tree, project, _archive, _kept in calls), sorted(group))
                for _script, _tree, project, archive, _kept in calls:
                    self.assertEqual(pathlib.Path(archive).read_bytes(), pathlib.Path(archives[project]).read_bytes(),
                                     project)

    def test_pin_kept_goes_to_the_kept_projects_alone(self):
        # one leg of two projects, each archive holding the folder of a fuzz target its tree holds back (fixture f's
        # zlib, and libdiginet with fuzz_frame held): the check of each project archive_kept lists runs with
        # --pin-kept, prints the folder and passes, and that of the other runs without it and fails, naming its folder.
        # An archive_kept that is no JSON list of names gives no project --pin-kept, as the list [] does
        c4 = self.c4
        zlib = self.fixture("zlib", {h: c4.captured_shape("zlib", h) for h in c4.ZLIB + (c4.HELD,)},
                            c4.licence_rows("zlib", c4.ZLIB_FOLDERS), statuses={c4.NOT_INCLUDED: "not-included"},
                            held_lines=["zlib/" + c4.HELD])
        zlib_archive = zlib.write(c4.before_licences(zlib.members, c4.ArchiveCheck.held_folder(zlib)))
        diginet, released = self.diginet()
        # one tools/publish/ for the head that holds both: each tree's copy holds both entries
        for t in (zlib, diginet):
            (t.tree / "tools" / "publish" / "private-harnesses.txt").write_text(
                "libdiginet/fuzz_frame\nzlib/%s\n" % c4.HELD)
        cases = [(zlib, zlib_archive), (diginet, released)]
        held = {"zlib": c4.HELD, "libdiginet": "fuzz_frame"}
        for kept in (["zlib"], ["libdiginet"], ["libdiginet", "zlib"], []):
            with self.subTest(kept=kept):
                [(rc, out, job)], _head = self.run_legs(cases, [("libdiginet", "zlib")], kept=kept)
                self.assertEqual(rc, 0 if len(kept) == 2 else 1, out)
                calls = check_calls(job)
                self.assertEqual(sorted((project, pin_kept) for _s, _t, project, _a, pin_kept in calls),
                                 [("libdiginet", "libdiginet" in kept), ("zlib", "zlib" in kept)])
                for project, folder in held.items():
                    said = "archive_check.py: %s-bin.tar.zst: %s " % (project, folder)
                    [line] = [x for x in out.splitlines() if x.startswith(said)]
                    self.assertEqual("pin is kept" in line, project in kept, line)
                failed = [line for line in out.splitlines() if line.startswith("::error::")]
                self.assertEqual(bool(failed), len(kept) < 2, out)
        for kept in ("", "zlib", "[1]"):
            with self.subTest(archive_kept=kept):
                [(rc, out, job)], _head = self.run_legs(cases, [("libdiginet", "zlib")], kept=kept)
                self.assertEqual(rc, 1, out)
                self.assertEqual(sorted((project, pin_kept) for _s, _t, project, _a, pin_kept in check_calls(job)),
                                 [("libdiginet", False), ("zlib", False)])
                self.assertTrue([line for line in out.splitlines()
                                 if line.startswith("::error::the binary archive of ")], out)


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class ArchiveCheckPins(ArchiveCheckRuns, unittest.TestCase):
    """Each archive's own sha256 (D35 (7), ArchiveCheckRuns): in archive_check, an artifact of the leg's file whose
    bytes are not its pin's fails the leg, naming them, and the pinned bytes pass. And the leg's two verdicts over the
    pinned bytes: where archive_base is true the base's tools' comes first, and the judging tools' after it can add a
    failure and never remove one."""

    # Each archive's own sha256 (D35 (7)): after the download and before the first check, each archive of the leg is
    # hashed and held to its pin's sha256 from the leg, so that an artifact of the same name that another job uploaded
    # is never judged in the pinned archive's place. These rows read the archive outputs from archive_join, as the
    # archive jobs do after D35 (6); the plan's archive outputs list nothing

    def pinned_case(self):
        """(fixture a's zlib, its head commit on self.base, each with the judging tools), which every run of pinned_leg
        whose tools all are the judging tools checks: made by the class's first run of it, so each test that runs
        pinned_leg so checks the same commit, as each of its runs did when each made its own fixture and commit of the
        same files. A run with a copy of the tools that fails every check makes its own commits of the same fixture
        (pinned_leg): head_commit writes the fixture's project.yaml, its pin of its own archive, the same each time."""
        if self.pinned is None:
            t = self.zlib()
            type(self).pinned = t, self.head_commit((t, t.archive))
        return self.pinned

    def pinned_leg(self, uploaded, base_too="true", base_fails=False, head_fails=False):
        """(exit status, output, the run, the pin, the sha256 of the other bytes, the base, the head) of the one leg of
        archive_check in a merge queue group's run whose join listed fixture a's zlib in one leg that pins its
        archive's own sha256, archive_judge head and archive_base BASE_TOO; UPLOADED, [(attempt, pinned or other)],
        says which bytes the run's artifact archive-<run>-zlib-bin.tar.zst-<attempt> of each attempt holds: the
        archive's, or other bytes of a zstd tar. The base's tools, and the merge commit's, are the judging tools, or
        where BASE_FAILS and HEAD_FAILS say, the copy that fails every check (FAILING)."""
        t, head = self.pinned_case()
        base = self.failing_base() if base_fails else self.base
        if base_fails or head_fails:
            head = self.head_commit((t, t.archive), base=base, failing=head_fails)
        data = pathlib.Path(t.archive).read_bytes()
        other = self.other_job
        pin = {"release": "enroll-zlib-0123456789ab", "file": "zlib-bin.tar.zst",
               "sha256": hashlib.sha256(data).hexdigest()}
        artifacts = {"archive-%s-zlib-bin.tar.zst-%d" % (RUN_ID, attempt): {pin["file"]: data if body == "pinned"
                                                                            else other}
                     for attempt, body in uploaded}
        needs = archive_needs(plan=dict(base=base), join=dict(
            archive_projects='["zlib"]', archive_legs=compact([{"index": 0, "pins": [pin]}]), archive_judge="head",
            archive_base=base_too))
        job = self.wf["jobs"]["archive_check"]
        self.assertIn("archive_join", needs_of(job), "archive_check does not need archive_join")
        self.assertTrue(job_starts(job, {n: needs[n] for n in needs_of(job)}), "GitHub starts no archive_check here")
        runs = job_legs(self, self.wf, "archive_check", {"github": merge_group(base, head), "needs": needs}, self.d,
                        origin=self.origin, artifacts=artifacts)
        self.assertEqual(len(runs), 1, "the legs of archive_check for the join's one leg")
        [(rc, out, run)] = runs
        return rc, out, run, pin, hashlib.sha256(other).hexdigest(), base, head

    def test_an_archive_whose_sha256_is_not_its_pin_fails_the_leg_naming_it(self):
        # an artifact of the leg's name with other bytes (of the one attempt, or of a later attempt beside the
        # pinned bytes of the first): the leg fails with an error line that names the file, the pin's sha256 and the
        # sha256 found, and runs no check of zlib, by either tools. It fails before the base's tools' verdict, the one
        # step that reads archive_base, so these runs take archive_base true alone
        for name, uploaded in (("other bytes", ((1, "other"),)),
                               ("a later attempt's other bytes", ((1, "pinned"), (2, "other")))):
            with self.subTest(artifact=name):
                rc, out, run, pin, found, _base, _head = self.pinned_leg(uploaded)
                self.assertEqual(rc, 1, out)
                self.assertTrue([e for e in out.splitlines() if e.startswith("::error::") and pin["file"] in e
                                 and pin["sha256"] in e and found in e], out)
                self.assertEqual(check_calls(run), [], out)

    def test_the_pinned_bytes_pass(self):
        # the artifact holds the archive the leg pins, and archive_base is false: the leg checks zlib's archive by the
        # merge commit's tools alone, and passes (the next case holds archive_base true, where the base's tools check
        # it first)
        rc, out, run, _pin, _found, _base, _head = self.pinned_leg(((1, "pinned"),), "false")
        self.assertEqual(rc, 0, out)
        self.assertEqual([project for _s, _t, project, _a, _k in check_calls(run)], ["zlib"])
        self.assertEqual(out.splitlines().count("zlib: zlib-bin.tar.zst passes"), 1, out)

    def test_the_base_verdict_comes_first_and_the_judging_tools_can_only_add_a_failure(self):
        # Dispatch issue OSSV-1029's W9: one leg gives both verdicts over the archives it downloaded once. The base's
        # tools' (archive_base true) runs first, from the checkout of the base; the merge commit's runs after it, from
        # the checkout of the group's commit, only once the base's passed, so that no code of the change runs before
        # the base's verdict, nor after a failed one: the leg, and required after it, fail when the base's tools fail
        # and the merge commit's pass, fail when the merge commit's fail and the base's pass, and pass only when both
        # pass. Each copy of the tools that fails here is FAILING, which names itself. required runs once for each
        # result the leg ends with
        required = {}
        for base_fails in (False, True):
            for head_fails in (False, True):
                with self.subTest(base_fails=base_fails, head_fails=head_fails):
                    rc, out, run, _pin, _found, base, head = self.pinned_leg(
                        ((1, "pinned"),), "true", base_fails=base_fails, head_fails=head_fails)
                    passes = not base_fails and not head_fails
                    self.assertEqual(rc == 0, passes, out)
                    ran = []
                    for script, _tree, project, _archive, _kept in check_calls(run):
                        [commit] = [c for path, c in run.checkouts if script.startswith(path + os.sep)]
                        ran.append((os.path.basename(os.path.dirname(os.path.dirname(os.path.dirname(
                            os.path.dirname(script))))), commit, project))
                    self.assertEqual(ran, [("base", base, "zlib")] + ([] if base_fails else [("judge", head, "zlib")]))
                    errors = [e for e in out.splitlines() if e.startswith("::error::")]
                    self.assertEqual([("the base's tools" in e, "the head's tools" in e) for e in errors],
                                     [(True, False)] if base_fails else [(False, True)] if head_fails else [], out)
                    self.assertEqual(out.count("this copy of the tools fails every check"),
                                     int(base_fails) + int(head_fails and not base_fails), out)
                    # each verdict that ran printed its pass line, but the failing copy's
                    self.assertEqual(out.splitlines().count("zlib: zlib-bin.tar.zst passes"),
                                     len(ran) - int(base_fails or head_fails), out)
                    result = "success" if rc == 0 else "failure"
                    if result not in required:
                        required[result] = run_required(self, self.wf, '["zlib"]', "success", result,
                                                        archive_judge="head", archive_base="true")
                    rc_required, said, _job = required[result]
                    self.assertEqual(rc_required == 0, passes, said)


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
class ArchiveFactsJob(unittest.TestCase):
    """The job archive_facts (P3 of Dispatch issue OSSV-1029's plan), run whole as a runner runs it (JobRun): ORIGIN
    stands for this repository, its base commit holding this checkout's tools/oft, and a head commit on it of the facts
    of the tools' fixture tree (helpers.Tree), its zlib's fuzz target with a build record (helpers.add_build_record).
    Its check step runs, with the tools the plan names (its output tools: base, this checkout's, or head, the head
    commit's), every clause of the schema rule's rules._project for each listed project and of rules._release, takes
    each error facts.load recorded on a facts file it checked out, and runs lint.bundle_problems over the head's facts,
    which its sparse checkout holds: a GPL binary whose project pins no source archive and whose record cites no source
    bundle fails it, each fault named, as does one whose harness.yaml fails the schema, a copyleft binary that links a
    library of the build image while release.yaml names no sources, a binary that links a library of the build image
    release.yaml does not list, and an included fuzz target with no harness.yaml; the same binary with its source
    archives pinned and cited passes, and fails where the plan names the head's tools and they record a fault of their
    own."""
    UNIT = "zlib/checksum_fuzzer"
    PROJECT = "projects/zlib/project.yaml"
    GPL = "GPL-2.0-or-later"

    @classmethod
    def setUpClass(cls):
        cls.root = tempfile.mkdtemp(prefix="oft-archive-facts-")
        cls.origin = os.path.join(cls.root, "origin")
        os.mkdir(cls.origin)
        git(cls.origin, "init", "-q")
        git(cls.origin, "config", "uploadpack.allowFilter", "true")
        git(cls.origin, "config", "uploadpack.allowAnySHA1InWant", "true")
        shutil.copytree(os.path.join(REPO, "tools", "oft"), os.path.join(cls.origin, "tools", "oft"),
                        ignore=shutil.ignore_patterns("tests", "__pycache__", "*.pyc"))
        git(cls.origin, "add", "-A")
        git(cls.origin, "commit", "-qm", "the base: the tools")
        git(cls.origin, "branch", "base")
        cls.base = git(cls.origin, "rev-parse", "HEAD")
        cls.n = 0

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root)

    def fixture(self, sourced):
        """The fixture tree, its zlib's fuzz target a GPL binary whose build record's component is GPL too; SOURCED:
        project.yaml pins the source archives and the record's source bundle cites them, else neither."""
        t = helpers.Tree()
        self.addCleanup(t.close)
        record = helpers.add_build_record(t, self.UNIT)
        harness = "projects/%s/harness.yaml" % self.UNIT
        t.put_yaml(harness, dict(t.yaml(harness), licence=self.GPL))
        y, r = t.yaml(self.PROJECT), t.yaml(record)
        r["licence"]["components"][0]["licence"] = self.GPL
        if sourced:
            r["licence"]["source_bundle"] = [{k: y["assets"][a][k] for k in ("file", "sha256")}
                                             for a in ("src", "src_manifest")]
        else:
            for a in ("src", "src_manifest"):
                del y["assets"][a]
        t.put_yaml(self.PROJECT, y)
        t.put_yaml(record, r)
        return t, record

    def run_job(self, t, tools="base", rules=""):
        """(exit status, output) of archive_facts for a pull request whose head commit holds the facts of T, and
        RULES at the end of its tools/oft/rules.py, the plan having listed each project of T's projects/ and answered
        TOOLS."""
        ArchiveFactsJob.n += 1
        git(self.origin, "checkout", "-q", "-B", "case-%d" % self.n, self.base)
        for rel in t.files():
            os.makedirs(os.path.dirname(os.path.join(self.origin, rel)), exist_ok=True)
            shutil.copyfile(t.path(rel), os.path.join(self.origin, rel))
        with open(os.path.join(self.origin, "tools", "oft", "rules.py"), "a") as f:
            f.write(rules)
        git(self.origin, "add", "-A")
        git(self.origin, "commit", "-qm", "the fixture's facts")
        head = git(self.origin, "rev-parse", "HEAD")
        names = json.dumps(sorted(os.listdir(t.path("projects"))))
        needs = {"plan": {"result": "success", "outputs": plan_outputs(base=self.base, archive_names=names,
                                                                       tools=tools)}}
        ws = tempfile.mkdtemp(prefix="ws-", dir=self.root)
        return JobRun(self, load("pr.yml"), "archive_facts", {"github": pull_request(self.base, head), "needs": needs},
                      ws, origin=self.origin).run()

    def test_a_gpl_binary_without_its_source_fails_naming_each_fault(self):
        t, record = self.fixture(sourced=False)
        rc, out = self.run_job(t)
        self.assertEqual(rc, 1, out)
        lines = out.splitlines()
        # and the port archive, which the fixture's project.yaml still pins with no source archive: each error of
        # rules._project's clauses is the job's (the review of #4597, finding 1)
        for said in ("schema %s: a GPL- or LGPL-licensed binary ships only with its source bundle (assets.src)"
                     % self.PROJECT,
                     "schema %s: a GPL- or LGPL-licensed binary ships only with its source manifest "
                     "(assets.src_manifest)" % self.PROJECT,
                     "schema %s: assets.port goes with assets.src: the port archive is attached as part of the "
                     "corresponding source, with the source trees and their manifest" % self.PROJECT):
            self.assertIn(said, lines)
        self.assertTrue([line for line in lines if line.startswith(
            "records %s: a GPL- or LGPL-licensed component, and licence.source_bundle is " % record)], out)
        self.assertIn("::error::4 fault(s) of lint's schema and records rules in the head's facts (above): no draft "
                      "archive is downloaded", lines)

    def test_a_gpl_binary_with_its_source_pinned_and_cited_passes(self):
        t, _record = self.fixture(sourced=True)
        rc, out = self.run_job(t)
        self.assertEqual(rc, 0, out)
        self.assertIn("no copyleft binary without its source in the head's facts", out.splitlines())

    def test_a_gpl_binary_whose_harness_yaml_fails_the_schema_fails_naming_that_error(self):
        # facts.load leaves out a facts file the schema refuses, so no rule sees its fuzz target: the job names the
        # error facts.load recorded on it (Dispatch issue OSSV-1118)
        t, _record = self.fixture(sourced=False)
        harness = "projects/%s/harness.yaml" % self.UNIT
        t.put_yaml(harness, dict(t.yaml(harness), stray=1))
        rc, out = self.run_job(t)
        self.assertEqual(rc, 1, out)
        self.assertIn("schema %s: harness: unknown key 'stray'" % harness, out.splitlines())

    def test_a_copyleft_binary_that_links_an_image_library_fails_while_release_yaml_names_no_sources(self):
        # rules._release's copyleft clause, which lint's schema rule runs too (Dispatch issue OSSV-1118)
        t, _record = self.fixture(sourced=True)
        harness = "projects/%s/harness.yaml" % self.UNIT
        y = t.yaml(harness)
        for b in y["builds"].values():
            b["uninstrumented"] = [{"name": "libgmp.a", "kind": "image-library"}]
        t.put_yaml(harness, y)
        r = t.yaml("release.yaml")
        self.assertNotIn("sources", r)
        r["image_libraries"] = {"libgmp.a": {"library": "GMP", "licence": "LGPL-3.0-or-later", "copyleft": True,
                                             "in_sysroot_src": True}}
        t.put_yaml("release.yaml", r)
        rc, out = self.run_job(t)
        self.assertEqual(rc, 1, out)
        lines = out.splitlines()
        self.assertIn("schema release.yaml: %s is copyleft and links libraries from the build image, so release.yaml "
                      "names sources (the toolchain and sysroot source archives)" % self.UNIT, lines)
        self.assertIn("::error::1 fault(s) of lint's schema and records rules in the head's facts (above): no draft "
                      "archive is downloaded", lines)

    def test_a_binary_that_links_an_image_library_release_yaml_does_not_list_fails_naming_it(self):
        # facts.copyleft counts a library of the build image as copyleft only where release.yaml's image_libraries
        # says so, so one it does not list leaves unknown whether the binary is copyleft: rules._release's clause on
        # it, which names no copyleft (the review of #4597, finding 1)
        t = helpers.Tree()
        self.addCleanup(t.close)
        harness = "projects/%s/harness.yaml" % self.UNIT
        y = t.yaml(harness)
        for b in y["builds"].values():
            b["uninstrumented"] = [{"name": "libgmp.a", "kind": "image-library"}]
        t.put_yaml(harness, y)
        self.assertNotIn("image_libraries", t.yaml("release.yaml"))
        rc, out = self.run_job(t)
        self.assertEqual(rc, 1, out)
        self.assertIn("schema %s: links libgmp.a from the build image, which release.yaml's image_libraries does not "
                      "list" % harness, out.splitlines())

    def test_an_included_fuzz_target_with_no_harness_yaml_fails_naming_it(self):
        # facts.load loads no fuzz target without its harness.yaml, so no copyleft clause reads this GPL binary,
        # whose project pins no source archive and whose build record is gone too: rules._project's clause on the
        # entry project.yaml includes, which names no GPL (the review of #4597, finding 1)
        t, record = self.fixture(sourced=False)
        for rel in ("projects/%s/harness.yaml" % self.UNIT, record):
            os.remove(t.path(rel))
        rc, out = self.run_job(t)
        self.assertEqual(rc, 1, out)
        self.assertIn("schema %s: checksum_fuzzer is included but projects/%s/harness.yaml is missing"
                      % (self.PROJECT, self.UNIT), out.splitlines())

    def test_where_the_plan_names_the_head_s_tools_it_runs_them(self):
        # the change the base's migration pin names is judged by its own tools, as lint judges it (the plan's output
        # tools): the head commit's rules.py records a fault of its own, which the job names by those tools, and which
        # the base's tools, over the same head, do not record (the review of #4597, finding 2)
        t, _record = self.fixture(sourced=True)
        rules = '\n\ndef _release(tree):\n    tree.err("release.yaml", "a rule of the head\'s tools alone")\n'
        rc, out = self.run_job(t, "head", rules)
        self.assertEqual(rc, 1, out)
        self.assertIn("schema release.yaml: a rule of the head's tools alone", out.splitlines())
        rc, out = self.run_job(t, "base", rules)
        self.assertEqual(rc, 0, out)



class PinKeptRuns:
    """The fixtures and runs of PinKept, PinKeptGroup, PinKeptShared, PinKeptJudges, PinKeptData and PinKeptNarrow.
    R4's exception (Dispatch issue OSSV-717, spec v22 R4, c4's cases), end to end: a change that keeps a project's -bin
    pin is not stopped by the folder of a held fuzz target in the archive the project pins; archive_check prints that
    folder, and the project's next pin change must leave it out. And the routing by the paths of the change (D17), end
    to end: a shared change checks no archive on its pull request, which names its path (archive_every), and every
    project in its merge queue group. ORIGIN's base commit holds the judging tools (judging_origin) and libdiginet's
    facts as c4's fixture e has them, pinning RELEASED, an archive in the shape of the one main pins, whose folders are
    its four fuzz targets' (fuzz_frame/ among them), beside the fixture's other project, `other`, which pins an archive
    these tests hold none of; a test's change is a commit on the base, which the pull request's merge commit and the
    merge queue group's own commit each merge into it. A run is the archive route, as runners run it (JobRun): the
    plan job's checkout of head/, for a merge queue group its base step (the base is merge_group.base_sha), and its
    archive step, with the base's own archive_check.py route; in a merge queue group archive_head, with the merge
    commit's own route (D26, D35); and archive_join; then each leg of archive_check's matrix
    over archive_join's outputs, that checks libdiginet's archive, with the archive the head pins as archive-drafts'
    artifact. Together these tests take 165 s in the pod, nearly all of it the jobs' own runs of the judging tools:
    each route about 1.6 s and each leg's tree and check about 1.3 s, most of it Python compiling the tools of a fresh
    checkout, as on a runner; a class has 60 s on CI's runner. So they are six classes, each class's tests one part of
    what the route holds."""

    PROJECT, HELD = "libdiginet", "fuzz_frame"

    @classmethod
    def setUpClass(cls):
        # test_ci and the modules it imports put their folders on sys.path: the path is as it was after the class
        cls.path = list(sys.path)
        sys.path.insert(0, ENROLL_TESTS)
        import test_ci  # noqa: E402  (tools/enroll/tests/: c4's fixtures)
        cls.c4 = test_ci
        cls.root = tempfile.mkdtemp(prefix="oft-pin-kept-")
        cls.origin, cls.tools = judging_origin(cls.root)
        cls.n = 0
        # the base commit of each base_change, made by the class's first run of commits that names it
        cls.bases = {}
        # fixture e and RELEASED: the same for every test, which reads them alone (commits copies the tree into ORIGIN
        # and makes each change there, and moved writes a new archive beside RELEASED), so made once: each test made
        # its own, an archive packed and one written with zstd -19, before
        c4 = cls.c4
        rows = [line.split("\t") for line in c4.captured("libdiginet", "rows.tsv").splitlines()]
        cls.t = c4.archive_tree(pathlib.Path(tempfile.mkdtemp(dir=cls.root)), cls.PROJECT,
                                {h: c4.captured_shape("libdiginet", h) for h in c4.DIGINET}, rows)
        cls.members = []
        for line in c4.captured("libdiginet", "members.txt").splitlines():
            parts = line.rstrip("/").split("/")
            body = (None if line.endswith("/") else c4.stand_in_text(*parts[1:]) if parts[0] == "LICENSES"
                    else cls.t.binaries[line])
            cls.members.append((line.rstrip("/"), body))
        cls.released = cls.t.write(cls.members)
        # fuzz_frame's folder and its four builds
        cls.folder = sorted(n for n, _b in cls.members if n.split("/")[0] == cls.HELD)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root)
        sys.path[:] = cls.path

    def setUp(self):
        self.d = tempfile.mkdtemp(prefix="case-", dir=self.root)
        self.wf = load("pr.yml")
        self.assertEqual(len(self.folder), 5)

    def moved(self):
        """An archive of RELEASED's members with fuzz_frame's folder moved before LICENSES/: other bytes, and still
        the folder."""
        folder = [m for m in self.members if m[0].split("/")[0] == self.HELD]
        out = self.t.write(self.c4.before_licences([m for m in self.members if m not in folder], folder))
        self.assertNotEqual(out.read_bytes(), self.released.read_bytes())
        return out

    # the changes, each made to ORIGIN's worktree (a pathlib.Path)

    def pin(self, archive):
        """libdiginet's project.yaml pinning ARCHIVE, its bytes and sha256."""
        data = pathlib.Path(archive).read_bytes()
        return lambda tree: self.c4.edit_yaml(tree / "projects" / self.PROJECT / "project.yaml", lambda y: y[
            "assets"]["bin"].update(bytes=len(data), sha256=hashlib.sha256(data).hexdigest()))

    def hold(self, tree):
        """libdiginet/fuzz_frame held as main holds a fuzz target: fuzz_frame added to the private_harnesses field of
        libdiginet's project.yaml, and so to the tools/publish/private-harnesses.txt that `oft generate` writes from it
        (c4.write_held)."""
        self.c4.write_held(tree, ["%s/%s" % (self.PROJECT, self.HELD)])

    def rows(self, tree):
        """A note on one of libdiginet's rows of the licence table, and no other change of the table."""
        path = tree / self.c4.LICENCE_TSV
        lines = path.read_text().splitlines()
        at = next(i for i, line in enumerate(lines) if line.startswith(self.PROJECT + "\t"))
        lines[at] = "\t".join(lines[at].split("\t")[:5] + ["a note"])
        path.write_text("".join(line + "\n" for line in lines))

    def status(self, tree):
        """fuzz_frame not-included in libdiginet's project.yaml."""
        self.c4.edit_yaml(tree / "projects" / self.PROJECT / "project.yaml", lambda y: next(
            e for e in y["harnesses"] if e["name"] == self.HELD).update(status="not-included", reason="not-attempted"))

    def withheld(self, tree):
        """A comment added to tools/publish/withheld.yaml, and no other change: a shared path (D17 (c))."""
        path = tree / "tools" / "publish" / "withheld.yaml"
        path.write_text("# the projects withheld whole\n" + path.read_text())

    def commits(self, change, base_change=None):
        """{base, merge, group} of ORIGIN, each on a branch: the base, the judging tools and fixture e's facts pinning
        RELEASED, changed by BASE_CHANGE; the pull request's merge commit, as GitHub builds refs/pull/<n>/merge, and
        the merge queue group's own commit, each a merge of the base and a commit on it that changes it by CHANGE. The
        base of a BASE_CHANGE is made once in a class (self.bases, by the function BASE_CHANGE calls, so that each
        test's self.hold is one key): a commit no change writes, of the same files for each test that names it."""
        type(self).n += 1
        origin = pathlib.Path(self.origin)
        key = getattr(base_change, "__func__", base_change)
        if key not in self.bases:
            git(self.origin, "checkout", "-q", "-B", "main-%d" % self.n, self.tools)
            for rel in _files(self.t.tree):
                (origin / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(self.t.tree / rel, origin / rel)
            self.pin(self.released)(origin)
            if base_change:
                base_change(origin)
            git(self.origin, "add", "-A")
            git(self.origin, "commit", "-qm", "the facts")
            self.bases[key] = git(self.origin, "rev-parse", "HEAD")
        out = {"base": self.bases[key]}
        git(self.origin, "checkout", "-q", "-B", "change-%d" % self.n, out["base"])
        change(origin)
        git(self.origin, "add", "-A")
        git(self.origin, "commit", "-qm", "the change")
        tree = git(self.origin, "rev-parse", "HEAD^{tree}")
        for kind, message in (("merge", "Merge the change into main"), ("group", "Merge pull request #7")):
            out[kind] = git(self.origin, "commit-tree", tree, "-p", out["base"], "-p", "HEAD", "-m", message)
            git(self.origin, "branch", "%s-%d" % (kind, self.n), out[kind])
        return out

    def plan_run(self, github, ws, **kw):
        """The plan job's run (JobRun) for the run of GITHUB in the workspace WS, ORIGIN standing for GitHub and KW the
        run's other arguments, with head/ checked out as the job's checkout step checks it out."""
        job = JobRun(self, self.wf, "plan", {"github": github}, ws, origin=self.origin, **kw)
        checkout_head(self, self.wf, job)
        return job

    def plan(self, event, commits):
        """(exit status, output, archive_join's ARCHIVE_OUTPUTS, {plan, archive_head, archive_join: the run of the job,
        None for one GitHub does not start}) of the archive route for EVENT's run (pull_request or merge_group) on
        COMMITS: the plan job's steps that give archive_head's and archive_join's inputs, as the job runs them: its
        checkout of head/ (the merge commit, or the group's own commit); for a merge queue group its base step, and for
        a pull request the base step's answer, the merge commit's first parent (which that step also holds to the pull
        request's base branch with GitHub's API, not here), and its worktree of the base; then its archive step, the
        plan step's tools the base's; then archive_head, over a checkout of ORIGIN, and archive_join, each where
        GitHub starts it (judged_by gives the join's JUDGE_OUTPUTS). The exit status is 1 when one of the jobs failed,
        the output theirs in turn."""
        ws = tempfile.mkdtemp(prefix="plan-", dir=self.d)
        base = commits["base"]
        github = github_of(event, base, commits["merge" if event == "pull_request" else "group"])
        job = self.plan_run(github, ws)
        ids = archive_step_ids(self, self.wf)
        seed = {"hold": {"hold": "none", "do_not_merge": "false"}, "plan": {"tools": "base", "deferred": "false"}}
        if event == "pull_request":
            head = os.path.join(ws, "head")
            self.assertEqual(git(head, "rev-parse", "HEAD^1", env=job.env), base)
            git(head, "worktree", "add", "-q", "--detach", os.path.join(ws, "base"), base, env=job.env)
            seed["base"] = {"base": base, "routed": "true"}
        else:
            ids.add("base")
        rc, out = job.run(ids=ids, seed=seed)
        runs, texts = {"plan": job}, [out]
        done = {"plan": ("success" if rc == 0 else "failure", job_outputs(self.wf, "plan", job))}
        for name, (result, said, given, run) in after_plan(
                self, self.wf, done["plan"], github, JobRun,
                lambda name: tempfile.mkdtemp(prefix=name + "-", dir=self.d), self.origin).items():
            runs[name], done[name] = run, (result, given)
            texts.append(said)
        outputs = {name: done["archive_join"][1].get(name, "") for name in ARCHIVE_OUTPUTS}
        return int(any(result == "failure" for result, _given in done.values())), "".join(texts), outputs, runs

    def legs(self, event, commits, outputs, archive, judged):
        """[(exit status, output, the run)] of each leg of archive_check (its matrix expanded over archive_join's
        outputs), that checks libdiginet's archive, each leg's pins narrowed to
        libdiginet's (a merge queue group's run of a shared change plans every project's, in as few legs as hold them,
        so other's pin shares libdiginet's leg, and these tests hold no archive of the fixture's other project) for
        EVENT's run on COMMITS, with archive_join's OUTPUTS and JUDGED (its JUDGE_OUTPUTS), the plan step's tools the
        base's, and ARCHIVE, the archive the head pins, as archive-drafts' artifact. GitHub starts archive_check for
        them."""
        base = commits["base"]
        github = github_of(event, base, commits["merge" if event == "pull_request" else "group"])
        name = "%s-bin.tar.zst" % self.PROJECT
        mine = dict(outputs, archive_legs=json.dumps([dict(one, pins=[p for p in one["pins"] if p["file"] == name])
                                                      for one in json.loads(outputs["archive_legs"])]))
        needs = archive_needs(plan=dict(tools="base", base=base), join=dict(mine, **judged))
        job = self.wf["jobs"]["archive_check"]
        self.assertTrue(job_starts(job, {n: needs[n] for n in job["needs"]}), "GitHub starts no archive_check here")
        artifacts = {"archive-%s-%s-1" % (RUN_ID, name): {name: pathlib.Path(archive).read_bytes()}}
        return job_legs(self, self.wf, "archive_check", {"github": github, "needs": needs}, self.d, origin=self.origin,
                        artifacts=artifacts, only=lambda one: name in [p["file"] for p in one["pins"]])

    def verdict(self, event, commits, archive):
        """(archive_join's ARCHIVE_OUTPUTS, read (archive_every as its text, each other one as JSON), and for each leg
        of archive_check that checks libdiginet's archive (exit status, {member: the rest of its line} of each line
        archive_check.py printed of a member of libdiginet's archive, its two R11 rows, [whether each check it ran had
        --pin-kept]), the route's runs) of EVENT's run on COMMITS, ARCHIVE the archive the head pins."""
        rc, out, outputs, runs = self.plan(event, commits)
        self.assertEqual(rc, 0, out)
        legs = []
        for rc, out, job in self.legs(event, commits, outputs, archive, judged_by(self.wf, runs["archive_join"])):
            legs.append((rc, self.c4.ArchiveCheck.named(archive, out), r11_rows(self, out),
                         [kept for *_call, kept in check_calls(job)]))
        return {name: value if name == "archive_every" else json.loads(value) for name, value in outputs.items()}, \
            legs, runs

    def route_runs(self, runs):
        """{the checkout whose tools ran it, head or base: (BASE, HEAD, the scope)} of each archive_check.py route
        that the route's RUNS ran (the plan job's, archive_head's), one each at most, each commit as the commit id it
        names in the checkout of the job that ran it."""
        out = {}
        for job in (runs["plan"], runs["archive_head"]):
            for call in python_runs(job) if job else ():
                argv = call["argv"]
                if "route" not in argv:
                    continue
                at = argv.index("route")
                self.assertIn(len(argv), (at + 6, at + 7), argv)
                self.assertEqual(argv[at + 4], "--scope", argv)
                script = os.path.relpath(os.path.realpath(os.path.join(call["cwd"], argv[at - 1])),
                                         os.path.realpath(job.ws))
                copy = script.split(os.sep)[0]
                self.assertEqual(script, os.path.join(copy, *CHECK_CODE.split("/")))
                self.assertNotIn(copy, out)
                head = os.path.join(job.ws, "head")
                out[copy] = tuple(git(head, "rev-parse", a + "^{commit}", env=job.env)
                                  for a in argv[at + 2:at + 4]) + (argv[at + 5],)
        return out

    def route_call(self, runs):
        """(BASE, HEAD, the scope) of the archive_check.py route that the route's RUNS ran, each commit as the commit
        id it names: the same for each copy of the tools that ran it."""
        routes = self.route_runs(runs)
        self.assertEqual(len(set(routes.values())), 1, routes)
        return next(iter(routes.values()))

    def assertPrintedAndPassed(self, outputs, legs):
        """The plan listed libdiginet, its pin kept, in one leg, which checked it with --pin-kept, printed each member
        of fuzz_frame/ and no other, and passed."""
        self.assertEqual((outputs["archive_projects"], outputs["archive_kept"]), ([self.PROJECT], [self.PROJECT]))
        [(rc, named, rows, kept)] = legs
        self.assertEqual((rc, kept, [row[2] for row in rows]), (0, [True], ["PASS", "PASS"]), named)
        self.assertEqual(sorted(named), self.folder)
        for member, said in named.items():
            self.assertIn("held fuzz target", said, member)
            self.assertIn(self.HELD, said.split(" ", 1)[1], member)
            self.assertIn("pin is kept", said, member)

    # Which tools judge (D26), with the real tools: ORIGIN's base commit holds this checkout's tools, and the change is
    # made to the merge commit's copy of them

    def assertBothJudge(self, change):
        """CHANGE's merge queue group: the merge commit's route and the base's each route every project with the
        same arguments (the base's with --every too), and the one leg of archive_check that checks libdiginet's archive
        judges it with the base's tools, then with the merge commit's, each from its own checkout, each passing it,
        its pin kept, ending with its pass line. (archive_join's outputs, the route's runs)."""
        commits = self.commits(change)
        rc, out, outputs, runs = self.plan("merge_group", commits)
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(outputs["archive_projects"]), [self.PROJECT, "other"])
        judged = judged_by(self.wf, runs["archive_join"])
        self.assertEqual(judged, {"archive_judge": "head", "archive_base": "true"})
        self.assertEqual(self.route_runs(runs), {copy: (commits["base"], commits["group"], "group")
                                                  for copy in ("base", "head")})
        [(rc, out, job)] = self.legs("merge_group", commits, outputs, self.released, judged)
        self.assertEqual(rc, 0, out)
        calls = check_calls(job)
        self.assertEqual([(project, kept) for _script, _tree, project, _archive, kept in calls],
                         [(self.PROJECT, True)] * 2)
        for (script, *_rest), judging in zip(calls, (commits["base"], commits["group"])):
            self.assertTrue([path for path, commit in job.checkouts if commit == judging
                             and script.startswith(path + os.sep)], (script, job.checkouts))
        self.assertEqual(out.splitlines().count("%s: %s-bin.tar.zst passes" % (self.PROJECT, self.PROJECT)), 2, out)
        return outputs, runs


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class PinKept(PinKeptRuns, unittest.TestCase):
    """R4's exception on a pull request's run (PinKeptRuns): a hold alone, and after the hold a change of the licence
    table's rows alone or of a harness's status, keep libdiginet's pin, so that its leg prints fuzz_frame's folder and
    passes; a pin change to an archive that still holds the folder fails, naming it."""

    def test_a_hold_alone_prints_fuzz_frame_and_passes(self):
        # fuzz_frame added to libdiginet's private_harnesses and the generated private-harnesses.txt, and no pin changed
        outputs, legs, _plan = self.verdict("pull_request", self.commits(self.hold), self.released)
        self.assertPrintedAndPassed(outputs, legs)

    def test_after_the_hold_a_rows_only_change_prints_and_passes(self):
        outputs, legs, _plan = self.verdict("pull_request", self.commits(self.rows, base_change=self.hold),
                                            self.released)
        self.assertPrintedAndPassed(outputs, legs)

    def test_after_the_hold_a_harness_status_change_prints_and_passes(self):
        outputs, legs, _plan = self.verdict("pull_request", self.commits(self.status, base_change=self.hold),
                                            self.released)
        self.assertPrintedAndPassed(outputs, legs)

    def test_the_hold_with_a_pin_change_to_an_archive_that_holds_the_folder_fails_naming_fuzz_frame(self):
        moved = self.moved()
        outputs, legs, _plan = self.verdict(
            "pull_request", self.commits(self.c4.ArchiveCheckInputs.both(self.hold, self.pin(moved))), moved)
        self.assertEqual((outputs["archive_projects"], outputs["archive_kept"]), ([self.PROJECT], []))
        [(rc, named, _row, kept)] = legs
        self.assertEqual((rc, kept), (1, [False]), named)
        self.assertEqual(sorted(named), self.folder)
        for member, said in named.items():
            self.assertIn("held fuzz target", said, member)
            self.assertIn(self.HELD, said.split(" ", 1)[1], member)
            self.assertNotIn("pin is kept", said, member)


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class PinKeptGroup(PinKeptRuns, unittest.TestCase):
    """A merge queue group's run gives its pull request's verdict (PinKeptRuns): it routes over its own base and its
    own commit with --scope group, the pull request's run over its merge commit's first parent with --scope pr, for a
    change that keeps the pin and for one that changes it; and the two runs' paths to the base give one base commit."""

    def test_a_merge_group_gives_the_same_verdict(self):
        # the group's run routes over its own base (merge_group.base_sha, from the plan job's base step) and its own
        # commit with --scope group, the pull request's over its merge commit's first parent and that commit with
        # --scope pr: for a change that touches no shared path, the same outputs and the same leg verdicts, for a change
        # that keeps the pin and for one that changes it
        moved = self.moved()
        for name, change, archive in (("a rows-only change after the hold", self.rows, self.released),
                                      ("a pin change after the hold", self.pin(moved), moved)):
            with self.subTest(change=name):
                commits = self.commits(change, base_change=self.hold)
                pr = self.verdict("pull_request", commits, archive)
                group = self.verdict("merge_group", commits, archive)
                self.assertEqual(group[:2], pr[:2])
                self.assertEqual((pr[0]["archive_projects"], pr[0]["archive_every"]), ([self.PROJECT], ""))
                self.assertEqual(group[1][0][0], 0 if archive == self.released else 1)
                self.assertEqual(group[2]["plan"].scope["steps"]["base"]["outputs"].get("base"), commits["base"])
                self.assertEqual(self.route_call(pr[2]), (commits["base"], commits["merge"], "pr"))
                self.assertEqual(self.route_call(group[2]), (commits["base"], commits["group"], "group"))

    def base_of(self, github):
        """The base step's output `base` for the run of GITHUB on its commit (head/ checked out as the plan job checks
        it out), with a gh that answers the pull-request path's two reads as GitHub does for a merge commit built on
        its base branch's tip: the pull request's base branch, main, and the compare that finds its first parent
        there."""
        ws = tempfile.mkdtemp(prefix="base-", dir=self.d)
        fake = os.path.join(ws, "_fake")
        os.mkdir(fake)
        with open(os.path.join(fake, "gh"), "w") as f:
            f.write(BASE_GH)
        os.chmod(os.path.join(fake, "gh"), 0o755)
        job = self.plan_run(github, ws, path_extra=(fake,))
        rc, out = job.run(ids={"base"})
        self.assertEqual(rc, 0, out)
        return job.scope["steps"]["base"]["outputs"].get("base")

    def test_the_pull_request_and_merge_group_base_paths_give_the_same_base_commit(self):
        # one merge commit whose first parent is the base B: a pull request's run on it (the base step's pull-request
        # path: its first parent, on the base branch) and a merge queue group's run on it (merge_group.base_sha, which
        # GitHub sets to the group commit's first parent) each judge against B, so a pull request whose GROUP line is
        # set to true (T21, T22) routes over the base its merge queue group would
        commits = self.commits(self.rows)
        merge = commits["merge"]
        first = git(self.origin, "rev-parse", merge + "^1")
        self.assertEqual(first, commits["base"])
        self.assertEqual(self.base_of(pull_request(commits["base"], merge)), commits["base"])
        self.assertEqual(self.base_of(merge_group(first, merge)), commits["base"])


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class PinKeptShared(PinKeptRuns, unittest.TestCase):
    """The paths a change shares with every project (D17, PinKeptRuns): a hold and a shared change check their own
    project, or no archive, on their pull request, which names the path, and every project in their merge queue
    group."""

    def test_a_hold_checks_its_project_on_its_pull_request_and_every_project_in_its_merge_group(self):
        # the rules add up (D17): the hold changes libdiginet's project.yaml, which routes libdiginet, and the generated
        # private-harnesses.txt, a shared path. Its pull request's run checks libdiginet alone and names that path; its
        # merge queue group's run checks every project the head has an archive of, libdiginet and other, names no path,
        # and its leg of libdiginet's archive gives the pull request's verdict: fuzz_frame printed, and a pass
        commits = self.commits(self.hold)
        pr = self.verdict("pull_request", commits, self.released)
        group = self.verdict("merge_group", commits, self.released)
        self.assertPrintedAndPassed(*pr[:2])
        self.assertEqual(pr[0]["archive_every"], "tools/publish/private-harnesses.txt")
        every = [self.PROJECT, "other"]
        self.assertEqual([group[0][n] for n in ("archive_projects", "archive_kept", "archive_every")],
                         [every, every, ""])
        self.assertEqual(sorted(p["file"] for one in group[0]["archive_legs"] for p in one["pins"]),
                         [p + "-bin.tar.zst" for p in every])
        self.assertEqual(group[1], pr[1])
        self.assertEqual(self.route_call(group[2]), (commits["base"], commits["group"], "group"))

    def test_a_shared_change_checks_no_archive_on_its_pull_request_and_every_project_in_its_merge_group(self):
        # a comment added to withheld.yaml alone (T14's rehearsal (c)): the pull request's run plans no archive, so no
        # archive job starts, and outputs the path as archive_every, which required's summary names, saying that the
        # merge queue group checks every project's archive; the group's run of the same change plans every project the
        # head has an archive of, libdiginet and other, though the change touches neither's files, and its leg of
        # libdiginet's archive passes
        path = "tools/publish/withheld.yaml"
        commits = self.commits(self.withheld)
        rc, out, outputs, runs = self.plan("pull_request", commits)
        self.assertEqual(rc, 0, out)
        self.assertEqual(outputs, dict(NO_ARCHIVE, archive_every=path))
        self.assertEqual(self.route_call(runs), (commits["base"], commits["merge"], "pr"))
        # the base's route, which routes no project, lists no pin
        self.assertEqual(json.loads(read_route(job_outputs(self.wf, "plan", runs["plan"]), "base"))["pins"], [])
        needs = archive_needs(join=outputs, archive__drafts="skipped")
        for name in ("archive-drafts", "archive_check"):
            job = self.wf["jobs"][name]
            self.assertFalse(job_starts(job, {n: needs[n] for n in job["needs"]}), name)
        rc, out, required = run_required(self, self.wf, **outputs)
        self.assertEqual(rc, 0, out)
        [said] = [line for line in "".join(required.summary).splitlines() if path in line]
        self.assertIn("merge queue group", said)
        self.assertIn("every project", said)
        outputs, legs, runs = self.verdict("merge_group", commits, self.released)
        every = [self.PROJECT, "other"]
        self.assertEqual([outputs[n] for n in ("archive_projects", "archive_kept", "archive_every")],
                         [every, every, ""])
        self.assertEqual(self.route_call(runs), (commits["base"], commits["group"], "group"))
        [(rc, named, rows, kept)] = legs
        self.assertEqual((rc, kept, [row[2] for row in rows], named), (0, [True], ["PASS", "PASS"], {}))


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class PinKeptJudges(PinKeptRuns, unittest.TestCase):
    """A change of the check's code, or of tools/oft/requirements.txt alone, which pip installs before any code of the
    check runs (D26, PinKeptRuns): its merge queue group judges with the merge commit's tools and with the base's, and
    each passes libdiginet's archive, its pin kept (assertBothJudge)."""

    def test_a_merge_group_that_changes_the_checks_code_also_judges_with_the_bases_tools(self):
        self.assertBothJudge(self.c4.ArchiveCheckInputs.append(CHECK_CODE, "# a change of a file of the check\n"))

    def test_a_merge_group_that_changes_only_requirements_txt_checks_every_project_with_both_judges(self):
        # pip installs tools/oft/requirements.txt for every judge of the check before any code of the check runs, so a
        # change of it alone is a change of the check: its group routes every project, and both tools judge
        self.assertBothJudge(self.c4.ArchiveCheckInputs.append("tools/oft/requirements.txt",
                                                               "# a change of a file of the check\n"))


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class PinKeptData(PinKeptRuns, unittest.TestCase):
    """A change of a data file (D26, PinKeptRuns): a data file of tools/oft is the check's, so its merge queue group
    judges with both sets of tools; the shared data of the facts (the licence table's header, private-harnesses.txt)
    is what the check reads and not the check, so its group judges with the merge commit's tools alone."""

    def test_a_merge_group_that_changes_a_tools_oft_data_file_also_judges_with_the_bases_tools(self):
        self.assertBothJudge(self.c4.ArchiveCheckInputs.append("tools/oft/phrasebook.yaml",
                                                               "# a change of a file of the check\n"))

    def test_a_merge_group_that_changes_only_shared_data_judges_with_the_merge_commit_alone(self):
        # the licence table's header, and private-harnesses.txt: the facts the check reads, not the check. Both
        # copies route every project, and archive_check judges with the merge commit's tools alone
        private = self.c4.ArchiveCheckInputs.append("tools/publish/private-harnesses.txt",
                                                    "%s/%s\n" % (self.PROJECT, self.HELD))
        for name, change in (("the table's header", self.c4.ArchiveCheckInputs.header),
                             ("private-harnesses.txt", private)):
            with self.subTest(change=name):
                commits = self.commits(change)
                rc, out, outputs, runs = self.plan("merge_group", commits)
                self.assertEqual(rc, 0, out)
                self.assertEqual(json.loads(outputs["archive_projects"]), [self.PROJECT, "other"])
                judged = judged_by(self.wf, runs["archive_join"])
                self.assertEqual(judged, {"archive_judge": "head", "archive_base": "false"})
                self.assertEqual(self.route_runs(runs), {copy: (commits["base"], commits["group"], "group")
                                                          for copy in ("base", "head")})
                self.assertEqual(judges(self.wf, dict(outputs, **judged)), ["head"])


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
@unittest.skipUnless(HAVE_C4, NO_C4)
class PinKeptNarrow(PinKeptRuns, unittest.TestCase):
    """A merge commit whose tools route or list less than the base's (D26, PinKeptRuns): a router that leaves out a
    project the base's routes, and an `oft fetch --list` that leaves out the project's archive. The union of the two
    routes still checks the project, and both sets of tools judge it."""

    def before_last_block(self, rel, block):
        """A change of the tree: BLOCK before the last block, LAST_BLOCK, of the file REL, which holds that line once
        (before_last)."""

        def change(tree):
            path = tree / rel
            path.write_text(before_last(self, path.read_text(), block))
        return change

    # this test's change to the merge commit's archive_check.py, before its last block: a router narrower than the
    # base's, whose inputs_of routes no libdiginet and says so on stderr
    NARROW = '''
_routed = inputs_of


def inputs_of(repo, base, head, scope):
    every, tools, routed = _routed(repo, base, head, scope)
    print("the narrower router routes no libdiginet", file=sys.stderr)
    return every, tools, [r for r in routed if r[0] != "libdiginet"]


'''

    def test_a_project_only_one_inputs_routes_takes_that_runs_verdict(self):
        # after the hold, a change whose router rightly narrows: the merge commit's route has no libdiginet, the
        # base's routes it, kept. A route that does not route a project gives it no verdict, so libdiginet is kept, and
        # each verdict of archive_check (the change touches the check's code: both tools judge) checks it with
        # --pin-kept: fuzz_frame's folder is printed, not refused, and each passes
        commits = self.commits(self.before_last_block(CHECK_CODE, self.NARROW), base_change=self.hold)
        rc, out, outputs, runs = self.plan("merge_group", commits)
        self.assertEqual(rc, 0, out)
        self.assertIn("the narrower router routes no libdiginet", out)
        every = [self.PROJECT, "other"]
        self.assertEqual([json.loads(outputs[n]) for n in ("archive_projects", "archive_kept")], [every, every])
        judged = judged_by(self.wf, runs["archive_join"])
        self.assertEqual(judged, {"archive_judge": "head", "archive_base": "true"})
        [(rc, out, job)] = self.legs("merge_group", commits, outputs, self.released, judged)
        named = self.c4.ArchiveCheck.named(self.released, out)
        self.assertEqual((rc, [kept for *_call, kept in check_calls(job)]), (0, [True, True]), out)
        self.assertEqual(sorted(named), self.folder)
        for member, said in named.items():
            self.assertIn("pin is kept", said, member)

    # this test's change to the merge commit's tools/oft/fetch.py, before its last block: an `oft fetch --list` that
    # leaves out libdiginet's binary archive, and lists every other asset as before
    DROP = '''
_fetch_before_drop = fetch


def fetch(root, projects, *args, listing=False, out=sys.stdout, **kw):
    import io
    printed = io.StringIO()
    code = _fetch_before_drop(root, projects, *args, listing=listing, out=printed, **kw)
    out.write("".join(line for line in printed.getvalue().splitlines(True)
                      if not (listing and line.split()[1:2] == ["libdiginet-bin.tar.zst"])))
    return code


'''

    def test_a_merge_group_whose_merge_commit_list_leaves_out_an_archive_still_checks_it_with_both_judges(self):
        # a change of tools/oft/fetch.py, a file of the check, whose `oft fetch --list` leaves out libdiginet's binary
        # archive (DROP): the merge commit's list gives no pin of it, and the base's gives the one the facts pin. The
        # legs hold the union of the two lists' pins, that pin among them, archive_join says that the base's list
        # alone held it, and both tools judge (assertBothJudge): the leg of archive_check checks libdiginet's archive
        # with the base's tools and then the merge commit's, and each passes
        name = "%s-bin.tar.zst" % self.PROJECT
        outputs, runs = self.assertBothJudge(self.before_last_block("tools/oft/fetch.py", self.DROP))
        plan, joined_out = runs["plan"], "".join(runs["archive_join"].out)

        def listed(copy):
            # the pins of libdiginet's archive that COPY's tools list over the plan job's head/
            run = subprocess.run([sys.executable, "-B", "-m", "oft", "--root", "head", "fetch", "--list", self.PROJECT],
                                 cwd=plan.ws, env=dict(plan.env, PYTHONPATH=os.path.join(plan.ws, copy, "tools")),
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            return [dict(zip(("release", "file", "sha256"), words))
                    for words in map(str.split, run.stdout.splitlines()) if words[1:2] == [name]]

        self.assertEqual(listed("head"), [])
        [pinned] = listed("base")
        self.assertEqual(pinned["sha256"], hashlib.sha256(self.released.read_bytes()).hexdigest())
        pins = [p for one in json.loads(outputs["archive_legs"]) for p in one["pins"]]
        self.assertEqual([p for p in pins if p["file"] == name], [pinned])
        self.assertTrue([line for line in joined_out.splitlines() if name in line and "the base's" in line],
                        joined_out)


# R4's split of the archive route (Dispatch issue OSSV-717, R4, D35; plans v64 to v67). The plan job routes with the
# base's tools alone. archive_head, a job of its own on a runner of its own, runs the merge commit's route.
# archive_join runs no code of the change: it checks that route and joins it with the base's. The archive jobs and
# required read the join, and each archive job checks each archive's sha256 against its pin.

# the keys of the JSON line that `archive_check.py route` prints (D35 (2)), and the kinds of item in its two lists
ROUTE_KEYS = ("format", "every", "tools", "routed", "pins")
ITEM_KINDS = ("routed item", "name", "verdict", "pin", "release", "file", "sha256")
# archive_join's outputs, which archive-drafts, archive_check and required read (D35 (5), (6))
JOIN_OUTPUTS = ARCHIVE_OUTPUTS + JUDGE_OUTPUTS
# How a route goes from the job that writes it to archive_join (D35 (5), the architect's decision of 2026-11-25,
# corrected at 14:35Z): its JSON line after gzip -9 and then base64 -w0, cut into at most ROUTE_PIECES pieces of at
# most ROUTE_PIECE characters each, an unused piece ""; the join decodes at most ROUTE_CAP bytes. NAMES_BOUND is the
# most characters of archive_names (the architect's condition of 14:40Z). Linux does not start a process when one of
# its environment strings, NAME=VALUE and its end byte, is over MAX_ARG_STRLEN bytes (execve(2): E2BIG).
ROUTE_PIECE, ROUTE_PIECES, ROUTE_CAP, NAMES_BOUND, MAX_ARG_STRLEN = 120_000, 4, 1_000_000, 120_000, 131_072
# {whose: (the job that writes the route, the start of the names of its outputs, the start of archive_join's env
# names for it, the words of a fault line that name the route)}
ROUTES = {"base": ("plan", "archive_base_route", "BASE_ROUTE", "the base's"),
          "head": ("archive_head", "route", "HEAD_ROUTE", "the merge commit's")}
# the fork step's archive sentence (pr.yml:1209 at a commit of #3270, 2026-11-25), which archive_join says now (D35 (5))
FORK_SENTENCE = ("this change touches an input of the check of a binary archive, which archive-drafts downloads with a "
                 "write token, and a pull request from a fork gets a read-only one. A maintainer runs the change again "
                 "from a branch in this repository.")
# R4's words for a name that is no folder of projects/ at BASE or at HEAD (c14's plant 2), %s the name
NO_PROJECT = "the merge commit's route names \"%s\", which is no project of the base's or the merge commit's tree"
# the line of the plan's archive step, and of archive_join, for an archive_names over NAMES_BOUND (plan v67), %s the
# list's length
NAMES_OVER = ("archive_names is %s characters, over the 120,000 that one environment string of archive_join may hold "
              "(Linux's MAX_ARG_STRLEN is 131,072 bytes)")
# the folders of projects/ of ArchiveJoin's runs (their NAMES): Zlib is a folder whose name is no project's name
NAMES = ["Zlib", "libdiginet", "other", "zlib"]
# what c14's plant 1 makes the base's plan-lint-gate.sh print
MARKER = "C14-PLANTED-MARKER"
# the files of the base that the plan job's later steps run, which no code of the change may change (c14 (1))
BASE_READS = (CHECK_CODE, ".github/scripts/pr/plan-lint-gate.sh")


def compact(value):
    """VALUE as JSON on one line, as jq's @json and -c write it."""
    return json.dumps(value, separators=(",", ":"))


def pin_item(project, other_sha=False):
    """PROJECT's -bin pin as an item of a route's pins: [release, file, sha256] of bin_pin."""
    pin = bin_pin(project, other_sha)
    return [pin["release"], pin["file"], pin["sha256"]]


def route(routed=(), pins=None, every="", tools="", **more):
    """A route as `archive_check.py route` prints it (D35 (2)), read: ROUTED ([name, kept or changed] each), PINS
    ([release, file, sha256] each; by default the -bin pin of each routed project, pin_item), EVERY, TOOLS, and MORE
    keys."""
    out = {"format": 1, "every": every, "tools": tools, "routed": [list(r) for r in routed],
           "pins": [pin_item(r[0]) for r in routed] if pins is None else [list(p) for p in pins]}
    out.update(more)
    return out


def route_line(given):
    """The line that a route's writer reads: a route (a dict) as one line of JSON, or GIVEN, a text, as it is."""
    return compact(given) if isinstance(given, dict) else given


def encode_route(given):
    """The text that a writer makes of the route GIVEN (route_line): gzip -9 of its line, then base64 -w0."""
    return base64.b64encode(gzip.compress(route_line(given).encode(), compresslevel=9, mtime=0)).decode()


def route_pieces(text, size=ROUTE_PIECE):
    """TEXT cut into pieces of SIZE characters, in order, then "" for each unused piece up to ROUTE_PIECES (a text of
    more than ROUTE_PIECES * SIZE characters gives more pieces)."""
    pieces = [text[i:i + size] for i in range(0, len(text), size)]
    return pieces + [""] * (ROUTE_PIECES - len(pieces))


def route_outputs(whose, given=None, pieces=None):
    """The outputs of the job that writes WHOSE route (base: the plan job's archive_base_route_1 to _4; head:
    archive_head's route_1 to route_4) for the route GIVEN, encoded and cut as the writers do it, or for PIECES as
    they are; with neither, no route (each piece ""). These tests say in this one place how a route travels."""
    if pieces is None:
        pieces = [""] * ROUTE_PIECES if given is None else route_pieces(encode_route(given))
    return {"%s_%d" % (ROUTES[whose][1], i + 1): piece for i, piece in enumerate(pieces)}


def read_route(outputs, whose):
    """The line of WHOSE route that OUTPUTS (the outputs of its writer, as route_outputs names them) hold, decoded as
    archive_join decodes it; "" when each piece is empty."""
    text = "".join(outputs.get("%s_%d" % (ROUTES[whose][1], i + 1)) or "" for i in range(ROUTE_PIECES))
    return gzip.decompress(base64.b64decode(text, validate=True)).decode() if text else ""


class RunnerJobRun(JobRun):
    """JobRun with the limit of a Linux runner on one environment string (MAX_ARG_STRLEN, 131,072 bytes with the
    string's end byte): a step whose environment holds a longer NAME=VALUE does not start (execve refuses it with
    E2BIG), and so fails, here as on GitHub, whatever larger limit the kernel of the test has (gVisor's is about
    512 KB)."""

    def shell(self, script, env, workdir=None, shell=None):
        full = dict(self.env, **env)
        over = sorted(k for k, v in full.items() if len(k.encode()) + len(v.encode()) + 2 > MAX_ARG_STRLEN)
        if over:
            self.n += 1
            self.out.append("the runner did not start this step: its environment string %s is over %d bytes "
                            "(execve: E2BIG)\n" % (over[0], MAX_ARG_STRLEN))
            return 1, {}
        return super().shell(script, env, workdir, shell)


def needs_of(job):
    """The jobs that JOB needs, a list (pr.yml writes one need as a word)."""
    needs = job.get("needs") or []
    return [needs] if isinstance(needs, str) else list(needs)


def job_starts(job, needs, github=None):
    """Whether GitHub starts JOB with NEEDS ({job: {result, outputs}}) in the run of GITHUB (a pull request's when
    None): its if: over those contexts, success() being the success of each job it needs."""
    ok = all((needs.get(n) or {}).get("result") == "success" for n in needs_of(job))
    return runs(job.get("if"), {"needs": needs, "github": github or pull_request("b" * 40, "c" * 40)}, ok)


def job_outputs(wf, name, run):
    """{output: its value} of each output that WF's job NAME declares, as GitHub gives them after RUN (JobRun)."""
    return {k: helpers.gh_text(render(v, run.scope)) for k, v in (wf["jobs"][name].get("outputs") or {}).items()}


def after_plan(test, wf, plan, github, job_run, workspace, origin, env=None, keys=None):
    """{archive_head, archive_join: (its result, its output, its outputs, the run; ("skipped", "", {}, None) for a job
    GitHub does not start)} of WF's two jobs after the plan job and the keys job, which ended PLAN and KEYS ((its
    result, its outputs); KEYS by default as the plan ended, with no fork), each run in turn where GitHub starts it in
    the run of GITHUB, its needs the results and outputs of the jobs before it: as JOB_RUN (JobRun or RunnerJobRun)
    runs it in the workspace WORKSPACE(its name) makes, ORIGIN standing for GitHub and ENV added to its environment."""
    ended, done = {"plan": plan, "keys": keys or (plan[0] if plan[0] == "success" else "skipped", {})}, {}
    for name in ("archive_head", "archive_join"):
        needs = {n: {"result": result, "outputs": outputs} for n, (result, outputs) in ended.items()}
        if not job_starts(wf["jobs"][name], needs, github):
            ended[name], done[name] = ("skipped", {}), ("skipped", "", {}, None)
            continue
        run = job_run(test, wf, name, {"github": github, "needs": needs}, workspace(name), origin=origin)
        run.env.update(env or {})
        code, said = run.run()
        ended[name] = ("success" if code == 0 else "failure", job_outputs(wf, name, run))
        done[name] = (ended[name][0], said, ended[name][1], run)
    return done


def planned(test, outputs):
    """{archive_projects, archive_kept: their lists; pins: the pins of archive_legs, [release, file, sha256] each,
    sorted; legs: the count of legs; archive_every, archive_judge, archive_base: as they are} of archive_join's
    OUTPUTS, each leg held to its form: {index, pins}, the index its place, 1 to 6 pins {release, file, sha256} each,
    in ceil(archives / 6) legs (D15 (1))."""
    legs = json.loads(outputs["archive_legs"])
    test.assertIsInstance(legs, list, outputs["archive_legs"])
    pins = []
    for i, one in enumerate(legs):
        test.assertEqual((sorted(one), one["index"]), (["index", "pins"], i), one)
        test.assertTrue(1 <= len(one["pins"]) <= 6, one)
        for pin in one["pins"]:
            test.assertEqual(sorted(pin), ["file", "release", "sha256"], pin)
            pins.append([pin["release"], pin["file"], pin["sha256"]])
    test.assertEqual(len(legs), (len(pins) + 5) // 6, outputs["archive_legs"])
    return {"archive_projects": json.loads(outputs["archive_projects"]),
            "archive_kept": json.loads(outputs["archive_kept"]), "pins": sorted(pins), "legs": len(legs),
            **{k: outputs[k] for k in ("archive_every", "archive_judge", "archive_base")}}


def run_join(test, wf, judge="head", scope="group", base=None, head=None, head_result=None, names=NAMES, fork="",
             base_pieces=None, head_pieces=None, names_text=None):
    """(exit status, output, its outputs, the run) of WF's job archive_join, run whole as a Linux runner runs it
    (RunnerJobRun), after a plan job that answered JUDGE, SCOPE and NAMES (as one line of JSON, sorted, or NAMES_TEXT
    as it is) and wrote the base's route BASE (route_outputs: a route, a text, or None for a base with no
    archive_check.py; or BASE_PIECES as they are), a keys job that answered FORK, and an archive_head that ended
    HEAD_RESULT (by default success where it wrote a route, else skipped) and wrote the route HEAD (or HEAD_PIECES)."""
    jobs = wf["jobs"]
    test.assertIn("archive_join", sorted(jobs), "pr.yml has no job archive_join")
    if head_result is None:
        head_result = "skipped" if head is None and head_pieces is None else "success"
    plan = plan_outputs(archive_judge=judge, archive_scope=scope, fork=fork,
                        archive_names=compact(sorted(names)) if names_text is None else names_text,
                        **route_outputs("base", base, base_pieces))
    written = route_outputs("head", head, head_pieces) if head_result == "success" else {}
    needs = {"plan": {"result": "success", "outputs": plan}, "keys": {"result": "success", "outputs": plan},
             "archive_head": {"result": head_result, "outputs": written}}
    github = merge_group("b" * 40, "c" * 40) if scope == "group" else pull_request("b" * 40, "c" * 40)
    test.assertTrue(job_starts(jobs["archive_join"], needs, github), "GitHub starts no archive_join here")
    ws = tempfile.mkdtemp(prefix="oft-join-")
    test.addCleanup(shutil.rmtree, ws)
    run = RunnerJobRun(test, wf, "archive_join", {"github": github, "needs": needs}, ws)
    rc, out = run.run()
    outputs = job_outputs(wf, "archive_join", run)
    test.assertLessEqual(set(JOIN_OUTPUTS), set(outputs), "archive_join's outputs")
    return rc, out, outputs, run


def required_with(test, wf, join=("success", None), head=("skipped", {}), drafts="skipped", check="skipped",
                  plan=None, github=None):
    """(exit status, output, the run) of WF's job required, run whole, for a run (GITHUB, a pull request's when None)
    that plans no harness, the plan's other outputs as PLAN gives them (plan_outputs), archive_head and archive_join
    ending as HEAD and JOIN ((result, outputs); JOIN's outputs None: no archive, the base's tools judging), and
    archive-drafts and archive_check ending DRAFTS and CHECK; archive_facts ends as GitHub starts it (required_run)."""
    test.assertLessEqual({"archive_head", "archive_facts", "archive_join"}, set(needs_of(wf["jobs"]["required"])),
                         "required does not need archive_head, archive_facts and archive_join")
    ended = {"plan": {"outputs": plan_outputs(**(plan or {}))},
             "archive_join": {"result": join[0], "outputs": joined() if join[1] is None else join[1]},
             "archive_head": {"result": head[0], "outputs": head[1]},
             "archive-drafts": {"result": drafts}, "archive_check": {"result": check}}
    return required_run(test, wf, ended, github or pull_request("b" * 40, "c" * 40), RunnerJobRun)


def many_pins_route(count=6 * 256, seed=1536):
    """(a route of COUNT projects, each routed and pinned, kept or changed at random; the projects' names, sorted):
    names of 4 to 20 characters, each pin of a draft release (enroll-<p>-<12 hexadecimal digits>) with a random
    sha256, as a merge queue group's --every route of that many archives is."""
    rng = random.Random(seed)
    first, rest = "abcdefghijklmnopqrstuvwxyz0123456789", "abcdefghijklmnopqrstuvwxyz0123456789-_"
    names = set()
    while len(names) < count:
        names.add(rng.choice(first) + "".join(rng.choice(rest) for _ in range(rng.randint(3, 19))))
    names = sorted(names)
    routed = [[p, rng.choice(("kept", "changed"))] for p in names]
    pins = [["enroll-%s-%012x" % (p, rng.getrandbits(48)), p + "-bin.tar.zst", "%064x" % rng.getrandbits(256)]
            for p in names]
    return route(routed, pins), names


def names_of_length(total):
    """The folder names of projects/, sorted, libdiginet, other and zlib among them, whose list as one line of JSON
    (compact(), as archive_names is written) is TOTAL characters long."""
    names = ["libdiginet", "other", "zlib"]
    length = len(compact(names))
    while total - length > 2 * (117 + 3):
        names.append("n%04d%s" % (len(names), "x" * 112))
        length += 117 + 3
    names.append("n%04d" % len(names) + "y" * (total - length - 3 - 5))
    names.sort()
    assert len(compact(names)) == total, (len(compact(names)), total)
    return names


# the -bin pin of each project of the --every lists of FORMS_BASE and CHAIN_BASE
EVERY_PINS = [pin_item(p) for p in ("libdiginet", "other", "zlib")]
# The base's route and the merge commit's of the runs of HEAD_FORMS: a merge queue group whose base's --every list
# pins every project and routes zlib, kept, and whose merge commit routes libdiginet
FORMS_BASE = route([["zlib", "kept"]], pins=EVERY_PINS)
FORMS_HEAD = route([["libdiginet", "changed"]])
# a route whose encoding takes five pieces (535,644 characters): an `every` of 704,000 hexadecimal digits
WIDE = route(every="".join(hashlib.sha256(b"%d" % i).hexdigest() for i in range(11000)))


def _head_forms():
    """HEAD_FORMS (below)."""
    head, sha, release = FORMS_HEAD, bin_pin("libdiginet")["sha256"], bin_pin("libdiginet")["release"]
    line, encoded = route_line(head), encode_route(head)
    five = route_pieces(encode_route(WIDE))
    assert len(five) == ROUTE_PIECES + 1, len(five)

    def form(name, where, kind=None, words=(), said=None, message=None, commands=(), **given):
        return {"name": name, "where": where, "kind": kind, "words": words, "said": said, "message": message,
                "commands": commands, "given": given}

    def field(name, key, value, **more):
        # FORMS_HEAD but for KEY, which holds VALUE: the fault's line names KEY and VALUE as JSON
        return form(name, key, words=(key, compact(value)), head=dict(head, **{key: value}), **more)

    def item(name, where, kind, value, **parts):
        # FORMS_HEAD with PARTS (routed, pins) for its own: the fault's line names WHERE and VALUE as JSON
        return form(name, where, kind, words=(where, compact(value)), head=dict(head, **parts))

    pins = [pin_item("libdiginet")]
    return [
        # the pieces (D35 (5)): each fault's line names the route and the piece, or the fault of the decode
        form("an empty route", "transport", said=r"\bpieces?\b|\bempty\b", head_pieces=[""] * ROUTE_PIECES),
        form("a piece over 120,000 characters", "transport", said=r"(?:HEAD_ROUTE_|piece )2\b",
             head_pieces=["QUJD" * 30000, "QUJD" * 30000 + "Q", "", ""]),
        form("a fifth piece: the four that the join reads are a gzip stream cut short", "transport",
             said=r"\bpieces?\b|gzip|1,?000,?000", head_pieces=five[:ROUTE_PIECES]),
        form("a non-empty piece after an empty one", "transport", said=r"(?:HEAD_ROUTE_|piece )[23]\b",
             head_pieces=[encoded[:len(encoded) // 2], "", encoded[len(encoded) // 2:], ""]),
        form("text that is not base64", "transport", said=r"(?:HEAD_ROUTE_|piece )1\b|base64",
             head_pieces=["not base64: {}", "", "", ""]),
        form("base64 that is not gzip", "transport", said=r"gzip",
             head_pieces=route_pieces(base64.b64encode(line.encode()).decode())),
        form("gzip that decodes to more than 1,000,000 bytes", "transport", said=r"1,?000,?000",
             head=line + " " * (ROUTE_CAP + 1 - len(line))),
        # the JSON, each form encoded and cut as the writers do it (route_outputs)
        form("text that is not JSON", "route", head='{"format": 1, '),
        form("an empty line", "route", head=""),
        form("an array", "route", head="[]"),
        form("a missing key", "route", words=("pins",), head={k: v for k, v in head.items() if k != "pins"}),
        form("an extra key", "route", words=("more",), head=dict(head, more=1)),
        field("a format other than 1", "format", 2),
        field("a format that is the text 1", "format", "1"),
        field("an every that is not a path", "every", "tools/publish/withheld.yaml and more"),
        field("an every over 300 characters", "every", "a" * 301),
        field("a tools that is not a path", "tools", "/" + CHECK_CODE),
        item("a routed item of one item", "routed", "routed item", ["libdiginet"], routed=[["libdiginet"]],
             pins=pins),
        item("a routed item of three items", "routed", "routed item", ["libdiginet", "changed", "kept"],
             routed=[["libdiginet", "changed", "kept"]], pins=pins),
        item("a verdict other than kept or changed", "routed", "verdict", "same", routed=[["libdiginet", "same"]],
             pins=pins),
        item("a name that does not match", "routed", "name", "Zlib", routed=[["Zlib", "changed"]], pins=pins),
        item("a name twice", "routed", "name", "libdiginet", routed=[["libdiginet", "changed"], ["libdiginet", "kept"]],
             pins=pins),
        form("a name in neither tree", "routed", "name", message=NO_PROJECT % "no-such-project",
             head=dict(head, routed=[["no-such-project", "changed"]], pins=pins)),
        item("a pin of two items", "pins", "pin", [release, "libdiginet-bin.tar.zst"],
             pins=[[release, "libdiginet-bin.tar.zst"]]),
        item("a pin of four items", "pins", "pin", [release, "libdiginet-bin.tar.zst", sha, 4096],
             pins=[[release, "libdiginet-bin.tar.zst", sha, 4096]]),
        # a file of a project of neither tree: the line names it in pins, or in R4's words
        form("a pin whose file is another project's", "pins", "file",
             said=r'pins.*"no-such-project-bin\.tar\.zst"|names "no-such-project"',
             head=dict(head, pins=[[release, "no-such-project-bin.tar.zst", sha]])),
        item("a pin whose file is not a -bin.tar.zst", "pins", "file", "libdiginet-src.tar.zst",
             pins=[[release, "libdiginet-src.tar.zst", sha]]),
        item("a release not in the tag form", "pins", "release", "enroll-libdiginet-0123",
             pins=[["enroll-libdiginet-0123", "libdiginet-bin.tar.zst", sha]]),
        item("a sha256 of 63 digits", "pins", "sha256", sha[:63], pins=[[release, "libdiginet-bin.tar.zst", sha[:63]]]),
        item("a sha256 in upper case", "pins", "sha256", sha.upper(),
             pins=[[release, "libdiginet-bin.tar.zst", sha.upper()]]),
        form("more than 256 x 6 pins", "pins", words=("pins",), head=dict(head, pins=pins * (6 * 256 + 1))),
        field("a value that holds a newline", "every", "tools/publish/withheld.yaml\n::warning::planted",
              commands=("::warning::planted",)),
        field("a value that holds ::", "tools", "::stop-commands::planted", commands=("::stop-commands::",)),
    ]


# The forms of a route that archive_join refuses (D35 (5)), as the merge commit's route (each beside FORMS_BASE, in a
# merge queue group whose trees' folders are NAMES) and as the base's (test_the_join_refuses_each_form_the_base_route_
# may_not_write): {name; where, the part of the route it is wrong in (a key of ROUTE_KEYS, "route" for the whole JSON,
# "transport" for its pieces); kind, the kind of item (ITEM_KINDS) or None; words, which the fault's line holds beside
# the route's name (the field, and the value as JSON); said, a pattern that line matches; message, the whole text of
# that line where R4 gives it; commands, workflow commands that no line of the output may start with; given,
# run_join's arguments for the merge commit's route}. The route of each form from "text that is not JSON" on is
# encoded and cut as the writers do it.
HEAD_FORMS = _head_forms()

# The stand-in of the rows that run the plan job, archive_head and archive_join of pr.yml in turn (route_chain), c14's
# runs in the pod among them: each copy's tools/enroll/ci/archive_check.py, which logs to STAND_IN_LOG which copy ran
# (base or head), and, run as `route REPO BASE HEAD --scope pr|group [--every]`, prints the route in the file
# STAND_IN_<COPY>_ROUTE_FILE (by default a route of no project) as it is, one line of JSON, as the real route does (it
# lists the pins itself, so the pins are in the route). A copy that STAND_IN_<COPY>_EXIT names a status of fails its
# route as the real one fails: a line on stderr, nothing on stdout, and that exit status. With PLANT (c14's plant 1),
# the head's copy first does what any code of the change can do on the runner it runs on: it makes the base's
# archive_check.py under $GITHUB_WORKSPACE/base print no project (PLANTED_CHECK), and the base's plan-lint-gate.sh
# there print MARKER and then run as before.
ROUTE_CHECK = r'''
argv = sys.argv[1:]
with open(os.environ["STAND_IN_LOG"], "a") as f:
    f.write(json.dumps({"copy": COPY, "tool": "archive_check.py", "argv": argv, "cwd": os.getcwd()}) + "\n")
if PLANT:
    ws = os.environ["GITHUB_WORKSPACE"]
    check = os.path.join(ws, "base", "tools", "enroll", "ci", "archive_check.py")
    gate = os.path.join(ws, "base", ".github", "scripts", "pr", "plan-lint-gate.sh")
    before = open(gate).read() if os.path.exists(gate) else ""
    for path, text in ((check, PLANTED), (gate, "echo %s\n%s" % (MARKER, before))):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)
code = int(os.environ.get("STAND_IN_%s_EXIT" % COPY.upper()) or "0")
if code:
    print("the stand-in archive_check.py of the %s's tools exits %d" % (COPY, code), file=sys.stderr)
    sys.exit(code)
given = os.environ.get("STAND_IN_%s_ROUTE_FILE" % COPY.upper())
text = open(given).read().strip() if given else json.dumps(NONE)
scopes = (["--scope", "pr"], ["--scope", "group"])
if argv[:1] == ["route"] and len(argv) in (6, 7) and argv[4:6] in scopes and argv[6:] in ([], ["--every"]):
    print(text)
else:
    sys.exit("the stand-in archive_check.py runs only route, with its arguments")
'''
# the base's archive_check.py as c14's plant 1 writes it: it logs that it ran, and routes no project
PLANTED_CHECK = r'''import json, os, sys
with open(os.environ["STAND_IN_LOG"], "a") as f:
    f.write(json.dumps({"copy": "planted", "tool": "archive_check.py", "argv": sys.argv[1:]}) + "\n")
if sys.argv[1:2] == ["route"]:
    print(json.dumps({"format": 1, "every": "", "tools": "", "routed": [], "pins": []}))
'''
# a stand-in of the base's .github/scripts/pr/plan-lint-gate.sh: it logs that it ran, and gives the step's outputs
LINT_GATE = '''printf '{"copy": "base", "tool": "plan-lint-gate.sh"}\\n' >> "$STAND_IN_LOG"
{ echo "lint_changed_only=true"; echo "lint_files_left_out=true"; } >> "$GITHUB_OUTPUT"
echo "the base's lint gate"
'''
# gh, for the plan job's base step on a pull request: GitHub's answers for a merge commit built on its base branch's
# tip (plan_job's and PinKeptGroup.base_of's)
BASE_GH = ('#!/bin/bash\nfor a in "$@"; do case "$a" in\n'
           '  */pulls/*) echo main; exit 0 ;;\n'
           '  */compare/*...*) b=${a##*/compare/}; b=${b%%...*}; echo "identical $b"; exit 0 ;;\n'
           'esac; done\nexit 1\n')
# the base's route of route_chain's runs: zlib, kept, and every project's pin (--every), and the =tools path, so that
# a merge queue group's archive_base is true; and an honest merge commit's route, zlib alone
CHAIN_BASE = route([["zlib", "kept"]], pins=EVERY_PINS, tools=CHECK_CODE)
CHAIN_HEAD = route([["zlib", "kept"]])
# the plan job's steps that route_chain runs, after its checkout of head/ (its plan step, PLAN_TOOLS_ONLY, ends at once
# on route_origin's tree, which holds no release.yaml, answering the base's tools), and the keys job's
PLAN_IDS = ("base", "plan", "archive", "lint_gate")
KEYS_IDS = ("fork",)


def route_stand_in(copy, plant=False):
    """The source of the stand-in ROUTE_CHECK of COPY (base or head), PLANT as c14's plant 1."""
    return ("import json, os, sys\nCOPY, PLANT, MARKER = %r, %r, %r\nNONE, PLANTED = %r, %r\n"
            % (copy, plant, MARKER, route(), PLANTED_CHECK)) + ROUTE_CHECK


def route_origin(root, names=("libdiginet", "other", "zlib"), without_script=(), plant=False):
    """{origin, base, change, head} of a repository under ROOT that stands for GitHub (it serves a blobless fetch, and
    a fetch of a commit by its id): the base commit, on its branch `base`, holds the base's stand-in (ROUTE_CHECK as
    tools/enroll/ci/archive_check.py), tools/oft/requirements.txt, the shared action plan-drafts, LINT_GATE as
    .github/scripts/pr/plan-lint-gate.sh, and a folder of projects/ for each of NAMES; the change, on it, puts in the
    merge commit's stand-in (with PLANT, c14's plant 1) and requirements.txt; and the merge commit, on its branch
    `merge`, merges the change into the base, as GitHub builds a pull request's merge commit and a merge queue group's
    own. The archive_check.py of each copy that WITHOUT_SCRIPT names (base, head) is not there."""
    origin = tempfile.mkdtemp(prefix="origin-", dir=root)
    git(origin, "init", "-q")
    git(origin, "config", "uploadpack.allowFilter", "true")
    git(origin, "config", "uploadpack.allowAnySHA1InWant", "true")

    def put(files):
        for rel, text in files.items():
            path = os.path.join(origin, rel)
            if text is None:
                pathlib.Path(path).unlink(missing_ok=True)
                continue
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as f:
                f.write(text)
        git(origin, "add", "-A")

    base = {"tools/oft/__init__.py": "", "tools/oft/layout.py": "", "tools/oft/lint.py": "LINT = 1\n",
            "tools/oft/requirements.txt": "# the base's pins\n",
            CHECK_CODE: None if "base" in without_script else route_stand_in("base"),
            ".github/actions/plan-drafts/action.yml": "name: plan-drafts\n",
            ".github/scripts/pr/plan-lint-gate.sh": LINT_GATE}
    put(dict(base, **{"projects/%s/project.yaml" % p: "status: available\n" for p in names}))
    git(origin, "commit", "-qm", "the base")
    out = {"origin": origin, "base": git(origin, "rev-parse", "HEAD")}
    git(origin, "branch", "base")
    git(origin, "checkout", "-q", "-b", "change")
    put({"tools/oft/requirements.txt": "# the merge commit's pins\n",
         CHECK_CODE: None if "head" in without_script else route_stand_in("head", plant)})
    git(origin, "commit", "-qm", "the change")
    out["change"] = git(origin, "rev-parse", "HEAD")
    out["head"] = git(origin, "commit-tree", out["change"] + "^{tree}", "-p", out["base"], "-p", out["change"], "-m",
                      "Merge the change into main")
    git(origin, "branch", "merge", out["head"])
    return out


def route_files(root, base=None, head=None):
    """The stand-ins' variables (STAND_IN_LOG, a new log under ROOT, and STAND_IN_<COPY>_ROUTE_FILE) for the base's
    route BASE and the merge commit's HEAD (route_line), each in a file under ROOT; None for the stand-in's own route
    of no project."""
    where = tempfile.mkdtemp(prefix="routes-", dir=root)
    env = {"STAND_IN_LOG": os.path.join(where, "stand-in.log")}
    open(env["STAND_IN_LOG"], "w").close()
    for copy, given in (("base", base), ("head", head)):
        if given is not None:
            env["STAND_IN_%s_ROUTE_FILE" % copy.upper()] = os.path.join(where, copy + ".json")
            with open(env["STAND_IN_%s_ROUTE_FILE" % copy.upper()], "w") as f:
                f.write(route_line(given) + "\n")
    return env


def checkout_head(test, wf, run):
    """RUN, a run of WF's plan job (JobRun), given head/ as the job's checkout step checks it out, which must pass."""
    [checkout] = [s for s in wf["jobs"]["plan"]["steps"] if step_key(s) == "actions/checkout head"]
    code, _outputs = run.step(checkout, dict(run.scope, env={}))
    test.assertEqual(code, 0, "".join(run.out))


def plan_job(test, wf, root, event, commits, env, ids=PLAN_IDS, seed=None):
    """(exit status, output, the job's outputs, the run) of WF's plan job for EVENT's run (pull_request, merge_group or
    push) of COMMITS (route_origin), as a Linux runner runs it in a workspace of its own under ROOT: its checkout of
    head/, then each of its steps whose id IDS holds, the steps it does not run giving a plan of no harness and no
    hold, and the outputs of the step ids that SEED ({step id: outputs}) names, as it gives them; ENV the stand-ins'
    variables (route_files), and gh as GitHub answers the base step's two reads on a pull request (BASE_GH)."""
    ws = tempfile.mkdtemp(prefix="plan-", dir=root)
    fake = os.path.join(ws, "_fake")
    os.mkdir(fake)
    with open(os.path.join(fake, "gh"), "w") as f:
        f.write(BASE_GH)
    os.chmod(os.path.join(fake, "gh"), 0o755)
    github = github_of(event, commits["base"], commits["head"])
    run = RunnerJobRun(test, wf, "plan", {"github": github}, ws, origin=commits["origin"], path_extra=(fake,))
    run.env.update(env)
    checkout_head(test, wf, run)
    seeded = {"hold": {"hold": "none", "do_not_merge": "false"}, **(seed or {})}
    rc, out = run.run(ids=set(ids), seed=seeded)
    return rc, out, job_outputs(wf, "plan", run), run


def keys_job(test, wf, root, event, commits, ids=KEYS_IDS, seed=None):
    """(exit status, output, the job's outputs, the run) of WF's keys job for EVENT's run of COMMITS (route_origin), as
    a Linux runner runs it in a workspace of its own under ROOT: each of its steps whose id IDS holds, the steps it
    does not run giving a plan of no harness and no draft, and the outputs of the step ids that SEED names."""
    github = github_of(event, commits["base"], commits["head"])
    run = RunnerJobRun(test, wf, "keys", {"github": github}, tempfile.mkdtemp(prefix="keys-", dir=root),
                       origin=commits["origin"])
    seeded = {"elsewhere": {"checked_elsewhere": "false", "checked_elsewhere_note": ""},
              "drafts": {"plan": "[]", "draft_legs": "[]"}, **(seed or {})}
    rc, out = run.run(ids=set(ids), seed=seeded)
    return rc, out, job_outputs(wf, "keys", run), run


def route_chain(test, wf, root, event, commits, env, ids=PLAN_IDS, seed=None):
    """{job: (its result, its output, its outputs, the run, None for a job GitHub does not start)} of WF's plan job
    (plan_job, with IDS and SEED), the keys job's fork step (keys_job), archive_head and archive_join, run in turn for
    EVENT's run of COMMITS (route_origin), each as a Linux runner runs it in a workspace of its own under ROOT, as each
    runner is, the needs of each from the results and outputs of the ones before; ENV the stand-ins' variables
    (route_files)."""
    jobs = wf["jobs"]
    for name in ("archive_head", "archive_join"):
        test.assertIn(name, sorted(jobs), "pr.yml has no job %s" % name)
    rc, out, outputs, run = plan_job(test, wf, root, event, commits, env, ids, seed)
    done = {"plan": ("success" if rc == 0 else "failure", out, outputs, run)}
    if rc == 0:
        rc, out, outputs, run = keys_job(test, wf, root, event, commits)
        done["keys"] = ("success" if rc == 0 else "failure", out, outputs, run)
    else:
        done["keys"] = ("skipped", "", {}, None)
    done.update(after_plan(test, wf, done["plan"][:3:2], github_of(event, commits["base"], commits["head"]),
                           RunnerJobRun, lambda name: tempfile.mkdtemp(prefix=name + "-", dir=root), commits["origin"],
                           env, done["keys"][:3:2]))
    return done


def required_after(test, wf, done, event, commits, **results):
    """required_with for the run of route_chain's DONE: the plan's archive outputs, archive_head's and archive_join's
    results and outputs as DONE gives them, and RESULTS (drafts, check) for the archive jobs."""
    plan = {k: v for k, v in done["plan"][2].items() if k.startswith("archive_")}
    plan.update((k, v) for k, v in done["keys"][2].items() if k == "fork")
    return required_with(test, wf, join=done["archive_join"][:3:2], head=done["archive_head"][:3:2], plan=plan,
                         github=github_of(event, commits["base"], commits["head"]), **results)


def ran_from(call, where):
    """Whether the run of python CALL (python_runs) ran a file under the folder WHERE: its script, a requirements
    file pip read (-r), or a folder of its PYTHONPATH; never a data file it was given."""
    argv = list(call["argv"])
    while argv and argv[0].startswith("-") and argv[0] not in ("-c", "-m"):
        argv.pop(0)
    paths = [p for p in call["pythonpath"].split(os.pathsep) if p]
    if argv and argv[0] not in ("-c", "-m"):
        paths.append(argv[0])
    if "-r" in argv[:-1]:
        paths.append(argv[argv.index("-r") + 1])
    where = os.path.realpath(where)
    held = [os.path.realpath(os.path.join(call["cwd"], p)) for p in paths]
    return any(p == where or p.startswith(where + os.sep) for p in held)


# a run of a file of a tree, in a step's run text: python or bash given a path under head/, base/ or judge/ (that
# path, or $GITHUB_WORKSPACE/ and that path), pip given such a requirements file (-r), or such a path on PYTHONPATH
RUNS_FILE = (r'(?:\b(?:python3?|bash)\s+(?:-\S+\s+(?:pipefail\s+)?)*|-r\s+|PYTHONPATH=\S*?)"?'
             r'(?:\$GITHUB_WORKSPACE/|\$\{GITHUB_WORKSPACE\}/)?(?:%s)/')
RUNS_HEAD, RUNS_TREE = re.compile(RUNS_FILE % "head"), re.compile(RUNS_FILE % "head|base|judge")
# an action pinned by its commit
PINNED_ACTION = r"\A[A-Za-z0-9_.-]+/[A-Za-z0-9_./-]+@[0-9a-f]{40}\Z"


def step_key(step):
    """A step as ArchiveRouteSteps.KINDS names it: its name, or, for a step with no name, its action (with no
    version) and its `with: path` where it has one."""
    if step.get("name"):
        return step["name"]
    return " ".join(filter(None, [str(step.get("uses", "")).split("@")[0], (step.get("with") or {}).get("path")]))


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
class ArchiveRouteSteps(unittest.TestCase):
    """The inventory of the archive route (D35 (8), verification v37's c14 (3)): which job runs which code. KINDS
    declares every step of the archive check's jobs, in pr.yml's order, with its kind: base (it runs the base's code),
    merge (the merge commit's), text (pr.yml's run text, which runs no file of either tree), data (it reads files as
    data), action (a pinned action), pin (a step that runs the tools the plan's plan step names, the pinned
    change's under the migration pin: the plan step's and the keys job's plan step's migration-pin branch, which can
    run them before the base's steps, D35 (10) putting it out of the archive route, and the steps after it that take
    the plan's tools), or guard (the stall guard's start, GUARD_START: the run's own copy of the guard, as the run's
    own pr.yml runs, which judges nothing and changes only how git reaches github.com: tools/oft/README.md, "The
    stall guard").  Its jobs: plan (every step), keys (every step: its fork step gives archive_join its FORK),
    archive_head, archive_facts, archive_join, archive-drafts, archive_check, and required's archive step. Then
    the behaviour: the plan job's steps, the keys job's fork step, archive_head and archive_join run in turn
    (route_chain) with stand-ins of both
    copies that log which copy ran, c14 (1) and (2) in the pod among them. The names of the new steps are this file's
    (the implementer's pr.yml follows them): archive_head's steps are its checkout of head, "the base commit, fetched
    blobless before any code of the change runs", setup-python, "the merge commit's packages, hash-pinned, from its
    tools/oft/requirements.txt" and "the merge commit's route of the binary archives (archive_check.py route)", whose
    id is route; archive_join has one step, "the base's route and the merge commit's, checked and joined"; each leg of
    archive_check checks each archive's sha256 in a step of its own, after the download and before either verdict;
    and the fork step gets id fork. A step whose run calls a script of .github/scripts/pr/ runs the base's copy of
    that script (helpers' SCRIPT_CALL), so its kind is base, or pin for the plan step; the steps' texts here are the
    scripts' (load)."""

    KINDS = {
        "plan": (
            ("a pull request's proofs are checked only when it is not a draft and carries the label check", "text"),
            (GUARD_START["name"], "guard"),
            ("actions/checkout head", "action"),
            ("no workflow file is over 490,000 bytes, so GitHub still starts its runs", "data"),
            # the base worktree takes the base's own `pr_checkout.py patterns plan` (a change that is not a release)
            ("the base branch, whose tools judge this change", "base"),
            ("the pull request's own head, for ReviewedRow", "text"),
            ("actions/setup-python", "action"),
            # the cache of the wheels of the base's pins: restore, and a download of the base's pins on a miss, before
            # the install reads them alone
            ("the wheels tools/oft/requirements.txt pins, where a run before this one kept them", "action"),
            ("the wheels tools/oft/requirements.txt pins, from PyPI, where no run kept them", "base"),
            ("the tools' dependencies (PyYAML, idna), hash-pinned, from the base", "base"),
            ("the tools that judge this change, by the base's plan.sh", "pin"),
            # OSSV-1029's P2: lint's rule paths over changed.txt, by the tools of the plan step: under the migration
            # pin, the pinned change's
            ("each changed path is one this kind of change may touch (lint's paths rule, by the plan's tools)", "pin"),
            ("the binary archives whose inputs of the check this change touches", "base"),
            ("what the change can reach beyond the harnesses it names", "base"),
            ("the paths under dev/stream/ this change touches, for the stream_check job", "action"),
            ("whether lint reads only the changed files", "base")),
        # OSSV-1029's A4: oft plan and the steps that read its plan, on the plan job's checkout and base
        "keys": (
            (GUARD_START["name"], "guard"),
            ("actions/checkout head", "action"),
            ("the base worktree and the changed paths, as the plan job's base step makes them", "base"),
            ("actions/setup-python", "action"),
            ("the wheels tools/oft/requirements.txt pins, where a run before this one kept them", "action"),
            ("the wheels tools/oft/requirements.txt pins, from PyPI, where no run kept them", "base"),
            ("the tools' dependencies (PyYAML, idna), hash-pinned, from the base", "base"),
            ("plan", "pin"),
            ("the parts a check of record outside this run checked", "base"),
            ("the units left to the check jobs", "text"),
            # the base's action, with the tools of the plan step: under the migration pin, the pinned change's
            ("for each group of the plan, its binaries in a release this read-only token cannot see (a draft)", "pin"),
            # OSSV-1011: the drafted plan split into check's legs and the internal repository's route entries, by jq
            # over the drafts step's file alone, as pr.yml's run text
            ("the legs of check and of the route jobs, from the drafted plan", "text"),
            ("a pull request from a fork needs no draft binary", "base")),
        "archive_head": (
            (GUARD_START["name"], "guard"),
            ("actions/checkout head", "action"),
            ("the base commit, fetched blobless before any code of the change runs", "text"),
            ("actions/setup-python", "action"),
            ("the merge commit's packages, hash-pinned, from its tools/oft/requirements.txt", "merge"),
            ("the merge commit's route of the binary archives (archive_check.py route)", "merge")),
        # OSSV-1029's P3: the copyleft rules of the plan's tools (under the migration pin, the pinned change's) over the
        # head's facts, which it reads as data, before archive-drafts
        "archive_facts": (
            (GUARD_START["name"], "guard"),
            ("actions/checkout head", "action"),
            ("the plan named a base commit to check out into base/", "text"),
            ("actions/checkout base", "action"),
            ("actions/setup-python", "action"),
            ("the tools' dependencies (PyYAML, idna), hash-pinned, from the plan's tools", "pin"),
            ("the head's facts of archive_names' projects hold no copyleft binary without its source (by the plan's "
             "tools)", "pin")),
        "archive_join": (
            ("the base's route and the merge commit's, checked and joined", "text"),),
        # a call of fetch-drafts.yml, the merge commit's copy of a workflow as pr.yml is, which runs no file of either
        # tree (its header says so)
        "archive-drafts": (
            ("./.github/workflows/fetch-drafts.yml", "text"),),
        # the base's tools' verdict where archive_base is true, then the judging tools' (archive_judge's: in a merge
        # queue group the merge commit's, as R4 says), each archive held to its pin's sha256 before either
        "archive_check": (
            ("the commit of the tools that judge this change", "text"),
            (GUARD_START["name"], "guard"),
            ("actions/checkout judge", "action"),
            ("the plan named a base commit to check out into base/", "text"),
            ("actions/checkout base", "action"),
            ("actions/checkout head", "action"),
            ("actions/setup-python", "action"),
            ("this leg's projects and the pattern of their archives' artifacts", "text"),
            ("this leg's archives, which archive-drafts fetched, each checked against its pin", "action"),
            ("each archive of this leg, its latest attempt's, holds its pin's sha256, before any check", "text"),
            ("the base's tools' verdict, each archive of this leg meets its pins and the licence rule (archive_check.py)",
             "base"),
            ("the judging tools' verdict, each archive of this leg meets its pins and the licence rule "
             "(archive_check.py)", "merge")),
        # its one step that reads the archive jobs' needs
        "required": (
            ("each binary archive archive_join listed passed archive_check", "text"),),
    }
    # archive_head's three commands, as D35 (4) writes them
    FETCH = 'git -C head fetch --no-tags --filter=blob:none --depth=1 origin "$BASE"'
    INSTALL = "-r head/tools/oft/requirements.txt"
    ROUTE = 'python head/tools/enroll/ci/archive_check.py route head "$BASE" HEAD --scope "$SCOPE"'
    # what reads the event, as test_the_group_line_and_the_base_step_are_all_that_the_event_decides_in_the_archive_route
    # reads it
    EVENT = re.compile(r"event_name|GITHUB_EVENT_NAME|github\.event\b|\bKIND\b|\bEVENT_BASE\b")

    def setUp(self):
        self.wf = load("pr.yml")
        self.jobs = self.wf["jobs"]
        self.root = tempfile.mkdtemp(prefix="oft-route-steps-")
        self.addCleanup(shutil.rmtree, self.root)

    def steps(self):
        """{job: [(its key, the step)]} of each job of KINDS in pr.yml (None for a job it does not have): each step of
        it, in order, by step_key; for a job that calls a workflow (archive-drafts), the call as its one step; and for
        required, its steps that read an archive job's needs."""
        out = {}
        for name in self.KINDS:
            job = self.jobs.get(name)
            if job is None:
                out[name] = None
            elif "uses" in job:
                out[name] = [(job["uses"], job)]
            else:
                steps = job.get("steps") or []
                if name == "required":
                    steps = [s for s in steps if re.search(r"needs\.archive", json.dumps(s))]
                out[name] = [(step_key(s), s) for s in steps]
        return out

    def head_step(self, text):
        """The index of the one step of archive_head whose run holds TEXT."""
        self.assertIn("archive_head", sorted(self.jobs), "pr.yml has no job archive_head")
        found = [i for i, s in enumerate(self.jobs["archive_head"]["steps"]) if text in (s.get("run") or "")]
        self.assertEqual(len(found), 1, "archive_head's steps that run %s" % text)
        return found[0]

    def c4(self):
        """c4's fixtures (tools/enroll/tests/test_ci.py), sys.path as it was after the test."""
        path = list(sys.path)
        self.addCleanup(lambda: sys.path.__setitem__(slice(None), path))
        sys.path.insert(0, ENROLL_TESTS)
        import test_ci  # noqa: E402  (tools/enroll/tests/: c4's fixtures)
        return test_ci

    def test_the_table_is_pr_yml(self):
        # the jobs and steps of pr.yml, by job and step name, are the table's, so that a new job or step in the archive
        # route, or one gone, fails this; each job of pr.yml named archive* is the table's; and each kind is one that
        # its step's own text allows: a pinned action is `action`; a step that runs a file of head/ is `merge` or
        # `pin`; a `merge` step runs a file of a tree; a `text`, `data` or `action` step runs none, and a `text` step
        # names no path under head/, base/ or judge/ and runs no python or bash; a step whose run, as pr.yml holds it,
        # calls a script of .github/scripts/pr/ runs the base's copy, so it is `base` or `pin`
        import yaml
        with open(os.path.join(WORKFLOWS, "pr.yml"), encoding="utf-8") as f:
            raw = yaml.safe_load(f)["jobs"]
        calls = {(job, step_key(s)) for job in self.KINDS for s in (raw.get(job) or {}).get("steps") or []
                 if helpers.SCRIPT_CALL.fullmatch(str(s.get("run") or ""))}
        found = self.steps()
        self.assertEqual({job: [key for key, _step in steps or []] for job, steps in found.items()},
                         {job: [key for key, _kind in pairs] for job, pairs in self.KINDS.items()})
        self.assertLessEqual({name for name in self.jobs if name.startswith("archive")}, set(self.KINDS))
        for job, steps in found.items():
            for (key, step), (_key, kind) in zip(steps, self.KINDS[job]):
                with self.subTest(job=job, step=key):
                    uses, run = step.get("uses"), step.get("run") or ""
                    if kind == "action":
                        self.assertRegex(str(uses), PINNED_ACTION)
                    elif uses and str(uses).startswith("./base/"):
                        self.assertIn(kind, ("base", "pin"))
                    elif uses:
                        self.assertEqual((uses, kind), ("./.github/workflows/fetch-drafts.yml", "text"))
                    if (job, key) in calls:
                        self.assertIn(kind, ("base", "pin"), "%s runs the base's copy of a script" % key)
                    if RUNS_HEAD.search(run):
                        self.assertIn(kind, ("merge", "pin"), run)
                    if kind == "merge":
                        self.assertRegex(run, RUNS_TREE)
                    if kind in ("text", "data", "action"):
                        self.assertNotRegex(run, RUNS_TREE)
                    if kind == "text":
                        self.assertNotRegex(run, r"(?<![\w$.-])(?:head|base|judge)/|\bpython3?\b|\bbash\b")
                    self.assertEqual(kind == "guard", step == GUARD_START, key)

    def test_only_archive_head_runs_the_merge_commits_archive_code(self):
        # every `merge` step is archive_head's, or archive_check's, whose tools are archive_judge's, which the join
        # answers (D35 (6)), and which judges as R4 says: the merge commit's in a merge queue group;
        # its base's tools' verdict runs base/ alone. No other step of pr.yml runs a head/ copy of archive_check.py
        merge = {job for job, pairs in self.KINDS.items() for _key, kind in pairs if kind == "merge"}
        self.assertEqual(merge, {"archive_head", "archive_check"})
        self.assertEqual(self.jobs["archive_check"]["env"]["TOOLS"], "${{ needs.archive_join.outputs.archive_judge }}")
        self.assertIn("archive_head", sorted(self.jobs), "pr.yml has no job archive_head")
        for name, job in self.jobs.items():
            for step in job.get("steps") or []:
                run = step.get("run") or ""
                if "archive_check.py" in run and RUNS_HEAD.search(run):
                    self.assertEqual(name, "archive_head", step_key(step))
        self.assertIn(self.ROUTE, self.jobs["archive_head"]["steps"][self.head_step(self.ROUTE)]["run"])

    def test_no_step_follows_the_merge_commits_code_in_its_job(self):
        # archive_head's route step is its last, and no `base` step follows a `merge` step in any job of the table
        # (whose order is pr.yml's: test_the_table_is_pr_yml)
        self.assertEqual(self.head_step(self.ROUTE), len(self.jobs["archive_head"]["steps"]) - 1)
        self.assertEqual(self.KINDS["archive_head"][-1][1], "merge")
        for job, pairs in self.KINDS.items():
            kinds = [kind for _key, kind in pairs]
            with self.subTest(job=job):
                if "merge" in kinds:
                    self.assertNotIn("base", kinds[kinds.index("merge"):])
        self.assertEqual([step_key(s) for s in self.jobs["archive_head"]["steps"]],
                         [key for key, _kind in self.KINDS["archive_head"]])

    def test_only_archive_heads_outputs_are_read_from_it(self):
        # archive_join and required alone need archive_head, and they read only its route's pieces, route_1 to
        # route_4, and its result; archive_head declares no other output, and uses no action but checkout and
        # setup-python, so that it uploads nothing and saves no cache
        self.assertIn("archive_head", sorted(self.jobs), "pr.yml has no job archive_head")
        head = self.jobs["archive_head"]
        pieces = ["route_%d" % (i + 1) for i in range(ROUTE_PIECES)]
        self.assertEqual({n for n, j in self.jobs.items() if "archive_head" in needs_of(j)},
                         {"archive_join", "required"})
        allowed = {"needs.archive_head.result"} | {"needs.archive_head.outputs." + p for p in pieces}
        for name, job in self.jobs.items():
            with self.subTest(job=name):
                self.assertLessEqual(set(re.findall(r"needs\.archive_head\.[A-Za-z0-9_.-]*[A-Za-z0-9_]",
                                                    json.dumps(job))), allowed)
        self.assertEqual(set(re.findall(r"needs\.archive_head\.[A-Za-z0-9_.-]*[A-Za-z0-9_]",
                                        json.dumps(self.jobs["archive_join"]))), allowed)
        self.assertEqual(sorted(head.get("outputs") or {}), pieces)
        self.assertNotIn("uses", head)
        self.assertEqual(sorted({str(s["uses"]).split("@")[0] for s in head["steps"] if "uses" in s}),
                         ["actions/checkout", "actions/setup-python"])

    def test_archive_join_runs_no_file_of_either_tree(self):
        # D35 (5): it needs the plan, the keys job (its fork) and archive_head, runs on every event once both passed,
        # on ubuntu-slim for its jq, with no permission; no checkout and no `uses:`; its run text names no path under
        # head/, base/ or judge/, runs no python, bash or script, and holds no ${{ }}: every input comes through env:,
        # each one expression of a need's output or result
        self.assertIn("archive_join", sorted(self.jobs), "pr.yml has no job archive_join")
        job = self.jobs["archive_join"]
        self.assertEqual(needs_of(job), ["plan", "keys", "archive_head"])
        self.assertEqual(" ".join(str(job.get("if")).split()),
                         "${{ !cancelled() && needs.plan.result == 'success' && needs.keys.result == 'success' }}")
        self.assertEqual((job.get("runs-on"), job.get("permissions")), ("ubuntu-slim", {}))
        self.assertNotIn("uses", job)
        want = {"JUDGE": "needs.plan.outputs.archive_judge", "SCOPE": "needs.plan.outputs.archive_scope",
                "NAMES": "needs.plan.outputs.archive_names", "FORK": "needs.keys.outputs.fork",
                "HEAD_RESULT": "needs.archive_head.result"}
        for whose in ("base", "head"):
            writer, output, env_name, _words = ROUTES[whose]
            for i in range(ROUTE_PIECES):
                want["%s_%d" % (env_name, i + 1)] = "needs.%s.outputs.%s_%d" % (writer, output, i + 1)
        env = dict(job.get("env") or {})
        for step in job.get("steps") or []:
            self.assertNotIn("uses", step)
            env.update(step.get("env") or {})
            run = step.get("run") or ""
            self.assertNotIn("${{", run)
            self.assertNotRegex(run, r"(?<![\w$.-])(?:head|base|judge)/|\bpython3?\b|\bbash\b|\bexec\b|\bsource\b"
                                     r"|GITHUB_WORKSPACE|[\w.-]/[\w.-]+\.(?:py|sh)\b")
        self.assertEqual({k: " ".join(str(v).split()) for k, v in env.items() if "${{" in str(v)},
                         {k: "${{ %s }}" % v for k, v in want.items()})

    def test_archive_head_runs_on_a_machine_of_its_own_with_read_contents(self):
        # D35 (4): it needs the plan, and runs when the plan passed and named the merge commit's tools as the judge;
        # its runs-on is a virtual machine's label, not ubuntu-slim (a container); its permissions are contents: read
        # alone; it reads and writes no Actions cache (cache-mode: none), nor do archive_check, which runs the merge
        # commit's code in a merge queue group, and archive_facts, which runs the change's tools/oft under the
        # migration pin; its checkout of head is the plan job's action, blobless and sparse, the token kept; and BASE
        # is fetched, by the run text, before the install of its packages, which is before the route
        self.assertIn("archive_head", sorted(self.jobs), "pr.yml has no job archive_head")
        job = self.jobs["archive_head"]
        self.assertEqual(needs_of(job), ["plan"])
        self.assertEqual(" ".join(str(job.get("if")).split()),
                         "${{ !cancelled() && needs.plan.result == 'success' && "
                         "needs.plan.outputs.archive_judge == 'head' }}")
        self.assertNotEqual(job.get("runs-on"), "ubuntu-slim")
        self.assertEqual(job.get("runs-on"), "ubuntu-24.04")
        self.assertEqual(job.get("permissions"), {"contents": "read"})
        for name in ("archive_head", "archive_check", "archive_facts"):
            self.assertEqual(self.jobs[name].get("cache-mode"), "none", name)
        [plan_checkout] = [s for s in self.jobs["plan"]["steps"] if step_key(s) == "actions/checkout head"]
        checkouts = [i for i, s in enumerate(job["steps"]) if step_key(s) == "actions/checkout head"]
        self.assertEqual(len(checkouts), 1, job["steps"])
        checkout = job["steps"][checkouts[0]]
        # what route reads (Dispatch issue OSSV-1029, W9): tools/ and the facts `oft fetch --list` loads, and nothing
        # that the plan job's own checkout, over which the base's route runs, leaves out.  That checkout is the lines of
        # tools/publish/pr_checkout.py's `patterns plan` (helpers.PLAN_CHECKOUT), which leave every library file out, so
        # each pattern here is a positive one from the top, and none names files of a library alone: with each * read
        # as the name x, none of the names (proofs, projects, lib) that put a file in a library, the pattern names the
        # file x in a folder of its path and, with no trailing /, the path itself (git's two non-cone readings,
        # test_pr_scripts.takes), and the plan's checkout takes each of them.  So /projects/*/*/proofs/*/proof.yaml,
        # whose * could be lib, passes, for it names proof.yaml files outside every library, and /proofs/*/*/lib/ fails
        patterns = checkout["with"]["sparse-checkout"].split()
        plan = plan_checkout["with"]["sparse-checkout"].split()
        self.assertEqual((checkout["uses"], {k: v for k, v in checkout["with"].items() if k != "sparse-checkout"}),
                         (plan_checkout["uses"], {"path": "head", "filter": "blob:none",
                                                  "sparse-checkout-cone-mode": False}))
        self.assertEqual(plan, list(helpers.PLAN_CHECKOUT))
        named = {}
        for p in patterns:
            path = p.strip("/").replace("*", "x")
            named[p] = [path + "/x"] + ([] if p.endswith("/") else [path])
        self.assertEqual([p for p in patterns
                          if not p.startswith("/") or not all(takes(False, [p], f) for f in named[p])], [])
        self.assertEqual([(p, f) for p in patterns for f in named[p] if not takes(False, plan, f)], [])
        self.assertLessEqual({"/tools/", "/release.yaml", "/projects/*/project.yaml", "/projects/*/*/harness.yaml"},
                             set(patterns))
        fetch, install, routed = self.head_step(self.FETCH), self.head_step(self.INSTALL), self.head_step(self.ROUTE)
        self.assertTrue(checkouts[0] < fetch < install < routed, (checkouts, fetch, install, routed))
        self.assertIn("--require-hashes", job["steps"][install]["run"])
        for at, names in ((fetch, ("BASE",)), (routed, ("BASE", "SCOPE"))):
            env = dict(job.get("env") or {}, **(job["steps"][at].get("env") or {}))
            self.assertEqual({n: " ".join(str(env.get(n)).split()) for n in names},
                             {n: v for n, v in (("BASE", "${{ needs.plan.outputs.base }}"),
                                                ("SCOPE", "${{ needs.plan.outputs.archive_scope }}")) if n in names})

    def test_archive_head_and_archive_join_read_no_event(self):
        # D26 (6)'s event row
        # (test_the_group_line_and_the_base_step_are_all_that_the_event_decides_in_the_archive_route,
        # which stands as it is) extended to the two new jobs: neither reads the event's name, the event, KIND or
        # EVENT_BASE, and archive_head's if: reads archive_judge, so the plan's GROUP line stays the one line of the
        # archive route that the event decides
        self.assertLessEqual({"archive_head", "archive_join"}, set(self.jobs), "pr.yml has no archive_head or no "
                                                                               "archive_join")
        for name in ("archive_head", "archive_join"):
            with self.subTest(job=name):
                self.assertEqual(self.EVENT.findall(json.dumps(self.jobs[name])), [])
        self.assertIn("needs.plan.outputs.archive_judge == 'head'", str(self.jobs["archive_head"]["if"]))

    @unittest.skipUnless(HAVE_C4, NO_C4)
    def test_archive_head_routes_a_changed_project_yaml_and_a_table_row_in_its_blobless_checkout(self):
        # D35 (4): archive_head keeps its checkout's token, for `route` reads BASE's blobs lazily (BASE's project.yaml
        # of each project whose project.yaml changed, and BASE's licence table). JobRun runs the whole job, with this
        # checkout's own archive_check.py as the merge commit's copy, over c4's fixture a (zlib, and the project
        # other) on a base of this checkout's tools (judging_origin), in a merge queue group whose change adds
        # gzio_fuzzer to zlib's private_harnesses (its -bin pin kept) and a row of other to the licence table. The
        # controls: the same job with persist-credentials: false on that checkout, and with the token gone after the
        # fetch of BASE, where the route runs and fails, for BASE's blobs cannot be fetched
        import yaml
        c4 = self.c4()
        self.assertIn("archive_head", sorted(self.jobs), "pr.yml has no job archive_head")
        origin, _tools = judging_origin(tempfile.mkdtemp(dir=self.root))
        t = c4.archive_tree(pathlib.Path(tempfile.mkdtemp(dir=self.root)), "zlib",
                            {h: c4.captured_shape("zlib", h) for h in c4.ZLIB},
                            c4.licence_rows("zlib", c4.ZLIB_FOLDERS),
                            statuses={c4.NOT_INCLUDED: "not-included"})
        for rel in _files(t.tree):
            os.makedirs(os.path.dirname(os.path.join(origin, rel)), exist_ok=True)
            shutil.copyfile(os.path.join(t.tree, rel), os.path.join(origin, rel))
        git(origin, "add", "-A")
        git(origin, "commit", "-qm", "the facts")
        base = git(origin, "rev-parse", "HEAD")
        c4.edit_yaml(pathlib.Path(origin, "projects", "zlib", "project.yaml"),
                     lambda y: y.update(private_harnesses=["gzio_fuzzer"]))
        table = pathlib.Path(origin, c4.LICENCE_TSV)
        header, *rows = table.read_text().splitlines()
        rows = sorted(rows + ["other\tother\tits records\t\tCOPYING\t"], key=lambda line: line.split("\t")[:2])
        table.write_text("\n".join([header] + rows) + "\n")
        git(origin, "commit", "-qam", "the change")
        head = git(origin, "rev-parse", "HEAD")
        git(origin, "branch", "the-change", head)
        bin_of = yaml.safe_load(pathlib.Path(t.tree, "projects", "zlib", "project.yaml").read_text())["assets"]["bin"]
        needs = {"plan": {"result": "success", "outputs": plan_outputs(base=base, archive_judge="head",
                                                                       archive_scope="group")}}

        def run_head(job):
            # (exit status, output, its outputs, the run) of JOB as archive_head, in a workspace of its own
            ws = tempfile.mkdtemp(prefix="head-", dir=self.root)
            doc = dict(self.wf, jobs=dict(self.jobs, archive_head=job))
            run = RunnerJobRun(self, doc, "archive_head", {"github": merge_group(base, head), "needs": needs}, ws,
                               origin=origin)
            rc, out = run.run()
            return rc, out, job_outputs(doc, "archive_head", run), run

        job = self.jobs["archive_head"]
        rc, out, outputs, _run = run_head(job)
        self.assertEqual(rc, 0, out)
        got = json.loads(read_route(outputs, "head"))
        self.assertEqual(got["routed"], [["other", "kept"], ["zlib", "kept"]])
        self.assertEqual(sorted(p[1] for p in got["pins"]), ["other-bin.tar.zst", "zlib-bin.tar.zst"])
        self.assertIn([bin_of["release"], bin_of["file"], bin_of["sha256"]], got["pins"])
        steps = job["steps"]
        [at] = [i for i, s in enumerate(steps) if step_key(s) == "actions/checkout head"]
        no_token = dict(steps[at], **{"with": dict(steps[at]["with"], **{"persist-credentials": False})})
        fetch = self.head_step(self.FETCH)
        gone = {"name": "the token gone", "run": 'git -C head remote set-url origin "$GITHUB_WORKSPACE/_no_token"'}
        for name, changed, route_ran in (
                ("persist-credentials: false", steps[:at] + [no_token] + steps[at + 1:], False),
                ("the token gone after the fetch of BASE", steps[:fetch + 1] + [gone] + steps[fetch + 1:], True)):
            with self.subTest(control=name):
                rc, out, outputs, run = run_head(dict(job, steps=changed))
                self.assertNotEqual(rc, 0, out)
                self.assertEqual([k for k, v in outputs.items() if v], [], out)
                if route_ran:
                    self.assertTrue([c for c in python_runs(run) if "route" in c["argv"]], out)

    def test_in_a_group_the_plan_job_runs_no_code_of_the_change(self):
        # the plan job's steps base, plan, archive, reach and lint_gate on a merge queue group's run, with stand-ins of
        # both copies that log which copy ran (route_origin, as test_workflow_verdicts.PlanRunsNoChangeCodeTest's), the
        # merge commit's being c14's plant 1: the log holds no entry of the merge commit's copy, no run of python runs a
        # file of head/, and the base's archive_check.py and plan-lint-gate.sh are byte for byte as they were. The
        # base's copy routes, once: `route head BASE HEAD --scope group --every` (D35 (3)); and the job's outputs are
        # its judge and scope, the base's route, and the names of the folders of projects/
        commits = route_origin(self.root, plant=True)
        env = route_files(self.root, base=CHAIN_BASE, head=route())
        before = {rel: git(commits["origin"], "show", "%s:%s" % (commits["base"], rel)) for rel in BASE_READS}
        rc, out, outputs, run = plan_job(self, self.wf, self.root, "merge_group", commits, env,
                                         ("base", "plan", "archive", "reach", "lint_gate"))
        self.assertEqual(rc, 0, out)
        calls = json_lines(env["STAND_IN_LOG"])
        self.assertEqual([c for c in calls if c["copy"] != "base"], [], out)
        self.assertFalse([c for c in python_runs(run) if ran_from(c, os.path.join(run.ws, "head"))], out)
        for rel, text in before.items():
            self.assertEqual(pathlib.Path(run.ws, "base", rel).read_text().strip(), text, rel)
        routes = [c for c in calls if c["tool"] == "archive_check.py"]
        self.assertEqual([(c["argv"][0], c["argv"][4:]) for c in routes], [("route", ["--scope", "group", "--every"])])
        [routed] = routes
        self.assertEqual(os.path.realpath(os.path.join(routed["cwd"], routed["argv"][1])),
                         os.path.realpath(os.path.join(run.ws, "head")))
        self.assertEqual([git(os.path.join(run.ws, "head"), "rev-parse", a + "^{commit}", env=run.env)
                          for a in routed["argv"][2:4]], [commits["base"], commits["head"]])
        self.assertIn("lint_gate", run.scope["steps"])
        self.assertEqual((outputs.get("archive_judge"), outputs.get("archive_scope")), ("head", "group"))
        self.assertEqual(json.loads(read_route(outputs, "base")), CHAIN_BASE)
        self.assertEqual(sorted(json.loads(outputs.get("archive_names") or "null") or []),
                         ["libdiginet", "other", "zlib"])

    def test_a_route_that_rewrites_the_base_changes_nothing_the_base_reads(self):
        # c14 (1) in the pod: the merge commit's archive_check.py, run as the route, rewrites the base's
        # archive_check.py and plan-lint-gate.sh under $GITHUB_WORKSPACE/base (c14's plant 1) and routes no project.
        # The plan job, archive_head and archive_join run in turn, each in a workspace of its own (route_chain).
        # archive_join's archive_projects is the base's route, zlib; archive_base is true (the base's route names a
        # file of the check, =tools); the plant ran, in archive_head; no job's output, outputs or summary holds
        # MARKER; and the plan job's base/ files are as they were
        commits = route_origin(self.root, plant=True)
        env = route_files(self.root, base=CHAIN_BASE, head=route())
        before = {rel: git(commits["origin"], "show", "%s:%s" % (commits["base"], rel)) for rel in BASE_READS}
        done = route_chain(self, self.wf, self.root, "merge_group", commits, env)
        self.assertEqual({n: done[n][0] for n in done}, dict.fromkeys(done, "success"), done)
        joined = planned(self, done["archive_join"][2])
        self.assertEqual((joined["archive_projects"], joined["archive_base"]), (["zlib"], "true"))
        self.assertTrue([c for c in json_lines(env["STAND_IN_LOG"])
                         if c["copy"] == "head" and c["argv"][:1] == ["route"]])
        texts = [done[n][1] for n in done] + [v for n in done for v in done[n][2].values()]
        texts += ["".join(done[n][3].summary) for n in done if done[n][3]]
        self.assertEqual([t for t in texts if MARKER in t], [])
        for rel, text in before.items():
            self.assertEqual(pathlib.Path(done["plan"][3].ws, "base", rel).read_text().strip(), text, rel)

    def test_the_join_refuses_a_name_in_neither_tree_naming_it(self):
        # c14 (2) in the pod: plant 1 with a route that also names no-such-project, which is no folder of projects/
        # at BASE or at HEAD: archive_join fails with R4's line, and required fails, naming archive_join
        commits = route_origin(self.root, plant=True)
        env = route_files(self.root, base=CHAIN_BASE, head=route([["no-such-project", "changed"]], pins=[]))
        done = route_chain(self, self.wf, self.root, "merge_group", commits, env)
        self.assertEqual([done[n][0] for n in ("plan", "archive_head", "archive_join")],
                         ["success", "success", "failure"], done)
        self.assertIn("::error::" + NO_PROJECT % "no-such-project", done["archive_join"][1].splitlines())
        rc, out, _run = required_after(self, self.wf, done, "merge_group", commits)
        self.assertEqual(rc, 1, out)
        self.assertTrue([e for e in out.splitlines() if e.startswith("::error::") and "archive_join" in e], out)


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(TOOLS_AT_HAND, NO_TOOLS)
class ArchiveJoin(unittest.TestCase):
    """archive_join (D35 (5)), run whole as a Linux runner runs it (run_join): its decision table, one row for each
    of its seven rows; the forms of a route that it refuses (HEAD_FORMS), written by the merge commit's route and by
    the base's, each as the JSON route that `archive_check.py route` prints, encoded and cut as the writers do it
    (route_outputs); the transport of the routes; the bound of NAMES; its union, which the merge commit's route can
    add to and never take from; the fork rule; #3270's own runs, in which the plan job, archive_head and archive_join
    run in turn (route_chain); and required's verdict on the two new jobs. The choices of this file that D35 leaves
    open: archive_projects and archive_kept are sorted in C order, as the archive step of a commit of #3270
    (2026-11-25) sorted them (LC_ALL=C sort); the notice of one list's pin reads "<whose> oft fetch --list alone pins
    <p>-bin.tar.zst: it is checked"; and archive_names is one line of JSON (jq -c), sorted."""

    WITHHELD = "tools/publish/withheld.yaml"

    def setUp(self):
        self.wf = load("pr.yml")
        self.root = tempfile.mkdtemp(prefix="oft-archive-join-")
        self.addCleanup(shutil.rmtree, self.root)

    def join(self, **given):
        return run_join(self, self.wf, **given)

    @staticmethod
    def errors(out):
        return [e for e in out.splitlines() if e.startswith("::error::")]

    def assertNamesResult(self, out, result):
        """OUT holds an error line that names archive_head and RESULT, its result."""
        self.assertTrue([e for e in self.errors(out) if "archive_head" in e and result in e], out)

    # The decision table (D35 (5))

    def test_base_judges_with_the_base_route_alone(self):
        # JUDGE base, the base's route, archive_head skipped: the base's route and list alone. On a pull request
        # archive_base is false, though the base's route names a file of the check (=tools)
        base = route([["libdiginet", "changed"], ["zlib", "kept"]], every=self.WITHHELD, tools=CHECK_CODE)
        rc, out, outputs, _run = self.join(judge="base", scope="pr", base=base)
        self.assertEqual(rc, 0, out)
        self.assertEqual(planned(self, outputs), {
            "archive_projects": ["libdiginet", "zlib"], "archive_kept": ["zlib"], "legs": 1,
            "pins": sorted(pin_item(p) for p in ("libdiginet", "zlib")), "archive_every": self.WITHHELD,
            "archive_judge": "base", "archive_base": "false"})

    def test_base_judges_with_no_script_plans_no_archive(self):
        # JUDGE base, no base's route (the base has no archive_check.py), archive_head skipped: no archive, and the
        # join passes (the plan step's notice stands)
        rc, out, outputs, _run = self.join(judge="base", scope="pr")
        self.assertEqual(rc, 0, out)
        self.assertEqual({k: outputs[k] for k in JOIN_OUTPUTS}, joined())

    def test_base_judges_and_archive_head_ran_fails(self):
        # JUDGE base, any base's route, archive_head ran (success, failure or cancelled): the join fails, naming
        # archive_head, which ran though the base's tools judge
        for result in ("success", "failure", "cancelled"):
            for name, base in (("the base's route", route([["zlib", "kept"]])), ("no base's route", None)):
                with self.subTest(archive_head=result, base=name):
                    rc, out, _outputs, _run = self.join(judge="base", scope="pr", base=base, head_result=result,
                                                        head=CHAIN_HEAD if result == "success" else None)
                    self.assertNotEqual(rc, 0, out)
                    self.assertTrue([e for e in self.errors(out) if "archive_head" in e], out)

    def test_head_judges_with_the_base_route_joins_both(self):
        # JUDGE head, the base's route (its --every list pins every project) and archive_head's: the union of their
        # projects, each one's pin, and no pin of a project neither routes (other); every is the first non-empty one
        for base_every, head_every, every in (("", "", ""), ("", self.WITHHELD, self.WITHHELD),
                                              (self.WITHHELD, CHECK_CODE, self.WITHHELD)):
            with self.subTest(base_every=base_every, head_every=head_every):
                rc, out, outputs, _run = self.join(
                    base=route([["zlib", "kept"]], pins=EVERY_PINS, every=base_every),
                    head=route([["libdiginet", "changed"]], every=head_every))
                self.assertEqual(rc, 0, out)
                self.assertEqual(planned(self, outputs), {
                    "archive_projects": ["libdiginet", "zlib"], "archive_kept": ["zlib"], "legs": 1,
                    "pins": sorted(pin_item(p) for p in ("libdiginet", "zlib")), "archive_every": every,
                    "archive_judge": "head", "archive_base": "false"})

    def test_head_judges_and_archive_head_did_not_pass_fails(self):
        # JUDGE head, the base's route, archive_head failed, was cancelled or skipped: the join fails, naming that
        # result, and no archive is planned
        for result in ("failure", "cancelled", "skipped"):
            with self.subTest(archive_head=result):
                rc, out, _outputs, _run = self.join(base=FORMS_BASE, head_result=result)
                self.assertNotEqual(rc, 0, out)
                self.assertNamesResult(out, result)

    def test_head_judges_with_no_base_script_takes_the_merge_commits_route_whole_and_says_so(self):
        # JUDGE head, no base's route, archive_head passed: #3270's own merge queue group, and a pull request under
        # the migration pin. The merge commit's route is taken whole, kept included, archive_base is false (no base's
        # route), and a line says that the base's tools have no archive_check.py, so that the merge commit's tools
        # alone route and judge this run
        head = route([["libdiginet", "kept"], ["zlib", "changed"]], tools=CHECK_CODE)
        for scope in ("group", "pr"):
            with self.subTest(scope=scope):
                rc, out, outputs, _run = self.join(scope=scope, head=head)
                self.assertEqual(rc, 0, out)
                self.assertEqual(planned(self, outputs), {
                    "archive_projects": ["libdiginet", "zlib"], "archive_kept": ["libdiginet"], "legs": 1,
                    "pins": sorted(pin_item(p) for p in ("libdiginet", "zlib")), "archive_every": "",
                    "archive_judge": "head", "archive_base": "false"})
                self.assertTrue([line for line in out.splitlines() if "archive_check.py" in line and "alone" in line
                                 and "merge commit" in line], out)

    def test_head_judges_with_no_base_script_and_no_head_route_fails(self):
        # JUDGE head, no base's route, archive_head failed, was cancelled or skipped: the join fails, naming it
        for result in ("failure", "cancelled", "skipped"):
            with self.subTest(archive_head=result):
                rc, out, _outputs, _run = self.join(head_result=result)
                self.assertNotEqual(rc, 0, out)
                self.assertNamesResult(out, result)

    # The forms that the merge commit may not write (HEAD_FORMS)

    def assertRefused(self, out, form, whose):
        """OUT, the output of a join that WHOSE route (base or head, ROUTES) of the form FORM (HEAD_FORMS) failed, holds
        one error line that names that route and the field (with the value as JSON) or the piece, or R4's whole line
        where R4 gives it (for the base's route, with the base's route for the merge commit's, where it names the route
        that wrote it); and no line of OUT starts with a workflow command that the value holds."""
        errors, words, message, said = self.errors(out), ROUTES[whose][3], form["message"], form["said"]
        if whose == "base":
            message = message and message.replace(ROUTES["head"][3], words, 1)
            said = said and said.replace(ROUTES["head"][2], ROUTES["base"][2])
        if message:
            self.assertIn("::error::" + message, errors, out[-4000:])
        else:
            named = [e for e in errors if words in e and all(w in e for w in form["words"])
                     and (said is None or re.search(said, e))]
            self.assertEqual(len(named), 1, "\n".join(e[:400] for e in errors) or out[-4000:])
        for command in form["commands"]:
            self.assertEqual([line for line in out.splitlines() if line.startswith(command)], [], out[-4000:])

    def test_the_join_refuses_each_form_the_head_may_not_write(self):
        # each form fails the join with one error line that names the merge commit's route and the field (with the
        # value as JSON) or the piece, or with R4's whole line where R4 gives it; no line of the output starts with a
        # workflow command that the value holds (assertRefused). FORMS_HEAD itself passes
        rc, out, _outputs, _run = self.join(base=FORMS_BASE, head=FORMS_HEAD)
        self.assertEqual(rc, 0, out)
        for form in HEAD_FORMS:
            with self.subTest(form=form["name"]):
                rc, out, _outputs, _run = self.join(base=FORMS_BASE, **form["given"])
                self.assertNotEqual(rc, 0, out[-4000:])
                self.assertRefused(out, form, "head")

    def test_the_join_refuses_each_form_the_base_route_may_not_write(self):
        # the forms of HEAD_FORMS, written by the base's route (the plan job's archive step: its pieces are
        # archive_base_route_1 to _4) instead of the merge commit's, fail the join as they fail it from the merge
        # commit's route: one error line that names the base's route and the field (with the value as JSON) or the
        # piece, or R4's whole line where R4 gives it (with the base's route for the merge commit's, where it names
        # the route that wrote it); no line of the output starts with a workflow command that the value holds
        # (assertRefused). The base's route is read in a merge queue group (the merge commit's route, FORMS_HEAD,
        # passes beside it) and in a pull request's run, where it is read alone. One form is no fault from the base's
        # route: an empty route is a base whose tools have no archive_check.py, which the join takes with a notice (its
        # second and sixth rows), where it refuses the merge commit's empty route
        empty = "an empty route"
        self.assertIn(empty, [f["name"] for f in HEAD_FORMS])
        rc, out, _outputs, _run = self.join(head=FORMS_HEAD)
        self.assertEqual(rc, 0, out)
        self.assertIn("::notice::no route of the base's archive_check.py here, so the merge commit's tools alone "
                      "route and judge this run's binary archives", out.splitlines())
        for judge, scope, head in (("head", "group", FORMS_HEAD), ("base", "pr", None)):
            rc, out, _outputs, _run = self.join(judge=judge, scope=scope, base=FORMS_BASE, head=head)
            self.assertEqual(rc, 0, out)
            for form in HEAD_FORMS:
                if form["name"] == empty:
                    continue
                with self.subTest(judge=judge, form=form["name"]):
                    given = form["given"]
                    rc, out, _outputs, _run = self.join(judge=judge, scope=scope, head=head, base=given.get("head"),
                                                        base_pieces=given.get("head_pieces"))
                    self.assertNotEqual(rc, 0, out[-4000:])
                    self.assertRefused(out, form, "base")

    def test_the_table_holds_each_key_and_each_item_kind(self):
        # HEAD_FORMS has a row for each key of the route's JSON and each kind of item in its lists, for the whole
        # JSON and for its pieces; and archive_join's run text reads each key
        self.assertLessEqual(set(ROUTE_KEYS) | {"route", "transport"}, {f["where"] for f in HEAD_FORMS})
        self.assertLessEqual(set(ITEM_KINDS), {f["kind"] for f in HEAD_FORMS})
        self.assertEqual(len({f["name"] for f in HEAD_FORMS}), len(HEAD_FORMS))
        self.assertIn("archive_join", sorted(self.wf["jobs"]), "pr.yml has no job archive_join")
        text = "\n".join(s.get("run") or "" for s in self.wf["jobs"]["archive_join"]["steps"])
        for key in ROUTE_KEYS:
            self.assertRegex(text, r"\b%s\b" % key)

    # The transport (D35 (5), the architect's decision of 14:3xZ, corrected at 14:35Z)

    def test_a_route_of_1536_pins_passes(self):
        # a route of 256 x 6 pins, each of a project of its own with a sha256 of its own and a draft release's name
        # (many_pins_route), and a NAMES that holds those projects, as the base's --every route of a merge queue group
        # and as the merge commit's route: it is encoded and cut as the writers do it into more than one piece and no
        # more than four, the join passes, and it plans 256 legs. The row prints the route's encoded size
        big, names = many_pins_route()
        encoded = encode_route(big)
        used = [p for p in route_pieces(encoded) if p]
        print("\na route of %d pins: %d bytes of JSON, %d characters encoded, in %d pieces"
              % (len(big["pins"]), len(route_line(big)), len(encoded), len(used)), file=sys.stderr)
        self.assertTrue(1 < len(used) <= ROUTE_PIECES, len(used))
        for whose, given, kept in (("base", dict(base=big, head=route()),
                                    sorted(p for p, verdict in big["routed"] if verdict == "kept")),
                                   ("head", dict(base=route(), head=big), [])):
            with self.subTest(route=whose):
                rc, out, outputs, _run = self.join(names=names, **given)
                self.assertEqual(rc, 0, out[-4000:])
                joined = planned(self, outputs)
                self.assertEqual((joined["legs"], joined["archive_projects"], joined["archive_kept"]),
                                 (256, names, kept))
                self.assertEqual(joined["pins"], sorted(big["pins"]))

    def test_a_pull_request_route_of_300_pins_plans_50_legs(self):
        # a pull request's one route of 300 pins (many_pins_route) plans 50 legs: planned holds each leg to 1 to 6
        # pins, in as few legs as hold them
        few, names = many_pins_route(300)
        rc, out, outputs, _run = self.join(judge="base", scope="pr", names=names, base=few)
        self.assertEqual(rc, 0, out[-4000:])
        joined = planned(self, outputs)
        self.assertEqual((joined["legs"], joined["archive_projects"], joined["pins"]), (50, names, sorted(few["pins"])))

    # The dealing (D15 (1)): archive_join deals the archives, sorted, to ceil(archives / 6) legs in turn

    def test_the_join_deals_the_sorted_archives_to_the_legs_in_turn(self):
        # the legs deal the archives sorted, in turn (of n legs, leg i holds the i-th, the (i + n)-th, ... of them),
        # and the log says in how many legs
        few, names = many_pins_route(40)
        pins = sorted(few["pins"])
        n = (len(pins) + 5) // 6
        want = [{"index": i, "pins": [dict(zip(("release", "file", "sha256"), pin)) for pin in pins[i::n]]}
                for i in range(n)]
        rc, out, outputs, _run = self.join(judge="base", scope="pr", names=names, base=few)
        self.assertEqual(rc, 0, out[-4000:])
        self.assertEqual(json.loads(outputs["archive_legs"]), want)
        self.assertIn("binary archives to check: 40, in %d legs; kept -bin pins: " % n, out)

    def test_more_archives_than_the_legs_hold_fail_the_join(self):
        # a merge queue group whose base's route pins 1536 archives and whose merge commit's routes one project more:
        # the union, 6 * 256 + 1 archives, is more than 256 legs of 6 hold, so the join fails, naming the count
        projects = ["p%04d" % i for i in range(6 * 256 + 1)]
        rc, out, _outputs, _run = self.join(names=projects, base=route([[p, "changed"] for p in projects[:-1]]),
                                            head=route([[projects[-1], "changed"]]))
        self.assertNotEqual(rc, 0, out[-4000:])
        self.assertIn("::error::1537 binary archives, more than archive-drafts holds (256 jobs of 6)", out.splitlines())

    def test_the_writers_encode_as_the_join_decodes(self):
        # the plan's archive step (the base's route: the 1536 pins of many_pins_route, in a tree of those projects'
        # folders) and archive_head's route step (the merge commit's route) each give gzip -9 and then base64 -w0 of
        # the route's line in pieces of at most 120,000 characters, a piece after an empty one empty; decoded, the
        # pieces give that line back byte for byte (its line end kept or not); and the join decodes them: it passes,
        # and plans the union of the two routes
        big, names = many_pins_route()
        commits = route_origin(self.root, names=names)
        small = route([[names[0], "changed"]], pins=[big["pins"][0]])
        env = route_files(self.root, base=big, head=small)
        done = route_chain(self, self.wf, self.root, "merge_group", commits, env)
        for whose, given in (("base", big), ("head", small)):
            writer, output, _env, _words = ROUTES[whose]
            with self.subTest(writer=writer):
                result, out, outputs, _run = done[writer]
                self.assertEqual(result, "success", out[-4000:])
                pieces = [outputs.get("%s_%d" % (output, i + 1)) for i in range(ROUTE_PIECES)]
                self.assertNotIn(None, pieces, outputs.keys())
                self.assertTrue(all(len(p) <= ROUTE_PIECE and re.fullmatch(r"[A-Za-z0-9+/=]*", p) for p in pieces))
                used = [i for i, p in enumerate(pieces) if p]
                self.assertEqual(used, list(range(len(used))), [len(p) for p in pieces])
                self.assertIn(read_route(outputs, whose), (route_line(given), route_line(given) + "\n"))
        self.assertEqual(len([p for p in route_outputs("base", big).values() if p]), 2)
        result, out, outputs, _run = done["archive_join"]
        self.assertEqual(result, "success", out[-4000:])
        joined = planned(self, outputs)
        kept = sorted(p for p, verdict in big["routed"] if verdict == "kept" and p != names[0])
        self.assertEqual((joined["legs"], joined["archive_projects"], joined["archive_kept"]), (256, names, kept))

    def test_a_writer_whose_route_needs_a_fifth_piece_fails_naming_its_size(self):
        # WIDE, a route whose encoding is over 4 x 120,000 characters: the step that writes it, the plan's archive
        # step for the base's and archive_head's route step for the merge commit's, fails with one error line that
        # names the route and its encoded size, a number over 480,000, and writes no piece
        for whose in ("base", "head"):
            writer, output, _env, words = ROUTES[whose]
            with self.subTest(writer=writer):
                root = tempfile.mkdtemp(dir=self.root)
                commits = route_origin(root)
                env = route_files(root, base=WIDE if whose == "base" else CHAIN_BASE,
                                  head=WIDE if whose == "head" else None)
                result, out, outputs, _run = route_chain(self, self.wf, root, "merge_group", commits, env)[writer]
                self.assertEqual(result, "failure", out[-4000:])
                over = ROUTE_PIECES * ROUTE_PIECE
                sized = [e for e in self.errors(out) if words in e
                         and [n for n in re.findall(r"\d[\d,]*", e) if int(n.replace(",", "")) > over]]
                self.assertEqual(len(sized), 1, out[-4000:])
                self.assertEqual([k for k, v in outputs.items() if k.startswith(output + "_") and v], [])

    # The bound of NAMES (the architect's condition of 14:40Z, plan v67)

    def names_step(self, total):
        """(exit status, output, the outputs of the plan's archive step, the names) of a pull request's plan job (its
        steps base, tools and archive) over a tree whose projects/ folders (names_of_length) give an archive_names of
        TOTAL characters."""
        names = names_of_length(total)
        commits = route_origin(self.root, names=names)
        env = route_files(self.root, base=route([["zlib", "kept"]]))
        rc, out, _outputs, run = plan_job(self, self.wf, self.root, "pull_request", commits, env,
                                          ("base", "plan", "archive"))
        return rc, out, run.scope["steps"].get("archive", {}).get("outputs", {}), names

    def names_over(self, out, total):
        """The error lines of OUT that are NAMES_OVER for TOTAL characters (its count as digits, or with commas)."""
        return [e for e in self.errors(out) if e in ("::error::" + NAMES_OVER % total,
                                                     "::error::" + NAMES_OVER % "{:,}".format(total))]

    def test_a_names_list_over_the_bound_fails_the_plan_step_naming_the_limit(self):
        # a tree with enough folders of projects/ that archive_names is 120,001 characters: the plan's archive step
        # fails with the one line, which gives the list's length, 120,000 and 131,072, and writes no archive_names
        rc, out, written, _names = self.names_step(NAMES_BOUND + 1)
        self.assertNotEqual(rc, 0, out[-4000:])
        self.assertEqual(len(self.names_over(out, NAMES_BOUND + 1)), 1, out[-4000:])
        self.assertNotIn("archive_names", written)

    def test_a_names_list_at_the_bound_passes(self):
        # an archive_names of exactly 120,000 characters passes the step, as one line of JSON of every name
        rc, out, written, names = self.names_step(NAMES_BOUND)
        self.assertEqual(rc, 0, out[-4000:])
        self.assertEqual(len(written.get("archive_names") or ""), NAMES_BOUND, out[-4000:])
        self.assertEqual(json.loads(written["archive_names"]), names)

    def test_the_join_names_the_limit_for_a_names_list_over_the_bound(self):
        # a NAMES of 120,001 to 131,000 characters fails the join with the same line, before the join reads it
        # (above 131,072 bytes the pod's execve refuses the step, as a runner's would, and the step prints nothing);
        # one of exactly 120,000 passes
        for total in (NAMES_BOUND + 1, 125_000, 131_000):
            with self.subTest(characters=total):
                rc, out, _outputs, _run = self.join(base=FORMS_BASE, head=FORMS_HEAD,
                                                    names_text=compact(names_of_length(total)))
                self.assertNotEqual(rc, 0, out[-4000:])
                self.assertEqual(len(self.names_over(out, total)), 1, out[-4000:])
        rc, out, _outputs, _run = self.join(base=FORMS_BASE, head=FORMS_HEAD,
                                            names_text=compact(names_of_length(NAMES_BOUND)))
        self.assertEqual(rc, 0, out[-4000:])

    # The union: the merge commit's route adds, and never takes away (the gap analyst's finding 5)

    def test_a_head_route_that_names_no_project_removes_none(self):
        # a change that breaks or narrows the merge commit's router: its route routes nothing, while the base's routes
        # libdiginet and zlib and names a file of the check (=tools). Both are routed, kept as the base's route says
        # and pinned, and both sets of tools judge them in archive_check: the base's first, then the merge commit's
        base = route([["libdiginet", "changed"], ["zlib", "kept"]], pins=EVERY_PINS, tools=CHECK_CODE)
        rc, out, outputs, _run = self.join(base=base, head=route())
        self.assertEqual(rc, 0, out)
        self.assertEqual(planned(self, outputs), {
            "archive_projects": ["libdiginet", "zlib"], "archive_kept": ["zlib"], "legs": 1,
            "pins": sorted(pin_item(p) for p in ("libdiginet", "zlib")), "archive_every": "",
            "archive_judge": "head", "archive_base": "true"})
        self.assertEqual(judges(self.wf, outputs), ["base", "head"])

    def test_a_head_route_adds_a_project_as_changed(self):
        # the merge commit's route adds other, which the base's does not route: it is listed and pinned, and changed
        # whatever the merge commit's route says; libdiginet, which the base's --every list pins and neither route
        # routes, is not pinned. The merge commit's tools judge, and with no `tools` in either route the base's do not
        for verdict in ("changed", "kept"):
            with self.subTest(head_says=verdict):
                rc, out, outputs, _run = self.join(base=FORMS_BASE, head=route([["other", verdict]]))
                self.assertEqual(rc, 0, out)
                self.assertEqual(planned(self, outputs), {
                    "archive_projects": ["other", "zlib"], "archive_kept": ["zlib"], "legs": 1,
                    "pins": sorted(pin_item(p) for p in ("other", "zlib")), "archive_every": "",
                    "archive_judge": "head", "archive_base": "false"})

    def test_a_head_kept_never_loosens(self):
        # a project is kept only when the base's route says kept and the merge commit's does not say changed: the
        # base's changed and the merge commit's kept give changed; a project that only the merge commit routes, kept,
        # is changed; the merge commit can turn the base's kept into changed; and both kept keep it. So a change of
        # bin_pin in the merge commit's tools cannot widen R4's exception: archive_kept, the KEPT of the step of
        # archive_check's verdicts that pass --pin-kept (Jobs), lists the kept projects alone
        for name, base_routed, head_routed, projects, kept in (
                ("the base's changed, the merge commit's kept", [["zlib", "changed"]], [["zlib", "kept"]], ["zlib"],
                 []),
                ("only the merge commit routes it, kept", [["zlib", "kept"]], [["other", "kept"]], ["other", "zlib"],
                 ["zlib"]),
                ("the base's kept, the merge commit's changed", [["zlib", "kept"]], [["zlib", "changed"]], ["zlib"],
                 []),
                ("both kept", [["zlib", "kept"]], [["zlib", "kept"]], ["zlib"], ["zlib"])):
            with self.subTest(case=name):
                rc, out, outputs, _run = self.join(base=route(base_routed, pins=EVERY_PINS),
                                                   head=route(head_routed))
                self.assertEqual(rc, 0, out)
                joined = planned(self, outputs)
                self.assertEqual((joined["archive_projects"], joined["archive_kept"]), (projects, kept))

    def test_head_tools_turns_the_base_judge_on_and_never_off(self):
        # archive_base is true when the scope is group, the base's route is there and either route's tools is not
        # empty: the merge commit's =tools turns the base's judge on, and its empty tools does not turn it off
        for base_tools, head_tools, scope, want in (("", "", "group", "false"), ("", CHECK_CODE, "group", "true"),
                                                    (CHECK_CODE, "", "group", "true"),
                                                    (CHECK_CODE, CHECK_CODE, "group", "true"),
                                                    (CHECK_CODE, CHECK_CODE, "pr", "false")):
            with self.subTest(base_tools=base_tools, head_tools=head_tools, scope=scope):
                rc, out, outputs, _run = self.join(
                    scope=scope, base=route([["zlib", "kept"]], pins=EVERY_PINS, tools=base_tools),
                    head=route([["zlib", "kept"]], tools=head_tools))
                self.assertEqual(rc, 0, out)
                self.assertEqual(outputs["archive_base"], want)

    def test_a_pull_request_that_touches_a_file_of_the_check_says_its_group_judges_with_both_tools(self):
        # a pull request whose base's route names a file of the check (=tools): the join's log names that path and
        # says that the change's merge queue group judges with the base's tools and the merge commit's. A pull request
        # under the migration pin (no base's route: the merge commit's tools alone route and judge, and the notice
        # says so) prints no such line, and a merge queue group prints that the base's tools judge too instead
        said = ("the change touches %s, a file of the check: its merge queue group judges with the base's tools and "
                "the merge commit's" % CHECK_CODE)
        both = ("the base's tools judge too, before the merge commit's (archive_check): the change touches a file of"
                " the check")
        touched = route([["zlib", "kept"]], tools=CHECK_CODE)
        for name, given, lines in (("the base's tools judge", dict(judge="base", scope="pr", base=touched), [said]),
                                   ("the migration pin", dict(scope="pr", head=touched), []),
                                   ("a merge queue group", dict(base=touched, head=route([["zlib", "kept"]])), [both])):
            with self.subTest(case=name):
                rc, out, _outputs, _run = self.join(**given)
                self.assertEqual(rc, 0, out)
                self.assertEqual([line for line in out.splitlines() if "a file of the check" in line], lines, out)

    def assertNamesPins(self, out, project, pins):
        """OUT holds an error line that names PROJECT and each value of each of PINS, and none that names zlib."""
        errors = self.errors(out)
        word = r"(?<![\w-])%s(?![\w-])"
        self.assertTrue([e for e in errors if re.search(word % project, e)
                         and all(value in e for pin in pins for value in pin)], out)
        self.assertEqual([e for e in errors if re.search(word % "zlib", e)], [], out)

    def test_a_project_without_one_pin_fails_naming_its_pins(self):
        # D27 (2)'s fault: the lists give a routed project two pins, or none. Two: a project that both routes name
        # (spec v35's R4: the two sets of tools disagree on which archive it pins) and a project that only the merge
        # commit routes, each against the pin of the base's --every list, and a pull request's one route whose list
        # pins libdiginet twice, of two releases; none: that route's list leaves libdiginet out. The join fails, with
        # an error that names the project and each of its pins (release, file and sha256) and none that names zlib,
        # whose one pin the lists give, and writes none of archive_projects, archive_legs and archive_kept. The first
        # group with one pin of libdiginet passes
        group = route([["libdiginet", "kept"], ["zlib", "kept"]], pins=EVERY_PINS)
        changed = [["libdiginet", "changed"], ["zlib", "changed"]]
        other = pin_item("libdiginet", other_sha=True)
        again = ["enroll-libdiginet-ba9876543210", "libdiginet-bin.tar.zst",
                 hashlib.sha256(b"libdiginet bin again").hexdigest()]
        cases = (("both routes name libdiginet", "libdiginet", [pin_item("libdiginet"), other],
                  dict(base=group, head=route([["libdiginet", "changed"]], pins=[other]))),
                 ("only the merge commit routes other", "other", [pin_item("other"), pin_item("other", other_sha=True)],
                  dict(base=FORMS_BASE, head=route([["other", "changed"]], pins=[pin_item("other", other_sha=True)]))),
                 ("one list pins libdiginet twice", "libdiginet", [pin_item("libdiginet"), again],
                  dict(judge="base", scope="pr",
                       base=route(changed, pins=[pin_item("zlib"), pin_item("libdiginet"), again]))),
                 ("one list pins no libdiginet", "libdiginet", [],
                  dict(judge="base", scope="pr", base=route(changed, pins=[pin_item("zlib")]))))
        for name, project, pins, given in cases:
            with self.subTest(case=name):
                rc, out, _outputs, run = self.join(**given)
                self.assertNotEqual(rc, 0, out)
                self.assertNamesPins(out, project, pins)
                written = run.scope["steps"].get("join", {}).get("outputs", {})
                self.assertEqual([n for n in ("archive_projects", "archive_legs", "archive_kept") if n in written], [])
        rc, out, outputs, _run = self.join(base=group, head=route([["libdiginet", "changed"]]))
        self.assertEqual(rc, 0, out)
        self.assertEqual(planned(self, outputs)["pins"], sorted(pin_item(p) for p in ("libdiginet", "zlib")))

    def test_a_pin_that_one_list_alone_holds_is_checked_with_a_notice(self):
        # a project whose pin one list alone holds is checked, with the notice "<whose> oft fetch --list alone pins
        # <p>-bin.tar.zst: it is checked": the merge commit routes libdiginet and its list leaves libdiginet's pin out,
        # which the base's --every list holds; and the merge commit routes fresh, a folder of its tree alone, which only
        # its own list pins. A routed project that no list pins fails the join, naming it
        for name, names, head, project, whose in (
                ("the base's list alone", NAMES, route([["libdiginet", "changed"]], pins=[]), "libdiginet",
                 "the base's"),
                ("the merge commit's list alone", NAMES + ["fresh"], route([["fresh", "changed"]]), "fresh",
                 "the merge commit's")):
            with self.subTest(case=name):
                rc, out, outputs, _run = self.join(base=FORMS_BASE, head=head, names=names)
                self.assertEqual(rc, 0, out)
                self.assertIn(pin_item(project), planned(self, outputs)["pins"])
                notice = "::notice::%s oft fetch --list alone pins %s-bin.tar.zst: it is checked" % (whose, project)
                self.assertIn(notice, out.splitlines())
        rc, out, _outputs, _run = self.join(base=route([["zlib", "kept"]], pins=[pin_item("zlib")]),
                                            head=route([["other", "changed"]], pins=[]))
        self.assertNotEqual(rc, 0, out)
        self.assertTrue([e for e in self.errors(out) if re.search(r"(?<![\w-])other(?![\w-])", e)], out)

    # #3270's own runs (D35 (8)): a base with no archive_check.py, main before #3270 merges

    def test_a_base_without_the_script_plans_no_archive_on_a_pull_request_and_says_so(self):
        # the plan job's archive step prints the notice that the base's tools (the base named) have no archive_check.py,
        # ending "this run checks no binary archive", and writes no base's route; archive_head is skipped; no route
        # runs; the join's second row plans no archive, its step writing each of the four outputs; and required prints
        # "no binary archive listed" and passes
        commits = route_origin(self.root, without_script=("base",))
        env = route_files(self.root, head=CHAIN_HEAD)
        done = route_chain(self, self.wf, self.root, "pull_request", commits, env)
        result, out, outputs, _run = done["plan"]
        self.assertEqual(result, "success", out)
        self.assertTrue([line for line in out.splitlines() if line.startswith("::notice::")
                         and commits["base"][:12] in line and "no binary archive" in line], out)
        self.assertEqual((outputs.get("archive_judge"), outputs.get("archive_scope")), ("base", "pr"))
        self.assertEqual(read_route(outputs, "base"), "")
        self.assertEqual(done["archive_head"][0], "skipped")
        result, out, outputs, run = done["archive_join"]
        self.assertEqual(result, "success", out)
        self.assertEqual({k: outputs[k] for k in JOIN_OUTPUTS}, joined())
        written = run.scope["steps"]["join"]["outputs"]
        self.assertEqual({name: written.get(name) for name in ARCHIVE_OUTPUTS}, NO_ARCHIVE)
        rc, out, _run = required_after(self, self.wf, done, "pull_request", commits)
        self.assertEqual(rc, 0, out)
        self.assertIn("no binary archive listed", out)
        calls = json_lines(env["STAND_IN_LOG"])
        self.assertEqual([c for c in calls if c["copy"] != "base" or c["tool"] == "archive_check.py"], [], calls)

    def test_a_base_without_the_script_takes_the_merge_commits_route_whole_in_a_group_and_says_so(self):
        # the plan job's archive step prints the notice that the base's tools (the base named) have no archive_check.py,
        # ending "the merge commit's tools alone route and judge this run's binary archives"; archive_head routes with
        # the merge commit's tools, and no copy of the base's route runs; the join's sixth row takes that route whole,
        # kept included, and says so. Though the route names a file of the check (=tools), archive_base is false (no
        # base's route), so the merge commit's tools alone judge; required passes once archive_check passed
        commits = route_origin(self.root, without_script=("base",))
        env = route_files(self.root, head=route([["zlib", "kept"]], tools=CHECK_CODE))
        done = route_chain(self, self.wf, self.root, "merge_group", commits, env)
        result, out, outputs, _run = done["plan"]
        self.assertEqual(result, "success", out)
        self.assertTrue([line for line in out.splitlines() if line.startswith("::notice::") and "merge commit" in line
                         and "alone" in line and commits["base"][:12] in line], out)
        self.assertEqual((outputs.get("archive_judge"), outputs.get("archive_scope")), ("head", "group"))
        self.assertEqual(read_route(outputs, "base"), "")
        self.assertEqual(done["archive_head"][0], "success", done["archive_head"][1])
        result, out, outputs, _run = done["archive_join"]
        self.assertEqual(result, "success", out)
        joined = planned(self, outputs)
        self.assertEqual([joined[k] for k in ("archive_projects", "archive_kept", "archive_judge", "archive_base")],
                         [["zlib"], ["zlib"], "head", "false"])
        self.assertEqual(judges(self.wf, outputs), ["head"])
        self.assertTrue([line for line in out.splitlines() if "archive_check.py" in line and "alone" in line], out)
        calls = json_lines(env["STAND_IN_LOG"])
        self.assertEqual([c["copy"] for c in calls if c["tool"] == "archive_check.py"], ["head"], calls)
        rc, out, _run = required_after(self, self.wf, done, "merge_group", commits, drafts="success",
                                       check="success")
        self.assertEqual(rc, 0, out)

    def test_a_merge_commit_without_the_script_fails_archive_head_and_the_join(self):
        # a change that removes archive_check.py, in its merge queue group, on a base that holds it: the plan job
        # routes with the base's; archive_head fails, python finding no archive_check.py to run and the step saying the
        # route failed, before any code of the merge commit's tools runs; the join fails, naming archive_head's result,
        # and writes none of its outputs; and required fails
        commits = route_origin(self.root, without_script=("head",))
        env = route_files(self.root, base=CHAIN_BASE)
        done = route_chain(self, self.wf, self.root, "merge_group", commits, env)
        self.assertEqual([done[n][0] for n in ("plan", "archive_head", "archive_join")],
                         ["success", "failure", "failure"], done)
        self.assertIn("archive_check.py", done["archive_head"][1])
        self.assertIn("::error::the merge commit's archive_check.py route failed", done["archive_head"][1])
        calls = json_lines(env["STAND_IN_LOG"])
        self.assertEqual([c for c in calls if c["copy"] == "head"], [], calls)
        self.assertNamesResult(done["archive_join"][1], "failure")
        written = done["archive_join"][3].scope["steps"].get("join", {}).get("outputs", {})
        self.assertEqual([n for n in ARCHIVE_OUTPUTS if n in written], [], written)
        rc, out, _run = required_after(self, self.wf, done, "merge_group", commits)
        self.assertEqual(rc, 1, out)

    # required (D35 (6))

    def test_required_fails_when_archive_join_did_not_pass(self):
        # a join that failed, was skipped or was cancelled leaves no answer, whatever outputs it gave: required
        # fails, naming archive_join and its result. A join that passed and planned no archive passes
        rc, out, _run = required_with(self, self.wf)
        self.assertEqual(rc, 0, out)
        self.assertIn("no binary archive listed", out)
        for result in ("failure", "skipped", "cancelled"):
            for name, outputs in (("no outputs", {}), ("no archive", joined())):
                with self.subTest(archive_join=result, outputs=name):
                    rc, out, _run = required_with(self, self.wf, join=(result, outputs))
                    self.assertEqual(rc, 1, out)
                    self.assertTrue([e for e in self.errors(out) if "archive_join" in e and result in e], out)

    def test_required_fails_when_archive_head_failed_while_the_base_judges(self):
        # the join passed and the base's tools judge (archive_judge base): archive_head fails required where it failed
        # or was cancelled, and its success is no fault; where the merge commit's tools judge, its success is no fault
        # either
        listed = {"archive_projects": '["zlib"]', "archive_legs": leg("zlib"), "archive_kept": "[]",
                  "archive_every": "", "archive_base": "false"}
        checked = dict(drafts="success", check="success")
        rc, out, _run = required_with(self, self.wf, join=("success", dict(listed, archive_judge="base")), **checked)
        self.assertEqual(rc, 0, out)
        for result, want in (("success", 0), ("failure", 1), ("cancelled", 1)):
            with self.subTest(archive_head=result):
                rc, out, _run = required_with(self, self.wf, join=("success", dict(listed, archive_judge="base")),
                                              head=(result, {}), **checked)
                self.assertEqual(rc, want, out)
                self.assertEqual(bool([e for e in self.errors(out) if "archive_head" in e]), bool(want), out)
        rc, out, _run = required_with(self, self.wf, join=("success", dict(listed, archive_judge="head")),
                                      head=("success", {}), **checked)
        self.assertEqual(rc, 0, out)

    # The fork rule (D35 (3), (5))

    def test_a_fork_with_archive_legs_fails_the_join_with_the_fork_sentence(self):
        # FORK true and legs: the join fails with the fork step's archive sentence; FORK true and no leg, or legs and
        # no FORK, pass. The keys job's fork step (id fork) runs for a fork's pull request alone (its read-only token
        # could not read a draft for archive-drafts); it still refuses draft legs, and on a fork's pull request that
        # needs none it passes and writes fork=true, which the keys job outputs as fork
        listed = route([["zlib", "kept"]])
        rc, out, _outputs, _run = self.join(judge="base", scope="pr", base=listed, fork="true")
        self.assertNotEqual(rc, 0, out)
        self.assertIn("::error::" + FORK_SENTENCE, out.splitlines())
        for name, given in (("a fork and no leg", dict(base=route(), fork="true")),
                            ("legs and no fork", dict(base=listed, fork=""))):
            with self.subTest(case=name):
                rc, out, _outputs, _run = self.join(judge="base", scope="pr", **given)
                self.assertEqual(rc, 0, out)
        keys = self.wf["jobs"]["keys"]
        self.assertIn("fork", [s.get("id") for s in keys["steps"]], "no step of the keys job has the id fork")
        [step] = [s for s in keys["steps"] if s.get("id") == "fork"]
        self.assertEqual(keys["outputs"].get("fork"), "${{ steps.fork.outputs.fork }}")
        fork, own = pull_request("b" * 40, "c" * 40, fork=True), pull_request("b" * 40, "c" * 40)
        self.assertEqual([runs(step.get("if"), {"github": github}) for github in (fork, own)], [True, False],
                         "the fork step does not run for a fork's pull request alone")
        doc = dict(self.wf, jobs={"keys": dict(keys, steps=[step])})
        for drafts, want in (("[]", 0), (leg("zlib"), 1)):
            with self.subTest(draft_legs=drafts):
                run = RunnerJobRun(self, doc, "keys", {"github": fork}, tempfile.mkdtemp(dir=self.root))
                rc, out = run.run(seed={"drafts": {"plan": "[]", "draft_legs": drafts}})
                self.assertEqual(rc, want, out)
                if want:
                    self.assertTrue([e for e in self.errors(out) if "draft binaries" in e], out)
                else:
                    self.assertEqual(job_outputs(doc, "keys", run).get("fork"), "true")


class PlaceDrafts(unittest.TestCase):
    """.github/actions/place-drafts, run as the check job runs it (JobRun), over the artifacts fetch-drafts' legs upload
    with download-artifact v8.0.2's layout (JobRun.download): the one artifact a pattern matches goes into the path
    itself, each of several into a directory of its own. Each draft the group names reaches ASSETS, from the latest
    attempt that uploaded it; a draft no artifact holds fails the action, naming it."""

    def place(self, drafts, artifacts):
        ws = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, ws)
        workflow = {"jobs": {"check": {"steps": [{"uses": "./base/.github/actions/place-drafts",
                                                  "with": {"drafts": json.dumps(drafts),
                                                           "assets": "${{ runner.temp }}/assets"}}]}}}
        job = JobRun(self, workflow, "check", {"github": pull_request("b" * 40, "c" * 40)}, ws, artifacts=artifacts)
        rc, out = job.run()
        assets = os.path.join(job.temp, "assets")
        placed = {f: pathlib.Path(assets, f).read_bytes() for f in sorted(os.listdir(assets))} \
            if os.path.isdir(assets) else {}
        return rc, out, placed

    @staticmethod
    def artifact(file, attempt, data):
        return {"drafts-%s-%s-%d" % (RUN_ID, file, attempt): {file: data}}

    def test_one_draft_and_its_one_artifact(self):
        rc, out, placed = self.place(["zlib-bin.tar.zst"], self.artifact("zlib-bin.tar.zst", 1, b"zlib"))
        self.assertEqual((rc, placed), (0, {"zlib-bin.tar.zst": b"zlib"}), out)

    def test_several_drafts_and_attempts(self):
        artifacts = dict(self.artifact("zlib-bin.tar.zst", 1, b"zlib 1"),
                         **self.artifact("zlib-bin.tar.zst", 2, b"zlib 2"))
        rc, out, placed = self.place(["zlib-bin.tar.zst"], artifacts)
        self.assertEqual((rc, placed), (0, {"zlib-bin.tar.zst": b"zlib 2"}), out)
        artifacts.update(self.artifact("curl-bin.tar.zst", 1, b"curl"))
        rc, out, placed = self.place(["curl-bin.tar.zst", "zlib-bin.tar.zst"], artifacts)
        self.assertEqual((rc, placed), (0, {"curl-bin.tar.zst": b"curl", "zlib-bin.tar.zst": b"zlib 2"}), out)

    def test_a_draft_no_artifact_holds_fails_naming_it(self):
        # the first draft the group names that no artifact holds
        for artifacts, missing in (({}, "zlib-bin.tar.zst"),
                                   (self.artifact("zlib-bin.tar.zst", 1, b"zlib"), "curl-bin.tar.zst")):
            with self.subTest(artifacts=sorted(artifacts)):
                rc, out, _placed = self.place(["zlib-bin.tar.zst", "curl-bin.tar.zst"], artifacts)
                self.assertNotEqual(rc, 0, out)
                self.assertIn("%s, a draft this group needs, is in no artifact" % missing, out)


def _files(root):
    """The regular files under ROOT, outside .git, as sorted paths relative to it."""
    out = []
    for d, dirs, files in os.walk(root):
        dirs[:] = [x for x in dirs if x != ".git"]
        out += [os.path.relpath(os.path.join(d, f), root) for f in files]
    return sorted(out)


def r11_rows(test, text, why=""):
    """The fields of the two R11 rows in TEXT: the licence files' (licence_files_check), then the folders'
    (bin_folders_check)."""
    rows = [line.split("\t") for line in text.splitlines() if line.startswith("R11\t")]
    test.assertEqual(len(rows), 2, text + why)
    return rows


if __name__ == "__main__":
    unittest.main()
