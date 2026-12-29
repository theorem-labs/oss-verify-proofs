"""The shellcheck steps of the stream_tools job of .github/workflows/pr.yml, which the stream_check job copies: the one
fetch of shellcheck, which serves the pinned tarball out of the Actions cache.

Two kinds of test.  The structural ones read the workflows: that no workflow downloads shellcheck anywhere else,
that stream_tools' restore and cache_in_main's save name one key and one path, and that no code of the change runs
before the job's tools are in place.  The rehearsals run the steps' own bash, as the tests of tools/oft/ci's scripts
do, against a stand-in curl and a stand-in tarball, over the three cases the cache has: a hit whose bytes are the
pinned ones, a hit whose bytes are not, and a miss.  A hit is not trusted because it is a hit, and both the guard and
the case it must not catch are here.

The release tarball is never downloaded by these tests.  The stand-in is a tar.xz built here, under a version of its
own, and the steps read the version and the hash from their `env:`, which a rehearsal sets, so a step that read the
pin some other way would fail these.

The wheels of each `pip install` of a job whose result `required` reads come out of the Actions cache by the same
pattern (tools/oft/README.md, "The wheels in the Actions cache", says why), and PipWheels and PipWheelsRehearsal hold
those steps: one restore of one path under one key in each job, a download on a miss alone and before the install, no
save, a key that names what is installed, and an install that reads the restored directory alone, so that a wheel
whose bytes are not the pinned ones fails it.  WheelsJob holds pr.yml's cache_in_main job, which saves those entries
and the shellcheck tarball's in main's scope, where a merge queue group reads them: the keys, the paths and the
downloads of the jobs that restore them, one entry for each set at a path that names no work folder,
a save on a push's miss of its own lookup alone, and a start on each push to main after lint passed or
the plan was skipped, and on nothing else: no pull request and no merge queue group.
No test here reaches PyPI: the wheels are built here, and pip reads no index."""
import hashlib
import io
import itertools
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import unittest
import zipfile

from oft import yamlio
from oft.tests import helpers
from oft.tests.helpers import NO_HOME, PIP_WHEELS, REPO, WORKFLOWS, child_environment, gh_truthy, gh_value
from oft.tests.test_check_job_isolation import PUBLIC_ID, QUEUE_REF, ROUTE_HERE, ROUTE_JOB, ROUTE_RESTARTS, cache_runner_legs
from oft.tests.test_facts_review_gate import evaluate
from oft.tests.test_git_guard_workflows import START

PR = os.path.join(WORKFLOWS, "pr.yml")
JOB = "stream_tools"
# the job that runs the stream tools' checker, whose shell check runs shellcheck: it keeps a copy of JOB's steps up to
# and with the one that puts shellcheck on PATH, the shellcheck steps in its leg check alone
# (Structure.test_only_this_job_downloads_shellcheck says why a copy)
CHECK_JOB = "stream_check"
# A file of the base's checkout, the trusted copy, by its literal path from the workspace, in a pair of double quotes or
# none: the workspace as $GITHUB_WORKSPACE or ${GITHUB_WORKSPACE}, then base/ and only the characters of a literal
# path, with no .. among them, so that no quote, backslash, brace, expansion or glob lets the run point it elsewhere.
BASE_FILE = r"(?:\$GITHUB_WORKSPACE|\$\{GITHUB_WORKSPACE\})/base/(?![\w./-]*\.\.)[\w./-]+"


def unquoted(word):
    """WORD without the pair of double quotes around it, or WORD itself when it has none."""
    return word[1:-1] if len(word) > 1 and word[0] == word[-1] == '"' else word


def writes(run, name):
    """The starts of the occurrences of NAME in RUN that are not reads: every one but `$NAME` and `${NAME...`."""
    return [m.start() for m in re.finditer(r"(?<!\w)%s(?!\w)" % re.escape(name), run)
            if not (run[:m.start()].endswith("$") or run[:m.start()].endswith("${"))]


def foreign_python(run, env=None):
    """What in RUN, a step's bash, and ENV, the env: it runs in (the workflow's, the job's and the step's, in one
    dict), can make python run a file that is not the base's: each program of a python call that is no file of the
    base, each occurrence of `python` that is not the start of such a call, each PYTHON... variable of RUN or ENV
    (PYTHONPATH or PYTHONSTARTUP loads a file before the program), and `GITHUB_WORKSPACE written` when RUN writes
    GITHUB_WORKSPACE or ENV sets it.  A call is `python` or `python3` at the start of a command, then spaces, then its
    program; the program is a file of the base when it is BASE_FILE, or a variable that ENV does not set and each of
    whose occurrences in RUN but its reads is the start of a line `NAME=<BASE_FILE>` alone, so that no export,
    declare, read, += or other write can point it elsewhere.  The rule names each form of a python call, of its
    program and of a PYTHON... name that it does not know.  These it does not decide, and a reader of the step judges
    them: a word that the run makes from parts (such as a name in two quoted halves, `"PYTH""ONPATH=..."`), whether a
    line runs (an assignment between `if false; then` and `fi` counts), eval, the rest of the environment (PATH,
    BASH_ENV, LD_PRELOAD), a write to $GITHUB_ENV in an earlier step, and a link that an earlier step makes in base/."""
    env = env or {}
    foreign = ["GITHUB_WORKSPACE written"] if writes(run, "GITHUB_WORKSPACE") or "GITHUB_WORKSPACE" in env else []
    foreign += ["%s in env" % key for key in env if key.startswith("PYTHON")]
    foreign += sorted({"%s in the run" % m.group() for m in re.finditer(r"PYTHON\w*", run)})
    literal = {m.start(1) for m in re.finditer(r"^[ \t]*(\w+)=(\S+)[ \t]*$", run, re.M)
               if re.fullmatch(BASE_FILE, unquoted(m.group(2)))}
    for at in re.finditer(r"python", run):
        call = re.match(r"python3? +(\S+)", run[at.start():])
        if not call or not re.search(r"(?:^|[\s(;|&])$", run[:at.start()]):
            foreign.append("python, not a call: %s" % run[at.start():].split("\n")[0][:40])
            continue
        program = unquoted(call.group(1))
        name = re.fullmatch(r"\$(\w+)|\$\{(\w+)\}", program)
        var = name and (name.group(1) or name.group(2))
        based = var and var != "GITHUB_WORKSPACE" and var not in env and writes(run, var) \
            and set(writes(run, var)) <= literal
        if not (re.fullmatch(BASE_FILE, program) or based):
            foreign.append(call.group(1))
    return foreign


# The stand-in's version. Not the pinned one, so a rehearsal that read the pin instead of its env would fail.
VERSION = "9.9.9"
# A stand-in curl: it records its arguments, and copies $CURL_SERVES to the --output path, or fails with
# $CURL_EXIT when that is set, as curl does when it gives up.
CURL = '''#!/bin/bash
printf '%s\\n' "$@" > "$CURL_LOG"
if [ -n "${CURL_EXIT:-}" ]; then echo "curl: (${CURL_EXIT}) stand-in failure" >&2; exit "$CURL_EXIT"; fi
out=; prev=
for a in "$@"; do [ "$prev" = --output ] && out=$a; prev=$a; done
[ -n "$out" ] || { echo "stand-in curl: no --output" >&2; exit 2; }
cp -- "$CURL_SERVES" "$out"
'''

# The wheels of the jobs' pip installs: their cache entry's path is helpers.PIP_WHEELS, the same string in every job.
# WHEELS_DIR is that folder as the tools jobs' bash names it, and TEMP_WHEELS_DIR the link to it that the stream jobs'
# downloads and the base's install scripts read.  lps_pin's install is not cached: that job is held to
# one text with release-check.yml's copy of it (test_workflow_verdicts.py, LpsPinTest), which installs from PyPI.  Nor
# is release_window's: it runs only while the release window's tag exists, as every step after that job's window step
# does (test_workflow_verdicts.py, ReleaseWindowTest, holds that step's text).  Nor is check's: that job runs the
# change's code, and its one Actions cache step is the restore of main's object store before its checkout
# (test_check_job_isolation.py, Dispatch issue OSSV-909).  Nor is outside_inputs': it installs the base's requirements
# for ledger-pins from PyPI by hash, a few seconds in each run of it (test_workflow_verdicts.py, OutsideInputsJobTest,
# holds the step's text).  Nor is
# unread_tables': its install step runs the base's .github/scripts/pr/unread-tables-install.sh, as each step of pr.yml
# runs the base's script, so a cache of it takes effect only once the base holds a script that installs out of one
# (docs/checking.md, "unread_tables: the step install").  Nor are the installs of the archive jobs of OSSV-717
# (#3270), archive_head and archive_check (each of whose verdicts, the base's tools' and the judging tools', installs
# its own pins: Dispatch issue OSSV-1029, W9), and of archive_facts (Dispatch issue OSSV-1029, P3): each installs
# tools/oft/requirements.txt from PyPI by hash, and each sets cache-mode none, so it reads and writes no cache;
# lint_records (Dispatch issue OSSV-1029, W5) installs so too, and saves no cache entry of its own (CI rule 9).  Nor
# is gateway_scripts': it installs PyYAML, capstone and pyelftools from PyPI by hash, and it reads and writes no cache
# (its cache-mode is none), because it runs the change's code (CI rule 9); the cut takes that job out of the public
# copy's pr.yml and required's needs, so it is listed only where tools/publish/withheld.yaml, which the cut removes
# with tools/publish/, marks the internal tree.  Nor is check_route's: main's route job (#4146, Dispatch issue
# OSSV-1011), kept as main has it, installs the base's tools/oft/requirements.txt from PyPI by hash (the base's
# check-dependencies.sh, as check runs it), and it reads and writes no cache (its cache-mode is none).
# Nor is check_route_restarts': main's job that reads the route jobs' restarts (#4146), kept as main has it, installs
# base/tools/oft/requirements.txt from PyPI by hash, in a step with a 1-minute limit, in a job held under ubuntu-slim's
# 15 minutes with continue-on-error, which is no leg and whose failure required passes, though not its cancellation.
# The cut takes both route jobs out of the public copy's pr.yml and required's needs (their marked blocks), so they are
# listed only where ROUTE_HERE (test_check_job_isolation.py) finds dev/stream/, which the cut removes too.  Nor is
# private_ids': the private-commit rule's job (Dispatch issue OSSV-636, tools/publish/README.md, "The private_ids job"),
# in a merge queue group alone, installs head/tools/oft/requirements.txt from PyPI by hash, and its one Actions cache
# step is the restore of main's object store before its checkout, as check's; no block marks it, so it is listed in both
# copies.  release_window is listed for as long as pr.yml has that job (OSSV-276's spec, R47, removes it: Dispatch issue
# OSSV-832), and PipWheels.test_each_job_left_uncached_is_a_job_required_reads fails once a job listed here is gone from
# pr.yml or from required's needs, so that no exception outlives its job.
WHEELS_DIR = "~/.cache/pip-wheels"
TEMP_WHEELS_DIR = '"$RUNNER_TEMP/pip-wheels"'
UNCACHED = {"archive_check", "archive_facts", "archive_head", "check", "lint_records", "lps_pin", "outside_inputs",
            "private_ids", "release_window", "unread_tables"}
if ROUTE_HERE:
    UNCACHED |= {ROUTE_JOB, ROUTE_RESTARTS}
if os.path.isfile(os.path.join(REPO, "tools", "publish", "withheld.yaml")):
    UNCACHED.add("gateway_scripts")
UV_KEY_STEP = "uv's pin, and the key of the wheels of uv and of the `ci` group"
# Each job's first step: it starts the stall guard of the run's commit, which reads no file of the checkout and installs
# nothing (tools/oft/README.md, "The stall guard", says why the run's own copy runs)
GUARD_STEP = START["name"]
# how each stream key step writes the workflow's one-line UV_REQUIREMENT into the requirements file pip reads: the
# requirement, a backslash, and the hash on a line of its own (PipWheelsRehearsal holds the bytes)
UV_WRITE = ("printf '%s \\\\\\n    %s\\n' \"${UV_REQUIREMENT% *}\" \"${UV_REQUIREMENT#* }\" "
            "> \"$RUNNER_TEMP/uv-requirement.txt\"")
# The jobs that install the stream's `ci` group from the one entry of its wheels
STREAM_JOBS = {"cluster_tests", "stream_check", "stream_outside_tests", "stream_tools", "stream_whole_tree_tests"}


def steps(job=JOB):
    return helpers.with_scripts(yamlio.load_file(PR))["jobs"][job]["steps"]


def step(step_id, job=JOB):
    for s in steps(job):
        if s.get("id") == step_id:
            return s
    raise AssertionError("no step with id %r in pr.yml's %s job" % (step_id, job))


def cache_step(kind, job=JOB):
    """The restore or the save step of the shellcheck cache, found by what it uses and by its path."""
    found = [s for s in steps(job)
             if s.get("uses", "").startswith("actions/cache/%s@" % kind)
             and "shellcheck-cache" in str(s.get("with", {}).get("path", ""))]
    if len(found) != 1:
        raise AssertionError("%d shellcheck cache %s step(s) in pr.yml's %s job" % (len(found), kind, job))
    return found[0]


def named(name, job_steps):
    """The one step of job_steps named name."""
    [found] = [s for s in job_steps if s.get("name") == name]
    return found


def uncommented(run):
    """The lines of a step's bash but its comment lines."""
    return [line for line in run.splitlines() if not line.strip().startswith("#")]


def commands(run, verbs):
    """Each `pip <verb>` command of a step's bash, for a verb matching the regex verbs, with its continuation lines
    joined and its comment lines dropped."""
    lines = [line.strip() for line in uncommented(re.sub(r"\s*\\\n\s*", " ", run))]
    return [line for line in lines if re.search(r"\bpip (?:%s)\b" % verbs, line)]


# A line of a step's bash that runs a script of dev/stream/ci/ (the stream jobs' install runs
# dev/stream/ci/install-ci-group.sh from the workspace, whose head/ is the checkout): script() reads the script's text
# in its place, so that its commands are judged as the step's own.  A released tree has no dev/stream/, and script()
# skips there: a test reads such a step in its job's subtest, after what pr.yml's text alone gives, so that the skip
# takes that job's rest and nothing else.
CI_SCRIPT = re.compile(r"^bash (?:head/)?(dev/stream/ci/[A-Za-z0-9_.-]+\.sh)$", re.M)


def script(step):
    """A step's bash, with each line that runs a script of dev/stream/ci/ replaced by that script's text."""
    def text(m):
        path = os.path.join(REPO, m.group(1))
        if not os.path.exists(path):
            raise unittest.SkipTest("no %s in this tree: a released tree cuts dev/stream/" % m.group(1))
        with open(path, encoding="utf-8") as f:
            return f.read()
    return CI_SCRIPT.sub(text, step.get("run", ""))


def installing(jobs=None):
    """{job: its steps} of each job required reads that runs `pip install`, but UNCACHED, from the parsed jobs of pr.yml,
    each step that runs a script of .github/scripts/pr/ given that script's text (read here when not given)."""
    jobs = jobs or helpers.with_scripts(yamlio.load_file(PR))["jobs"]
    return {name: jobs[name]["steps"] for name in jobs["required"]["needs"]
            if name not in UNCACHED and any(commands(script(s), "install") for s in jobs[name].get("steps", []))}


def wheel_caches(job_steps, kind, path=PIP_WHEELS):
    """(index, step) of each restore or save (kind) of a job's steps of the wheels' cache entry, by what it uses and
    by its path: PIP_WHEELS, or the path given."""
    return [(i, s) for i, s in enumerate(job_steps) if s.get("uses", "").startswith("actions/cache/%s@" % kind)
            and s.get("with", {}).get("path") == path]


def saving(job_steps):
    """The index of each step of a job's steps that saves a cache entry: one that uses actions/cache/save or
    actions/cache."""
    return [i for i, s in enumerate(job_steps)
            if str(s.get("uses", "")).startswith(("actions/cache@", "actions/cache/save@"))]


def wheel(path, name, body="VALUE = 1\n"):
    """A wheel of `name` 1.0 at path, holding one module: what pip installs, and nothing it could build."""
    info = "%s-1.0.dist-info" % name
    files = {"%s.py" % name: body,
             info + "/METADATA": "Metadata-Version: 2.1\nName: %s\nVersion: 1.0\n" % name,
             info + "/WHEEL": "Wheel-Version: 1.0\nGenerator: test\nRoot-Is-Purelib: true\nTag: py3-none-any\n"}
    files[info + "/RECORD"] = "".join("%s,,\n" % f for f in list(files) + [info + "/RECORD"])
    with zipfile.ZipFile(path, "w") as z:
        for rel, text in files.items():
            z.writestr(rel, text)
    return path


def pip_runs():
    return subprocess.run([sys.executable, "-m", "pip", "--version"], capture_output=True).returncode == 0


def render(text, values):
    """A `${{ ... }}` expression replaced by what the test says it is.  An expression the test did not name is a
    failure, never an empty string: a rehearsal that quietly dropped one would run a script the job does not."""
    def one(m):
        expression = m.group(1).strip()
        if expression not in values:
            raise AssertionError("the rehearsal does not say what %r is" % expression)
        return values[expression]
    return re.sub(r"\$\{\{(.*?)\}\}", one, text)


def tarball(directory, name, version=VERSION, body="#!/bin/sh\necho 'ShellCheck - shell script analysis tool'\n"):
    """A tar.xz holding shellcheck-v<version>/shellcheck, as the release tarball does.  Returns its path."""
    stage = os.path.join(directory, "stage-" + name)
    inner = os.path.join(stage, "shellcheck-v" + version)
    os.makedirs(inner, exist_ok=True)
    with open(os.path.join(inner, "shellcheck"), "w") as f:
        f.write(body)
    os.chmod(os.path.join(inner, "shellcheck"), 0o755)
    path = os.path.join(directory, name)
    subprocess.run(["tar", "--create", "--xz", "--file", path, "-C", stage, "shellcheck-v" + version], check=True)
    return path


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


class Structure(unittest.TestCase):
    """What the workflows say, read as YAML."""

    def test_only_this_job_downloads_shellcheck(self):
        """One fetch, this job's, and two copies of it and of nothing else.  stream_check's: its checker's shell check
        runs shellcheck, and this job's legs run the cases of dev/stream/tests/test_repo_checks.py that run that check
        and skip where no shellcheck is on PATH, so both jobs need it; its steps up to and with the one that puts
        shellcheck on PATH are this job's but for base/'s sparse set, which takes its checker (test_workflow_verdicts
        holds both), and for the `if:` of its leg check on the three shellcheck steps, which its leg collection, the
        collection, counts and entry points that run no shellcheck, skips (tools/oft/README.md, "stream_check"), so
        they too run before any code of the change (test_no_code_of_the_change_runs_before_the_install).
        The cache_in_main job's copy of the step, which keeps the entry in main's scope and runs no shellcheck
        (WheelsJob holds it to this job's text).  The steps are copied, not made a composite action: a path under
        .github/actions/ fails the lint of the pull request that adds it, which the base's rules judge, and a run takes
        each action from the base's checkout (./base/.github/actions/), so the pull request that adds one runs without
        it (tools/oft/README.md, "The shellcheck tarball in the Actions cache").  Another job that grew its own would be
        caught here."""
        for name in sorted(os.listdir(WORKFLOWS)):
            with open(os.path.join(WORKFLOWS, name)) as f:
                text = f.read()
            with self.subTest(workflow=name):
                if name != "pr.yml":
                    self.assertNotIn("koalaman", text, "this workflow downloads shellcheck itself")
        self.assertEqual(1, sum("koalaman" in str(s.get("run", "")) for s in steps()))
        on_path = steps().index(step("shellcheck")) + 1

        def but_base(job_steps):
            return [s for s in job_steps[:on_path] if (s.get("with") or {}).get("path") != "base"]
        shellcheck = {"shellcheck_key", "shellcheck_restore", "shellcheck"}
        self.assertEqual([s.get("if") for s in steps(CHECK_JOB) if s.get("id") in shellcheck],
                         ["${{ matrix.leg == 'check' }}"] * len(shellcheck))
        self.assertEqual([{k: v for k, v in s.items() if k != "if" or s.get("id") not in shellcheck}
                          for s in but_base(steps(CHECK_JOB))], but_base(steps()))
        self.assertEqual([s["run"] for s in steps(CACHE_JOB) if "koalaman" in str(s.get("run", ""))],
                         [step("shellcheck")["run"]])
        for job, body in helpers.with_scripts(yamlio.load_file(PR))["jobs"].items():
            if job not in (JOB, CHECK_JOB, CACHE_JOB):
                with self.subTest(job=job):
                    self.assertNotIn("koalaman", str(body.get("steps", "")))

    def test_the_restore_and_the_save_name_one_key_and_one_path(self):
        """stream_tools restores the entry and cache_in_main saves it, in main's scope.  A save under another key or
        another path is an entry no restore ever matches: actions/cache versions an entry by its path as well as its
        key."""
        restore, save = cache_step("restore"), cache_step("save", CACHE_JOB)
        self.assertEqual(restore["with"]["key"], save["with"]["key"])
        self.assertEqual(restore["with"]["path"], save["with"]["path"])
        self.assertEqual("${{ steps.shellcheck_key.outputs.key }}", restore["with"]["key"])

    def test_the_restore_matches_the_key_exactly_and_a_miss_is_not_a_failure(self):
        """No restore-keys: a near match is a different file, and the only thing to do with it would be to fail on
        its hash.  No fail-on-cache-miss either: actions/cache warns and reports no hit when the cache service
        fails, and turning that into a red job is the thing these steps exist to stop."""
        with_ = cache_step("restore")["with"]
        self.assertNotIn("restore-keys", with_)
        self.assertNotIn("fail-on-cache-miss", with_)

    def test_no_code_of_the_change_runs_before_the_install(self):
        """The steps up to the job's install are the stall guard's start (GUARD_STEP says why it runs nothing of the
        change that its workflow does not), the checkout, the step that stops the job when the plan named no
        base commit, the base's scripts of the job's steps (test_pr_scripts), the deepen of the checkout's history,
        setup-python, the three shellcheck steps and the three steps that bring the install's wheels (PipWheels holds
        them), and nothing of the change runs among them: up to the wheels' steps no `run` starts a file of the
        checkout, uv or pip, and python only a file of the base's checkout, by its path or by a variable the run sets
        to such a path alone (the history step's guard, base/tools/publish/checkout_inputs.py); and the wheels' steps
        read the base's lock and the workflow's pin of uv, no file of the change's checkout.  So the tarball is hashed
        and the wheels are in their directory before any code of the change runs.  The install takes the `ci` group of
        the base's dev/stream/uv.lock, not the change's (.github/scripts/pr/stream-tools-pins.sh exports it with `uv
        export --project base/dev/stream`), and the steps after it run the base's checker, under base/dev/stream/bin/,
        over the change's tree, so the change's own code first runs at the collection of its tests.  No step of the
        job saves a cache entry: cache_in_main keeps the tarball and the wheels in main's scope (WheelsJob)."""
        all_steps = steps()
        install = next(i for i, s in enumerate(all_steps)
                       if s.get("name") == "ruff, pytest and uv, which the check and the tests need, pinned and hashed")
        before = [s.get("name") or s["uses"].split("@")[0] for s in all_steps[:install]]
        self.assertEqual(before, [GUARD_STEP, "actions/checkout", "the plan named a base commit to check out into base/",
                                  "actions/checkout", "this commit's whole history, and no other branch's",
                                  "actions/setup-python", "the key of the pinned shellcheck tarball",
                                  "the pinned shellcheck tarball, where a run before this one kept it",
                                  "shellcheck on PATH, hashed whichever way it came", UV_KEY_STEP,
                                  "the wheels of uv and of the `ci` group, where a run before this one kept them",
                                  "the wheels of uv and of the `ci` group, from PyPI, where no run kept them"])
        self.assertEqual(all_steps[3]["with"]["path"], "base")
        wheels = before.index(UV_KEY_STEP)
        # the env: a step runs in is the workflow's, then the job's, then its own
        workflow = yamlio.load_file(PR)
        outer = {**(workflow.get("env") or {}), **(workflow["jobs"][JOB].get("env") or {})}
        for s in all_steps[1:wheels]:
            run = "\n".join(uncommented(s.get("run", "")))
            self.assertNotRegex(run, r"\./dev/stream|head/dev/stream|\buv |\bpip ", s.get("name"))
            self.assertEqual(foreign_python(run, {**outer, **(s.get("env") or {})}), [], s.get("name"))
        for s in all_steps[wheels:install]:
            with self.subTest(step=s.get("name")):
                self.assertNotIn("working-directory", s)
                env = "\n".join(str(value) for value in (s.get("env") or {}).values())
                self.assertNotRegex("\n".join(uncommented(s.get("run", ""))) + "\n" + env, r"\bhead/|\./dev/stream")
        saves = [all_steps[i].get("name") for i in saving(all_steps)]
        self.assertEqual(saves, [], "the steps of pr.yml's stream_tools job that save a cache entry")

    def test_python_before_the_install_starts_only_a_literal_file_of_the_base(self):
        """foreign_python, the rule the test above applies: the base's guard by its literal path, or by a variable
        written only on its own literal lines, passes, also inside $( ); each of these is named: a file of the change;
        a path after base/ that climbs out of it, or holds an expansion, a glob, a quote, a backslash, braces or a
        pattern substitution; a variable set to a head path, set twice, written by export, declare, read or +=, or set
        by the step's env; a PYTHON... variable in the run or the env; a run or an env that writes GITHUB_WORKSPACE; and
        each `python` that is not the start of a call (after a tab, quoted, in a variable, python3.13, python3<file)."""
        guard = '"$GITHUB_WORKSPACE/base/tools/publish/checkout_inputs.py"'
        for run in ('python3 %s --narrowing checkout-inputs/1' % guard,
                    'guard=%s\nif [ -e "$guard" ]; then python3 "$guard" --narrowing checkout-inputs/1; fi' % guard,
                    'guard=%s\nnarrow=$(python3 "$guard" --narrowing checkout-inputs/1)' % guard,
                    'python3 ${GITHUB_WORKSPACE}/base/tools/publish/checkout_inputs.py --narrowing checkout-inputs/1'):
            with self.subTest(run=run):
                self.assertEqual(foreign_python(run), [])
        head = '"$GITHUB_WORKSPACE/head/evil.py"'
        for program in ('dev/stream/bin/x', '"$GITHUB_WORKSPACE/base/../head/evil.py"',
                        '$GITHUB_WORKSPACE/base/tools/*.py', '$GITHUB_WORKSPACE/base/x?.py',
                        '$GITHUB_WORKSPACE/base/[x].py', "$GITHUB_WORKSPACE/base/.''./head/evil.py",
                        r'$GITHUB_WORKSPACE/base/\.\./head/evil.py', '$GITHUB_WORKSPACE/base/{.,}./head/evil.py',
                        '${GITHUB_WORKSPACE/base/x}/head/evil.py', '"${GITHUB_WORKSPACE/base/x}/head/evil.py"'):
            with self.subTest(program=program):
                self.assertEqual(foreign_python("python3 %s --narrowing checkout-inputs/1" % program), [program])
        for run, env, want in (
                ('relative=../head/evil.py\npython3 "$GITHUB_WORKSPACE/base/$relative"', {},
                 ['"$GITHUB_WORKSPACE/base/$relative"']),
                ('python3 "$GITHUB_WORKSPACE/base/$(cat which)"', {}, ['"$GITHUB_WORKSPACE/base/$(cat']),
                ('python3 "$GITHUB_WORKSPACE/base/`cat which`"', {}, ['"$GITHUB_WORKSPACE/base/`cat']),
                ('guard=head/evil.py\npython3 "$guard"', {}, ['"$guard"']),
                ('guard=%s\nguard=head/evil.py\npython3 "$guard"' % guard, {}, ['"$guard"']),
                ('guard=%s\nexport guard=%s\npython3 "$guard"' % (guard, head), {}, ['"$guard"']),
                ('guard=%s\ndeclare guard=%s\npython3 "$guard"' % (guard, head), {}, ['"$guard"']),
                ('guard=%s\nread -r guard <<< %s\npython3 "$guard"' % (guard, head), {}, ['"$guard"']),
                ('guard="$GITHUB_WORKSPACE/base/tools"\nguard+=/../../head/evil.py\npython3 "$guard"', {},
                 ['"$guard"']),
                ('if false; then\nguard=%s\nfi\npython3 "$guard"' % guard, {"guard": head}, ['"$guard"']),
                ('PYTHONPATH="$GITHUB_WORKSPACE/head" python3 %s' % guard, {}, ["PYTHONPATH in the run"]),
                ('python3 %s' % guard, {"PYTHONPATH": "head"}, ["PYTHONPATH in env"]),
                ('GITHUB_WORKSPACE="$GITHUB_WORKSPACE/head"\npython3 "$GITHUB_WORKSPACE/base/evil.py"', {},
                 ["GITHUB_WORKSPACE written"]),
                ('python3 %s' % guard, {"GITHUB_WORKSPACE": "/x/head"}, ["GITHUB_WORKSPACE written"])):
            with self.subTest(run=run, env=env):
                self.assertEqual(foreign_python(run, env), want)
        for run in ('python3\t%s' % head, '"python3" %s' % head, 'py=python3\n$py %s' % head,
                    'python3.13 %s' % head, 'python3<%s' % head):
            with self.subTest(run=run):
                self.assertEqual([f.split(":")[0] for f in foreign_python(run)], ["python, not a call"])

    def test_the_two_steps_name_one_pin(self):
        """The key step and the install step each carry the version and the hash; two pins that drifted apart
        would key an entry by one file and check the bytes against another."""
        key, install = step("shellcheck_key"), step("shellcheck")
        self.assertEqual(str(key["env"]["VERSION"]), str(install["env"]["VERSION"]))
        self.assertEqual(str(key["env"]["SHA256"]), str(install["env"]["SHA256"]))
        self.assertEqual("0.11.0", str(key["env"]["VERSION"]))
        self.assertRegex(str(key["env"]["SHA256"]), r"^[0-9a-f]{64}$")

    def test_the_download_retries_every_transient_error_within_a_bound(self):
        """The 504s of 2026-11-09 came back as 5xx and as reset connections; --retry alone covers only the first,
        and an unbounded retry is a step that hangs instead of a step that fails."""
        run = step("shellcheck")["run"]
        for flag in ("--retry-all-errors", "--retry-max-time", "--connect-timeout", "--fail"):
            with self.subTest(flag=flag):
                self.assertIn(flag, run)


@unittest.skipUnless(shutil.which("xz"), "no xz on PATH: tarball builds the stand-in tarball with tar --create --xz")
class Rehearsal(unittest.TestCase):
    """The steps' bash, run here.  Each case builds the cache directory the restore would have left, puts a
    stand-in curl in front of PATH, and reads the step's exit status, its $GITHUB_OUTPUT, its $GITHUB_PATH and
    whether curl was called at all.  A machine with no xz, such as a Legion pod, skips each case: tarball cannot
    build the stand-in there."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-shellcheck-")
        self.dir = self._tmp.name
        self.temp = os.path.join(self.dir, "runner-temp")
        self.store = os.path.join(self.temp, "shellcheck-cache")
        self.bin = os.path.join(self.temp, "tools-bin")
        self.path_dir = os.path.join(self.dir, "stand-ins")
        os.makedirs(self.temp)
        os.makedirs(self.path_dir)
        self.curl_log = os.path.join(self.dir, "curl-args")
        curl = os.path.join(self.path_dir, "curl")
        with open(curl, "w") as f:
            f.write(CURL)
        os.chmod(curl, 0o755)
        self.good = tarball(self.dir, "good.tar.xz")
        self.sha = sha256(self.good)
        self.addCleanup(self._tmp.cleanup)

    def run_step(self, step_id, restored="", serves=None, curl_exit=None, sha=None, version=VERSION):
        """One step of the job, with its `env:` rendered and the pin replaced by the stand-in's, run under bash."""
        s = step(step_id)
        sha = self.sha if sha is None else sha
        values = {"runner.temp": self.temp, "steps.shellcheck_key.outputs.key": self.key(version, sha),
                  "steps.shellcheck_restore.outputs.cache-hit": restored}
        env = {name: render(str(value), values) for name, value in s["env"].items()}
        # the pin the step carries, replaced by the stand-in's: the step reads both out of its environment
        env.update(VERSION=version, SHA256=sha)
        out, github_path = os.path.join(self.dir, "output"), os.path.join(self.dir, "github-path")
        for f in (out, github_path):
            open(f, "a").close()
        env.update(GITHUB_OUTPUT=out, GITHUB_PATH=github_path, CURL_LOG=self.curl_log,
                   CURL_SERVES=serves or os.devnull, PATH=self.path_dir + os.pathsep + os.environ["PATH"])
        if curl_exit is not None:
            env["CURL_EXIT"] = str(curl_exit)
        done = subprocess.run(["bash", "-c", s["run"]], capture_output=True, text=True,
                              env=child_environment(NO_HOME, **env), cwd=self.dir)
        with open(out) as f:
            outputs = dict(line.split("=", 1) for line in f.read().splitlines() if "=" in line)
        with open(github_path) as f:
            on_path = f.read().split()
        return done, outputs, on_path

    def key(self, version=VERSION, sha=None):
        return "shellcheck-%s-%s" % (version, self.sha if sha is None else sha)

    def place(self, source, version=VERSION):
        """What a restored cache entry leaves behind: the tarball under the store, at the name the step reads."""
        os.makedirs(self.store, exist_ok=True)
        shutil.copy(source, os.path.join(self.store, "shellcheck-v%s.linux.x86_64.tar.xz" % version))

    def curl_ran(self):
        return os.path.exists(self.curl_log)

    # ---- the key step -------------------------------------------------------------------------------------

    def test_the_key_names_the_version_and_the_hash(self):
        done, outputs, _ = self.run_step("shellcheck_key")
        self.assertEqual(0, done.returncode, done.stderr)
        self.assertEqual(self.key(), outputs["key"])

    def test_the_key_step_names_the_version_and_the_hash_as_given(self):
        """The key is the version and the hash the step carries, whatever their form."""
        for version, sha in ((VERSION, "not-a-hash"), ("v9.9.9", self.sha), (VERSION, self.sha.upper())):
            with self.subTest(version=version, sha=sha):
                done, outputs, _ = self.run_step("shellcheck_key", version=version, sha=sha)
                self.assertEqual(0, done.returncode, done.stderr)
                self.assertEqual(self.key(version, sha), outputs["key"])

    def test_the_real_pin_passes_that_guard(self):
        """The case it must not catch: the version and the hash the job actually carries."""
        env = step("shellcheck_key")["env"]
        done, outputs, _ = self.run_step("shellcheck_key", version=str(env["VERSION"]), sha=str(env["SHA256"]))
        self.assertEqual(0, done.returncode, done.stderr)
        self.assertEqual("shellcheck-%s-%s" % (env["VERSION"], env["SHA256"]), outputs["key"])

    # ---- the install step, over the three cases the cache has ---------------------------------------------

    def test_a_hit_whose_bytes_are_the_pinned_ones_downloads_nothing(self):
        self.place(self.good)
        done, outputs, on_path = self.run_step("shellcheck", restored="true")
        self.assertEqual(0, done.returncode, done.stderr + done.stdout)
        self.assertFalse(self.curl_ran(), "a cache hit downloaded the tarball anyway")
        # the step writes no output, and no step reads one: cache_in_main's save reads its own restore's cache-hit
        self.assertEqual({}, outputs)
        self.assertEqual([self.bin], on_path)
        self.assertTrue(os.access(os.path.join(self.bin, "shellcheck"), os.X_OK))
        self.assertIn("out of the cache entry " + self.key(), done.stdout)

    def test_a_hit_whose_bytes_are_not_the_pinned_ones_fails_naming_the_entry(self):
        """The case the hash exists to catch: an entry anyone with read access could have written, holding a
        tarball nobody pinned.  It fails, and it does not quietly download over it."""
        self.place(tarball(self.dir, "tampered.tar.xz", body="#!/bin/sh\nexit 0\n"))
        done, outputs, on_path = self.run_step("shellcheck", restored="true")
        self.assertEqual(1, done.returncode)
        self.assertIn("::error::the cache entry " + self.key(), done.stdout)
        self.assertIn("is not the pinned shellcheck", done.stdout)
        self.assertFalse(self.curl_ran(), "a bad cache entry was downloaded over instead of refused")
        self.assertNotIn("cache-hit", outputs)
        self.assertEqual([], on_path)
        self.assertFalse(os.path.exists(os.path.join(self.bin, "shellcheck")))

    def test_a_miss_downloads_hashes_and_leaves_the_tarball_for_the_save(self):
        done, outputs, on_path = self.run_step("shellcheck", serves=self.good)
        self.assertEqual(0, done.returncode, done.stderr + done.stdout)
        self.assertTrue(self.curl_ran(), "a miss downloaded nothing")
        with open(self.curl_log) as f:
            args = f.read().split("\n")
        self.assertIn("--retry-all-errors", args)
        self.assertIn("--retry-max-time", args)
        self.assertIn("https://github.com/koalaman/shellcheck/releases/download/v%s/"
                      "shellcheck-v%s.linux.x86_64.tar.xz" % (VERSION, VERSION), args)
        self.assertEqual({}, outputs)
        self.assertIn("shellcheck %s downloaded from github.com, sha256 checked\n" % VERSION, done.stdout)
        self.assertEqual([self.bin], on_path)
        self.assertTrue(os.access(os.path.join(self.bin, "shellcheck"), os.X_OK))
        # what cache_in_main's save keeps after its copy of this step, under the key its restore asked for
        self.assertTrue(os.path.exists(os.path.join(self.store, "shellcheck-v%s.linux.x86_64.tar.xz" % VERSION)))

    def test_a_download_whose_bytes_are_not_the_pinned_ones_fails_naming_the_download(self):
        """The same hash, the other side of it: a bad download is the release host, not the cache, and the two
        messages must not be confused for each other."""
        done, _, on_path = self.run_step("shellcheck", serves=tarball(self.dir, "other.tar.xz", body="#!/bin/sh\n"))
        self.assertEqual(1, done.returncode)
        self.assertIn("::error::the shellcheck %s tarball downloaded from github.com" % VERSION, done.stdout)
        self.assertNotIn("the cache entry", done.stdout)
        self.assertEqual([], on_path)

    def test_a_download_that_gives_up_fails_the_step(self):
        """curl's own exit, after its retries: the step fails and nothing is put on PATH."""
        done, _, on_path = self.run_step("shellcheck", curl_exit=22)
        self.assertNotEqual(0, done.returncode)
        self.assertEqual([], on_path)

    def test_a_restored_entry_that_holds_no_tarball_is_a_miss(self):
        """The restore said it had the entry and the file is not there: the step downloads, as on a miss."""
        done, outputs, _ = self.run_step("shellcheck", restored="true", serves=self.good)
        self.assertEqual(0, done.returncode, done.stderr + done.stdout)
        self.assertEqual({}, outputs)
        self.assertIn(f"shellcheck {VERSION} downloaded from github.com, sha256 checked\n", done.stdout)
        self.assertTrue(self.curl_ran())

    def test_a_restore_that_reported_nothing_is_a_miss(self):
        """No hit reported, no file, so the step downloads."""
        done, outputs, _ = self.run_step("shellcheck", restored="false", serves=self.good)
        self.assertEqual(0, done.returncode, done.stderr + done.stdout)
        self.assertEqual({}, outputs)
        self.assertIn("shellcheck %s downloaded from github.com, sha256 checked\n" % VERSION, done.stdout)
        self.assertTrue(self.curl_ran())


class PipWheels(unittest.TestCase):
    """The wheels of each `pip install` of a job whose result required reads, out of the Actions cache by the pattern
    of the shellcheck steps: tools/oft/README.md, "The wheels in the Actions cache", says why, and what each of the
    three steps does."""

    def wheel_steps(self, job_steps):
        """The indices of a job's restore and download of the wheels, which pr.yml's text alone gives; the job has no
        step that saves a cache entry."""
        restores = [i for i, _s in wheel_caches(job_steps, "restore")]
        downloads = [i for i, s in enumerate(job_steps) if commands(s.get("run", ""), "download")]
        saves = saving(job_steps)
        self.assertEqual((len(restores), len(downloads), len(saves)), (1, 1, 0), "one restore, one download, no save")
        return restores[0], downloads[0]

    @staticmethod
    def first_install(job_steps, download):
        """The index of a job's first install of the wheels but its download (the step at index download), each step
        read by script(): a stream job's install runs a script of dev/stream/ci/, so this skips where the tree has
        none, and a test asks for it after the assertions that read pr.yml's text alone."""
        return [i for i, s in enumerate(job_steps) if commands(script(s), "install") and i != download][0]

    def test_every_job_required_reads_that_installs_is_here(self):
        """So that a job whose install is left out is a decision someone wrote down (UNCACHED), not a gap."""
        self.assertEqual(sorted(installing()),
                         ["cluster_tests", "controls", "corpus_rows", "enroll_publish_tests", "keys", "lint",
                          "plan", "public_rows", "rekey", "stream_check",
                          "stream_outside_tests", "stream_tools", "stream_whole_tree_tests", "tests",
                          "whole_tree_lint"])

    def test_each_job_left_uncached_is_a_job_required_reads(self):
        """UNCACHED's exceptions do not outlive their jobs: each names a job of pr.yml that required needs."""
        jobs = yamlio.load_file(PR)["jobs"]
        for name in sorted(UNCACHED):
            with self.subTest(job=name):
                self.assertTrue(name in jobs, "pr.yml has no job %s: take it out of UNCACHED" % name)
                self.assertTrue(name in jobs["required"]["needs"],
                                "required does not need %s: take it out of UNCACHED" % name)

    def test_every_install_reads_the_restored_wheels_alone(self):
        """--no-index and --find-links that directory, with --require-hashes: a hit reaches no index, and a wheel whose
        bytes the requirements do not pin fails the install rather than being fetched again.  A job's steps are read
        in its own subtest, so that where script() skips a stream job's install, the other jobs are still read."""
        for name, job_steps in installing().items():
            with self.subTest(job=name):
                for s in job_steps:
                    for command in commands(script(s), "install"):
                        with self.subTest(command=command):
                            directory = TEMP_WHEELS_DIR if name in STREAM_JOBS else WHEELS_DIR
                            self.assertIn("--no-index --find-links %s --require-hashes" % directory, command)

    def test_each_job_restores_one_path_under_one_key_and_saves_nothing(self):
        """No restore-keys and no fail-on-cache-miss (the shellcheck restore's reasons), and the download on a miss
        alone.  No step of the job saves a cache entry: cache_in_main keeps each entry in main's scope (WheelsJob), and
        no job of a pull_request or merge_group run saves one (test_cache_mode.py)."""
        for name, job_steps in installing().items():
            with self.subTest(job=name):
                r, d = self.wheel_steps(job_steps)
                restore = job_steps[r]
                self.assertEqual(restore.get("id"), "pip_wheels")
                self.assertEqual(sorted(restore["with"]), ["key", "path"])
                self.assertEqual([k for k in ("if", "continue-on-error") if k in restore], [])
                self.assertEqual(job_steps[d]["if"], "steps.pip_wheels.outputs.cache-hit != 'true'")
                self.assertEqual(restore["uses"], "actions/cache/restore@5a3ec84eff668545956fd18022155c47e93e2684")

    def test_a_miss_downloads_wheels_alone_before_the_install(self):
        """Restore, download and install, with nothing between: the download takes wheels alone, whose code does not
        run as they are fetched, and the install reads them next."""
        for name, job_steps in installing().items():
            with self.subTest(job=name):
                r, d = self.wheel_steps(job_steps)
                self.assertEqual(d, r + 1)
                downloads = commands(job_steps[d]["run"], "download")
                self.assertTrue(downloads)
                for command in downloads:
                    directory = TEMP_WHEELS_DIR if name in STREAM_JOBS else WHEELS_DIR
                    self.assertIn("pip download --require-hashes --only-binary=:all: -d %s -r " % directory, command)
                # last, since script() skips a stream job's install where the tree has no dev/stream/
                self.assertEqual(self.first_install(job_steps, d), r + 2)

    def test_the_key_names_what_is_installed(self):
        """A key is the hash of the requirements whose wheels its entry holds, so a pin raised asks for an entry that
        does not exist yet: the requirements file each download and install of the job reads, or, for the stream jobs,
        uv's pin, which their key step writes, and the lock and pyproject.toml of the project whose `ci` group they
        export. The jobs of STREAM_JOBS (stream_check, stream_tools, stream_outside_tests,
        stream_whole_tree_tests and cluster_tests) write one pin, the workflow's one
        UV_REQUIREMENT value, so they share one entry: pr.yml writes `uv==` once, and each key step writes that value
        and no pin of its own."""
        workflow = yamlio.load_file(PR)
        self.assertRegex(workflow["env"]["UV_REQUIREMENT"], r"^uv==\d+\.\d+\.\d+ --hash=sha256:[0-9a-f]{64}$")
        with open(PR, encoding="utf-8") as f:
            self.assertEqual(f.read().count("uv=="), 1)
        for name, job_steps in installing().items():
            with self.subTest(job=name):
                r, d = self.wheel_steps(job_steps)
                key, key_step = job_steps[r]["with"]["key"], job_steps[r - 1]
                stream = UV_KEY_STEP == key_step.get("name")
                if stream:
                    self.assertEqual(key, "${{ steps.pip_wheels_key.outputs.key }}")
                    self.assertEqual(key_step["id"], "pip_wheels_key")
                    self.assertIn("\n%s\n" % UV_WRITE, key_step["run"])
                # what the download and the install read: after the key, since script() skips a stream job's install
                # where the tree has no dev/stream/
                install = script(job_steps[self.first_install(job_steps, d)])
                read = {re.search(r" -r (\S+)$", c).group(1)
                        for c in commands(job_steps[d]["run"], "download") + commands(install, "install")}
                if not stream:
                    [requirements] = read
                    self.assertRegex(requirements, r"^(head|base)/tools/oft/requirements\.txt$")
                    self.assertEqual(key, "pip-wheels-v1-py3.12-${{ hashFiles('%s') }}" % requirements)
                    continue
                self.assertEqual(read, {'"$RUNNER_TEMP/uv-requirement.txt"',
                                        '"$RUNNER_TEMP/stream-tools-requirements.txt"'})
                [project] = set(re.findall(r"uv export --project (\S+) ", job_steps[d]["run"] + install))
                self.assertEqual(key_step["env"], {"LOCK": "${{ hashFiles('%s/uv.lock', '%s/pyproject.toml') }}"
                                                           % (project, project)})


class PipWheelsRehearsal(unittest.TestCase):
    """The steps' bash, run here: each stream key step with its TEMP link, and the tools installs out of
    ~/.cache/pip-wheels with no link, with pip reading no index, over a wheel whose bytes are pinned, one whose bytes
    are not, and none."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-pip-wheels-")
        self.addCleanup(self._tmp.cleanup)
        self.dir = self._tmp.name
        self.home = os.path.join(self.dir, "home")
        self.temp = os.path.join(self.dir, "runner-temp")
        self.wheels = os.path.join(self.home, ".cache", "pip-wheels")
        os.makedirs(self.temp)

    def run_bash(self, run, **env):
        out = os.path.join(self.dir, "output")
        open(out, "w").close()
        done = subprocess.run(["bash", "-eo", "pipefail", "-c", run], capture_output=True, text=True, cwd=self.dir,
                              env=child_environment(self.home, RUNNER_TEMP=self.temp, GITHUB_OUTPUT=out, **env))
        with open(out) as f:
            return done, dict(line.split("=", 1) for line in f.read().splitlines() if "=" in line)

    def test_each_stream_key_takes_the_pin_and_the_lock_and_links_the_base_scripts_folder(self):
        """Every stream key writes the same key from uv's pin and the lock, an empty lock as an empty last part.
        Each reader's step makes ~/.cache/pip-wheels before it links $RUNNER_TEMP/pip-wheels there, so a miss leaves
        no dangling link.  An occupied link name fails the step and keeps what was there.  The writer makes no TEMP
        link."""
        uv = yamlio.load_file(PR)["env"]["UV_REQUIREMENT"]
        lock = "0123456789abcdef" * 4
        for job in sorted(STREAM_JOBS | {CACHE_JOB}):
            with self.subTest(job=job):
                self.home = os.path.join(self.dir, job + "-home")
                self.temp = os.path.join(self.dir, job + "-temp")
                self.wheels = os.path.join(self.home, ".cache", "pip-wheels")
                os.makedirs(self.temp)
                run = named(UV_KEY_STEP, steps(job))["run"]
                done, outputs = self.run_bash(run, LOCK=lock, UV_REQUIREMENT=uv)
                self.assertEqual(0, done.returncode, done.stdout + done.stderr)
                with open(os.path.join(self.temp, "uv-requirement.txt")) as f:
                    pin = f.read()
                self.assertRegex(pin, r"^uv==\d+\.\d+\.\d+ \\\n    --hash=sha256:[0-9a-f]{64}\n$")
                self.assertEqual(outputs["key"],
                                 "pip-wheels-v1-py3.12-uv-%s-%s" % (hashlib.sha256(pin.encode()).hexdigest(), lock))
                temp, self.temp = self.temp, os.path.join(self.dir, job + "-no-lock-temp")
                os.makedirs(self.temp)
                done, outputs = self.run_bash(run, LOCK="", UV_REQUIREMENT=uv)
                self.temp = temp
                self.assertEqual(0, done.returncode, done.stdout + done.stderr)
                self.assertEqual(outputs["key"], f"pip-wheels-v1-py3.12-uv-{hashlib.sha256(pin.encode()).hexdigest()}-")
                link = os.path.join(self.temp, "pip-wheels")
                if job == CACHE_JOB:
                    self.assertFalse(os.path.lexists(link))
                    continue
                self.assertTrue(os.path.islink(link))
                self.assertTrue(os.path.isdir(link), "a miss must not leave a dangling link")
                self.assertEqual(os.path.realpath(link), os.path.realpath(self.wheels))
                os.unlink(link)
                os.mkdir(link)
                marker = os.path.join(link, "unowned")
                with open(marker, "w") as f:
                    f.write("do not replace")
                done, _ = self.run_bash(run, LOCK=lock, UV_REQUIREMENT=uv)
                self.assertNotEqual(0, done.returncode)
                with open(marker) as f:
                    self.assertEqual(f.read(), "do not replace")

    def test_the_tools_installs_take_the_pinned_wheel_without_a_temp_link_and_refuse_any_other(self):
        """The plan job's install from base/ and the tests job's from head/ read ~/.cache/pip-wheels directly: the
        pinned wheel installs with no $RUNNER_TEMP/pip-wheels; other bytes under its name, or no wheel, fail."""
        if not pip_runs():
            self.skipTest("no pip beside this interpreter")
        bin_dir = os.path.join(self.dir, "bin")
        os.makedirs(bin_dir)
        with open(os.path.join(bin_dir, "python"), "w") as f:
            f.write('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
        os.chmod(os.path.join(bin_dir, "python"), 0o755)
        pinned = wheel(os.path.join(self.dir, "honest-1.0-py3-none-any.whl"), "honest")
        os.makedirs(self.wheels)
        for side in ("head", "base"):
            requirements = os.path.join(self.dir, side, "tools", "oft", "requirements.txt")
            os.makedirs(os.path.dirname(requirements))
            with open(requirements, "w") as f:
                f.write("honest==1.0 --hash=sha256:%s\n" % sha256(pinned))
        placed = os.path.join(self.wheels, os.path.basename(pinned))
        for job in ("plan", "tests"):
            job_steps = steps(job)
            download = job_steps.index(named(TOOLS_DOWNLOAD, job_steps))
            install = job_steps[PipWheels.first_install(job_steps, download)]
            for case, source, code, said in (("the pinned wheel", pinned, 0, ""),
                                             ("other bytes under its name", "other", 1, "DO NOT MATCH THE HASHES"),
                                             ("no wheel", None, 1, "No matching distribution found for honest==1.0")):
                with self.subTest(job=job, case=case):
                    site = os.path.join(self.dir, "site-%s-%d%s" % (job, code, case.replace(" ", "-")))
                    if source == "other":
                        wheel(placed, "honest", body="VALUE = 2\n")
                    elif source:
                        shutil.copy(source, placed)
                    elif os.path.exists(placed):
                        os.remove(placed)
                    done, _ = self.run_bash(install["run"], PATH=bin_dir + os.pathsep + os.environ["PATH"],
                                            PIP_TARGET=site, PIP_CONFIG_FILE=os.devnull, PIP_NO_CACHE_DIR="1")
                    self.assertEqual(code, min(done.returncode, 1), done.stdout + done.stderr)
                    self.assertIn(said, done.stdout + done.stderr)
                    installed = sorted(n for n in os.listdir(site)
                                       if not n.endswith(".dist-info") and n != "__pycache__") \
                        if os.path.isdir(site) else []
                    self.assertEqual(installed, ["honest.py"] if code == 0 else [], done.stdout + done.stderr)
                    self.assertFalse(os.path.lexists(os.path.join(self.temp, "pip-wheels")))


# pr.yml's job that saves the entries above and the shellcheck tarball's in main's scope (tools/oft/README.md,
# "cache_in_main", says why), and the wheels' download steps, by the names the jobs that restore those entries give
# theirs
CACHE_JOB = "cache_in_main"
TOOLS_DOWNLOAD = "the wheels tools/oft/requirements.txt pins, from PyPI, where no run kept them"
STREAM_DOWNLOAD = "the wheels of uv and of the `ci` group, from PyPI, where no run kept them"


def plain(text):
    """A key or a script without the checkout's folder: the plan job reads the base's files at base/, the other jobs
    the change's at head/, and cluster_tests the change's at the workspace's root, and hashFiles hashes the files' bytes,
    not their paths."""
    return re.sub(r"\b(?:head|base)/", "", text)


def step_runs(step, steps, files=True):
    """Whether a step's `if:` lets it run (one with none runs), over the outputs `steps` gives the steps before it,
    with hashFiles() giving a hash where `files` and '' (no such file) otherwise."""
    if "if" not in step:
        return True
    text = step["if"].strip()
    text = text if text.startswith("${{") else "${{ %s }}" % text
    return gh_truthy(gh_value(text, {"steps": steps}, {"hashFiles": lambda *paths: "ab" * 32 if files else ""}))


def writer_download(run):
    """A reader's download RUN as cache_in_main's download step runs it: WHEELS_DIR emptied first, so that the entry
    it saves holds this set's wheels alone, and the wheels written to WHEELS_DIR where a stream job writes them
    through its link to it, TEMP_WHEELS_DIR, which cache_in_main does not make."""
    prelude = "set -euo pipefail\n" if run.startswith("set -euo pipefail\n") else ""
    body = run[len(prelude):]
    return prelude + "rm -rf " + WHEELS_DIR + "\n" + body.replace(TEMP_WHEELS_DIR, WHEELS_DIR)


class WheelsJob(unittest.TestCase):
    """pr.yml's cache_in_main job saves in main's scope, where a merge queue group reads them, each entry the jobs above
    restore and stream_tools' shellcheck tarball, on each push to main after lint passed or the plan was skipped
    (tools/oft/README.md, "cache_in_main", says why): under the keys and the paths of those jobs' restores, with their
    downloads, on a miss alone, and as no verdict.  Each wheel set has one entry at ~/.cache/pip-wheels, saved on a
    miss of its own restore, whatever the other set's restore found.  It sets cache-mode write, and the workflow's top
    sets read.  It starts on no pull request and
    in no merge queue group, whatever the plan answers: in a group cluster_tests runs the case, and required
    judges it.  This class holds that rule, with the rest of when the job starts."""

    def setUp(self):
        self.jobs = helpers.with_scripts(yamlio.load_file(PR))["jobs"]
        self.job = self.jobs[CACHE_JOB]
        self.steps = self.job["steps"]

    def named(self, name, job_steps=None):
        return named(name, self.steps if job_steps is None else job_steps)

    def cache(self, kind, job_steps=None):
        return [s for _i, s in wheel_caches(self.steps if job_steps is None else job_steps, kind)]

    def runs(self, event, ref="refs/heads/main", commits=(), plan="success", lint="success", answers=None,
             cancelled=False):
        """Whether GitHub starts the job on this event and ref, whose commits each add, modify and remove the files
        given, after a plan and a lint job of these results, the plan giving the outputs `answers` (none by
        default)."""
        listed = [dict(zip(("added", "modified", "removed"), commit)) for commit in commits]
        needs = {"plan": {"result": plan, "outputs": dict(answers or {}) if plan == "success" else {}},
                 "lint": {"result": lint, "outputs": {}}}
        return evaluate(self.job["if"], needs, cancelled,
                        {"event_name": event, "ref": ref, "event": {"commits": listed}})

    def test_it_asks_for_the_keys_and_the_path_the_jobs_that_restore_ask_for(self):
        """Each set's restore and save use the readers' path and key, so the entry it saves is the one they restore.
        The stream key is the seven stream jobs' key, each made from the same files under its own checkout
        (PipWheelsRehearsal runs every key step and compares the keys)."""
        mine = self.cache("restore")
        self.assertEqual(len(mine), 2)
        self.assertEqual([s["with"]["path"] for s in mine + self.cache("save")], [PIP_WHEELS] * 4)
        installed = installing(self.jobs)
        theirs = {plain(self.cache("restore", job_steps)[0]["with"]["key"]) for job_steps in installed.values()}
        self.assertEqual(len(theirs), 2, theirs)
        self.assertEqual({plain(s["with"]["key"]) for s in mine}, theirs)
        stream_key = plain(mine[1]["with"]["key"])
        stream = {name for name, job_steps in installed.items()
                  if plain(self.cache("restore", job_steps)[0]["with"]["key"]) == stream_key}
        self.assertEqual(stream, STREAM_JOBS)
        self.assertIn("plan", set(installed) - stream)
        for name in sorted(stream):
            with self.subTest(job=name):
                self.assertEqual(plain(named(UV_KEY_STEP, installed[name])["env"]["LOCK"]),
                                 plain(self.named(UV_KEY_STEP)["env"]["LOCK"]))

    def test_it_keeps_the_shellcheck_tarball_under_stream_tools_key_and_path_with_that_job_s_download(self):
        """stream_tools' key step but its comments; a lookup-only restore under that job's key and path; that job's
        step after its restore, which downloads and hashes the tarball, by the same id, env and text, which here runs
        on a miss alone; and right after it a save under that job's key and path."""
        key = step("shellcheck_key", CACHE_JOB)
        self.assertEqual((key["env"], uncommented(key["run"])),
                         (step("shellcheck_key")["env"], uncommented(step("shellcheck_key")["run"])))
        restore = step("shellcheck_restore", CACHE_JOB)
        self.assertEqual(restore["uses"], cache_step("restore")["uses"])
        self.assertEqual(restore["with"], dict(cache_step("restore")["with"], **{"lookup-only": True}))
        download = step("shellcheck", CACHE_JOB)
        self.assertEqual((download["env"], download["run"]), (step("shellcheck")["env"], step("shellcheck")["run"]))
        save, theirs = cache_step("save", CACHE_JOB), cache_step("restore")
        self.assertEqual(save["uses"], theirs["uses"].replace("actions/cache/restore@", "actions/cache/save@"))
        self.assertEqual(save["with"], {"path": theirs["with"]["path"], "key": theirs["with"]["key"]})
        self.assertEqual([self.steps.index(s) for s in (key, restore, download, save)],
                         list(range(self.steps.index(key), self.steps.index(key) + 4)))

    def test_on_a_miss_it_downloads_as_those_jobs_do(self):
        """Each download is the text the jobs that restore that entry run on a miss, as this job runs it
        (writer_download), and each of those jobs is compared: the stream's download with that of each job of
        STREAM_JOBS, and the tools' with every other job that installs, plan's among them."""
        installed = installing(self.jobs)
        tools_key, stream_key = (plain(s["with"]["key"]) for s in self.cache("restore"))
        restoring = {key: {name for name, job_steps in installed.items()
                           if plain(self.cache("restore", job_steps)[0]["with"]["key"]) == key}
                     for key in (tools_key, stream_key)}
        compared = {TOOLS_DOWNLOAD: set(), STREAM_DOWNLOAD: set()}
        for name, job_steps in installed.items():
            for download in compared:
                if any(s.get("name") == download for s in job_steps):
                    compared[download].add(name)
                    with self.subTest(job=name, step=download):
                        self.assertEqual(plain(self.named(download)["run"]),
                                         plain(writer_download(self.named(download, job_steps)["run"])))
        self.assertEqual(compared, {TOOLS_DOWNLOAD: restoring[tools_key], STREAM_DOWNLOAD: restoring[stream_key]})

    def check_writer_hits(self, job_steps):
        """Run the wheel steps with each set independently hit or missed, and inspect each saved entry."""
        restores = self.cache("restore")
        first = self.steps.index(restores[0])
        install = self.named("pytest, pinned and hashed, as the stream_tools job installs it")
        last = self.steps.index(install)
        for tools_hit, stream_hit in itertools.product(("true", "", "false"), repeat=2):
            with tempfile.TemporaryDirectory(prefix="oft-writer-wheels-") as root:
                home, temp, bin_dir = (os.path.join(root, n) for n in ("home", "temp", "bin"))
                canonical = os.path.join(home, ".cache", "pip-wheels")
                for path in (canonical, temp, bin_dir):
                    os.makedirs(path)
                open(os.path.join(canonical, "stale.whl"), "w").close()
                fixtures = {}
                for name in ("honest", "uv", "pytest"):
                    path = wheel(os.path.join(root, name + "-1.0-py3-none-any.whl"), name)
                    fixtures[name] = (path, sha256(path))
                requirements = os.path.join(root, "head", "tools", "oft", "requirements.txt")
                os.makedirs(os.path.dirname(requirements))
                with open(requirements, "w") as f:
                    f.write("honest==1.0 --hash=sha256:%s\n" % fixtures["honest"][1])
                export = os.path.join(root, "export")
                with open(export, "w") as f:
                    f.write("pytest==1.0 --hash=sha256:%s\n" % fixtures["pytest"][1])
                calls = os.path.join(root, "calls")
                with open(os.path.join(bin_dir, "python"), "w") as f:
                    f.write("#!%s\n" % sys.executable + textwrap.dedent('''\
                        import glob, hashlib, os, re, shutil, sys
                        args = sys.argv[1:]
                        if args == ["-m", "pytest", "--version"]:
                            print("pytest 1.0")
                            raise SystemExit(0)
                        assert args[:2] == ["-m", "pip"], args
                        assert "--require-hashes" in args and "--only-binary=:all:" in args, args
                        req = args[args.index("-r") + 1]
                        if args[2] == "download":
                            dest = args[args.index("-d") + 1]
                            os.makedirs(dest, exist_ok=True)
                        else:
                            assert args[2] == "install" and "--no-index" in args, args
                            dest = args[args.index("--find-links") + 1]
                            assert dest == os.path.join(os.environ["HOME"], ".cache", "pip-wheels"), dest
                        with open(req) as inp:
                            text = inp.read().replace("\\\\\\n", " ")
                        pins = re.findall(r"(\\w+)==1\\.0\\s+--hash=sha256:([0-9a-f]{64})", text)
                        assert pins, text
                        for name, digest in pins:
                            source = glob.glob(os.path.join(os.environ["FIXTURES"], name + "-*.whl"))[0]
                            assert hashlib.sha256(open(source, "rb").read()).hexdigest() == digest
                            if args[2] == "download":
                                shutil.copy(source, dest)
                                with open(os.environ["CALLS"], "a") as out:
                                    out.write(name + "\\n")
                            else:
                                placed = os.path.join(dest, os.path.basename(source))
                                assert hashlib.sha256(open(placed, "rb").read()).hexdigest() == digest
                        '''))
                with open(os.path.join(bin_dir, "uv"), "w") as f:
                    f.write('#!/bin/bash\n[ "$1" = export ] && [[ " $* " = *" --locked "* ]] || exit 2\n'
                            'while [ "$1" != --output-file ]; do shift; done\ncp "$EXPORT" "$2"\n')
                for program in ("python", "uv"):
                    os.chmod(os.path.join(bin_dir, program), 0o755)
                output = os.path.join(temp, "output")
                env = child_environment(home, RUNNER_TEMP=temp, GITHUB_OUTPUT=output, FIXTURES=root, EXPORT=export,
                                        CALLS=calls, PATH=bin_dir + os.pathsep + os.environ["PATH"],
                                        UV_REQUIREMENT="uv==1.0 --hash=sha256:" + fixtures["uv"][1])
                lock = "ab" * 32
                scope = {"steps": {}, "runner": {"temp": temp}}
                functions = {"hashFiles": lambda *paths: lock}
                saved = {}
                for s in job_steps[first:last + 1]:
                    # Archive caches have their own checks; this window rehearses wheel downloads and saves.
                    if any(tool in s.get("id", "") or tool in s.get("name", "") for tool in ("shellcheck", "jj")):
                        continue
                    if not step_runs(s, scope["steps"]):
                        continue
                    uses = s.get("uses", "")
                    if uses.startswith("actions/cache/"):
                        given = s["with"]
                        path = gh_value(given["path"], scope, functions)
                        path = os.path.join(home, path[2:]) if path.startswith("~/") else path
                        self.assertEqual(path, canonical)
                        key = gh_value(given["key"], scope, functions)
                        if "/restore@" in uses:
                            stream = key.startswith("pip-wheels-v1-py3.12-uv-")
                            hit = stream_hit if stream else tools_hit
                            scope["steps"][s["id"]] = {"outputs": {"cache-hit": hit, "cache-primary-key": key}}
                            if hit == "true" and not given.get("lookup-only"):
                                os.makedirs(path, exist_ok=True)
                                for name in ("uv", "pytest") if stream else ("honest",):
                                    shutil.copy(fixtures[name][0], path)
                        else:
                            saved[key] = sorted(os.listdir(path))
                    elif "run" in s:
                        open(output, "w").close()
                        own = {k: gh_value(v, scope, functions) for k, v in s.get("env", {}).items()}
                        done = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", s["run"]],
                                              cwd=root, env=dict(env, **own), capture_output=True, text=True, timeout=10)
                        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
                        if s.get("id"):
                            with open(output) as f:
                                scope["steps"][s["id"]] = {"outputs": dict(line.rstrip().split("=", 1)
                                                                         for line in f if "=" in line)}
                tools_key, stream_key = [scope["steps"][s["id"]]["outputs"]["cache-primary-key"] for s in restores]
                self.assertNotEqual(tools_key, stream_key)
                expected, downloaded = {}, []
                for key, hit, names in ((tools_key, tools_hit, ("honest",)),
                                        (stream_key, stream_hit, ("uv", "pytest"))):
                    if hit != "true":
                        expected[key] = sorted(os.path.basename(fixtures[name][0]) for name in names)
                        downloaded.extend(names)
                self.assertEqual(saved, expected, (tools_hit, stream_hit))
                with open(calls) if os.path.isfile(calls) else open(os.devnull) as f:
                    self.assertEqual(f.read().splitlines(), downloaded, (tools_hit, stream_hit))
                self.assertFalse(os.path.lexists(os.path.join(temp, "pip-wheels")))

    def test_the_downloads_and_saves_obey_each_sets_own_miss_and_isolate_the_wheels(self):
        """Over each set's hit and miss: a set downloads and saves on its own miss alone, each saved entry holds its
        own wheels and no stale file or other set's wheel, and the case's pytest installs out of ~/.cache/pip-wheels.
        Controls fail the rehearsal: a download that reads the other set's restore, a download that does not empty the
        folder first, and a case install that reads the TEMP folder, which cache_in_main no longer makes."""
        self.check_writer_hits(self.steps)
        for name, own, other in ((TOOLS_DOWNLOAD, "tools_wheels", "stream_wheels"),
                                  (STREAM_DOWNLOAD, "stream_wheels", "tools_wheels")):
            target = self.named(name)
            mutations = (dict(target, **{"if": target["if"].replace(own, other)}),
                         dict(target, run=target["run"].replace("rm -rf " + PIP_WHEELS, ":")))
            for mutation in mutations:
                with self.subTest(step=name, mutation=mutation):
                    changed = [mutation if s is target else s for s in self.steps]
                    with self.assertRaises(AssertionError):
                        self.check_writer_hits(changed)
        target = self.named("pytest, pinned and hashed, as the stream_tools job installs it")
        mutation = dict(target, run=target["run"].replace(PIP_WHEELS, TEMP_WHEELS_DIR))
        with self.assertRaises(AssertionError):
            self.check_writer_hits([mutation if s is target else s for s in self.steps])

    def test_it_saves_an_entry_only_where_main_s_scope_has_none(self):
        """Each save and download uses its own miss, never the other set's result; a miss is '' or 'false'.  The
        steps from the tools' lookup to the tarball's save run in this order.  No step's if: reads the event: the
        job's if: holds it to a push to main."""
        self.assertEqual([s.get("name") for s in self.steps if "github." in str(s.get("if", ""))], [])
        restores, saves = self.cache("restore"), self.cache("save")
        lookup = step("shellcheck_restore", CACHE_JOB)
        self.assertEqual([s["with"].get("lookup-only") for s in restores + [lookup]], [True, None, True])
        self.assertEqual([s["with"]["key"] for s in saves],
                         ["${{ steps.%s.outputs.cache-primary-key }}" % s["id"] for s in restores])
        tarball_save = cache_step("save", CACHE_JOB)
        at, end = self.steps.index(restores[0]), self.steps.index(tarball_save)
        self.assertEqual([restores[0], self.named(TOOLS_DOWNLOAD), saves[0], self.named(UV_KEY_STEP), restores[1],
                          self.named(STREAM_DOWNLOAD), saves[1], step("shellcheck_key", CACHE_JOB), lookup,
                          step("shellcheck", CACHE_JOB), tarball_save], self.steps[at:end + 1])
        for tools_hit, stream_hit, tarball_hit in itertools.product(("true", "", "false"), repeat=3):
            outputs = {"pip_wheels_key": {"outputs": {"key": "k"}},
                       "shellcheck_key": {"outputs": {"key": "s"}},
                       restores[0]["id"]: {"outputs": {"cache-hit": tools_hit}},
                       restores[1]["id"]: {"outputs": {"cache-hit": stream_hit}},
                       lookup["id"]: {"outputs": {"cache-hit": tarball_hit}}}
            for s, runs in ((self.named(TOOLS_DOWNLOAD), tools_hit != "true"), (saves[0], tools_hit != "true"),
                            (self.named(STREAM_DOWNLOAD), stream_hit != "true"), (saves[1], stream_hit != "true"),
                            (step("shellcheck", CACHE_JOB), tarball_hit != "true"),
                            (cache_step("save", CACHE_JOB), tarball_hit != "true")):
                with self.subTest(step=s.get("name"), tools_hit=tools_hit, stream_hit=stream_hit,
                                  tarball_hit=tarball_hit):
                    self.assertIs(step_runs(s, outputs), runs)

    def test_a_tree_without_the_stream_s_lock_saves_no_stream_or_tarball_entry_and_runs_no_case(self):
        """The public tree has no stream lock: only the tools entry is looked up, downloaded and saved."""
        key_step = self.named(UV_KEY_STEP)
        self.assertIs(step_runs(key_step, {}, files=False), False)
        self.assertIs(step_runs(key_step, {}), True)
        for s in self.steps[self.steps.index(key_step) + 1:]:
            for hit in ("true", "", "false"):
                with self.subTest(step=s.get("name"), hit=hit):
                    self.assertIs(step_runs(s, {"pip_wheels_key": {"outputs": {}}, "shellcheck_key": {"outputs": {}},
                                                "stream_wheels": {"outputs": {"cache-hit": hit}},
                                                "shellcheck_restore": {"outputs": {"cache-hit": hit}}},
                                            files=False), False)
        for s in self.steps[:self.steps.index(key_step)]:
            self.assertIs(step_runs(s, {"tools_wheels": {"outputs": {}}}, files=False), True)

    def test_it_starts_on_each_push_to_main_after_lint_or_a_skipped_plan(self):
        """It saves on each push to main that reaches it, so that an entry GitHub evicted is saved again, and it runs
        the case on each such push.  The job starts on a push to refs/heads/main, whatever its commits list (no commit,
        a commit of no file, a commit of files no key is made of, a commit of a file a key is made of), once lint has
        passed, or where the plan was skipped (queue_run found that the merge queue checked the push, and lint was
        skipped with it): the case is the change's own code (Dispatch issue OSSV-737, R3).  It does not start after a
        plan that failed, nor after lint failed or was cancelled, nor once the run is cancelled, nor on a push to
        another ref.  On a pull request and in a merge queue group it never starts, whatever the plan answers (its
        `if:` reads no output of the plan, and each output true does not start it): required judges the case wherever
        it runs for one, in a merge queue group's cluster_tests.  Its `if:` reads no github.event.commits.  This test
        holds that rule whole."""
        self.assertNotIn("needs.plan.outputs", self.job["if"])
        self.assertNotIn("event.commits", self.job["if"])
        for commits in ((), (([], [], []),), ((["README.md"], ["CHANGELOG.md"], ["docs/old.md"]),),
                        (([], ["tools/oft/requirements.txt"], []),)):
            with self.subTest(commits=commits):
                for plan, lint, starts in (("success", "success", True), ("skipped", "skipped", True),
                                           ("failure", "skipped", False), ("success", "failure", False),
                                           ("success", "cancelled", False)):
                    self.assertIs(self.runs("push", commits=commits, plan=plan, lint=lint), starts, (plan, lint))
                self.assertFalse(self.runs("push", commits=commits, cancelled=True))
                for ref in ("refs/heads/x", "refs/heads/main-x", QUEUE_REF, "refs/tags/v1"):
                    self.assertFalse(self.runs("push", ref, commits=commits), ref)
        answers = dict.fromkeys(self.jobs["plan"]["outputs"], "true")
        for event, ref in (("pull_request", "refs/pull/1/merge"), ("pull_request", "refs/heads/main"),
                           ("merge_group", QUEUE_REF), ("merge_group", "refs/heads/main")):
            for given in (None, answers):
                with self.subTest(event=event, ref=ref, answers=given is not None):
                    self.assertFalse(self.runs(event, ref, answers=given))

    def test_it_waits_for_plan_and_lint_and_no_verdict_waits_for_it(self):
        """It needs the plan and lint jobs, on a push for lint's result, or the plan's skip where queue_run found that
        the merge queue checked the push (above); required does not wait for it, so its result is no verdict.  It
        sets cache-mode write, so that its saves are not refused under the workflow's read (test_cache_mode.py holds
        its `if:` to a push to main).  Its token reads the tree and nothing more (the cache saves with the runner's
        own token). Its hosted leg uses a runner that a reader of these entries also uses (tools/oft/README.md,
        "cache_in_main", Which runners). test_cache_mode.py checks the complete runner matrix."""
        self.assertEqual(self.job["needs"], ["plan", "lint"])
        self.assertNotIn(CACHE_JOB, self.jobs["required"]["needs"])
        self.assertEqual(self.job["cache-mode"], "write")
        self.assertEqual(self.job["permissions"], {"contents": "read"})
        hosted, = cache_runner_legs(self.job, {"repository_id": PUBLIC_ID})
        self.assertIn(hosted, {self.jobs[name]["runs-on"] for name in installing(self.jobs)})

    def test_its_checkout_is_the_files_the_case_reads_and_they_import_the_case_s_module(self):
        """The job's sparse checkout is helpers.IMAGE_WHEELS_READS, no more and no less, where a line that ends in /
        stands for the files of that directory, as git's sparse patterns read it: pr.yml names the programs by their
        directory, since the release's name scan reads some of their names as machine names (helpers.py). A tree that
        holds those files alone imports dev/stream/bin/test_ossv_n6.py, as pytest's collection of the case does first:
        a file the module reads when it is imported and the checkout lacks fails the case at collection on every push to
        main (the build cluster's job script, which RUNS reads, did so in push run 47468723323; Dispatch issue
        OSSV-1029, R8).  A released tree cuts dev/stream/, so there the import is skipped."""
        [checkout] = [s for s in self.steps if str(s.get("uses", "")).startswith("actions/checkout@")]
        lines = set(checkout["with"]["sparse-checkout"].split())
        reads = {"/" + p for p in helpers.IMAGE_WHEELS_READS}
        dirs = {line for line in lines if line.endswith("/")}
        held = {read for read in reads if read in lines or any(read.startswith(d) for d in dirs)}
        used = {line for line in lines if line in reads or any(read.startswith(line) for read in reads if line in dirs)}
        self.assertEqual((held, used), (reads, lines))
        if not os.path.isdir(os.path.join(REPO, "dev", "stream")):
            self.skipTest("no dev/stream/ in this tree: a released tree cuts dev/stream/")
        with tempfile.TemporaryDirectory() as tree:
            for rel in helpers.IMAGE_WHEELS_READS:
                os.makedirs(os.path.dirname(os.path.join(tree, rel)), exist_ok=True)
                shutil.copy2(os.path.join(REPO, rel), os.path.join(tree, rel))
            module = os.path.join(tree, "dev", "stream", "bin", "test_ossv_n6.py")
            p = subprocess.run([sys.executable, "-I", "-B", "-c", "import runpy, sys; runpy.run_path(sys.argv[1])",
                                module], capture_output=True, text=True, cwd=os.path.dirname(module),
                               env=child_environment(NO_HOME), timeout=120)
            self.assertEqual(p.returncode, 0, p.stderr[-2000:])


class JjTarball(unittest.TestCase):
    """The workflow installer never extracts or runs an unpinned download or cache entry."""

    def test_cache_and_download_bytes_are_checked_before_use(self):
        install = named("jj for real checkout tests, hashed whichever way it came", steps())
        with tempfile.TemporaryDirectory(prefix="oft-jj-") as directory:
            release = os.path.join(directory, "release.tar.gz")
            marker = os.path.join(directory, "ran")
            payload = ("#!/bin/sh\nprintf 'jj test\\n'\ntouch '%s'\n" % marker).encode()
            with tarfile.open(release, "w:gz") as archive:
                member = tarfile.TarInfo("./jj")
                member.mode, member.size = 0o755, len(payload)
                archive.addfile(member, io.BytesIO(payload))
            digest = sha256(release)
            run = re.sub(r"(?m)^SHA256=[0-9a-f]{64}$", "SHA256=" + digest, install["run"])
            fakes = os.path.join(directory, "bin")
            os.mkdir(fakes)
            curl_log = os.path.join(directory, "curl")
            with open(os.path.join(fakes, "curl"), "w") as output:
                output.write(CURL)
            os.chmod(os.path.join(fakes, "curl"), 0o755)
            for case, cached, restored, served, want, fetched in (
                    ("hit", "good", "true", release, 0, False),
                    ("miss", None, "", release, 0, True),
                    ("bad cache", "bad", "true", release, 1, False),
                    ("incomplete cache", None, "true", release, 0, True),
                    ("bad download", None, "", os.devnull, 1, True)):
                with self.subTest(case=case):
                    temp = tempfile.mkdtemp(dir=directory)
                    store = os.path.join(temp, "jj-cache")
                    if cached:
                        os.mkdir(store)
                        target = os.path.join(store, "jj-v0.46.0-x86_64-unknown-linux-musl.tar.gz")
                        shutil.copy(release if cached == "good" else os.devnull, target)
                    for path in (marker, curl_log):
                        if os.path.exists(path):
                            os.unlink(path)
                    github_path = os.path.join(temp, "path")
                    env = child_environment(NO_HOME, RUNNER_TEMP=temp, RESTORED=restored,
                                            GITHUB_PATH=github_path, CURL_LOG=curl_log, CURL_SERVES=served,
                                            PATH=fakes + os.pathsep + os.environ["PATH"])
                    done = subprocess.run(["bash", "-c", run], capture_output=True, text=True, env=env)
                    self.assertEqual(done.returncode, want, done.stdout + done.stderr)
                    self.assertEqual(os.path.exists(curl_log), fetched)
                    self.assertEqual(os.path.exists(marker), want == 0)
                    self.assertEqual(os.path.exists(os.path.join(temp, "jj-bin", "jj")), want == 0)
                    if want == 0:
                        with open(github_path) as output:
                            self.assertEqual(output.read(), os.path.join(temp, "jj-bin") + "\n")


if __name__ == "__main__":
    unittest.main()
