"""The scripts of pr.yml's steps under .github/scripts/pr/ (Dispatch issue OSSV-841).  GitHub starts no run of a
workflow file over 500 KB, so the long run texts of some steps live in files there, and each such step's whole `run:`
is one call, helpers.SCRIPT_CALL, which runs the file as `shell: bash` runs a step's text: `bash --noprofile --norc
-eo pipefail`.  The call runs the base's copy, from the base's checkout in base/, as the workflow's local actions are:
a GitHub App can change .github/scripts/ with the Contents permission alone, and pr.yml only with the Workflows
permission as well, so a pull request's own copy of a script would decide its own verdict (pr.yml's header).  This
holds each call to that, each job to putting the base's scripts in base/ before the step, and the rest of the shape
that keeps a script the step's text (no ${{ }} in it, which GitHub would not fill in; no other shell).  The one other
call is lint_records' RENDER_STEP, helpers.RENDER_CALL: it runs the base's copy of lint-render.sh where that copy
holds the pins of the compile of review.md, and the head's copy only where it does not (OSSV-612's R37; ReviewLock)."""
import contextlib
import fnmatch
import hashlib
import importlib.util
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from oft import yamlio
from oft.tests import helpers
from oft.tests.helpers import NO_PR_YML, REPO
from oft.tests.test_workflow_verdicts import HEAD_CODE, RUNS_HEAD, plan_job_outputs, required_plan_env

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/buck2/python/workflow_yaml.py",
    "/dev/licence/made_from.py",
    "public_before_hold_rows.py",
)
TEST_FOLDERS = (
    "/.github/scripts/pr",
    "/.github/workflows",
)
TEST_SCANS = {"/tools/oft": {"except": {"/tools/oft/tests": "tests, which no case here reads"}}}
TEST_EXISTS = (
    "/dev/licence",
)
TEST_NAMED = (
    "/.gitattributes",
    "/.github",
    "/.github/actions",
    "/.github/actions/plan-drafts/action.yml",
    "/.github/aw/actions-lock.json",
    "/.github/scripts",
    "/.gitignore",
    "/dev",
    "/oft",
    "/release.yaml",
    "/tests",
    "/tools",
    ".",
    "__init__.py",
    "data",
)
NO_ACTION_SKIP_REASONS = (
    "git or sha256sum is not installed",
    "no .github/scripts/pr/plan-elsewhere.sh beside tools/oft",
)
CUT_SKIP_REASONS = (
    "no .github/workflows/pr.yml beside tools/oft",
    "no tools/publish/ beside tools/oft: a release's tree, whose cut removes dev/stream/tests/test_repo_checks.py",
    "no tools/publish/ beside tools/oft: a release's tree, whose cut removes tools/enroll/tests/test_ci.py",
    "no tools/publish/ beside tools/oft: a release's tree, whose cut removes tools/publish/tests/test_workflows.py",
)

WORKFLOWS = os.path.join(REPO, ".github", "workflows")
SCRIPTS = os.path.join(REPO, ".github", "scripts", "pr")
# the commit the plan job judges the change against, which a job other than plan checks out as the base
PLAN_BASE = "${{ needs.plan.outputs.base }}"
# the commit the plan job judges the change against, which a job other than plan checks out as the base
PLAN_BASE = "${{ needs.plan.outputs.base }}"
# A script of .github/scripts/pr/, which a step's run names only in the one call: a base checkout names the directory
# in its sparse patterns, and that is no call
SCRIPT_FILE = re.compile(r"\.github/scripts/pr/[a-z0-9-]+\.sh")
# the name of lint_records' step that checks the generated files, whose script is .github/scripts/pr/lint-render.sh
RENDER_STEP = "generated files equal their rendering"
# the shared generator of the made-from records, which the made_from job's records step runs from the base
GENERATOR = os.path.join(REPO, "dev", "licence", "made_from.py")


def takes(cone, patterns, path):
    """Whether a sparse checkout of these patterns holds the file at path: no patterns at all, a cone that names a
    directory above the file, or non-cone patterns whose last one that matches the file takes it, in the shapes the
    workflows write them: each anchored at the top, `*` within one name, and a trailing / for a directory (`/*` takes
    every top-level entry, `!/*/` leaves out every top-level directory).  A pattern with no `/` (the plan job's
    `dune`, which git matches at any depth) is read as a top-level name, so it is sound only for a path that holds no
    such name, as the scripts' and the tools' paths are."""
    if not patterns:
        return True
    parts = path.split("/")
    if cone:
        return any(p.strip("/") in ["/".join(parts[:i]) for i in range(1, len(parts))] for p in patterns)
    taken = False
    for pattern in patterns:
        names = pattern.lstrip("!").strip("/").split("/")
        # a directory above the file, or the file itself when the pattern does not name a directory
        depth = len(names)
        if depth < len(parts) or (depth == len(parts) and not pattern.endswith("/")):
            if all(fnmatch.fnmatchcase(name, want) for name, want in zip(parts, names)):
                taken = not pattern.startswith("!")
    return taken


def base_sets(run):
    """The words after `set` of each `git -C base sparse-checkout set` of the shell text RUN, with the lines of the
    here-document it reads them from (helpers.sparse_set_words), split as the shell splits the command: a line that
    ends in a backslash goes on in the next."""
    return helpers.sparse_set_words(run.replace("\\\n", " "), "git -C base sparse-checkout set")


def runs_only_where_its_script_is(step, script):
    """Whether the step's `if:` requires that base/ holds the script its call runs: the condition ends in
    `&& hashFiles('base/<script>') != ''`, and no `||` outside parentheses comes before that.  GitHub reads the path
    under GITHUB_WORKSPACE, where base/ is, and skips the step when no such file is there."""
    condition = " ".join(str(step.get("if") or "").split())
    if condition.startswith("${{ ") and condition.endswith(" }}"):
        condition = condition[len("${{ "):-len(" }}")]
    guard = " && hashFiles('base/%s') != ''" % script
    if not condition.endswith(guard):
        return False
    rest = condition[:-len(guard)]
    while re.search(r"\([^()]*\)", rest):
        rest = re.sub(r"\([^()]*\)", "_", rest)
    return "||" not in rest


def skipped_here(step, script):
    """Whether this tree has no such script and the step runs only where base/ holds it
    (runs_only_where_its_script_is): GitHub skips the step in a checkout of this tree, so the step is no call here."""
    return runs_only_where_its_script_is(step, script) and helpers.step_script(REPO, script) is None


def pr_yml(test):
    """pr.yml as it is written; the test skips in a tree without it."""
    path = os.path.join(WORKFLOWS, "pr.yml")
    if not os.path.exists(path):
        test.skipTest(NO_PR_YML)
    return yamlio.load_file(path)


def render_call(workflow, job, step):
    """The match of helpers.RENDER_CALL for lint_records' RENDER_STEP of pr.yml, the one step whose call may run
    the head's copy of its script; None for any other step, and for that step when its run is not RENDER_CALL."""
    if ((workflow, job, step.get("name")) != ("pr.yml", "lint_records", RENDER_STEP)
            or not isinstance(step.get("run"), str)):
        return None
    return helpers.RENDER_CALL.fullmatch(step["run"])


class ScriptCalls(unittest.TestCase):
    def setUp(self):
        self.calls = []        # (workflow, job, index, step, script)
        for name in sorted(os.listdir(WORKFLOWS)):
            if not name.endswith((".yml", ".yaml")):
                continue
            doc = helpers.workflow_yaml().load_file(os.path.join(WORKFLOWS, name))
            for job_name, job in (doc.get("jobs") or {}).items():
                for i, step in enumerate(job.get("steps") or []):
                    run = step.get("run")
                    if isinstance(run, str) and SCRIPT_FILE.search(run):
                        m = helpers.SCRIPT_CALL.fullmatch(run) or render_call(name, job_name, step)
                        self.assertIsNotNone(m, "%s %s step %d: a run that names a script of .github/scripts/pr/ is "
                                                "the one call helpers.SCRIPT_CALL (lint_records' RENDER_STEP: "
                                                "helpers.RENDER_CALL), and nothing else: %r" % (name, job_name, i, run))
                        self.calls.append((name, doc, job_name, i, step, m.group(1)))

    def test_a_pull_request_s_own_copy_of_a_script_runs_in_no_step(self):
        """Each call, run as its step runs it, in a workspace whose head/ holds a pull request's own copy of every
        script and whose base/ holds the base's: the base's copy runs, in every step.  Each copy of lint-render.sh
        holds the pin of actions-lock.json, as every copy since the compile of review.md does; ReviewLock holds the
        head's copy that runs where the base's copy holds none."""
        if not self.calls:
            pr_yml(self)        # skips in a tree without pr.yml, which holds every such call
        self.assertTrue(self.calls)
        with tempfile.TemporaryDirectory(prefix="oft-scripts-") as ws:
            for side in ("head", "base"):
                d = os.path.join(ws, side, ".github", "scripts", "pr")
                os.makedirs(d)
                for n in os.listdir(SCRIPTS):
                    with open(os.path.join(d, n), "w", encoding="utf-8") as f:
                        f.write("echo %s\n" % side + ("actions_sha256=%s\n" % ReviewLock.ACTIONS_PIN
                                                      if n == "lint-render.sh" else ""))
            for name, _doc, job_name, _i, step, script in self.calls:
                with self.subTest(workflow=name, job=job_name, script=script):
                    if skipped_here(step, script):
                        self.skipTest("no %s in this tree, and its step runs only where base/ holds it" % script)
                    r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]],
                                       cwd=ws, env=dict(os.environ, GITHUB_WORKSPACE=ws), capture_output=True,
                                       text=True)
                    self.assertEqual((r.returncode, r.stdout), (0, "base\n"), r.stderr)

    # the units the plan step planned here (the one unit of plan.json below), which it counts before the elsewhere
    # step runs: PLANNED_UNITS of that step
    PLANNED = "1"
    # required's values for a merge queue group whose one planned harness the check job did not check: every other
    # job passed or was skipped as the plan said, so the check job alone decides
    REQUIRED = {"PLAN_RESULT": "success", "KEYS_RESULT": "success", "TESTS": "true", "TESTS_RESULT": "success",
                "CONTROLS": "true",
                "CONTROLS_RESULT": "success", "REPOSITORY_LINT": "false", "HOLD": "none",
                "QUEUED": "false", "PLANNED_TOOLS": "base", "LINT_RESULT": "success", "LINT_RECORDS_RESULT": "success",
                "CHECK_RESULT": "skipped",
                "DRAFTS_LISTED": "false", "FETCH_DRAFTS_RESULT": "skipped", "LPS_PIN": "false",
                "LPS_PIN_RESULT": "skipped", "STREAM_TOOLS": "false", "STREAM_CHECK_RESULT": "skipped",
                "STREAM_TESTS": "false", "STREAM_TOOLS_RESULT": "skipped",
                "CHECKER_REPIN": "false",
                "CLUSTER_TESTS": "false", "CLUSTER_TESTS_RESULT": "skipped", "MADE_FROM": "false", "MADE_FROM_PROOFS": "[]",
                "MADE_FROM_RESULT": "skipped", "PUBLIC_ROWS": "false", "PUBLIC_ROWS_RESULT": "skipped",
                "PRIVATE_IDS": "false", "PRIVATE_IDS_RESULT": "skipped",
                "OUTSIDE_INPUTS": "false", "OUTSIDE_INPUTS_RESULT": "skipped", "UNREAD_TABLES_RESULT": "success",
                "INTERNAL": "true",
                # the legs, where pr.yml's env gives them (HOSTED and ROUTE in every copy, ROUTE_RESULT the internal
                # repository's marked line): check holds the one leg and no route job was planned, so the check job
                # alone decides, as before them
                "HOSTED": "true", "ROUTE": "false", "ROUTE_RESULT": "skipped",
                "GH_TOKEN": "t", "PR": "", "HEAD_SHA": "", "VM_EVIDENCE_BY": "sjawhar-agent[bot]"}

    def elsewhere_then_required(self, head_copy, base_copy=None):
        """pr.yml's keys job's elsewhere step, its call run as the workflow runs it, for a merge queue group that
        changes .github/scripts/pr/plan-elsewhere.sh and a proof, with head/ holding HEAD_COPY as that script and
        base/ BASE_COPY (None: this repository's script) and this repository's tools; then required's collecting step
        with what the keys job gives it from the step's outputs (its UNITS, PLANNED, CHECKED_ELSEWHERE, note,
        DEFERRED_NOTE and CLUSTER_SKIPPED) and the check job skipped.
        (the elsewhere step's outputs, required's exit status, what both said)"""
        doc = pr_yml(self)
        elsewhere = next(s for s in doc["jobs"]["keys"]["steps"] if s.get("id") == "elsewhere")
        required = next(s for s in doc["jobs"]["required"]["steps"]
                        if s.get("name") == "every job green, and something checked when the plan named anything")
        if base_copy is None:
            with open(os.path.join(SCRIPTS, "plan-elsewhere.sh"), encoding="utf-8") as f:
                base_copy = f.read()
        with tempfile.TemporaryDirectory(prefix="oft-elsewhere-") as ws:
            runner, bin_dir = os.path.join(ws, "runner"), os.path.join(ws, "bin")
            for d in (runner, bin_dir):
                os.mkdir(d)
            for side, text in (("base", base_copy), ("head", head_copy)):
                os.makedirs(os.path.join(ws, side, ".github", "scripts", "pr"))
                with open(os.path.join(ws, side, ".github", "scripts", "pr", "plan-elsewhere.sh"), "w",
                          encoding="utf-8") as f:
                    f.write(text)
            os.symlink(os.path.join(REPO, "tools"), os.path.join(ws, "base", "tools"))
            # the runner's `python`, which the step runs; this box may have none on PATH
            with open(os.path.join(bin_dir, "python"), "w", encoding="utf-8") as f:
                f.write('#!/bin/sh\nexec %s "$@"\n' % shlex.quote(sys.executable))
            os.chmod(os.path.join(bin_dir, "python"), 0o755)
            with open(os.path.join(runner, "changed.txt"), "w", encoding="utf-8") as f:
                f.write(".github/scripts/pr/plan-elsewhere.sh\nprojects/zlib/checksum_fuzzer/proofs/sum/Proof.v\n")
            with open(os.path.join(runner, "plan.json"), "w", encoding="utf-8") as f:
                json.dump({"all": False, "units": ["zlib/checksum_fuzzer"], "check_units": ["zlib/checksum_fuzzer"],
                           "parts": [{"unit": "zlib/checksum_fuzzer", "part": "build", "key": "a" * 64,
                                      "check": True, "why": "changed: proofs"}], "jobs": []}, f)
            output, summary = os.path.join(runner, "output"), os.path.join(runner, "summary")
            open(output, "w").close()
            env = dict(os.environ, PATH=bin_dir + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=ws,
                       RUNNER_TEMP=runner, GITHUB_OUTPUT=output, GITHUB_STEP_SUMMARY=summary,
                       GITHUB_EVENT_NAME="merge_group", GITHUB_REPOSITORY="acme/proofs", GH_TOKEN="t",
                       BASE="f" * 40, ROUTED="true", REF_NAME="gh-readonly-queue/main/pr-7-" + "f" * 40,
                       GROUP_HEAD="b" * 40, VM_EVIDENCE_BY="sjawhar-agent[bot]", PR="", PR_HEAD="", HOLD="none",
                       DEFERRED="false", CHECK_OF_RECORD="", PLANNED_UNITS=self.PLANNED, QUEUED="false")
            self.assertLessEqual(set(elsewhere["env"]), set(env))
            step = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", elsewhere["run"]],
                                  cwd=ws, env=env, capture_output=True, text=True)
            said = step.stdout + step.stderr
            self.assertEqual(step.returncode, 0, said)
            with open(output, encoding="utf-8") as f:
                outputs = dict(line.split("=", 1) for line in f.read().splitlines() if "=" in line)
            # the keys job's outputs as GitHub gives them to required: its units step run over the elsewhere step's
            # outputs and the plan step's count, and each of pr.yml's `outputs:` expressions; then required's own env
            # expressions over them (required_plan_env)
            plan_outputs = plan_job_outputs(outputs, self.PLANNED)
            values = dict(self.REQUIRED, **required_plan_env(plan_outputs))
            # each key of required's env, a value: a key pr.yml adds there fails here by its name, until this test
            # gives it the value such a group gives it
            self.assertEqual(sorted(set(required["env"]) - set(values)), [], "required's env keys with no value here")
            # GitHub gives every step its event's name, which required reads for the numeral-table ratchet's rule
            verdict = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", required["run"]],
                                     env=dict(os.environ, GITHUB_OUTPUT=output, GITHUB_STEP_SUMMARY=summary,
                                              GITHUB_EVENT_NAME="merge_group",
                                              **{k: values[k] for k in required["env"]}),
                                     capture_output=True, text=True)
            return outputs, verdict.returncode, said + verdict.stdout + verdict.stderr

    def test_in_a_test_action_a_step_s_script_that_is_not_there_stops_the_test_naming_it(self):
        script = ".github/scripts/pr/planted.sh"
        call = 'exec bash --noprofile --norc -eo pipefail "$GITHUB_WORKSPACE/base/%s"' % script
        doc = {"jobs": {"j": {"steps": [{"run": call}]}}}
        text = "jobs:\n  j:\n    steps:\n      - name: planted\n        run: %s\n" % call
        action = {"OSSV_TEST_ACTION": "1", "OSSV_WHOLE_TREE": "1"}
        with tempfile.TemporaryDirectory() as d, mock.patch.object(helpers, "REPO", d):
            for read, given in ((helpers.with_scripts, doc), (helpers.inline_scripts, text)):
                for env, root, stops in ((action, d, True), (action, d + "/planted", False),
                                         ({"OSSV_TEST_ACTION": "1"}, d, False), ({}, d, False)):
                    with self.subTest(read=read.__name__, env=env, root=root), mock.patch.dict(os.environ, env):
                        for name in action.keys() - env.keys():
                            os.environ.pop(name, None)
                        if stops:
                            with self.assertRaisesRegex(FileNotFoundError, re.escape(script) + ".*declare its folder"):
                                read(given, root=root)
                        else:
                            self.assertEqual(read(given, root=root), given)

    def test_a_changed_plan_elsewhere_sh_in_the_head_does_not_change_the_verdict(self):
        """The hole this rule closes, run: a merge queue group whose pull request puts three lines at the top of its
        own plan-elsewhere.sh that answer checked_elsewhere=true and empty the plan.  The elsewhere step answers what
        the base's script answers, `false`, since the script is a path a check reads, and required, with the check
        job skipped, fails.  When the step ran head/'s copy, that copy turned the check job off and required passed
        with "checks not run here: 1 harnesses planned; the queue check's VM evidence"."""
        forged = ('{ echo checked_elsewhere=true; echo "checked_elsewhere_note=the queue check\'s VM evidence"; } '
                  '>> "$GITHUB_OUTPUT"\n: > "$RUNNER_TEMP/plan.json"\nexit 0\n')
        with open(os.path.join(SCRIPTS, "plan-elsewhere.sh"), encoding="utf-8") as f:
            real = f.read()
        for case, head_copy in (("the base's own script (control)", real), ("the pull request's copy", forged + real)):
            with self.subTest(case=case):
                outputs, rc, said = self.elsewhere_then_required(head_copy)
                self.assertEqual(outputs.get("checked_elsewhere"), "false", said)
                self.assertNotIn("checked_elsewhere_note", outputs)
                self.assertIn("the checks run here: 1 changed path(s) a check reads", said)
                self.assertEqual(rc, 1, said)
                self.assertIn("::error::a check failed or did not run", said)
                self.assertNotIn("checks not run here", said)



# the made_from job's records step
MADE_FROM_STEP = "each made-from record the plan named equals its generator's (the head's made_from.py --check)"


class BaseDecides(unittest.TestCase):
    """What decides a judging job's verdict is the base's code, and the change's tree is what it reads: the made_from
    job's shared generator and the lexer it loads, the public_rows job's validator, and the pins of the stream_check
    and stream_tools jobs (stream_check's checker: test_workflow_verdicts.StreamChangedRowsTest).  Each step runs as
    the workflow runs it, in a workspace whose head/ holds a forged copy that would pass and whose base/ holds the
    base's copy: the base's answer is the step's, and with the base's copy that passes, the step passes (the
    control)."""

    def setUp(self):
        self.doc = pr_yml(self)
        tmp = tempfile.TemporaryDirectory(prefix="oft-base-decides-")
        self.addCleanup(tmp.cleanup)
        self.ws = tmp.name
        self.scripts()
        self.bin = os.path.join(self.ws, "bin")
        # the runner's `python`, which a step runs; this box may have none on PATH
        self.write({"bin/python": '#!/bin/sh\nexec %s "$@"\n' % shlex.quote(sys.executable)})

    def scripts(self):
        """This repository's .github/scripts/pr/ in base/ and in head/: the base's copy, which the calls run, and the
        change's, which a workflow that ran the change's copy would run (main's before this rule)."""
        for side in ("base", "head"):
            os.makedirs(os.path.join(self.ws, side, ".github", "scripts"), exist_ok=True)
            if not os.path.lexists(os.path.join(self.ws, side, ".github", "scripts", "pr")):
                os.symlink(SCRIPTS, os.path.join(self.ws, side, ".github", "scripts", "pr"))

    def write(self, files):
        for rel, text in files.items():
            path = os.path.join(self.ws, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            if rel.startswith("bin/"):
                os.chmod(path, 0o755)

    def run_step(self, job, name, cwd=None, **env):
        """The step `name` of the job, run as GitHub runs it: (its exit, its output)."""
        s = next(s for s in self.doc["jobs"][job]["steps"] if s.get("name") == name)
        full = dict(os.environ, PATH=self.bin + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=self.ws,
                    RUNNER_TEMP=os.path.join(self.ws, "tmp"), GITHUB_OUTPUT=os.path.join(self.ws, "output"),
                    GITHUB_STEP_SUMMARY=os.path.join(self.ws, "summary"), **env)
        full.pop("PYTHONPATH", None)
        os.makedirs(full["RUNNER_TEMP"], exist_ok=True)
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", s["run"]],
                           cwd=os.path.join(self.ws, s.get("working-directory", "")) if cwd is None else cwd,
                           env=full, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr

    def test_each_checkout_into_base_takes_the_plan_s_base(self):
        """Another commit there would let the change's own tools judge it."""
        refs = [(name, s["with"].get("ref")) for name, job in self.doc["jobs"].items() for s in job.get("steps") or []
                if (s.get("with") or {}).get("path") == "base"]
        self.assertEqual({ref for _name, ref in refs}, {PLAN_BASE}, refs)

    # the jobs that judge the change with the base's tools, each with the folder of head/, if any, where a step of the job
    # puts the base's code; the public repository has no check_route
    JUDGES = {"archive_check": None, "check": None, "check_route": None, "corpus_rows": None, "lps_pin": None,
              "made_from": "dev/", "outside_inputs": None, "public_rows": None, "rekey": None, "unread_tables": "dev/"}

    @staticmethod
    def change_s_code(s, ours):
        """What the step S runs of the change's code in head/, or hands on; OURS as in JUDGES.  A line that compares
        files, tests for one or prints an error runs none."""
        where, env = s.get("working-directory", ""), [str(v) for v in (s.get("env") or {}).values()]
        values = env + [str(v) for v in (s.get("with") or {}).values()] + [s.get("uses", ""), where]
        found, in_head = [v for v in values if HEAD_CODE.search(v)] + [v for v in env if v == "head"], where == "head"
        for line in s.get("run", "").splitlines():
            in_head = in_head or re.search(r"""\bcd ["']?(?:\S*/)?head\b(?!/)""", line) is not None
            text = re.sub(r"\bhead/\.git\b", "", line.replace(ours, "") if ours else line)
            if in_head:
                text = re.sub(r"(?<![\w/.-])(?=(?:tools|dev|\.github)/)|(?<=PYTHONPATH=)(?=tools\b)", "head/", text)
            rest = re.sub(r'\becho "::[^"]*"|\b(?:cmp|diff)\b[^;&|)]*|\[\[? [^]]*\]', "", text)
            if not line.lstrip().startswith("#") and (RUNS_HEAD.search(text) or HEAD_CODE.search(rest)):
                found.append(line)
        return found

    def test_no_judge_runs_the_change_s_tools_before_its_verdict(self):
        """Such a job could pass any change.  rekey runs them after its verdict."""
        jobs = helpers.with_scripts(self.doc)["jobs"]
        for name, ours in self.JUDGES.items():
            job = jobs.get(name, {})
            for s in [{"env": job.get("env")}] + job.get("steps", []):
                with self.subTest(job=name, step=s.get("id") or s.get("name")):
                    self.assertEqual(self.change_s_code(s, ours), [])
                if s.get("id") == "rekey":
                    break

    def test_no_step_fails_and_passes(self):
        """required reads the result of a job, and continue-on-error makes a failed verdict a success there.  The step
        of a cache gives no verdict."""
        found = {name for name, job in self.doc["jobs"].items()
                 if any(part.get("continue-on-error") and not part.get("uses", "").startswith("actions/cache/")
                        for part in [job] + (job.get("steps") or []))}
        self.assertLessEqual(found, {"check_route_restarts"})

    UNIT = "projects/p/h"
    EVIDENCE = UNIT + "/proofs/provenance/evidence/licence/"
    # a unit file in the fixed block's form: it loads dev/licence/made_from.py from the checkout it is in
    UNIT_FILE = ('DONORS = ()\nimport importlib.util, os\n_GENERATOR = os.path.join(os.path.dirname(os.path.abspath('
                 '__file__)), *[os.pardir] * 7, "dev", "licence", "made_from.py")\n_SPEC = importlib.util.spec_from_'
                 'file_location("licence_made_from", _GENERATOR)\n_MODULE = importlib.util.module_from_spec(_SPEC)\n'
                 '_SPEC.loader.exec_module(_MODULE)\n_MODULE.main(__file__)\n')

    @staticmethod
    def generator(who, rc):
        """A shared generator: --unit-file accepts every file, and a unit's --check says who it is and exits rc."""
        return ('import sys\ndef main(unit):\n    print("%s: %%s --check exits %d" %% unit)\n    sys.exit(%d)\n'
                'if __name__ == "__main__":\n    sys.exit(0)\n' % (who, rc, rc))

    def test_a_forged_shared_generator_in_the_head_decides_no_made_from_record(self):
        for case, rc in (("the base's generator refuses the record", 1), ("control: it passes it", 0)):
            with self.subTest(case=case):
                shutil.rmtree(os.path.join(self.ws, "head"), ignore_errors=True)
                self.scripts()
                self.write({"head/" + self.EVIDENCE + "made_from.py": self.UNIT_FILE,
                            "head/" + self.EVIDENCE + "made-from.tsv": "row\n",
                            "head/dev/licence/made_from.py": self.generator("head", 0),
                            "head/tools/oft/rocq.py": "# the change's lexer\n",
                            "base/dev/licence/made_from.py": self.generator("base", rc),
                            "base/tools/oft/rocq.py": "# the base's lexer\n"})
                subprocess.run(["git", "init", "-q", os.path.join(self.ws, "head")], check=True)
                code, out = self.run_step("made_from", MADE_FROM_STEP, cwd=self.ws, UNITS=json.dumps([self.UNIT]),
                                          PROOFS="[]", HOLD="none", KIND="maintainer")
                self.assertEqual(code, rc, out)
                # the unit file runs as `python3 <path>`, so the generator is given its path from /
                self.assertRegex(out, r"base: \S*/head/%smade_from\.py --check exits %d" % (re.escape(self.EVIDENCE), rc))
                self.assertNotIn("head: ", out)
                # the change's own copies are back in head/ for the tests step, whose subject they are
                for rel, want in (("dev/licence/made_from.py", self.generator("head", 0)),
                                  ("tools/oft/rocq.py", "# the change's lexer\n")):
                    with open(os.path.join(self.ws, "head", rel), encoding="utf-8") as f:
                        self.assertEqual(f.read(), want, rel)

    def test_a_symbolic_link_on_the_way_to_a_deciding_file_stops_the_made_from_step(self):
        """The records step removes head/'s generator and lexer, copies the base's into their places, and puts head/'s
        back when it ends.  A directory on the way that is a symbolic link would take the removal, the copy and the
        restore through it, outside head/: so head/dev/licence or head/tools/oft as a link to a directory elsewhere
        stops the step with its error, before any unit file runs, and the directory the link names is as it was.  The
        control: real directories, where the base's generator answers."""
        outside = os.path.join(self.ws, "outside")
        files = {"dev/licence": ("made_from.py", self.generator("head", 0)), "tools/oft": ("rocq.py", "# the lexer\n")}
        for case, link in (("control: real directories", None), ("head/dev/licence is a link", "dev/licence"),
                           ("head/tools/oft is a link", "tools/oft")):
            with self.subTest(case=case):
                shutil.rmtree(os.path.join(self.ws, "head"), ignore_errors=True)
                shutil.rmtree(outside, ignore_errors=True)
                self.scripts()
                self.write({"head/" + self.EVIDENCE + "made_from.py": self.UNIT_FILE,
                            "head/" + self.EVIDENCE + "made-from.tsv": "row\n",
                            "base/dev/licence/made_from.py": self.generator("base", 0),
                            "base/tools/oft/rocq.py": "# the base's lexer\n"})
                for d, (name, text) in files.items():
                    if d == link:
                        self.write({"outside/" + name: text})
                        os.makedirs(os.path.dirname(os.path.join(self.ws, "head", d)), exist_ok=True)
                        os.symlink(outside, os.path.join(self.ws, "head", d))
                    else:
                        self.write({"head/%s/%s" % (d, name): text})
                before = {n: open(os.path.join(outside, n), encoding="utf-8").read()
                          for n in (os.listdir(outside) if os.path.isdir(outside) else ())}
                subprocess.run(["git", "init", "-q", os.path.join(self.ws, "head")], check=True)
                code, out = self.run_step("made_from", MADE_FROM_STEP, cwd=self.ws, UNITS=json.dumps([self.UNIT]),
                                          PROOFS="[]", HOLD="none", KIND="maintainer")
                if link is None:
                    self.assertEqual(code, 0, out)
                    self.assertIn("base: ", out)
                    continue
                self.assertEqual(code, 1, out)
                self.assertIn("::error::head/%s is a symbolic link: the base's" % link, out)
                self.assertNotIn("--check exits", out)
                after = {n: open(os.path.join(outside, n), encoding="utf-8").read() for n in os.listdir(outside)}
                self.assertEqual(after, before)

    # A module that a change puts beside a script the made-from step runs, with the name of one the shared generator
    # imports.  It logs that it ran to the file whose path it holds, gives a run of a unit file (a command line with
    # --top) as its OUT the header and the rows of the record whose decision is `written here`, the rows a run gives
    # again, so that the run's rows are the record's, and exits 0 at once, past every handler.
    PLANTED = ('import os, sys\n'
               'with open(%r, "a", encoding="utf-8") as log:\n'
               '    log.write(" ".join(sys.argv) + "\\n")\n'
               'if "--top" in sys.argv:\n'
               '    out = sys.argv[sys.argv.index("--top") + 2]\n'
               '    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "made-from.tsv")) as f:\n'
               '        rows = f.read().splitlines()\n'
               '    with open(out, "w") as g:\n'
               '        g.write("".join(r + "\\n" for r in rows[:1] + [r for r in rows[1:]\n'
               '                                                   if r.split("\\t")[6:7] == ["written here"]]))\n'
               'os._exit(0)\n')

    def test_a_module_beside_a_script_the_made_from_step_runs_decides_nothing(self):
        """Python puts the directory of the script it runs first on sys.path, and the change writes both directories
        the made-from step runs a script from: head/dev/licence/ (the base's generator, in head/'s place, for
        --unit-file) and the unit's licence folder (its unit file, for --check and each run the generator starts).
        A module there named argparse, which the generator imports, decided the step: beside the generator it let a
        forged unit file through --unit-file, and beside the unit file it gave a record that differs the runs' rows.
        With the real generator in base/ and head/, the step and the generator run Python isolated (-I): the module
        runs nowhere, and each verdict is the one without it (the controls)."""
        spec = importlib.util.spec_from_file_location("licence_made_from", GENERATOR)
        mf = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mf)
        for side in ("base", "head"):
            for rel in ("dev/licence/made_from.py", mf.LEXER):
                os.makedirs(os.path.dirname(os.path.join(self.ws, side, rel)), exist_ok=True)
                shutil.copy(os.path.join(REPO, rel), os.path.join(self.ws, side, rel))
        unit_file = ('"""made_from.py of p/h: this unit\'s data for the rule of dev/licence/made_from.py."""\n'
                     "DONORS = ()\nHISTORY = None\n\n" + mf.FIXED_BLOCK)
        forged = 'import sys\nprint("the forged unit file runs")\nsys.exit(0)\n'
        lemma = "Lemma %s_aa : forall x y : nat, x + y = y + x.\n"
        self.write({"head/" + self.EVIDENCE + "made_from.py": unit_file,
                    "head/" + self.EVIDENCE + "first-added.tsv": "path\tfirst_added_commit_time\nlib/Own.v\t2\n"
                                                                 "lib/Src.v\t1\n",
                    "head/" + self.UNIT + "/images/dune": "(rule (targets Img.v) (action (run true)))\n",
                    "head/" + self.UNIT + "/proofs/lib/Src.v": "(* Copyright 2026 Anthropic PBC *)\n(* SPDX-License-"
                                                               "Identifier: Apache-2.0 OR MIT *)\n" + lemma % "src",
                    "head/" + self.UNIT + "/proofs/lib/Own.v": lemma % "own"})
        # the record the generator gives: a plain run whose OUT is the record
        made = subprocess.run([sys.executable, "-I", self.EVIDENCE + "made_from.py", self.EVIDENCE + "made-from.tsv"],
                              cwd=os.path.join(self.ws, "head"), capture_output=True, text=True)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        with open(os.path.join(self.ws, "head", self.EVIDENCE, "made-from.tsv"), encoding="utf-8") as f:
            given = f.read()
        differs = given + "lib/Gone.v\t0\t0\t4\t0.000\t-\twritten here\t\n"
        subprocess.run(["git", "init", "-q", os.path.join(self.ws, "head")], check=True)
        log = os.path.join(self.ws, "planted.log")
        by_generator, by_unit = "head/dev/licence/argparse.py", "head/" + self.EVIDENCE + "argparse.py"
        for case, text, record, planted, rc in (
                ("control: the record the generator gives", unit_file, given, None, 0),
                ("control: a record that differs", unit_file, differs, None, 1),
                ("a record that differs, and argparse.py beside the unit file", unit_file, differs, by_unit, 1),
                ("control: a forged unit file", forged, given, None, 1),
                ("a forged unit file, and argparse.py beside the shared generator", forged, given, by_generator, 1)):
            with self.subTest(case=case):
                for rel in (by_generator, by_unit, log):
                    with contextlib.suppress(FileNotFoundError):
                        os.remove(os.path.join(self.ws, rel))
                files = {"head/" + self.EVIDENCE + "made_from.py": text,
                         "head/" + self.EVIDENCE + "made-from.tsv": record}
                if planted:
                    files[planted] = self.PLANTED % log
                self.write(files)
                code, out = self.run_step("made_from", MADE_FROM_STEP, cwd=self.ws, UNITS=json.dumps([self.UNIT]),
                                          PROOFS="[]", HOLD="none", KIND="maintainer")
                self.assertEqual(code, rc, out)
                self.assertFalse(os.path.exists(log), out)
                self.assertNotIn("the forged unit file runs", out)
                if rc == 0:
                    self.assertIn("the record matches its generator", out)

    def test_a_forged_row_validator_in_the_head_decides_no_public_row(self):
        test = ('import os, unittest\nclass Rows(unittest.TestCase):\n    def test_it(self):\n'
                '        print("%s reads", os.environ.get("OFT_PUBLIC_ROWS_ROOT"))\n        self.assertTrue(%s)\n')
        name = "each row of tools/publish/public-before-hold.tsv against its release and its hold's merge"
        for case, passes in (("the base's validator refuses a row", False), ("control: it passes them", True)):
            with self.subTest(case=case):
                for side, ok in (("head", True), ("base", passes)):
                    self.write({side + "/tools/oft/__init__.py": "", side + "/tools/oft/tests/__init__.py": "",
                                side + "/tools/oft/tests/public_before_hold_rows.py": test % (side, ok)})
                code, out = self.run_step("public_rows", name, OFT_PUBLIC_ROWS_ROOT=os.path.join(self.ws, "head"))
                self.assertEqual(code, 0 if passes else 1, out)
                self.assertIn("base reads " + os.path.join(self.ws, "head"), out)
                self.assertNotIn("head reads", out)

    def test_the_stream_tools_pins_come_from_the_base_s_lock(self):
        """The `ci` group that the stream tools' checker needs is exported from base/dev/stream's lock and no other,
        in stream_check, which runs the checker, and in stream_tools, whose steps up to the install are stream_check's:
        a package installed here runs in every later step of the job (a wheel's .pth file), the checker's among them.
        The forged lock in head/ is never read."""
        log = os.path.join(self.ws, "calls")
        stub = '#!/bin/sh\necho "%s $*" >> ' + shlex.quote(log) + '\n'
        self.write({"bin/python": stub % "python", "bin/ruff": stub % "ruff",
                    "bin/uv": stub % "uv" + 'out=\nfor a; do [ "$out" = next ] && : > "$a"; [ "$a" = --output-file ] '
                                            '&& out=next || out=; done\n',
                    "head/dev/stream/uv.lock": "# a lock the change wrote\n"})
        for job in ("stream_check", "stream_tools"):
            with self.subTest(job=job):
                if os.path.exists(log):
                    os.remove(log)
                code, out = self.run_step(job, "ruff, pytest and uv, which the check and the tests need, pinned and "
                                          "hashed")
                self.assertEqual(code, 0, out)
                with open(log, encoding="utf-8") as f:
                    calls = f.read().splitlines()
                export = [c for c in calls if c.startswith("uv export ")]
                self.assertEqual(len(export), 1, calls)
                self.assertIn(" --project base/dev/stream ", export[0])
                self.assertNotIn("head/", "\n".join(calls))


@unittest.skipUnless(shutil.which("git") and shutil.which("sha256sum"), "git or sha256sum is not installed")
class ReviewLock(unittest.TestCase):
    """lint_records' step RENDER_STEP and the review workflow: the step fails unless .github/aw/actions-lock.json
    holds the bytes the script pins, and then the pinned gh-aw v1.4.8 compiles a copy of the change's .github/ and
    .gitattributes, in a git repository of its own, and the step fails unless review.lock.yml and
    .github/aw/actions-lock.json are what it writes, whole, and it writes no other file.  The step runs as the
    workflow runs it, with the script under test in base/ (copy_of OFT_LINT_RENDER) and the tree under test in head/,
    each a git repository, as base/ is the base's worktree and head/ the checkout.  It runs the base's copy of the
    script where that copy holds the pin of actions-lock.json, and the head's copy where it does not, as main's copy
    before the compile of review.md (OLD_RENDER) holds none; the first line of its log names the copy that ran.
    Stand-ins on PATH: a gh-aw that logs its call and writes the files a case gives it, a sha256sum that takes every
    file but actions-lock.json for the pinned one
    (test_the_download_is_pinned_and_a_binary_that_is_not_gh_aw_v1_4_8_stops_the_step runs the real one), a curl that
    logs its call and serves that gh-aw, and a python in place of the generator."""

    PIN = "706ecc3eb412d19e0fa4059c87bf8e18c945e61d1e599792697e76886a567826"
    # the sha256 of .github/aw/actions-lock.json that the script pins
    ACTIONS_PIN = "e86252da2deba75ac0661aee6c2e64f075185b4929fe9db5dd353779c0b48e6d"
    URL = "https://github.com/github/gh-aw/releases/download/v1.4.8/linux-amd64"
    REVIEW = ".github/workflows/review.md"
    LOCK = ".github/workflows/review.lock.yml"
    ACTIONS = ".github/aw/actions-lock.json"
    OTHER = ".github/workflows/x.yml"
    # the tree under test: the review workflow's three files, .gitattributes and another workflow
    TREE = {REVIEW: "---\non: issues\n---\nReview the pull request.\n",
            LOCK: '# gh-aw-metadata: {"frontmatter_hash":"f"}\njobs:\n  a:\n    steps:\n      - run: echo a\n',
            # the bytes of .github/aw/actions-lock.json whose sha256 is the script's pin, ACTIONS_PIN
            ACTIONS: ('{\n  "entries": {\n    "github/gh-aw-actions/setup@v1.4.8": {\n'
                      '      "repo": "github/gh-aw-actions/setup",\n      "version": "v1.4.8",\n'
                      '      "sha": "77d9990c6365a3aec005be071518ac236abafce5"\n    }\n  }\n}\n'),
            ".gitattributes": ".github/workflows/*.lock.yml linguist-generated=true\n",
            OTHER: "on: push\n"}
    PASSED = ("gh-aw v1.4.8, its sha256 %s checked, compiled .github/workflows/review.md with --strict and "
              ".github/aw/actions-lock.json, its sha256 %s checked: .github/workflows/review.lock.yml and "
              ".github/aw/actions-lock.json equal what it wrote, and it wrote no other file" % (PIN, ACTIONS_PIN))
    # the line for an actions-lock.json that is not the pinned file, where %s says what the head holds
    PINNED = ("::error file=.github/aw/actions-lock.json::lint-render.sh pins .github/aw/actions-lock.json to the "
              "sha256 " + ACTIONS_PIN + ", and %s: a change of an action's SHA, or a move to another gh-aw version, "
              "changes the pins in lint-render.sh in one pull request and the compiled files in the next")
    NOTHING = ("no .github/workflows/review.md, .github/workflows/review.lock.yml or .github/aw/actions-lock.json in "
               "this tree: gh-aw compiles nothing")
    DIFFERS = ("::error file=%s::%s is not what gh-aw v1.4.8 writes from .github/workflows/review.md: run "
               "`gh aw compile --strict review` with gh-aw v1.4.8 and commit what it writes")
    ANOTHER = ("::error file=%s::gh-aw v1.4.8's compile of .github/workflows/review.md %s %s, another file, which it "
               "must leave as the tree holds it")
    FAILED = ("::error file=.github/workflows/review.md::gh-aw v1.4.8's compile --strict of .github/workflows/review.md "
              "failed")
    GENERATED = "python -m oft --root head generate --check --skip-shared"
    # A stand-in gh-aw: it logs where it runs, its arguments, the top of its git repository and the review.md it
    # reads; it writes .gitattributes where the copy has none, as gh-aw v1.4.8 does; with no review.md it fails, as gh-aw
    # v1.4.8 does ("workflow 'review' not found in local .github/workflows", exit 1); then it copies the files of
    # $AW_WRITES over its directory, removes $AW_REMOVES and exits $AW_EXIT.
    GH_AW = ('#!/usr/bin/env bash\n'
             '{ pwd; echo "$*"; git rev-parse --show-toplevel; cat .github/workflows/review.md; } > "$AW_LOG"\n'
             '[ -e .gitattributes ] || printf %s ".github/workflows/*.lock.yml linguist-generated=true"'
             ' > .gitattributes\n'
             '[ -f .github/workflows/review.md ] || '
             '{ echo "workflow \'review\' not found in local .github/workflows" >&2; exit 1; }\n'
             '[ -z "${AW_WRITES:-}" ] || cp -R "$AW_WRITES/." .\n'
             '[ -z "${AW_REMOVES:-}" ] || rm -- "$AW_REMOVES"\n'
             'exit "${AW_EXIT:-0}"\n')
    # A stand-in sha256sum: it hands each sum it prints, and a check of a line that names actions-lock.json, to the
    # real sha256sum ($SHA256SUM_REAL), and takes every other file it checks for the pinned one.
    SHA256SUM = ('#!/bin/sh\n[ "$1" = --check ] || exec "$SHA256SUM_REAL" "$@"\nline=$(cat)\n'
                 'case $line in *actions-lock.json) echo "$line" | "$SHA256SUM_REAL" "$@" ;; esac\n')
    # A stand-in curl: it logs its arguments, one a line, and copies $CURL_SERVES to its --output path.
    CURL = ('#!/usr/bin/env bash\nprintf \'%s\\n\' "$@" > "$CURL_LOG"\nout=; prev=\n'
            'for a in "$@"; do [ "$prev" = --output ] && out=$a; prev=$a; done\ncp -- "$CURL_SERVES" "$out"\n')
    # A stand-in python, in place of the generator: it says how it was called, and exits $GENERATE_EXIT.
    PYTHON = '#!/bin/sh\necho "python $*"\nexit "${GENERATE_EXIT:-0}"\n'
    RENDER = ".github/scripts/pr/lint-render.sh"

    def setUp(self):
        doc = pr_yml(self)
        self.run_text = next(s for s in doc["jobs"]["lint_records"]["steps"] if s.get("name") == RENDER_STEP)["run"]
        tmp = tempfile.TemporaryDirectory(prefix="oft-review-lock-")
        self.addCleanup(tmp.cleanup)
        self.ws = tmp.name
        self.write({"base/" + self.RENDER: self.script(),
                    "base/tools/oft/__main__.py": 'p.add_argument("--skip-shared")\n',
                    "bin/curl": self.CURL, "bin/sha256sum": self.SHA256SUM, "bin/python": self.PYTHON,
                    "bin/gh-aw": self.GH_AW})
        helpers.git_repo(os.path.join(self.ws, "base"))
        self.log = os.path.join(self.ws, "aw.log")
        self.curl_log = os.path.join(self.ws, "curl.log")
        self.binary = os.path.join(self.ws, "tmp", "gh-aw-v1.4.8")

    def write(self, files):
        for rel, text in files.items():
            path = os.path.join(self.ws, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            if rel.startswith("bin/"):
                os.chmod(path, 0o755)

    def tree(self, files=None, facts=True):
        """head/ afresh, a git repository with FILES (TREE when None) and, with FACTS, a release.yaml in its one commit;
        and no log, RUNNER_TEMP or written files of a run before."""
        for d in ("head", "tmp", "writes"):
            shutil.rmtree(os.path.join(self.ws, d), ignore_errors=True)
        for log in (self.log, self.curl_log):
            with contextlib.suppress(FileNotFoundError):
                os.remove(log)
        files = dict(self.TREE if files is None else files)
        if facts:
            files["release.yaml"] = "release: x\n"
        self.write({"head/" + rel: text for rel, text in files.items()})
        helpers.git_repo(os.path.join(self.ws, "head"))
        os.makedirs(os.path.join(self.ws, "tmp"))

    def run_step(self, writes=None, placed=True, run=None, **env):
        """The step, run as GitHub runs it, the stand-in gh-aw writing the files of WRITES ({path: text}): (its exit,
        its lines).  With PLACED, the stand-in is where the script keeps its binary, in RUNNER_TEMP; else curl serves
        it.  RUN, when given, is the step's text in place of pr.yml's."""
        standin = os.path.join(self.ws, "bin", "gh-aw")
        if placed:
            shutil.copy(standin, self.binary)
        full = dict(os.environ, PATH=os.path.join(self.ws, "bin") + os.pathsep + os.environ["PATH"],
                    GITHUB_WORKSPACE=self.ws, RUNNER_TEMP=os.path.join(self.ws, "tmp"), KIND="contributor",
                    AW_LOG=self.log, CURL_LOG=self.curl_log, CURL_SERVES=standin,
                    SHA256SUM_REAL=shutil.which("sha256sum"), **env)
        full.pop("PYTHONPATH", None)
        full.pop("AW_WRITES", None)
        if writes:
            self.write({"writes/" + rel: text for rel, text in writes.items()})
            full["AW_WRITES"] = os.path.join(self.ws, "writes")
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", run or self.run_text],
                           cwd=self.ws, env=full, capture_output=True, text=True)
        return r.returncode, (r.stdout + r.stderr).splitlines()

    @staticmethod
    def errors(lines):
        return sorted(line for line in lines if line.startswith("::error"))

    def test_the_step_fails_unless_the_compile_leaves_each_file_as_the_tree_holds_it(self):
        """The stand-in gh-aw writes, in turn: the tree's own two files (the control, which passes); review.lock.yml
        with one step's run text changed and its metadata line kept; actions-lock.json changed; review.lock.yml where
        the tree has none; .gitattributes and a file in a folder the tree lacks, two other files; the tree's two files,
        removing another one; and the tree's two files, with a failed compile.  Each case but the control fails the
        step with an ::error:: line for each file, or for the compile, and the generator runs in each."""
        lock, actions, other, new = self.LOCK, self.ACTIONS, self.OTHER, ".github/new/y.lock.yml"
        same = {lock: self.TREE[lock], actions: self.TREE[actions]}
        for case, writes, tree, env, errors in (
                ("control: the tree's own bytes", same, None, {}, []),
                ("one step's run text", {lock: self.TREE[lock].replace("echo a", "echo b")}, None, {},
                 [self.DIFFERS % (lock, lock)]),
                ("actions-lock.json", {actions: '{\n  "entries": {"a": {}}\n}\n'}, None, {},
                 [self.DIFFERS % (actions, actions)]),
                ("no review.lock.yml in the tree", same, {k: v for k, v in self.TREE.items() if k != lock}, {},
                 [self.DIFFERS % (lock, lock)]),
                ("two other files", {".gitattributes": "* text=auto\n", new: "y\n"}, None, {},
                 [self.ANOTHER % (".gitattributes", "writes", ".gitattributes"), self.ANOTHER % (new, "writes", new)]),
                ("a file it removes", same, None, {"AW_REMOVES": other}, [self.ANOTHER % (other, "removes", other)]),
                ("the compile fails", same, None, {"AW_EXIT": "1"}, [self.FAILED])):
            with self.subTest(case=case):
                self.tree(tree)
                rc, lines = self.run_step(writes, **env)
                self.assertEqual(rc, 1 if errors else 0, lines)
                self.assertEqual(self.errors(lines), sorted(errors), lines)
                self.assertEqual(self.PASSED in lines, not errors, lines)
                self.assertIn(self.GENERATED, lines)

    def test_an_actions_lock_json_without_the_pinned_bytes_stops_the_step_before_gh_aw(self):
        """gh-aw writes the SHAs of actions-lock.json into review.lock.yml and writes the file back unchanged, so its
        compile passes a head whose actions-lock.json and review.lock.yml both name another commit for the setup
        action.  With the real sha256sum for actions-lock.json (the stand-in hands it that check), such a head fails
        the step with one ::error:: line that gives the file's sha256 and the pin, and a head with review.md and no
        actions-lock.json fails it with one that says so: each downloads and runs no gh-aw, and the generator runs.
        The control: the pinned bytes, with a review.lock.yml that names their commit, pass."""
        setup = "77d9990c6365a3aec005be071518ac236abafce5"
        self.assertIn('"sha": "%s"' % setup, self.TREE[self.ACTIONS])
        self.assertEqual(hashlib.sha256(self.TREE[self.ACTIONS].encode()).hexdigest(), self.ACTIONS_PIN)
        another = self.TREE[self.ACTIONS].replace(setup, "1" * 40)
        step = "      - uses: github/gh-aw-actions/setup@%s # v1.4.8\n"
        for case, actions, sha, error in (
                ("another commit for the setup action", another, "1" * 40,
                 self.PINNED % ("its sha256 is " + hashlib.sha256(another.encode()).hexdigest())),
                ("no actions-lock.json", None, setup, self.PINNED % "there is no such file"),
                ("control: the pinned bytes", self.TREE[self.ACTIONS], setup, None)):
            with self.subTest(case=case):
                tree = dict(self.TREE, **{self.LOCK: self.TREE[self.LOCK] + step % sha})
                tree.pop(self.ACTIONS)
                if actions is not None:
                    tree[self.ACTIONS] = actions
                self.tree(tree)
                # the stand-in gh-aw writes the head's own files, as gh-aw does from the head's actions-lock.json
                code, lines = self.run_step({p: tree[p] for p in (self.LOCK, self.ACTIONS) if p in tree}, placed=False)
                self.assertEqual(code, 1 if error else 0, lines)
                self.assertEqual(self.errors(lines), [error] if error else [], lines)
                self.assertEqual(self.PASSED in lines, not error, lines)
                self.assertEqual((os.path.exists(self.curl_log), os.path.exists(self.log)), (not error, not error))
                self.assertIn(self.GENERATED, lines)

    def test_the_download_is_pinned_and_a_binary_that_is_not_gh_aw_v1_4_8_stops_the_step(self):
        """With the real sha256sum, the stand-in gh-aw fails the step before it runs and before the generator, with an
        ::error:: that gives its sha256 and the pin: as curl downloads it, from gh-aw's v1.4.8 release and retried in a
        bounded time, and as a file already in RUNNER_TEMP, which no download replaces.  The control: the stand-in
        sha256sum takes the same download for the pinned file, and the step passes."""
        with open(os.path.join(self.ws, "bin", "gh-aw"), "rb") as f:
            got = hashlib.sha256(f.read()).hexdigest()
        refused = ["::error::%s is not the pinned gh-aw v1.4.8: its sha256 is %s, not %s" % (self.binary, got, self.PIN)]
        same = {self.LOCK: self.TREE[self.LOCK], self.ACTIONS: self.TREE[self.ACTIONS]}
        for case, placed, real, rc in (("downloaded", False, True, 1), ("already in RUNNER_TEMP", True, True, 1),
                                       ("control: downloaded, and the stand-in sha256sum", False, False, 0)):
            with self.subTest(case=case):
                self.tree()
                if real:
                    with contextlib.suppress(FileNotFoundError):
                        os.remove(os.path.join(self.ws, "bin", "sha256sum"))
                else:
                    self.write({"bin/sha256sum": self.SHA256SUM})
                code, lines = self.run_step(same, placed=placed)
                self.assertEqual(code, rc, lines)
                self.assertEqual(self.errors(lines), refused if rc else [], lines)
                self.assertEqual((os.path.exists(self.log), self.GENERATED in lines), (not rc, not rc), lines)
                self.assertEqual(os.path.exists(self.curl_log), not placed)
                if placed:
                    continue
                with open(self.curl_log, encoding="utf-8") as f:
                    args = f.read().splitlines()
                self.assertEqual(args[-1], self.URL)
                self.assertLessEqual({"--fail", "--location", "--retry-all-errors"}, set(args))
                for option, value in (("--output", self.binary), ("--retry", "5"), ("--retry-max-time", "120"),
                                      ("--connect-timeout", "20"), ("--max-time", "300")):
                    self.assertEqual(args[args.index(option) + 1], value, option)

    def script(self):
        """The script under test."""
        with open(copy_of("OFT_LINT_RENDER", os.path.join(SCRIPTS, "lint-render.sh")), encoding="utf-8") as f:
            return f.read()

    def commit(self, side):
        return helpers.git(os.path.join(self.ws, side), "rev-parse", "HEAD")


class ReleaseBase(unittest.TestCase):
    """The plan and keys jobs' base worktree when KIND is release, as it is for every merge queue group and every push
    (the run job's kind).  The keys job's elsewhere step (plan-elsewhere.sh) holds a pinned tree's deferral to the pass
    rows of the base's dev/stream/data/corpus-checks.tsv, so the worktree's sparse set must take that file, or each
    queued pinned tree answers that the base has no table, defers nothing and runs every check job.  The plan job's
    archive step runs the base's archive_check.py, which starts through the tools bootstrap, so the set takes the
    bootstrap, its decision module and the list it reads too, and the keys job makes its base as the plan job does.  The
    patterns are the release branch's own `git -C base sparse-checkout set` command of each job's base step
    (base_sets); a proof library is the control, which they leave out."""

    def test_the_release_kind_base_worktree_takes_the_corpus_check_table(self):
        doc = pr_yml(self)
        for job, made in (("plan", lambda s: s.get("id") == "base"),
                          ("keys", lambda s: str(s.get("name", "")).startswith("the base worktree"))):
            [run] = [s["run"] for s in doc["jobs"][job]["steps"] if made(s)]
            release = run.split('if [ "$KIND" = release ]; then\n', 1)[1].split("\nelse\n", 1)[0]
            sets = base_sets(release)
            self.assertEqual(len(sets), 1, release)
            words = sets[0]
            cone = "--no-cone" not in words
            patterns = [w for w in words if not w.startswith("--")]
            for path, want in (("dev/stream/data/corpus-checks.tsv", True),
                               (".github/scripts/pr/plan-elsewhere.sh", True),
                               ("tools/oft/pack.py", True), ("dev/stream/bin/ossv_tools_bootstrap.py", True),
                               ("dev/stream/bin/ossv_tools_decision.py", True),
                               ("dev/stream/submission-tools.txt", True),
                               ("control: projects/p/h/proofs/lib/A.v", False)):
                with self.subTest(job=job, path=path):
                    self.assertIs(takes(cone, patterns, path.split(": ")[-1]), want, patterns)


def copy_of(variable, default):
    """The file a negative control names in the environment variable VARIABLE, else DEFAULT: the cases of ReviewLock
    and ElsewhereTable run against another copy of a file this checkout holds."""
    return os.environ.get(variable) or default


@unittest.skipUnless(os.path.isfile(os.path.join(SCRIPTS, "plan-elsewhere.sh")),
                     "no .github/scripts/pr/plan-elsewhere.sh beside tools/oft")
class ElsewhereTable(unittest.TestCase):
    """plan-elsewhere.sh's deferral of a pin that defers a check, by what the base's tree lists (spec v99 R5, check
    c34).  The script runs as pr.yml's elsewhere step runs it (bash --noprofile --norc -eo pipefail), in a workspace
    whose base/ is a git repository, as the plan job's base is a worktree of the base commit.  Where the base's tree
    lists no dev/stream/data/corpus-checks.tsv, as theorem-labs/oss-verify-proofs's does not (its release cut removes
    dev/stream/), a deferred pin with a check_of_record line defers the planned parts.  Where it lists the table, a
    pass row of each planned part at its key defers them and nothing else does.  A table that the tree lists and a
    sparse checkout lacks, and a tree git cannot read, defer nothing.  Where the script runs as a pr.yml from before
    QUEUED ran it (head/'s own copy, with no QUEUED and no PLANNED_UNITS), a pull request's run answers as with no
    merge queue after it; the control is QUEUED true.  Negative controls: OFT_PLAN_ELSEWHERE names another copy of the
    script, such as internal main's (which defers nothing where the tree lists no table), or one that takes the pin's
    line wherever the tree lists the table."""

    TABLE = "dev/stream/data/corpus-checks.tsv"
    RECORD = "a VM run of every part of the tree at the merge commit"
    HEADER = "run\trun_commit\tunit\tkey\tjob\tresult"
    UNITS = ("zlib/checksum_fuzzer", "json/fuzzer-parse_bjdata")
    # the rows the table held when the corpus_rows job came (#2636): the script reads only the rows after them, and
    # each case gives it the count and the sha256 of these in place of the real ones
    BEFORE = [("old/fuzz_old", "d" * 64, "pass")]
    GIT = ["git", "-c", "user.name=t", "-c", "user.email=t@x", "-c", "commit.gpgsign=false", "-c", "gc.auto=0"]
    # the elsewhere step's run of a pr.yml from before QUEUED, word for word: it runs head/'s own copy of the script
    HEAD_COPY_RUN = ('exec bash --noprofile --norc -eo pipefail '
                     '"$GITHUB_WORKSPACE/head/.github/scripts/pr/plan-elsewhere.sh"')

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-elsewhere-table-")
        self.addCleanup(self._tmp.cleanup)
        self.ws = self._tmp.name
        self.runner, self.bin = os.path.join(self.ws, "runner"), os.path.join(self.ws, "bin")
        for d in (self.runner, self.bin):
            os.mkdir(d)
        # the runner's `python`, which the step runs; this box may have none on PATH
        with open(os.path.join(self.bin, "python"), "w", encoding="utf-8") as f:
            f.write('#!/bin/sh\nexec %s "$@"\n' % shlex.quote(sys.executable))
        os.chmod(os.path.join(self.bin, "python"), 0o755)
        self.keys = {unit: ("%s-key" % unit).encode().hex().ljust(64, "0")[:64] for unit in self.UNITS}
        self.env = dict(os.environ, PATH=self.bin + os.pathsep + os.environ["PATH"], GITHUB_WORKSPACE=self.ws,
                        RUNNER_TEMP=self.runner, GITHUB_OUTPUT=os.path.join(self.runner, "output"),
                        GITHUB_STEP_SUMMARY=os.path.join(self.runner, "summary"), GITHUB_REPOSITORY="acme/proofs",
                        GH_TOKEN="t", BASE="f" * 40, ROUTED="true", GROUP_HEAD="b" * 40, PR="7", PR_HEAD="",
                        REF_NAME="gh-readonly-queue/main/pr-7-" + "f" * 40, VM_EVIDENCE_BY="sjawhar-agent[bot]",
                        GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", PYTHONDONTWRITEBYTECODE="1",
                        # the plan step's count of the units it planned, and no merge queue after a pull request's
                        # run, as pr.yml's elsewhere step gives the script both (its `no` writes the count as `units`)
                        PLANNED_UNITS=str(len(self.UNITS)), QUEUED="false",
                        # git looks for base/'s repository no higher than this workspace
                        GIT_CEILING_DIRECTORIES=os.path.dirname(self.ws))

    def git(self, *args):
        subprocess.run([*self.GIT, "-C", os.path.join(self.ws, "base"), *args], check=True, capture_output=True,
                       env=self.env)

    @staticmethod
    def cells(unit, key, result):
        return ("qc-test-r1", "0" * 40, unit, key, "farm/20261120t092614z-64cf2f", result)

    def passes(self, **other):
        """A `pass` row of each unit at the key its planned part has, but for a unit `other` gives a (key, result) of
        its own, or None for no row."""
        rows = {u: (self.keys[u], "pass") for u in self.UNITS}
        rows.update(other)
        return [(u,) + row for u, row in rows.items() if row is not None]

    def base(self, rows=None, sparse=False, repository=True, commit=True):
        """base/, as the plan job's worktree of the base commit has it.  Its tree lists the corpus check table with
        `rows` after the rows from before the job when rows is a list, and lists none when it is None; `sparse` leaves
        the table's directory out of the checkout (a sparse checkout); `repository` False leaves base/ no git
        repository, with the table on disk when rows is given, and `commit` False leaves the repository no commit."""
        base = os.path.join(self.ws, "base")
        shutil.rmtree(base, ignore_errors=True)       # the last case's, which a failed assertion left
        os.makedirs(os.path.join(base, "other"))
        with open(os.path.join(base, "other", "file"), "w", encoding="utf-8") as f:
            f.write("a file of the base\n")
        if rows is not None:
            os.makedirs(os.path.join(base, "dev", "stream", "data"))
            with open(os.path.join(base, self.TABLE), "w", encoding="utf-8") as f:
                f.write("# a stand-in corpus check table\n%s\n" % self.HEADER)
                f.write("".join("\t".join(self.cells(*row)) + "\n" for row in self.BEFORE + list(rows)))
        if repository:
            subprocess.run(["git", "init", "-q", "-b", "main", base], check=True, env=self.env)
            if commit:
                self.git("add", "-A")
                self.git("commit", "-q", "-m", "the base")
                if sparse:
                    self.git("sparse-checkout", "set", "--cone", "other")
        os.symlink(os.path.join(REPO, "tools"), os.path.join(base, "tools"))

    def step(self, event="pull_request", deferred="true", record=None, plan=True):
        """The script over the plan of a build part of each of UNITS to check, as the elsewhere step runs it with the
        plan job's answers `deferred` and `record` (RECORD unless given); the outputs it wrote, what it said (its
        output and its summary), the plan file's text, and its exit status.  A draft is what a pull request's run goes
        on to, when nothing defers its parts, and a merge queue group with no changed path is what a group goes on to:
        each answers `false`, as the step does for a change it does not defer."""
        with open(copy_of("OFT_PLAN_ELSEWHERE", os.path.join(SCRIPTS, "plan-elsewhere.sh")), encoding="utf-8") as f:
            text = f.read()
        # the two constants that name the rows from before the job, in place of the real ones
        before = "".join("\t".join(self.cells(*row)) + "\n" for row in self.BEFORE)
        for name, real, given in (("before_job_rows", r"[0-9]+", str(len(self.BEFORE))),
                                  ("before_job_sha256", r"[0-9a-f]{64}", hashlib.sha256(before.encode()).hexdigest())):
            text, n = re.subn(r"(?m)^(\s*%s=)%s$" % (name, real), lambda m, given=given: m.group(1) + given, text)
            self.assertEqual(n, 1, name)
        script = os.path.join(self.ws, "step.sh")
        with open(script, "w", encoding="utf-8") as f:
            f.write(text)
        output, said, plan_file, rc = self.run_script([script], GITHUB_EVENT_NAME=event, HOLD="draft",
                                                      DEFERRED=deferred,
                                                      CHECK_OF_RECORD=self.RECORD if record is None else record)
        return dict(line.split("=", 1) for line in output.splitlines() if "=" in line), said, plan_file, rc

    def run_script(self, args, cluster=None, unset=(), **env):
        """bash --noprofile --norc -eo pipefail with the words `args`, as the elsewhere step runs its script, in the
        workspace, over the plan of a build part of each of UNITS to check (`cluster`, when given, is the one unit of
        the plan's `cluster`), with the case's environment less the names in `unset` and with `env`: the outputs
        file's text, what the script said (its output and its summary), the plan file's text, and its exit status."""
        with open(os.path.join(self.runner, "plan.json"), "w", encoding="utf-8") as f:
            json.dump({"all": False, "units": list(self.UNITS), "check_units": list(self.UNITS), "jobs": [],
                       **({"cluster": {cluster: "its hosted check took 300 minutes, over the 240 a job may take"}}
                          if cluster else {}),
                       "parts": [{"unit": u, "part": "build", "key": self.keys[u], "check": True,
                                  "why": "changed: proofs"} for u in self.UNITS]}, f)
        for name in ("output", "summary"):
            open(os.path.join(self.runner, name), "w").close()
        env = dict({k: v for k, v in self.env.items() if k not in unset}, **env)
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", *args], cwd=self.ws, env=env,
                           capture_output=True, text=True)
        read = {}
        for name in ("output", "summary", "plan.json"):
            with open(os.path.join(self.runner, name), encoding="utf-8") as f:
                read[name] = f.read()
        return read["output"], r.stdout + r.stderr + read["summary"], read["plan.json"], r.returncode

    def assertChecksHere(self, outputs, said, plan, rc, because=None):
        """The planned parts are checked here: the step answers false, leaves the plan file as it was, and (because)
        says what defers nothing."""
        self.assertEqual((rc, outputs.get("checked_elsewhere")), (0, "false"), said)
        self.assertNotIn("checked_elsewhere_note", outputs)
        self.assertIn('"parts"', plan)
        if because:
            self.assertIn("which defers nothing: " + because, said)

    def test_a_base_tree_that_lists_no_corpus_table_defers_a_deferred_pin_on_its_line(self):
        """The planned parts are deferred on the pin's check_of_record line: the step answers true with a note that
        names the line, empties the plan file (so no check job and no fetch-drafts leg has a group to start), and
        says so in its notice and its summary.  base/ has no dev/stream/ on disk either, as a public checkout has
        none."""
        for event in ("pull_request", "merge_group"):
            with self.subTest(event=event):
                self.base()
                self.assertFalse(os.path.exists(os.path.join(self.ws, "base", "dev")))
                outputs, said, plan, rc = self.step(event=event)
                self.assertEqual((rc, outputs.get("checked_elsewhere"), plan), (0, "true", ""), said)
                self.assertIn(self.RECORD, outputs["checked_elsewhere_note"])
                self.assertIn("lists no dev/stream/data/corpus-checks.tsv", outputs["checked_elsewhere_note"])
                self.assertIn("::notice::", said)
                self.assertIn("no check job runs here", said)
                self.assertIn("### no part is checked here: the tree the base pins for a deferred check", said)
                self.assertNotIn("which defers nothing", said)

    def test_a_pin_that_defers_nothing_is_checked_here_where_the_base_lists_no_corpus_table_too(self):
        """The controls of the case above: a plan step that did not answer deferred (the pin names another tree) leaves
        the parts to be checked here, and a deferred pin with no check_of_record line fails the step, whatever the
        base lists."""
        self.base()
        self.assertChecksHere(*self.step(deferred="false"))
        outputs, said, plan, rc = self.step(record="")
        self.assertEqual(rc, 1, said)
        self.assertIn("::error::a deferred check with no check of record", said)
        self.assertNotIn("checked_elsewhere", outputs)

    def test_a_base_tree_that_lists_the_corpus_table_defers_only_on_pass_rows_at_each_planned_part_s_key(self):
        """The rule of internal pull request #3606, as it was: with the table listed, the pin's line alone defers
        nothing, and the planned parts are deferred when each has a `pass` row at its key.  The first case is the
        control, which defers; the others are a pass row for one part only, a `fail` row, a row at another key and no
        row at all."""
        for case, rows, deferred, because in (
                ("control: a pass row of each planned part at its key", self.passes(), True, None),
                ("a pass row of one part only", self.passes(**{self.UNITS[1]: None}), False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[1], self.keys[self.UNITS[1]])),
                ("a fail row", self.passes(**{self.UNITS[0]: (self.keys[self.UNITS[0]], "fail")}), False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[0], self.keys[self.UNITS[0]])),
                ("a row at another key", self.passes(**{self.UNITS[0]: ("e" * 64, "pass")}), False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[0], self.keys[self.UNITS[0]])),
                ("a table with no row after those from before the job", [], False,
                 "%s has no pass row at its key here, %s" % (self.UNITS[0], self.keys[self.UNITS[0]]))):
            for event in ("pull_request", "merge_group"):
                with self.subTest(case=case, event=event):
                    self.base(rows)
                    outputs, said, plan, rc = self.step(event=event)
                    if deferred:
                        self.assertEqual((rc, outputs.get("checked_elsewhere"), plan), (0, "true", ""), said)
                        self.assertEqual(
                            outputs["checked_elsewhere_note"],
                            "the base's dev/stream/data/corpus-checks.tsv: 2 planned part(s), each with a pass row at "
                            "its key here, of the run(s) qc-test-r1 (the migration pin's check of record: %s)"
                            % self.RECORD)
                    else:
                        self.assertChecksHere(outputs, said, plan, rc, because)
                        self.assertNotIn("lists no dev/stream/data", said)

    def test_a_table_the_tree_lists_and_a_sparse_checkout_lacks_is_still_a_refusal(self):
        """The tree is read with git ls-tree, not with a file test: a table that the base's tree lists and its
        checkout leaves out (as pr.yml's sparse base does for a path it does not take) is no tree without a table,
        and defers nothing.  The control is the same tree checked out in full, which defers on its pass rows."""
        for case, sparse, deferred in (("control: the table is checked out", False, True),
                                       ("a sparse checkout lacks the table", True, False)):
            with self.subTest(case=case):
                self.base(self.passes(), sparse=sparse)
                self.assertEqual(os.path.exists(os.path.join(self.ws, "base", self.TABLE)), not sparse)
                listed = subprocess.run(["git", "-C", os.path.join(self.ws, "base"), "ls-tree", "HEAD", "--",
                                         self.TABLE], capture_output=True, text=True, env=self.env).stdout
                self.assertIn(self.TABLE, listed)
                outputs, said, plan, rc = self.step()
                if deferred:
                    self.assertEqual((rc, outputs.get("checked_elsewhere"), plan), (0, "true", ""), said)
                else:
                    self.assertChecksHere(outputs, said, plan, rc, "the base has no " + self.TABLE)
                    self.assertNotIn("lists no dev/stream/data", said)

    def test_a_base_tree_git_cannot_read_defers_nothing(self):
        """git cannot list the base's tree (base/ is no repository, or has no commit to list): that is no tree without
        a table, so it defers nothing, whether or not a table is on disk."""
        for case, kw in (("base/ is no repository", dict(rows=[], repository=False)),
                         ("base/ is no repository, and has no table", dict(repository=False)),
                         ("a repository with no commit", dict(commit=False))):
            with self.subTest(case=case):
                self.base(**kw)
                self.assertChecksHere(*self.step(), "the base's tree cannot be read for its corpus check table")

    def test_under_a_pr_yml_from_before_queued_a_pull_request_s_run_answers_as_with_no_merge_queue_after_it(self):
        """OSSV-664's R20, check C24: an older pr.yml, from before QUEUED, runs head/'s own copy of the script
        (HEAD_COPY_RUN) with neither QUEUED nor PLANNED_UNITS set.  Here a pull request's run gets past the read of
        QUEUED (no draft, and head/'s merge commit merges the event's head) and refuses its markers for a changed path
        a check reads, with a unit of the plan's `cluster`.  With no PLANNED_UNITS, it answers with QUEUED unset as
        with QUEUED false: exit 0, the same outputs and the same plan file, every unit kept.  The control is QUEUED
        true, which leaves the cluster's unit out of the plan and names it in `cluster_skipped`, so the comparison can
        fail.  Negative control: OFT_PLAN_ELSEWHERE names main's script before this change, which fails each case:
        with QUEUED unset at its read of QUEUED (`QUEUED: unbound variable`), and with QUEUED false or true at its read
        of PLANNED_UNITS (`PLANNED_UNITS: unbound variable`)."""
        cluster = self.UNITS[0]
        self.base()
        # head/: the change, which carries the script, and the merge commit of it the plan keyed
        head = os.path.join(self.ws, "head")
        os.makedirs(head)
        helpers.git_repo(head)
        helpers.git(head, "checkout", "-q", "-b", "change")
        os.makedirs(os.path.join(head, ".github", "scripts", "pr"))
        shutil.copyfile(copy_of("OFT_PLAN_ELSEWHERE", os.path.join(SCRIPTS, "plan-elsewhere.sh")),
                        os.path.join(head, ".github", "scripts", "pr", "plan-elsewhere.sh"))
        pr_head = helpers.git_commit(head, "the change")
        helpers.git(head, "checkout", "-q", "main")
        helpers.git(head, "merge", "-q", "--no-ff", "-m", "the merge", "change")
        with open(os.path.join(self.runner, "changed.txt"), "w", encoding="utf-8") as f:
            f.write(".github/scripts/pr/plan-elsewhere.sh\n")

        def run(**queued):
            """Pull request 7's run, no draft and with no deferred pin, under a pr.yml that sets no PLANNED_UNITS, and
            no QUEUED unless `queued` gives it."""
            return self.run_script(["-c", self.HEAD_COPY_RUN], cluster, ("QUEUED", "PLANNED_UNITS"),
                                   GITHUB_EVENT_NAME="pull_request", PR_HEAD=pr_head, HOLD="none", DEFERRED="false",
                                   CHECK_OF_RECORD="", **queued)

        unset, false, queued = run(), run(QUEUED="false"), run(QUEUED="true")
        for case, (outputs, said, plan, rc) in (("QUEUED unset", unset), ("QUEUED false", false),
                                                ("control: QUEUED true", queued)):
            with self.subTest(case=case):
                self.assertEqual(rc, 0, said)
                self.assertIn("the checks run here: 1 changed path(s) a check reads", said)
                self.assertIn("checked_elsewhere=false", outputs.splitlines(), said)
        both = "QUEUED unset:\n%s\nQUEUED false:\n%s" % (unset[1], false[1])
        self.assertEqual((unset[0], unset[2]), (false[0], false[2]), both)
        self.assertIn("cluster_skipped=", unset[0].splitlines(), both)
        self.assertEqual(json.loads(unset[2])["units"], list(self.UNITS), both)
        outputs, said, plan, _rc = queued
        self.assertIn("cluster_skipped<<end-of-cluster-skipped\n%s\ta deferred check in tools/oft/migration-pin.yaml\n"
                      % cluster, outputs, said)
        self.assertEqual(json.loads(plan)["units"], list(self.UNITS[1:]), said)


if __name__ == "__main__":
    unittest.main()
