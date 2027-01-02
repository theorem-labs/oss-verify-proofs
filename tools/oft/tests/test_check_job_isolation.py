"""What pr.yml's check job holds and takes besides the change's proofs, read from the workflow files (Dispatch issue
OSSV-909, R1).  The check job compiles the change's own proofs, so the change's code runs in it with the job's token:
the job holds contents: read and packages: read alone (a); no job of pr.yml can cancel a run, lint, check and made_from
among them (b); the check job's one Actions cache step restores main's object store before its checkout, and no step of
it saves an entry (c); and it downloads each draft binary itself, by the id of the artifact its own fetch-drafts leg
uploaded, never by a name that another job of the run can upload under (e).  No job of pr.yml, of release-check.yml,
of ci.yml in this repository's checkout, or of a workflow they call holds id-token: write unless ID_TOKEN_ALLOWED names
it with the reason it runs no file of the change (d); pr.yml's corpus_rows job compares keys.checker of the base and of
the head before it signs in (f).

In this repository pr.yml's job check_route checks each leg's build parts as a Job of the build cluster, through its
internal local action, which calls agent-infra's CI route (Dispatch issue OSSV-1011, R3).  The route job holds
contents: read and id-token: write alone (a), restores no Actions cache, in its steps or in its local action (c), takes
each draft binary by the id of its leg's artifact (e), and is named in ID_TOKEN_ALLOWED (d); and no token reaches the
inputs or the command the route gives the Job (g).

GitObjectsStoreTest holds where the object store of main that images.yml keeps is saved and restored, and what it
holds (Dispatch issue OSSV-1117).

CiYmlWorkflowTest and CiYmlExpressionsTest hold ci.yml, the new workflow of OSSV-1393's stage 1 (Dispatch issue
OSSV-1395, task t1-ci), with stage 2's container job (OSSV-1396): each job's grant (CI_GRANTS), the order of its first
steps and the base each job takes, its if: conditions and the jobs that run for each event, and each
line that calls a CI command, read by that command's own parser.  ci.yml is internal and the release's cut removes it,
so they skip where it is not there; they read it with helpers.workflow_yaml(), since it holds aliases.

Each test reads the workflows from WORKFLOWS when it starts, so that a control can point it at an edited copy."""
import contextlib
import copy
import importlib.util
import io
import itertools
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

from oft import yamlio
from oft.tests.helpers import (GH_FUNCTIONS, INTERNAL, NO_HOME, NO_PR_YML, PUBLIC, REPO, child_environment, gh_text,
                               gh_value, git, git_commit, git_repo, with_scripts, workflow_yaml)
from oft.tests.test_facts_review_gate import evaluate

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/buck2/python/workflow_yaml.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/.github/actions",
    "/.github/scripts/pr",
    "/.github/workflows",
    "/workflow_steps/lps-pin",
)
TEST_NAMED = (
    "/.github",
    "/buck2",
    "/dev",
    "/tools",
    "/tools/oft/check.py",
    "/tools/oft/lint.py",
    ".",
)
NO_ACTION_SKIP_REASONS = ("no git",)
CUT_SKIP_REASONS = (
    "no dev/stream/: the public repository, whose pr.yml the cut made without the route jobs",
    "no .github/workflows/ci.yml or buck2/internal/ to plant",
    "no .github/workflows/ci.yml or buck2/internal/: the internal repository alone has them",
    "no .github/workflows/pr.yml beside tools/oft",
)

# The folder every read of a workflow goes through; the folder two levels above it is the root with_scripts reads
# .github/scripts/pr/ from
WORKFLOWS = os.path.join(REPO, ".github", "workflows")
# {"<workflow file>/<job>": "<why it runs no file of the change>"}: the jobs that may hold id-token: write.  A job that
# needs it is added here with its reason; the reading below stays as it is.
ID_TOKEN_ALLOWED = {
    "pr.yml/corpus_rows": "it signs in to read the runs' bucket; the check after the sign-in is the base's copy, and it "
                          "runs a row commit's own keys.py only when that commit's keys.checker is the base's, the "
                          "head's or one of the base line's, and the step before the sign-in fails a head whose "
                          "keys.checker is not the base's (reading (f)), so every key code it runs is the base's or "
                          "main's",
    "pr.yml/check_route": "the route signs in with it as ci-route@ to make the leg's Job (OSSV-1011): its runner runs "
                          "the base's code and the tools that the plan named, the base's or the change's own only "
                          "where the base's migration pin names them by digest, and the change's proofs reach the Job "
                          "as data",
    "ci.yml/merge-group": "it only calls main's native-merge-group.yml, whose job client has the entry below",
    "native-merge-group.yml/client": "it signs in with the code of the workflow's own commit, and the base's command, "
                                     "which builds the change, runs in a sandbox that holds neither the job's token "
                                     "request nor a sign-in",
}

# The route job (OSSV-1011), and the local action it calls from the base's checkout.  The cut strips the job from
# pr.yml (its marked blocks) and removes the action, and removes dev/stream/ with them (release_tree.INTERNAL), so the
# cases of the route job skip in a checkout without dev/stream/: the public repository's.  A checkout of this
# repository without the job fails them.
ROUTE_JOB = "check_route"
# the job that reads the route jobs' restarts after them, in the same marked block
ROUTE_RESTARTS = "check_route_restarts"
ROUTE_ACTION = ".github/actions/check-route"
ROUTE_HERE = os.path.isdir(os.path.join(REPO, "dev", "stream"))
NO_ROUTE = CUT_SKIP_REASONS[0]
# ci.yml, the new workflow, and buck2/internal/, the CI commands that
# its lines call, are internal too, and the release's cut removes both, so each of ci.yml's entries below applies only
# where both exist
CI = os.path.join(WORKFLOWS, "ci.yml")
CI_FOLDER = os.path.join(REPO, "buck2", "internal", "ci")
PROXY_FOLDER = os.path.join(REPO, "buck2", "internal", "proxy")
CI_HERE = os.path.exists(CI) and os.path.isdir(CI_FOLDER) and os.path.isdir(PROXY_FOLDER)
# pr.yml where this tree has it, so that a case that reads other workflows beside it reads those in any tree
PR_YML_HERE = ("pr.yml",) if os.path.exists(os.path.join(WORKFLOWS, "pr.yml")) else ()
# the workflows an event starts whose jobs (d) reads, each with every workflow it calls
STARTED = PR_YML_HERE + ("public-ci.yml", "release-check.yml") + (("ci.yml",) if CI_HERE else ())
# {"ci.yml/<job>": {"<scope>: <level>": "<why>"}}: each job's permissions in ci.yml, exactly
# (CiYmlWorkflowTest.test_each_job_holds_its_grant_exactly)
CI_GRANTS = {
    "ci.yml/plan": {"contents: read": "step b's reads of the merge commit, the base's and the head's sparse "
                                      "checkouts, and a merge group's wheels from the pre-release pinned-inputs-v1"},
    "ci.yml/drafts": {"contents: write": "the draft assets, which no other scope sees: it is the fourth caller of "
                                         "the fetch-drafts.yml entry of CI rule 9 (ci-rules.md v427), for a pull "
                                         "request, a push to main and a merge group; it fetches drafts before any "
                                         "copyleft check, as pr.yml's fetch-drafts does only after lint, which is "
                                         "harmless here because the repository is private and the release's cut "
                                         "removes ci.yml"},
    "ci.yml/build": {"contents: read": "step b's reads, the merge commit's parents that run.py base reads, the "
                                       "checkouts, s-copy's fetch of the head's blobs, and the base's fetch code, "
                                       "run.py fetch, the beside of run.py start and the rewrite of a lost archive by "
                                       "run.py finish, whose git takes it for this repository's fixed "
                                       "commits alone",
                     "actions: read": "its own run alone: its jobs list, where run.py base and start read the plan "
                                      "job's conclusion, since build runs beside it, and beside's reads of the run's "
                                      "artifacts list and download of each draft's artifact as it comes",
                     "pull-requests: read": "the labels of this pull request, which run.py start reads once: with "
                                            "all-targets the run builds the targets of its own values too"},
    "ci.yml/build-main": {"contents: read": "build's, for its steps: run.py fetch, the beside of run.py start and "
                                            "run.py finish run the base's fetch code",
                          "actions: read": "build's, for its steps"},
    "ci.yml/ratchet": {"contents: read": "the checkout of main, and ratchet.py job's: its read of the merge commit, "
                                         "its checkouts of the base and of a commit that it builds itself, and that "
                                         "build's s-copy, run.py fetch, start and finish, as the build job's",
                       "actions: read": "its own run: the record of its build job; and the side of the base, which "
                                        "main's run at the base's commit left"},
    "ci.yml/ratchet-main": {"contents: read": "the checkout of the push, ratchet_main.py's checkouts of earlier "
                                              "commits of main, and its reads of the commits and of their pull "
                                              "requests",
                            "actions: read": "the sides and the verdicts that the pushes of earlier commits left, and "
                                             "the records of their builds",
                            "pull-requests: write": "the comment on each pull request since the last verdict, where a "
                                                    "chain is longer"},
    **dict.fromkeys(("ci.yml/ratchet-group", "ci.yml/ratchet-report"), {
        "contents: read": "the checkout of the group's base, and ratchet.py group's read of the head's commit",
        "actions: read": "the side or the record of this run's build, and the side of the base, which main's run at "
                         "the base's commit or the base's own merge group left"}),
    "ci.yml/post": {"checks: write": "the whole build check",
                    "actions: read": "its own run alone: the run, its attempt, its jobs, its artifacts and their "
                                     "download, under the ci.yml entry's condition 3 (ci-rules.md v431)",
                    "contents: read": "step b's reads and the contents API's read of fetch_module.py at the base"},
    "ci.yml/container-cases": {"contents: read": "step b's read of the merge commit, the contents API's read of "
                                                 "fetch_module.py at the base, the head's checkout, the cases' "
                                                 "fetch of its history with no blobs, and the wheels and the package "
                                                 "from the pre-release pinned-inputs-v1"},
    "ci.yml/reads": {"contents: read": "step b's reads, the contents API's read of fetch_module.py at the base, and "
                                       "reads.py's fetches of this repository's refs, commits and files, and of "
                                       "the wheels in the pre-release pinned-inputs-v1",
                     "actions: read": "the runs, jobs and artifacts behind the records of publications, which "
                                      "tools/publish/record checks",
                     "deployments: read": "the deployment of each such run, which record checks",
                     "attestations: read": "the attestations of the release images and of the test image",
                     "packages: read": "the manifest of the private test image"},
    "ci.yml/merge-group": {"contents: read": "the native job's checkouts and its stall guard's read of main",
                           "id-token: write": "the native job's sign-in to Google Cloud as the merge queue's account",
                           **{scope + ": read": "what the called workflow's job inputs may ask for, as OSSV-1397's "
                                                "reads need it; the job that builds the change asks for none of them"
                              for scope in ("actions", "attestations", "deployments", "packages")}},
    "ci.yml/graph": {"contents: read": "the base's checkout and the stall guard's read of the run's own commit"},
    "ci.yml/chain": {"actions: read": "the graphs in the artifacts of this merge group's run and of earlier ones",
                     "contents: read": "the read of fetch_module.py, and that module's own read, at the base"},
    "ci.yml/build-files": {"contents: read": "the head's checkout"},
    "ci.yml/gate": {"contents: read": "step b's read of the merge commit and the contents API's read of fetch_module.py "
                                      "at the base",
                    "pull-requests: read": "main_gate.py's read of the pull request's labels"},
}
# the same job but for what starts it and the labels, which decide the head's build alone
# (buck2/internal/ci/tests/test_ci_yml.py's build_start_problems)
CI_GRANTS["ci.yml/second"] = {scope: why for scope, why in CI_GRANTS["ci.yml/build"].items()
                              if scope != "pull-requests: read"}
# a step's call of a local action, from this checkout or from the base's (the job's base/ worktree)
LOCAL_ACTION = re.compile(r"\./(?:base/)?(\.github/actions/[A-Za-z0-9_.-]+)")
# the step of the route job that packs the Job's inputs and writes its command (OSSV-1011, I2)
PR_INPUTS = re.compile(r"ossv-verdicts[\"']?\s+pr-inputs\b")
# the secrets context, whatever follows its name, in the text of a value or of a job; buck2/internal/ci/tests/
# test_ci_jobs.py, which reads ci.yml's container job with the same pattern, holds the two equal
SECRETS = re.compile(r"(?:\\[nrt]|\b)secrets\b", re.IGNORECASE)
# what carries the job's token or a secret into a value: (g) holds the Job's inputs and command free of each.  SECRETS
# leaves the token out, since jobs that it reads may hold it: the store's rule and ci.yml's container job
CREDENTIAL = re.compile(SECRETS.pattern + r"|\bgithub\s*(?:\.\s*token\b|\[\s*'token'\s*\])|\btoJSON\s*\(\s*github\s*\)"
                        r"|\bGH_TOKEN\b|\bGITHUB_TOKEN\b", re.IGNORECASE)

# A token's grant as GitHub reads a permissions value: (the level of each scope it does not name, {scope: level}), each
# level an index of LEVELS.  A mapping sets every scope it does not name to none; write-all writes every scope, id-token
# among them; read-all reads every scope.
# https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#permissions
LEVELS = ("none", "read", "write")
NONE, READ, WRITE = range(len(LEVELS))
# the jobs reading (b) names: three of those that run the change's code, which held actions: write for the merge
# queue's watch until Dispatch issue INFRA-5358
THE_THREE = ("lint", "check", "made_from")
# a call of a workflow of this repository: of the caller's own commit, or of main's copy, for which the tests read this
# tree's file, the copy that main holds after the merge
CALL = re.compile(r"(?:\./(?!.*@)|%s/(?=.*@main$))\.github/workflows/([A-Za-z0-9_.-]+\.ya?ml)(?:@main)?"
                  % re.escape(INTERNAL))
# GitHub runs a chain of at most ten workflows; a deeper one is a loop or a mistake
MAX_CHAIN = 10
CACHE = re.compile(r"actions/cache(?:/restore|/save)?@", re.IGNORECASE)
PLACE_DRAFTS = re.compile(r"(?:^|/)place-drafts(?:@.*)?$")
DOWNLOAD = "actions/download-artifact@"
# v8.0.2, the one download-artifact tools/enroll/tests/test_ci.py allows in a workflow
DOWNLOAD_PIN = "9000827ccba6bdab643e8b6fd33ac0654aef8333"
IDS_OF_A_STEP = re.compile(r"\$\{\{\s*steps\.([A-Za-z_][A-Za-z0-9_-]*)\.outputs\.ids\s*\}\}")
DRAFT_IDS = re.compile(r"\bneeds\.draft_ids\.outputs\.ids\b")
FETCH_DRAFTS_RESULT = re.compile(r"needs(?:\.fetch-drafts|\[\s*'fetch-drafts'\s*\])\.result")
# the sign-in step of pr.yml's corpus_rows job, and the step before it that holds keys.checker of the head to the base's
AUTH = re.compile(r"google-github-actions/auth@")
CHECKER_GATE = "keys.checker of this head is the base's, before the sign-in"


def grant(value):
    """VALUE, a permissions value, as a grant; None when GitHub would not accept it."""
    if value == "write-all":
        return WRITE, {}
    if value == "read-all":
        return READ, {}
    if isinstance(value, dict) and all(isinstance(v, str) and v in LEVELS for v in value.values()):
        return NONE, {scope: LEVELS.index(v) for scope, v in value.items()}
    return None


def level(given, scope):
    return given[1].get(scope, given[0])


def capped(given, cap):
    """GIVEN within CAP, scope by scope: a called workflow's job never holds more than the job that calls it."""
    return min(given[0], cap[0]), {s: min(level(given, s), level(cap, s)) for s in set(given[1]) | set(cap[1])}


def label(step, i):
    return step.get("name") or step.get("id") or step.get("uses") or "#%d" % i


class PrCheckIsolationWorkflowTest(unittest.TestCase):
    def setUp(self):
        self.folder = WORKFLOWS
        self.docs, self.nodes = {}, {}

    def workflow(self, name):
        """The workflow file NAME of the folder, each step that runs a script of .github/scripts/pr/ given that
        script's text; the test skips where NAME is a pr.yml that this tree lacks."""
        if name == "pr.yml" and not PR_YML_HERE:
            self.skipTest(NO_PR_YML)
        if name not in self.docs:
            self.docs[name] = with_scripts(workflow_yaml().load_file(os.path.join(self.folder, name)),
                                           root=os.path.dirname(os.path.dirname(self.folder)))
        return self.docs[name]

    def job(self, workflow, name):
        jobs = self.workflow(workflow).get("jobs") or {}
        if name not in jobs:
            self.fail("%s has no job %s" % (workflow, name))
        return jobs[name]

    def at(self, workflow, *keys):
        """`<workflow>:<line>` of the key at KEYS (mapping keys, and indexes of a list) in the file, or of the nearest
        one above it that the file holds."""
        if workflow not in self.nodes:
            with open(os.path.join(self.folder, workflow), encoding="utf-8") as f:
                self.nodes[workflow] = workflow_yaml().compose(f.read())
        node, mark = self.nodes[workflow], None
        for key in keys:
            if isinstance(key, int) and getattr(node, "id", None) == "sequence" and key < len(node.value):
                node = node.value[key]
                mark = node.start_mark
            elif isinstance(key, str) and getattr(node, "id", None) == "mapping":
                pair = next(((k, v) for k, v in node.value if k.value == key), None)
                if pair is None:
                    break
                mark, node = pair[0].start_mark, pair[1]
            else:
                break
        return "%s:%s" % (workflow, mark.line + 1 if mark else "?")

    def held(self, workflow, name, caller=None):
        """(grant, where): the token job NAME of WORKFLOW runs with, as GitHub gives it (its own permissions, else its
        workflow's), and where the file says so (the keys of that block).  CALLER, for a called workflow, is the grant
        of the job that calls it, which a job of it inherits when neither it nor its workflow has a block, and which
        caps it when one has.  The grant is None for a job of a workflow an event starts that has no block at either
        level: it runs with the repository's default token, which no file shows."""
        doc, job = self.workflow(workflow), self.job(workflow, name)
        if "permissions" in job:
            given, where = grant(job["permissions"]), ("jobs", name, "permissions")
        elif "permissions" in doc:
            given, where = grant(doc["permissions"]), ("permissions",)
        elif caller is not None:
            return caller, ("jobs", name)
        else:
            return None, ("jobs", name)
        self.assertIsNotNone(given, "%s: %s/%s's permissions are no value GitHub reads" % (
            self.at(workflow, *where), workflow, name))
        return (given if caller is None else capped(given, caller)), where

    def every_job(self):
        """([(chain, workflow, grant, where)], [problem]): each job of the STARTED workflows and of each workflow
        they call, a called workflow's once for each call; CHAIN names each job from the started one down to it,
        `<workflow file>/<job>`.  A problem is a call this test cannot read."""
        found, problems = [], []

        def walk(workflow, caller, chain):
            for name, job in (self.workflow(workflow).get("jobs") or {}).items():
                given, where = self.held(workflow, name, caller)
                here = chain + ("%s/%s" % (workflow, name),)
                found.append((here, workflow, given, where))
                if "uses" not in job:
                    continue
                m = CALL.fullmatch(str(job["uses"]).strip())
                if not m:
                    problems.append("%s: %s calls %r, a workflow this test cannot read" % (
                        self.at(workflow, "jobs", name, "uses"), " > ".join(here), job["uses"]))
                elif len(here) >= MAX_CHAIN:
                    problems.append("%s: %s calls %s deeper than GitHub runs a chain" % (
                        self.at(workflow, "jobs", name, "uses"), " > ".join(here), m.group(1)))
                else:
                    walk(m.group(1), given, here)

        for workflow in STARTED:
            walk(workflow, None, ())
        return found, problems

    def assert_permissions_exactly(self, name, want):
        """pr.yml's job NAME holds exactly the permissions WANT, in a block of its own."""
        job = self.job("pr.yml", name)
        given = job.get("permissions")
        if given == want:
            return
        if not isinstance(given, dict):
            self.fail("%s: pr.yml/%s's permissions are %r, not %r" % (
                self.at("pr.yml", "jobs", name, "permissions"), name, given, want))
        wrong = ["%s: %s: %s" % (self.at("pr.yml", "jobs", name, "permissions", scope), scope, value)
                 for scope, value in given.items() if want.get(scope) != value]
        wrong += ["%s: no %s: %s" % (self.at("pr.yml", "jobs", name, "permissions"), scope, value)
                  for scope, value in want.items() if scope not in given]
        words = " and ".join("%s: %s" % (scope, value) for scope, value in want.items())
        self.fail("pr.yml/%s's permissions are not exactly %s:\n%s" % (name, words, "\n".join(wrong)))

    def test_the_check_job_holds_contents_and_packages_read_alone(self):
        """(a) pr.yml's check job's permissions are exactly contents: read and packages: read: the checkout, and the
        pinned images from ghcr.io.  Its own block, so that no change to the workflow's block widens it."""
        self.assert_permissions_exactly("check", {"contents": "read", "packages": "read"})

    @unittest.skipUnless(ROUTE_HERE, NO_ROUTE)
    def test_the_route_job_holds_contents_read_and_id_token_write_alone(self):
        """(a) for the route job: check_route's permissions are exactly contents: read, for the checkouts, and
        id-token: write, with which the route signs in as its own account.  Its own block, so that no change to the
        workflow's block widens it."""
        self.assert_permissions_exactly(ROUTE_JOB, {"contents": "read", "id-token": "write"})

    @unittest.skipUnless(ROUTE_HERE, NO_ROUTE)
    def test_the_route_restarts_job_holds_actions_read_and_contents_read_alone(self):
        """(a) for the job that reads the route jobs' restarts (check_route_restarts, OSSV-1011's D10): its permissions
        are exactly actions: read, for this run's jobs and their logs, and contents: read, for its checkout of the
        base's tools and programs in this private repository; no id-token and no write.  Its own block, so that no
        change to the workflow's block widens it."""
        self.assert_permissions_exactly(ROUTE_RESTARTS, {"actions": "read", "contents": "read"})

    def test_lint_check_and_made_from_hold_no_actions_write(self):
        """(b) actions: write can cancel this run.  No job of pr.yml holds it, lint, check and made_from, which run the
        change's code, among them: the merge queue's cancels are .github/workflows/dequeued.yml's, which GitHub runs
        from the default branch.  Every job of the file is read, through the workflow's permissions when it has none."""
        jobs = self.workflow("pr.yml").get("jobs") or {}
        self.assertEqual([name for name in THE_THREE if name not in jobs], [], "jobs pr.yml no longer has")
        found = []
        for name in jobs:
            given, where = self.held("pr.yml", name)
            if given is None:
                found.append("%s: pr.yml/%s has no permissions block, nor has its workflow: it runs with the "
                             "repository's default token" % (self.at("pr.yml", *where), name))
            elif level(given, "actions") == WRITE:
                found.append("%s: pr.yml/%s holds actions: write" % (self.at("pr.yml", *where, "actions"), name))
        self.assertEqual(found, [], "jobs of pr.yml that hold actions: write:\n" + "\n".join(found))

    def action_steps(self, rel):
        """The steps of the local action REL, its folder from the top of this checkout (the base's copy at the base);
        None when it has no action.yml."""
        path = os.path.join(os.path.dirname(os.path.dirname(self.folder)), rel, "action.yml")
        if not os.path.isfile(path):
            return None
        return (yamlio.load_file(path).get("runs") or {}).get("steps") or []

    def cache_steps(self, name):
        """([problem], [local action read]): each step of pr.yml's job NAME, and each step of each local action it
        calls (the checkout's own copy, which is the base's copy at the base), that uses actions/cache,
        actions/cache/restore or actions/cache/save."""
        steps = self.job("pr.yml", name).get("steps") or []
        self.assertTrue(steps, "pr.yml/%s has no steps" % name)
        found = ["%s: pr.yml/%s's step %r uses %s" % (self.at("pr.yml", "jobs", name, "steps", i, "uses"), name,
                                                     label(s, i), s["uses"])
                 for i, s in enumerate(steps) if CACHE.match(str(s.get("uses", "")).strip())]
        read = []
        for i, s in enumerate(steps):
            m = LOCAL_ACTION.fullmatch(str(s.get("uses", "")).strip())
            if not m:
                continue
            own = self.action_steps(m.group(1))
            if own is None:
                found.append("%s: pr.yml/%s's step %r uses %s, and there is no %s/action.yml" % (
                    self.at("pr.yml", "jobs", name, "steps", i, "uses"), name, label(s, i), s["uses"], m.group(1)))
                continue
            read.append(m.group(1))
            for j, a in enumerate(own):
                if CACHE.match(str(a.get("uses", "")).strip()):
                    found.append("%s/action.yml: its step %r uses %s" % (m.group(1), label(a, j), a["uses"]))
        return found, read

    def test_the_check_job_restores_only_the_store_before_its_checkout(self):
        """(c) A restore puts the bytes of a cache entry in the check job, which runs the change's code.  images.yml's
        git_objects alone saves the store (GitObjectsStoreTest), and no job of a pull_request or merge_group run saves
        any entry (test_cache_mode.py).  So the one step of pr.yml's check job that uses actions/cache,
        actions/cache/restore or actions/cache/save is an actions/cache/restore of the store: path head/.git, key and
        restore-keys git-objects-v1-, before the job's first actions/checkout.  No step of a local action it calls uses
        one of them."""
        steps = self.job("pr.yml", "check").get("steps") or []
        found, _read = self.cache_steps("check")
        cached = [i for i, s in enumerate(steps) if CACHE.match(str(s.get("uses", "")).strip())]
        # cache_steps lists the job's own steps first, then the steps of the local actions it calls
        self.assertEqual(found[len(cached):], [], "steps of the local actions pr.yml's check job calls that restore or "
                         "save a cache")
        self.assertEqual(len(cached), 1, "steps of pr.yml's check job that restore or save a cache:\n"
                         + "\n".join(found))
        [i] = cached
        restore, given = steps[i], steps[i].get("with") or {}
        where = self.at("pr.yml", "jobs", "check", "steps", i)
        self.assertTrue(str(restore["uses"]).strip().startswith("actions/cache/restore@"),
                        "%s: pr.yml/check's step %r uses %s, which saves too" % (where, label(restore, i),
                                                                             restore["uses"]))
        self.assertEqual({k: str(given.get(k, "")).strip() for k in ("path", "key", "restore-keys")},
                         {"path": "head/.git", "key": STORE_PREFIX, "restore-keys": STORE_PREFIX}, where)
        checkouts = [j for j, s in enumerate(steps) if CHECKOUT.match(str(s.get("uses", "")).strip())]
        self.assertTrue(checkouts, "pr.yml/check has no actions/checkout")
        self.assertLess(i, checkouts[0], "%s: pr.yml/check restores the store after its first checkout" % where)

    @unittest.skipUnless(ROUTE_HERE, NO_ROUTE)
    def test_no_step_of_the_route_job_restores_a_cache(self):
        """(c) for the route job: no step of check_route, nor of its local action .github/actions/check-route, which
        the case reads, uses actions/cache, actions/cache/restore or actions/cache/save."""
        found, read = self.cache_steps(ROUTE_JOB)
        self.assertEqual(found, [], "steps of pr.yml's check_route job that restore or save a cache:\n"
                         + "\n".join(found))
        self.assertIn(ROUTE_ACTION, read, "the local actions of pr.yml/check_route that the case read")

    def test_no_job_holds_id_token_but_the_allowed(self):
        """(d) id-token: write lets a job ask GitHub for an identity token that a cloud trades for its credentials.
        No job of a workflow of STARTED or a workflow they call holds it, but a job ID_TOKEN_ALLOWED names with its
        reason.  Each job's grant is read as
        GitHub gives it: its own permissions, else its workflow's; write-all writes every scope; a called workflow's
        job never holds more than the job that calls it, and with no block of its own or of its workflow inherits that
        job's grant.
        https://docs.github.com/en/actions/reference/workflows-and-actions/reusing-workflow-configurations"""
        self.assertEqual([key for key, why in ID_TOKEN_ALLOWED.items() if not str(why).strip()], [],
                         "entries of ID_TOKEN_ALLOWED with no reason")
        jobs, problems = self.every_job()
        for workflow in STARTED:
            self.assertTrue([chain for chain, *_ in jobs if chain[0].startswith(workflow + "/")],
                            "no job of %s was read" % workflow)
        for chain, workflow, given, where in jobs:
            if given is None:
                problems.append("%s: %s has no permissions block, nor has its workflow: it runs with the "
                                "repository's default token" % (self.at(workflow, *where), " > ".join(chain)))
            elif level(given, "id-token") == WRITE and chain[-1] not in ID_TOKEN_ALLOWED:
                problems.append("%s: %s holds id-token: write" % (self.at(workflow, *where, "id-token"),
                                                                  " > ".join(chain)))
        self.assertEqual(problems, [], "jobs that hold id-token: write and are not allowed it:\n" + "\n".join(problems))

    def draft_problems(self, name):
        """What keeps pr.yml's job NAME from taking each draft binary by its leg's artifact id, [] when nothing does:
        (e)'s reading, which the check job and the route job share."""
        job = self.job("pr.yml", name)
        steps = job.get("steps") or []
        self.assertTrue(steps, "pr.yml/%s has no steps" % name)
        found, downloads = [], []
        for i, s in enumerate(steps):
            uses = str(s.get("uses", "")).strip()
            at = self.at("pr.yml", "jobs", name, "steps", i, "uses")
            if PLACE_DRAFTS.search(uses):
                found.append("%s: step %r uses %s, which downloads each draft by its artifact's name" % (
                    at, label(s, i), uses))
            if uses.lower().startswith(DOWNLOAD):
                downloads.append(i)
                by_name = sorted({"name", "pattern"} & set(s.get("with") or {}))
                if by_name:
                    found.append("%s: step %r downloads by %s" % (at, label(s, i), " and ".join(by_name)))
        if len(downloads) != 1:
            found.append("%s: pr.yml/%s has %d actions/download-artifact steps, not one%s" % (
                self.at("pr.yml", "jobs", name, "steps"), name, len(downloads),
                "".join(" (%s)" % self.at("pr.yml", "jobs", name, "steps", i, "uses") for i in downloads)))
        else:
            i = downloads[0]
            s, at = steps[i], self.at("pr.yml", "jobs", name, "steps", i, "uses")
            if str(s["uses"]).strip() != DOWNLOAD + DOWNLOAD_PIN:
                found.append("%s: the download step uses %s, not %s%s" % (at, s["uses"], DOWNLOAD, DOWNLOAD_PIN))
            ids = (s.get("with") or {}).get("artifact-ids")
            m = IDS_OF_A_STEP.fullmatch(ids.strip()) if isinstance(ids, str) else None
            if not m:
                found.append("%s: the download step's artifact-ids is %r, not ${{ steps.<id>.outputs.ids }}" % (
                    self.at("pr.yml", "jobs", name, "steps", i, "with", "artifact-ids"), ids))
            else:
                earlier = [(j, e) for j, e in enumerate(steps[:i]) if e.get("id") == m.group(1)]
                if not earlier:
                    found.append("%s: no step before the download step has the id %s" % (at, m.group(1)))
                elif not any(DRAFT_IDS.search(str(v)) for v in (earlier[0][1].get("env") or {}).values()):
                    found.append("%s: the env of step %s does not read needs.draft_ids.outputs.ids" % (
                        self.at("pr.yml", "jobs", name, "steps", earlier[0][0]), m.group(1)))
        needs = job.get("needs") or []
        needs = [needs] if isinstance(needs, str) else list(needs)
        if "draft_ids" not in needs:
            found.append("%s: pr.yml/%s needs %s, not draft_ids" % (self.at("pr.yml", "jobs", name, "needs"), name,
                                                                     needs))
        condition = " ".join(str(job.get("if", "")).split())
        if "needs.draft_ids.result" not in condition:
            found.append("%s: pr.yml/%s's if does not read needs.draft_ids.result" % (
                self.at("pr.yml", "jobs", name, "if"), name))
        if FETCH_DRAFTS_RESULT.search(condition):
            found.append("%s: pr.yml/%s's if reads needs.fetch-drafts.result" % (
                self.at("pr.yml", "jobs", name, "if"), name))
        return found

    def test_the_check_job_downloads_each_draft_by_its_leg_s_artifact_id(self):
        """(e) A draft binary comes only from the artifact its own fetch-drafts leg uploaded, found by its id: the
        draft_ids job reads each id from the leg's own log, and an artifact uploaded again under the same name by
        another job of the run gets another id.  So pr.yml's check job uses no place-drafts, which downloads by name,
        and no download by name or pattern; its one actions/download-artifact step is the pinned one and takes
        artifact-ids from an earlier step of the job that reads needs.draft_ids.outputs.ids; the job needs draft_ids
        and its condition reads draft_ids' result, not fetch-drafts'."""
        found = self.draft_problems("check")
        self.assertEqual(found, [], "how pr.yml's check job takes its draft binaries:\n" + "\n".join(found))

    @unittest.skipUnless(ROUTE_HERE, NO_ROUTE)
    def test_the_route_job_downloads_each_draft_by_its_leg_s_artifact_id(self):
        """(e) for the route job: check_route takes the draft binaries its Job's inputs carry as the check job takes
        them, each from the artifact its own fetch-drafts leg uploaded, by the id draft_ids read, and never by a name
        another job of the run can upload under."""
        found = self.draft_problems(ROUTE_JOB)
        self.assertEqual(found, [], "how pr.yml's check_route job takes its draft binaries:\n" + "\n".join(found))

    @unittest.skipUnless(ROUTE_HERE, NO_ROUTE)
    def test_the_route_job_holds_id_token_with_its_reason(self):
        """(d) for the route job: check_route holds id-token: write, with which the route signs in, and
        ID_TOKEN_ALLOWED names pr.yml/check_route with the reason it may.  The job must be there: (d) reads only the
        jobs the file has, so without this case it would pass for want of the job it must allow."""
        given, where = self.held("pr.yml", ROUTE_JOB)
        self.assertIsNotNone(given, "%s: pr.yml/%s runs with the repository's default token" % (
            self.at("pr.yml", *where), ROUTE_JOB))
        self.assertEqual(level(given, "id-token"), WRITE, "%s: pr.yml/%s does not hold id-token: write" % (
            self.at("pr.yml", *where), ROUTE_JOB))
        self.assertIn("pr.yml/" + ROUTE_JOB, ID_TOKEN_ALLOWED, "ID_TOKEN_ALLOWED does not name pr.yml/" + ROUTE_JOB)
        self.assertTrue(str(ID_TOKEN_ALLOWED["pr.yml/" + ROUTE_JOB]).strip(), "ID_TOKEN_ALLOWED gives no reason")

    @unittest.skipUnless(ROUTE_HERE, NO_ROUTE)
    def test_no_token_reaches_the_route_job_s_inputs_or_command(self):
        """(g) The route gives its Job the inputs and the command that check_route hands its local action, and the
        Job's pod holds no GitHub token and no credential but the route's own account (R3).  So no value that reaches
        them names the secrets context, github.token or GH_TOKEN: no with: of check_route's step that calls the action;
        no env: or with: of a step whose outputs that with: reads, nor of the step that runs ossv-verdicts pr-inputs,
        which packs the inputs and writes the command, nor the env: of the job or of the workflow, which those steps
        see; and no env: or with: of a step of the local action, which passes them on to the route."""
        steps = self.job("pr.yml", ROUTE_JOB).get("steps") or []
        calls = [i for i, s in enumerate(steps)
                 if (m := LOCAL_ACTION.fullmatch(str(s.get("uses", "")).strip())) and m[1] == ROUTE_ACTION]
        self.assertEqual(len(calls), 1, "steps of pr.yml/%s that call %s" % (ROUTE_JOB, ROUTE_ACTION))
        call = steps[calls[0]]
        given = call.get("with") or {}
        self.assertEqual(sorted({"inputs", "command"} - set(given)), [],
                         "inputs of the Job that %s's call of %s does not give" % (ROUTE_JOB, ROUTE_ACTION))
        found = []

        def read(block, where, whose):
            for key, value in (block or {}).items():
                if CREDENTIAL.search(str(value)):
                    found.append("%s: %s %s: %s" % (where, whose, key, value))

        read(given, self.at("pr.yml", "jobs", ROUTE_JOB, "steps", calls[0], "with"),
             "the with: of the step %r" % label(call, calls[0]))
        fed = set(re.findall(r"\bsteps\s*\.\s*([A-Za-z_][A-Za-z0-9_-]*)\s*\.\s*outputs\b",
                             " ".join(str(v) for v in given.values())))
        feeders = [i for i, s in enumerate(steps[:calls[0]])
                   if s.get("id") in fed or PR_INPUTS.search(str(s.get("run", "")))]
        self.assertTrue([i for i in feeders if PR_INPUTS.search(str(steps[i].get("run", "")))],
                        "no step of pr.yml/%s before the call of %s runs ossv-verdicts pr-inputs" % (ROUTE_JOB,
                                                                                                     ROUTE_ACTION))
        for i in feeders:
            for key in ("env", "with"):
                read(steps[i].get(key), self.at("pr.yml", "jobs", ROUTE_JOB, "steps", i, key),
                     "the %s: of the step %r" % (key, label(steps[i], i)))
        read(self.job("pr.yml", ROUTE_JOB).get("env"), self.at("pr.yml", "jobs", ROUTE_JOB, "env"), "the job's env:")
        read(self.workflow("pr.yml").get("env"), self.at("pr.yml", "env"), "the workflow's env:")
        action = self.action_steps(ROUTE_ACTION)
        self.assertTrue(action is not None, "no %s/action.yml" % ROUTE_ACTION)
        for j, a in enumerate(action):
            for key in ("env", "with"):
                read(a.get(key), "%s/action.yml" % ROUTE_ACTION, "the %s: of its step %r" % (key, label(a, j)))
        self.assertEqual(found, [], "values that bring a token to the inputs or the command of the route's Job:\n"
                         + "\n".join(found))

    def test_each_use_of_the_secrets_context_and_of_the_job_s_token_is_a_credential(self):
        for value in ("${{ secrets.X }}", "${{ secrets['X'] }}", "${{ secrets.* }}", "${{ toJSON(secrets) }}",
                      "${{ toJson( secrets ) }}", "${{ format('{0}', secrets) }}", "${{ Secrets.X }}",
                      ["${{\nsecrets.X }}"], "${{ github.token }}", "${{ github['token'] }}", "${{ toJSON(github) }}",
                      "${{ fromJSON(toJson( github )).token }}", "$GH_TOKEN", "$GITHUB_TOKEN"):
            with self.subTest(value=value):
                self.assertTrue(CREDENTIAL.search(str(value)))
        self.assertIsNone(CREDENTIAL.search("${{ steps.inputs.outputs.path }} $RUNNER_TEMP/inputs ${{ github.sha }} "
                                            "${{ toJSON(github.event) }}"))

    def corpus_rows_steps(self):
        """(steps of pr.yml's corpus_rows job, [index of each google-github-actions/auth step], [index of each step
        named CHECKER_GATE])."""
        steps = self.job("pr.yml", "corpus_rows").get("steps") or []
        auth = [i for i, s in enumerate(steps) if AUTH.match(str(s.get("uses", "")).strip())]
        gate = [i for i, s in enumerate(steps) if s.get("name") == CHECKER_GATE]
        return steps, auth, gate

    def test_corpus_rows_compares_keys_checker_before_it_signs_in(self):
        """(f) corpus_rows holds id-token: write (ID_TOKEN_ALLOWED says why), and after its sign-in its check runs a
        row commit's own tools/oft/keys.py when that commit's keys.checker is the base's, this head's or that of a
        commit of the base's first-parent line.  So a step before the sign-in computes keys.checker of the base and of
        the head with the base's keys.py and stops the job when the two differ: after it, the key code that runs is
        the base's or main's."""
        steps, auth, gate = self.corpus_rows_steps()
        self.assertEqual(len(auth), 1, "google-github-actions/auth steps of pr.yml/corpus_rows")
        self.assertEqual(len(gate), 1, "steps of pr.yml/corpus_rows named %r" % CHECKER_GATE)
        self.assertLess(gate[0], auth[0], "%s: the step %r comes after the sign-in at %s" % (
            self.at("pr.yml", "jobs", "corpus_rows", "steps", gate[0]), CHECKER_GATE,
            self.at("pr.yml", "jobs", "corpus_rows", "steps", auth[0])))
        self.assertEqual(sorted((steps[gate[0]].get("env") or {})), ["BASE"])

    def test_corpus_rows_stops_a_head_that_moves_keys_checker(self):
        """(f) The step, run as GitHub runs it with the base's tools of this checkout, over a scratch repository: a
        head that changes tools/oft/check.py, a file of the checker, fails it and names the cause; a head that changes
        only a file under dev/stream/ passes it."""
        if not shutil.which("git"):
            self.skipTest("no git")
        steps, _auth, gate = self.corpus_rows_steps()
        self.assertEqual(len(gate), 1, "steps of pr.yml/corpus_rows named %r" % CHECKER_GATE)
        script = steps[gate[0]]["run"]
        with tempfile.TemporaryDirectory(prefix="oft-corpus-rows-") as d:
            head = os.path.join(d, "head")
            for rel, text in (("tools/oft/check.py", "check\n"), ("tools/oft/lint.py", "lint\n"),
                              ("dev/stream/bin/tool", "tool\n")):
                os.makedirs(os.path.join(head, os.path.dirname(rel)), exist_ok=True)
                with open(os.path.join(head, rel), "w") as f:
                    f.write(text)
            base = git_repo(head)
            # the base's tools: this checkout's tools/, as the job's base worktree holds the base's
            os.makedirs(os.path.join(d, "base"))
            os.symlink(os.path.join(REPO, "tools"), os.path.join(d, "base", "tools"))
            # setup-python's python; the pod and a runner both have python3
            bin_dir = os.path.join(d, "bin")
            os.makedirs(bin_dir)
            os.symlink(sys.executable, os.path.join(bin_dir, "python"))
            for path, changed, fails in (("dev/stream/bin/tool", "tool, changed\n", False),
                                         ("tools/oft/check.py", "check, changed\n", True)):
                with self.subTest(path=path):
                    git(head, "checkout", "-q", "--detach", base)
                    with open(os.path.join(head, path), "w") as f:
                        f.write(changed)
                    tip = git_commit(head, "change " + path)
                    summary = os.path.join(d, "summary-" + os.path.basename(path))
                    env = child_environment(NO_HOME, PATH=bin_dir + os.pathsep + os.environ["PATH"], BASE=base,
                                            GITHUB_STEP_SUMMARY=summary)
                    r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script], cwd=d,
                                       env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                                       timeout=120)
                    out = r.stdout + r.stderr
                    self.assertEqual(r.returncode != 0, fails, out)
                    self.assertIn(tip, out)
                    if fails:
                        self.assertIn("::error::this change moves keys.checker", out)
                        self.assertIn("put the rows in a pull request of their own", out)
                    else:
                        self.assertNotIn("::error::", out)


# The object store of main that images.yml's git_objects job keeps in the Actions cache, and that the whole-tree
# checkouts of pr.yml and release-check.yml start from (GitObjectsStoreTest, Dispatch issue OSSV-1117): the prefix of
# its keys; the public repository and the internal one by their ids (`gh api repos/{owner}/{repo} --jq .id`), and
# another; the files that save or restore it
STORE_PREFIX = "git-objects-v1-"
PUBLIC_ID, INTERNAL_ID, OTHER_ID = "1430054678", "1425069221", "123456789"
STORE_FILES = ("images.yml",) + PR_YML_HERE + ("release-check.yml",)
SAVE = re.compile(r"actions/cache(?:/save)?@", re.IGNORECASE)
RESTORE = re.compile(r"actions/cache(?:/restore)?@", re.IGNORECASE)
CHECKOUT = re.compile(r"actions/checkout@", re.IGNORECASE)
# a path that names a repository's .git folder
GIT_DIR = re.compile(r"(?:^|/)\.git(?:/|$)")
# a call of a status function: an if: without one waits for every job it needs, and is skipped when one is skipped
STATUS_CALL = re.compile(r"\b(?:success|failure|always|cancelled)\s*\(")
# the steps of images.yml's git_objects that T3 and T7 run, by their names
FETCH_STEP = "main, one commit deep, in a repository with no working tree"
# T3: the ref the fetch step's run: fetches main into; the steps of pr.yml that print the store their checkout starts
# from, by their name; and a ref their run: reads with rev-parse
FETCHED_MAIN = re.compile(r"\+refs/heads/main:(refs/[^\"\s]+)")
INFO_STEP = "the object store this checkout starts from"
READ_REF = re.compile(r"rev-parse (refs/[^)\s]+)")
# a merge queue group's branch as GitHub names it, gh-readonly-queue/<base branch>/pr-<n>-<the group's base commit>
QUEUE_REF = "refs/heads/gh-readonly-queue/main/pr-1-" + "ab" * 20
# T2's events and refs
STORE_EVENTS = ("push", "schedule", "workflow_dispatch", "pull_request", "pull_request_target", "merge_group", "issues",
                "issue_comment", "workflow_run", "release")
STORE_REFS = ("refs/heads/main", "refs/heads/x", QUEUE_REF, "refs/pull/1/merge")
# The plan job's outputs that start each job whose if: these tests read: pr.yml's lint over the whole tree,
# whole_tree_lint, controls, made_from, check (no hold) and private_ids, and release-check.yml's check (a plan of one
# unit)
PLAN_OUTPUTS = {"lint_files_left_out": "false", "made_from": "true", "repository_lint": "true", "controls": "true",
                "private_ids": "true", "units": "1", "hold": "none"}
# The keys job's outputs that start pr.yml's check (Dispatch issue OSSV-1029 moved oft plan into that job): a plan of
# one unit with a leg of check, checked here, and no draft
KEYS_OUTPUTS = {"units": "1", "plan": '[{"index": 0}]', "checked_elsewhere": "false", "draft_legs": "[]"}
# the one function the if: and env: values these tests read call beside those of helpers.gh_value and
# test_facts_review_gate.evaluate
STORE_FUNCTIONS = {"startsWith": GH_FUNCTIONS["startsWith"]}
# T4's table: each step that restores the store, as (<file>, <job>, the step's name or id), and the runs on which it
# may: GUARDED, in the public repository a push to main and the release App's release pull request from a branch of
# that repository, and in the internal one every run (OSSV-1117's D1); EVERY, every run; QUEUE, a merge queue group
# (pr.yml's private_ids, whose job runs there alone: Dispatch issue OSSV-636); MAIN, in the public repository a push to
# main and a run by hand (release-check.yml, whose jobs run in no other repository, has no pull request trigger);
# SAVED, the runs on which git_objects keeps a store (store_saved).
# The lint job's step after its restore is a row too: it reads the store, under an if: of its own.  Each row's runs are
# read under each plan of STORE_PLANS (T6 says why a plan with no checkout_filter checks out the whole tree).
GUARDED, EVERY, QUEUE, MAIN, SAVED = "guarded", "every", "queue", "main", "saved"
STORE_RESTORES = {
    ("pr.yml", "lint", "git_objects"): GUARDED,
    ("pr.yml", "lint", "the object store this checkout starts from"): GUARDED,
    ("pr.yml", "made_from", "git_objects"): GUARDED,
    ("pr.yml", "check", "git_objects"): GUARDED,
    ("pr.yml", "whole_tree_lint", "git_objects"): EVERY,
    ("pr.yml", "controls", "git_objects"): EVERY,
    ("pr.yml", "private_ids", "git_objects"): QUEUE,
    ("release-check.yml", "check", "git_objects"): MAIN,
    ("images.yml", "git_objects", "is today's store kept already"): SAVED,
    ("images.yml", "git_objects_used", "the store the save job kept"): SAVED,
}
# T4's plans, each read over PLAN_OUTPUTS: (its outputs, the route it stands for, the rows that run on no run under
# it).  The plan's lint_gate writes checkout_filter blob:none where the base's guard (tools/publish/checkout_inputs.py)
# narrows the checkouts (tools/publish/tests/test_checkout_inputs.py holds that answer); made_from, check and controls
# then check out their sparse sets blobless, fetch the blobs of their own sets alone (pr_checkout.py) and restore on no
# run (Dispatch issue OSSV-1029).  It writes lint_files_left_out true for a pull request's or a merge queue group's lint
# that reads only the changed files, and lint's restore and the step after it then run on no run
# (test_workflow_verdicts.LintChangedOnlyTest and LintChangedOnlyDeletedProofFileTest hold that answer for each kind of
# change).  The first plan, PLAN_OUTPUTS alone, is a base with no guard and a lint that reads every file.
STORE_PLANS = (
    ({}, "", frozenset()),
    ({"checkout_filter": "blob:none", "lint_files_left_out": "true"},
     " for a plain change under the base's guard (checkout_filter blob:none, lint_files_left_out true)",
     frozenset({("pr.yml", "made_from", "git_objects"), ("pr.yml", "check", "git_objects"),
                ("pr.yml", "controls", "git_objects"), ("pr.yml", "lint", "git_objects"),
                ("pr.yml", "lint", "the object store this checkout starts from")})),
    ({"checkout_filter": "blob:none"},
     " for a change to a file every verdict reads, or to a proof file's provenance, under the base's guard "
     "(checkout_filter blob:none, lint_files_left_out false)",
     frozenset({("pr.yml", "made_from", "git_objects"), ("pr.yml", "check", "git_objects"),
                ("pr.yml", "controls", "git_objects")})),
    ({"lint_files_left_out": "true"},
     " for a plain change on a base with no guard (no checkout_filter, lint_files_left_out true)",
     frozenset({("pr.yml", "lint", "git_objects"), ("pr.yml", "lint", "the object store this checkout starts from")})),
)
# T4's pull requests of the public repository, as GitHub's API gave them on 2026-12-03 to the command beside each
# (but #55's login, which its comment names), where JQ='{number, user: {login: .user.login}, author_association, head:
# {ref: .head.ref, repo: {full_name: .head.repo.full_name, fork: .head.repo.fork}}, base: {ref: .base.ref}} |
# tojson', each with whether lint, made_from and check restore the store for it: for the release App's release pull
# request alone
PUBLIC_PULLS = (
    # gh api repos/theorem-labs/oss-verify-proofs/pulls/58 --jq "$JQ"
    ('{"author_association":"CONTRIBUTOR","base":{"ref":"main"},"head":{"ref":"release/v2026.12.0-47001449794",'
     '"repo":{"fork":false,"full_name":"theorem-labs/oss-verify-proofs"}},"number":58,'
     '"user":{"login":"theorem-publisher[bot]"}}', True),
    # gh api repos/theorem-labs/oss-verify-proofs/pulls/50 --jq "$JQ"
    ('{"author_association":"CONTRIBUTOR","base":{"ref":"main"},"head":{"ref":"release/v2026.11.3-zlib-held",'
     '"repo":{"fork":false,"full_name":"theorem-labs/oss-verify-proofs"}},"number":50,'
     '"user":{"login":"legion-implementer[bot]"}}', False),
    # gh api repos/theorem-labs/oss-verify-proofs/pulls/55 --jq "$JQ", its login replaced with one that names no
    # person: T4 needs only a login that is not the release App's
    ('{"author_association":"MEMBER","base":{"ref":"main"},"head":{"ref":"tewaro-codeowner",'
     '"repo":{"fork":false,"full_name":"theorem-labs/oss-verify-proofs"}},"number":55,"user":{"login":"a-maintainer"}}',
     False),
    # gh api repos/theorem-labs/oss-verify-proofs/pulls/53 --jq "$JQ"
    ('{"author_association":"CONTRIBUTOR","base":{"ref":"main"},"head":{"ref":"zero12v-plain-halts-draft",'
     '"repo":{"fork":true,"full_name":"TrevorHansen/oss-verify-proofs"}},"number":53,"user":{"login":"TrevorHansen"}}',
     False),
)
# T4's public pull requests made by hand, because the public repository has none such: a member's fork whose branch
# is named as a release's, a fork that an account named as the release App opened, and the release App's pull request
# from a branch of the public repository that is not a release/ branch.  None restores in lint, made_from or check.
HAND_MADE_PULLS = (
    {"author_association": "MEMBER", "base": {"ref": "main"},
     "head": {"ref": "release/x", "repo": {"fork": True, "full_name": "a-member/oss-verify-proofs"}}, "number": 901,
     "user": {"login": "a-member"}},
    {"author_association": "CONTRIBUTOR", "base": {"ref": "main"},
     "head": {"ref": "release/x", "repo": {"fork": True, "full_name": "theorem-publisher/oss-verify-proofs"}},
     "number": 902, "user": {"login": "theorem-publisher[bot]"}},
    {"author_association": "CONTRIBUTOR", "base": {"ref": "main"},
     "head": {"ref": "x", "repo": {"fork": False, "full_name": PUBLIC}}, "number": 903,
     "user": {"login": "theorem-publisher[bot]"}},
)
# T5: the grant of each job of pr.yml that restores the store, as main has it
STORE_GRANTS = {"lint": {"contents": "read"}, "whole_tree_lint": {"contents": "read"},
                "controls": {"contents": "read", "packages": "read"}, "made_from": {"contents": "read"},
                "check": {"contents": "read", "packages": "read"}, "private_ids": {"contents": "read"}}
# {"<file>/<job>": "<why T5 does not read it>"}: the two jobs that keep the store and check it
STORE_KEEPERS = {
    "images.yml/git_objects": "it runs only on a push, a schedule or a run by hand, runs no code of a pull request, "
                              "and needs actions: write to delete the older stores",
    "images.yml/git_objects_used": "it runs only after git_objects, on the same runs, and runs no code of a pull "
                                   "request",
}


def store_saved(github):
    """Whether images.yml's git_objects keeps a store on the run of GITHUB, a github context: a push to main in the
    public repository, and the schedule or a run by hand in the internal one on any ref but a merge queue branch."""
    if github["repository_id"] == PUBLIC_ID:
        return github["event_name"] == "push" and github["ref"] == "refs/heads/main"
    return (github["repository_id"] == INTERNAL_ID and github["event_name"] in ("schedule", "workflow_dispatch")
            and not github["ref"].startswith("refs/heads/gh-readonly-queue/"))


def store_admits(row, github, admitted):
    """Whether a step of T4's row ROW may restore the store on the run of GITHUB, an event fixture of which ADMITTED
    says whether a GUARDED step may."""
    if row == GUARDED:
        return admitted
    if row == QUEUE:
        return github["event_name"] == "merge_group"
    if row == MAIN:
        return github["repository_id"] == PUBLIC_ID and (
            github["event_name"] == "workflow_dispatch"
            or (github["event_name"] == "push" and github["ref"] == "refs/heads/main"))
    return row == EVERY or store_saved(github)


def names_the_store(step, uses):
    """Whether STEP calls an action that USES matches with the object store: a path that names a .git folder, or a
    key or a restore key that starts with STORE_PREFIX."""
    if not uses.match(str(step.get("uses", "")).strip()):
        return False
    given = step.get("with") or {}
    keys = str(given.get("key", "")).splitlines() + str(given.get("restore-keys", "")).splitlines()
    return (any(GIT_DIR.search(p.strip()) for p in str(given.get("path", "")).splitlines())
            or any(k.strip().startswith(STORE_PREFIX) for k in keys))


def pull_request_run(repository, repository_id, pull):
    """The github context of a pull_request run of REPOSITORY for PULL, a pull request as GitHub's API gives it."""
    return {"event_name": "pull_request", "repository": repository, "repository_id": repository_id,
            "ref": "refs/pull/%d/merge" % pull["number"], "head_ref": pull["head"]["ref"],
            "base_ref": pull["base"]["ref"], "event": {"pull_request": pull}}


def other_run(repository, repository_id, event, ref):
    """The github context of a push or a merge queue group's run of REPOSITORY on REF."""
    payload = {"merge_group": {"head_ref": ref, "base_ref": "refs/heads/main"}} if event == "merge_group" else {}
    return {"event_name": event, "repository": repository, "repository_id": repository_id, "ref": ref,
            "head_ref": "", "base_ref": "", "event": payload}


def store_events():
    """T4's event fixtures: [(what, the github context, whether a GUARDED step may restore the store there)]."""
    pulls = [(json.loads(text), admitted) for text, admitted in PUBLIC_PULLS] + [(p, False) for p in HAND_MADE_PULLS]
    internal = {"author_association": "MEMBER", "base": {"ref": "main"}, "number": 1, "user": {"login": "a-member"},
                "head": {"ref": "x", "repo": {"fork": False, "full_name": INTERNAL}}}
    return [("public pull request #%d (%s, from %s)" % (p["number"], p["user"]["login"],
                                                        p["head"]["repo"]["full_name"]),
             pull_request_run(PUBLIC, PUBLIC_ID, p), admitted) for p, admitted in pulls] + [
        ("a push to public main", other_run(PUBLIC, PUBLIC_ID, "push", "refs/heads/main"), True),
        ("a public merge queue group", other_run(PUBLIC, PUBLIC_ID, "merge_group", QUEUE_REF), False),
        ("an internal pull request", pull_request_run(INTERNAL, INTERNAL_ID, internal), True),
        ("an internal merge queue group", other_run(INTERNAL, INTERNAL_ID, "merge_group", QUEUE_REF), True),
        ("a push to internal main", other_run(INTERNAL, INTERNAL_ID, "push", "refs/heads/main"), True)]


def cache_runner_legs(job, github):
    """The runner labels a one-axis cache job's matrix selects on this run."""
    matrix = job.get("strategy", {}).get("matrix")
    if matrix is None:
        return [job["runs-on"]]
    if set(matrix) != {"runner"}:
        raise ValueError("expected only the runner axis, got %s" % sorted(matrix))
    runners = matrix["runner"]
    if isinstance(runners, str):
        runners = gh_value(runners, {"github": github}, {"fromJSON": json.loads})
    return [gh_value(job["runs-on"], {"github": github, "matrix": {"runner": runner}}) for runner in runners]


class GitObjectsStoreTest(unittest.TestCase):
    # PrCheckIsolationWorkflowTest's reading of the folder, a workflow file, a job, a line, a grant and a local action
    setUp = PrCheckIsolationWorkflowTest.setUp
    workflow = PrCheckIsolationWorkflowTest.workflow
    job = PrCheckIsolationWorkflowTest.job
    at = PrCheckIsolationWorkflowTest.at
    held = PrCheckIsolationWorkflowTest.held
    action_steps = PrCheckIsolationWorkflowTest.action_steps

    def workflow_files(self):
        return [name for name in sorted(os.listdir(self.folder))
                if name.endswith((".yml", ".yaml")) and os.path.isfile(os.path.join(self.folder, name))]

    def store_restores(self):
        """[(workflow, job, index, step)]: each step of STORE_FILES that restores the object store."""
        return [(workflow, name, i, s) for workflow in STORE_FILES
                for name, job in (self.workflow(workflow).get("jobs") or {}).items()
                for i, s in enumerate(job.get("steps") or []) if names_the_store(s, RESTORE)]

    def events(self, workflow):
        """The on: of WORKFLOW as {event: its filters}, whether the file writes it as a word, a list or a mapping."""
        on = self.workflow(workflow).get("on")
        return on if isinstance(on, dict) else dict.fromkeys([on] if isinstance(on, str) else on or ())

    def starts(self, workflow, github):
        """Whether the on: of WORKFLOW starts the run of GITHUB, a github context: it names the event, and a push's
        branches filter names the pushed branch (by its name: the files these tests read filter by name alone)."""
        events = self.events(workflow)
        if github["event_name"] not in events:
            return False
        branches = (events[github["event_name"]] or {}).get("branches") if github["event_name"] == "push" else None
        return branches is None or github["ref"] in ["refs/heads/" + b for b in branches]

    def holds(self, condition, scope):
        """Whether the if: CONDITION holds over SCOPE, as test_facts_review_gate.evaluate reads it."""
        return evaluate(condition, scope["needs"], github=scope["github"], extra=STORE_FUNCTIONS)

    def needs(self, job):
        needs = job.get("needs") or []
        return [needs] if isinstance(needs, str) else list(needs)

    def scope(self, job, github, plan=None):
        """The contexts an if: of JOB reads on the run of GITHUB: each job it needs passed, the plan with
        PLAN_OUTPUTS, over which PLAN ({output: value}) writes its own, and the keys job with KEYS_OUTPUTS."""
        outputs = {"plan": {**PLAN_OUTPUTS, **(plan or {})}, "keys": KEYS_OUTPUTS}
        return {"github": github, "needs": {n: {"result": "success", "outputs": dict(outputs.get(n, {}))}
                                            for n in self.needs(job)}}

    def job_runs(self, workflow, name, github, plan=None):
        """Whether job NAME of WORKFLOW runs on the run of GITHUB, the plan's outputs as scope gives them with PLAN:
        the workflow's on: starts it and the job's if: holds, and, when that if: calls no status function, each job it
        needs runs."""
        if not self.starts(workflow, github):
            return False
        job = self.job(workflow, name)
        condition = job.get("if")
        started = {n: self.job_runs(workflow, n, github, plan) for n in self.needs(job)}
        if not STATUS_CALL.search(str(condition or "")) and not all(started.values()):
            return False
        scope = self.scope(job, github, plan)
        for dependency, runs in started.items():
            if not runs:
                scope["needs"][dependency]["result"] = "skipped"
        return condition is None or self.holds(condition, scope)

    def step_runs(self, workflow, name, index, github, plan=None):
        """Whether the step INDEX of job NAME of WORKFLOW runs on the run of GITHUB, the plan's outputs as scope gives
        them with PLAN: the job runs, and the step's if: holds, each step before it having passed."""
        job = self.job(workflow, name)
        condition = job["steps"][index].get("if")
        return self.job_runs(workflow, name, github, plan) and (
            condition is None or self.holds(condition, self.scope(job, github, plan)))

    def git_objects_step(self, name):
        """(index, step, where): images.yml/git_objects's one step named NAME, and where the file has it."""
        steps = self.job("images.yml", "git_objects").get("steps") or []
        found = [i for i, s in enumerate(steps) if s.get("name") == name]
        self.assertEqual(len(found), 1, "%s: the steps of images.yml/git_objects named %r" % (
            self.at("images.yml", "jobs", "git_objects"), name))
        where = "%s: images.yml/git_objects' step %r" % (
            self.at("images.yml", "jobs", "git_objects", "steps", found[0]), name)
        return found[0], steps[found[0]], where

    def run_step(self, step, github, cwd, **variables):
        """STEP run as GitHub runs a step, in CWD: its env: as the run of GITHUB gives it, over VARIABLES."""
        env = {key: gh_text(gh_value(value, {"github": github}, STORE_FUNCTIONS))
               for key, value in (step.get("env") or {}).items()}
        return subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]], cwd=cwd,
                              env=child_environment(NO_HOME, **variables, **env), stdin=subprocess.DEVNULL,
                              capture_output=True, text=True, timeout=120)

    def test_only_images_git_objects_saves_the_store(self):
        """Every whole-tree checkout that restores the store takes the newest git-objects-v1- entry it can read, so one
        step alone saves it: of every workflow file and every local action under .github/actions/, the steps that use
        actions/cache/save or actions/cache with a path that names a .git folder or a key that starts with
        git-objects-v1- are images.yml/git_objects' step "keep it for today" alone, and its path is head/.git, the
        path each restore names (an entry's version is a hash of its path)."""
        found = []
        for workflow in self.workflow_files():
            for name, job in (self.workflow(workflow).get("jobs") or {}).items():
                found += [("%s/%s" % (workflow, name), label(s, i), self.at(workflow, "jobs", name, "steps", i), s)
                          for i, s in enumerate(job.get("steps") or []) if names_the_store(s, SAVE)]
        actions = os.path.join(os.path.dirname(os.path.dirname(self.folder)), ".github", "actions")
        for rel in sorted(os.listdir(actions)) if os.path.isdir(actions) else ():
            found += [(".github/actions/" + rel, label(a, j),
                       self.at(os.path.join(os.pardir, "actions", rel, "action.yml"), "runs", "steps", j), a)
                      for j, a in enumerate(self.action_steps(os.path.join(".github", "actions", rel)) or [])
                      if names_the_store(a, SAVE)]
        self.assertEqual([(whose, step) for whose, step, _at, _s in found],
                         [("images.yml/git_objects", "keep it for today")],
                         "the steps that save the object store:\n" + "\n".join(
                             "%s: %s's step %r" % (at, whose, step) for whose, step, at, _s in found))
        self.assertEqual(str((found[0][3].get("with") or {}).get("path", "")).strip(), "head/.git",
                         "%s: the path images.yml/git_objects saves the store from" % found[0][2])

    def test_the_store_is_saved_on_a_push_to_public_main_and_on_an_internal_schedule_or_dispatch_alone(self):
        """The store is saved in main's cache scope, which every restore reads.  A push, the schedule and a run by hand
        may write that scope, and so does facts-review.yml's keep on pull_request_target, which saves only facts-review/
        keys.  images.yml/git_objects saves the store on a push to main in the public repository, each push, so that it
        holds the newest release, and in the internal repository on the schedule and on a run by hand, as before; never
        on a merge queue branch.  Each repository (the public one, the internal one, another), event and ref
        is read through the workflow's on:, its push branch filter and the job's if:.  The workflow's cache-mode is
        read, git_objects' is write, and no other job of the file sets one that writes."""
        wrong = []
        at = self.at("images.yml", "jobs", "git_objects", "if")
        for repository_id in (PUBLIC_ID, INTERNAL_ID, OTHER_ID):
            for event in STORE_EVENTS:
                for ref in STORE_REFS:
                    github = {"repository_id": repository_id, "event_name": event, "ref": ref, "event": {}}
                    runs = self.job_runs("images.yml", "git_objects", github)
                    if runs != store_saved(github):
                        wrong.append("%s: images.yml/git_objects %s on %s, %s, in the repository of id %s" % (
                            at, "runs" if runs else "does not run", event, ref, repository_id))
        doc = self.workflow("images.yml")
        if doc.get("cache-mode") != "read":
            wrong.append("%s: images.yml's cache-mode is %r, not read" % (
                self.at("images.yml", "cache-mode" if "cache-mode" in doc else "permissions"), doc.get("cache-mode")))
        for name, job in (doc.get("jobs") or {}).items():
            mode = job.get("cache-mode")
            # write-only saves too (GitHub's "Controlling cache access with cache-mode"): any mode but read or none
            if (name == "git_objects" and mode != "write"
                    or name != "git_objects" and mode not in (None, "read", "none")):
                wrong.append("%s: images.yml/%s's cache-mode is %r, and git_objects' alone writes" % (
                    self.at("images.yml", "jobs", name, "cache-mode"), name, mode))
        self.assertEqual(wrong, [], "where images.yml saves the object store:\n" + "\n".join(wrong))

    def test_the_store_holds_main_s_tip_commit_and_nothing_of_another_ref(self):
        """images.yml's step that fetches the store, run as GitHub runs it (its env:, GH_TOKEN a stand-in) against a
        file:// server whose repository owner/name has a main of two commits, a branch other and a tag, each with a
        blob of its own, keeps exactly main's tip commit with its trees and blobs, the empty tree and the one commit
        that HEAD rests on: no object of the branch, of the tag or of main's first commit alone.  Its refs are the ref
        the step fetches main into, which pr.yml's info steps read with rev-parse, and refs/remotes/origin/main, both
        at main's tip (git's fetch also moves the remote-tracking ref that origin's fetch refspec maps the fetched
        branch to), and a detached HEAD on the empty tree, so that a restoring checkout writes the tree once; it is one
        commit deep; its .git/config holds no extraheader, the credential; and its origin is
        $GITHUB_SERVER_URL/$GITHUB_REPOSITORY, the URL for which actions/checkout keeps a repository.  The ref is read
        from the step's run:, which fetches main into one ref, and each of pr.yml's info steps (its steps named "the
        object store this checkout starts from") reads that ref alone; both are read before the step runs."""
        if not shutil.which("git"):
            self.skipTest("no git")
        _i, step, where = self.git_objects_step(FETCH_STEP)
        fetched = FETCHED_MAIN.findall(str(step.get("run", "")))
        self.assertEqual(len(fetched), 1, "%s: the refs its run: fetches main into: %s" % (where, fetched))
        into, found, wrong = fetched[0], 0, []
        with self.subTest(reads="pr.yml's info steps"):
            for name, job in (self.workflow("pr.yml").get("jobs") or {}).items():
                for i, s in enumerate(job.get("steps") or []):
                    if s.get("name") != INFO_STEP:
                        continue
                    found += 1
                    refs = sorted(set(READ_REF.findall(str(s.get("run", "")))))
                    if refs != [into]:
                        wrong.append("%s: pr.yml/%s's step %r reads %s with rev-parse, not %s, the ref the fetch step "
                                     "fetches main into (%s)" % (self.at("pr.yml", "jobs", name, "steps", i), name,
                                                                 INFO_STEP, ", ".join(refs) or "no ref", into, where))
            self.assertTrue(found, "pr.yml has no step %r" % INFO_STEP)
            self.assertEqual(wrong, [], "the refs pr.yml's info steps read:\n" + "\n".join(wrong))
        with tempfile.TemporaryDirectory(prefix="oft-git-objects-") as d:
            work, server, workspace = (os.path.join(d, name) for name in ("work", "server", "workspace"))
            for folder in (os.path.join(work, "sub"), os.path.join(server, "owner"), workspace):
                os.makedirs(folder)
            for rel, text in (("kept.txt", "in both commits of main\n"), ("sub/kept.txt", "in a tree of both\n"),
                              ("old.txt", "in main's first commit alone\n")):
                with open(os.path.join(work, rel), "w") as f:
                    f.write(text)
            git_repo(work)
            os.remove(os.path.join(work, "old.txt"))
            with open(os.path.join(work, "new.txt"), "w") as f:
                f.write("in main's tip alone\n")
            tip = git_commit(work, "main's tip")
            git(work, "checkout", "-q", "-b", "other")
            with open(os.path.join(work, "other.txt"), "w") as f:
                f.write("on the branch other alone\n")
            git_commit(work, "the branch other")
            git(work, "checkout", "-q", "--detach", tip)
            with open(os.path.join(work, "tagged.txt"), "w") as f:
                f.write("on the tag alone\n")
            git_commit(work, "the tag")
            git(work, "tag", "-a", "-m", "a tag", "v1")
            git(work, "checkout", "-q", "main")
            others = {"main's first commit": git(work, "rev-parse", "main~1:old.txt"),
                      "the branch other": git(work, "rev-parse", "other:other.txt"),
                      "the tag": git(work, "rev-parse", "v1:tagged.txt")}
            want = {tip, git(work, "rev-parse", "main^{tree}")}
            want |= {line.split()[2] for line in git(work, "ls-tree", "-r", "-t", "main").splitlines()}
            git(d, "clone", "-q", "--bare", work, os.path.join(server, "owner", "name"))
            url = "file://" + server
            r = self.run_step(step, {"token": "stand-in-token"}, workspace, GIT_CONFIG_GLOBAL=os.devnull,
                              GIT_CONFIG_NOSYSTEM="1", GITHUB_WORKSPACE=workspace,
                              GITHUB_STEP_SUMMARY=os.path.join(workspace, "summary.md"), GITHUB_SERVER_URL=url,
                              GITHUB_REPOSITORY="owner/name")
            self.assertEqual(r.returncode, 0, "%s failed:\n%s" % (where, r.stdout + r.stderr))
            store = os.path.join(workspace, "head")
            empty, rest = git(store, "hash-object", "-t", "tree", "/dev/null"), git(store, "rev-parse", "HEAD")
            got = {line.split()[0]
                   for line in git(store, "cat-file", "--batch-all-objects", "--batch-check").splitlines()}
            for whose, blob in others.items():
                self.assertNotIn(blob, got, "%s: the store holds the blob of %s" % (where, whose))
            self.assertEqual(sorted(got), sorted(want | {empty, rest}), "%s: the objects of the store" % where)
            self.assertEqual(sorted(git(store, "for-each-ref", "--format=%(refname) %(objectname)").splitlines()),
                             sorted([into + " " + tip, "refs/remotes/origin/main " + tip]),
                             "%s: the refs of the store" % where)
            with open(os.path.join(store, ".git", "HEAD")) as f:
                self.assertEqual(f.read().strip(), rest, "%s: HEAD is not detached" % where)
            self.assertNotEqual(rest, tip, "%s: HEAD rests on main's tip" % where)
            self.assertEqual(git(store, "rev-parse", "HEAD^{tree}"), empty, "%s: HEAD's tree" % where)
            with open(os.path.join(store, ".git", "shallow")) as f:
                self.assertEqual(f.read().splitlines(), [tip], "%s: the store's .git/shallow" % where)
            with open(os.path.join(store, ".git", "config")) as f:
                self.assertNotIn("extraheader", f.read(), "%s: the store's .git/config" % where)
            self.assertEqual(git(store, "config", "--get", "remote.origin.url"), url + "/owner/name",
                             "%s: the store's origin" % where)

    def test_each_restore_of_the_store_runs_only_where_no_entry_of_unmerged_code_can_mislead_its_job(self):
        """A restore takes the newest git-objects-v1- entry of its run's cache scope, and then of main's.  No run of a
        pull request or of a merge queue group saves one: images.yml's git_objects alone saves the store
        (test_only_images_git_objects_saves_the_store), on a push, the schedule or a run by hand alone (the test after
        that one); and no job of a pull_request or merge_group run saves any entry (test_cache_mode.py).  Each
        step of images.yml, pr.yml and release-check.yml that restores the store is a row of STORE_RESTORES, which says
        on which runs it may, and over T4's event fixtures (store_events) the step runs there alone, its job's if: and
        its workflow's on: read with it: lint and made_from, which judge the change by the base's rules, and check,
        which compiles the change's proofs, restore in the public repository on a push to main and on the release App's
        release pull request alone, and in the internal repository on every run; whole_tree_lint and controls, whose
        verdict the change's own code decides already, on every run; private_ids, whose verdict the change's own
        private-ids decides, in a merge queue group, where its job's if: runs it alone; release-check.yml's check in
        the public repository, on a push to main and on a run by hand; images.yml's two jobs where git_objects saves.
        A restore the table does not name fails, so that a new one is classified before it lands.  Each row is read
        over each route of STORE_PLANS: under the first, a base with no guard and a lint that reads every file, it runs
        on those runs; under each other route it runs on the same runs but where that route names it, and then on none.
        So each route is the others' control."""
        wrong = []
        for workflow, name, i, s in self.store_restores():
            if (workflow, name, label(s, i)) not in STORE_RESTORES:
                wrong.append("%s: %s/%s's step %r restores the object store, and STORE_RESTORES does not say where it "
                             "may" % (self.at(workflow, "jobs", name, "steps", i), workflow, name, label(s, i)))
        self.assertLessEqual(set().union(*(rows for _plan, _under, rows in STORE_PLANS)), set(STORE_RESTORES))
        events = store_events()
        for (workflow, name, step), row in STORE_RESTORES.items():
            if workflow not in STORE_FILES:
                continue
            steps = self.job(workflow, name).get("steps") or []
            found = [i for i, s in enumerate(steps) if label(s, i) == step]
            if len(found) != 1:
                wrong.append("%s: %s/%s has %d steps %r, not one" % (self.at(workflow, "jobs", name, "steps"),
                                                                     workflow, name, len(found), step))
                continue
            for what, github, admitted in events:
                for plan, under, narrowed in STORE_PLANS:
                    runs = self.step_runs(workflow, name, found[0], github, plan)
                    want = store_admits(row, github, admitted) and (workflow, name, step) not in narrowed
                    if runs != want:
                        wrong.append("%s: %s/%s's step %r %s on %s%s" % (
                            self.at(workflow, "jobs", name, "steps", found[0]), workflow, name, step,
                            "runs" if runs else "does not run", what, under))
        self.assertEqual(wrong, [], "where the object store is restored:\n" + "\n".join(wrong))

    def test_the_jobs_that_restore_the_store_for_a_pull_request_or_a_push_hold_no_secret_write_scope_or_id_token(self):
        """A job that restores the store runs whatever bytes the entry holds, so none of pr.yml and release-check.yml
        holds a write scope or id-token in its grant (its own permissions, else its workflow's) or names secrets., and
        those of pr.yml hold exactly the grant they hold on main.  images.yml's two jobs are left out by name, each
        with its reason (STORE_KEEPERS)."""
        jobs = sorted({(workflow, name) for workflow, name, _i, _s in self.store_restores()
                       if "%s/%s" % (workflow, name) not in STORE_KEEPERS})
        self.assertTrue(jobs, "no job of pr.yml or release-check.yml restores the object store")
        wrong = []
        for workflow, name in jobs:
            given, where = self.held(workflow, name)
            at = self.at(workflow, *where)
            if given is None:
                wrong.append("%s: %s/%s runs with the repository's default token" % (at, workflow, name))
                continue
            if given[0] == WRITE or WRITE in given[1].values():
                wrong.append("%s: %s/%s holds a write scope" % (at, workflow, name))
            if level(given, "id-token") != NONE:
                wrong.append("%s: %s/%s holds id-token" % (at, workflow, name))
            if SECRETS.search(str(self.job(workflow, name))):
                wrong.append("%s: %s/%s names secrets." % (self.at(workflow, "jobs", name), workflow, name))
            if workflow == "pr.yml" and given != grant(STORE_GRANTS.get(name)):
                wrong.append("%s: pr.yml/%s's grant is not exactly %s" % (at, name, STORE_GRANTS.get(name)))
        self.assertEqual(wrong, [], "the grants of the jobs that restore the object store:\n" + "\n".join(wrong))


# ci.yml's base rule: the expression of a job that reads a pull request's base itself through its step b, the same text
# in each place, and the plan job's, the same with a merge group's base last; the step that reads fetch_module.py at a
# base through the contents API
CI_BASE = "${{steps.b.outputs.s || github.event.before}}"
PLAN_BASE = "${{steps.b.outputs.s || github.event.before || github.event.merge_group.base_sha}}"
# the commits of CiYmlExpressionsTest's runs: a pull request's merge commit, its first parent (the base branch's head,
# the event's pull_request.base.sha) and its head; the event's before (the old head of a synchronize, main before a
# push); the merge base of main and a stacked branch's head; a pushed commit; a merge group's commit and its base
MERGE, FIRST, HEAD, BEFORE, MAIN_BASE, PUSHED, GROUP, GROUP_SHA = (c * 40 for c in "12345678")
LEGS = '[{"index":0,"pins":[{"release":"enroll-p-0123456789ab","file":"p-bin.tar.zst","sha256":"%s"}]}]' % ("a" * 64)
# run.py plan's trees for a change that touches no checker file, the head's alone, and for one that touches one: the job
# second starts by them, and post reads them
HEAD_TREES, BOTH_TREES = '["head"]', '["head","second"]'
# a runner's own variables, which a run line's words read beside its envs
RUNNER = {"RUNNER_TEMP": "/runner-temp", "GITHUB_REPOSITORY": INTERNAL, "GITHUB_WORKSPACE": "/workspace"}
# The container job, which runs the cases that no test action can run in every run of ci.yml, with no needs: its own
# step b takes a merge group's base, else a push's before, from the event, and in a pull request the merge commit's
# first parent by the commits API, or into another branch the merge base of main and that parent by the compare API,
# asked again as post's calls are, since a synchronize carries before too; then post's fixed read at it and its run
CONTAINER = "container-cases"
# The job that runs the change's own generator over the whole tree, with no base and no credential kept
BUILD_FILES = "build-files"
# The job that decides the merge, by the base's main_gate.py, from the results of the jobs that it needs
GATE = "gate"


def ci_pull_request(base_ref="main", fork=False):
    """A pull_request run's github context, a synchronize of pull request #7 into base_ref, from a branch of this
    repository or from a fork, as GitHub's payload gives the fields that ci.yml reads."""
    return {"event_name": "pull_request", "repository": INTERNAL, "sha": MERGE, "ref": "refs/pull/7/merge",
            "base_ref": base_ref, "head_ref": "a-change", "token": "t",
            "event": {"action": "synchronize", "before": BEFORE, "after": HEAD,
                      "pull_request": {"number": 7, "base": {"ref": base_ref, "sha": FIRST},
                                       "head": {"sha": HEAD, "ref": "a-change",
                                                "repo": {"full_name": "someone/proofs" if fork else INTERNAL}}}}}


def ci_push(ref="refs/heads/main"):
    return {"event_name": "push", "repository": INTERNAL, "sha": PUSHED, "ref": ref, "base_ref": "", "head_ref": "",
            "token": "t", "event": {"before": BEFORE, "after": PUSHED}}


def ci_merge_group():
    ref = "refs/heads/gh-readonly-queue/main/pr-7-" + GROUP_SHA
    return {"event_name": "merge_group", "repository": INTERNAL, "sha": GROUP, "ref": ref, "base_ref": "",
            "head_ref": "", "token": "t",
            "event": {"merge_group": {"base_sha": GROUP_SHA, "head_sha": GROUP, "base_ref": "refs/heads/main",
                                      "head_ref": ref}}}


def ci_starts(doc, github):
    """Whether ci.yml's on: starts the run of github: its event, with the branches filter of a pull request (the
    base), a push (the ref) or a merge group (the group's base)."""
    on = doc.get("on") or {}
    if github["event_name"] not in on:
        return False
    branches = (on[github["event_name"]] or {}).get("branches")
    branch = {"pull_request": github["base_ref"], "push": github["ref"].removeprefix("refs/heads/"),
              "merge_group": ((github["event"].get("merge_group") or {}).get("base_ref") or "").removeprefix(
                  "refs/heads/")}.get(github["event_name"])
    return branches is None or branch in branches


def ci_outputs(job, github, steps):
    return {k: gh_text(gh_value(v, {"github": github, "steps": steps})) for k, v in (job.get("outputs") or {}).items()}


def ci_runs(doc, github, plan="success", legs=LEGS, cancelled=False, trees=HEAD_TREES):
    """{job: (result, outputs)} of each job of ci.yml that runs for the run of github, in the order of the file, which
    puts each job after the jobs it needs: plan concludes plan, and where it passes its step p writes legs and trees;
    every other job that runs passes.  A job that does not run is skipped, with no outputs, for the jobs that need
    it."""
    if not ci_starts(doc, github):
        return {}
    done = {}
    for name, job in doc["jobs"].items():
        needs = job.get("needs") or []
        needs = [needs] if isinstance(needs, str) else needs
        given = {n: {"result": done[n][0], "outputs": done[n][1]} if n in done else {"result": "skipped", "outputs": {}}
                 for n in needs}
        if not evaluate(str(job.get("if", "true")), given, cancelled=cancelled, github=github):
            continue
        if name == "plan":
            steps = {"p": {"outputs": {"legs": legs, "t": trees} if plan == "success" else {}}}
            done[name] = (plan, ci_outputs(job, github, steps))
        else:
            done[name] = ("success", ci_outputs(job, github, {}))
    return done


def run_ci_step(doc, step, github, d, gh, **given):
    """The step of doc's jobs run in d as GitHub runs it for github, with the text of gh as its gh and a sleep that
    takes no time, adds its argument to d's waits and makes the file t, by which post's first reads count their limit,
    as much older: the process that ran it."""
    folder = os.path.join(d, "bin")
    os.makedirs(folder, exist_ok=True)
    for name, text in (("gh", gh), ("sleep", '#!/bin/sh\necho "$1" >> "$STUB_WAITS"\n'
                                             '[ ! -e t ] || touch -d "@$(($(stat -c %Y t) - $1))" t\n')):
        with open(os.path.join(folder, name), "w") as f:
            f.write(text)
        os.chmod(os.path.join(folder, name), 0o755)
    output = os.path.join(d, "output")
    open(output, "w").close()
    env = {k: gh_text(gh_value(v, {"github": github})) for block in (doc.get("env"), step.get("env"))
           for k, v in (block or {}).items() if k != "STALL_GUARD"}
    return subprocess.run(["bash", "--noprofile", "--norc", "-e", "-c", step["run"]], cwd=d, capture_output=True,
                          text=True, env=child_environment(NO_HOME, PATH=folder + os.pathsep + os.environ["PATH"],
                                                           GITHUB_OUTPUT=output, GITHUB_SHA=github["sha"],
                                                           GITHUB_REPOSITORY=INTERNAL,
                                                           GITHUB_HEAD_REF=github["head_ref"],
                                                           GITHUB_BASE_REF=github["base_ref"],
                                                           STUB_WAITS=os.path.join(d, "waits"), **{**env, **given}))


def step_b(doc, job, github, d):
    """The outputs of job's step b, run as GitHub runs it where its if: holds (the container job's has none), with a
    stand-in gh that answers the merge commit's first parent and the compare read's merge base: the first parent
    itself when the read compares it with the merge commit (a pull request into main), else the merge base of main and
    that parent; {} where it does not run."""
    step = next(s for s in doc["jobs"][job]["steps"] if s.get("id") == "b")
    if "if" in step and not evaluate(step["if"], {}, github=github):
        return {}
    r = run_ci_step(doc, step, github, d, BASE_GH, STUB_FIRST=FIRST, STUB_MAIN_BASE=MAIN_BASE)
    if r.returncode != 0:
        raise AssertionError("%s's step b failed: %s" % (job, r.stdout + r.stderr))
    with open(os.path.join(d, "output")) as f:
        return dict(line.split("=", 1) for line in f.read().splitlines())


# step_b's gh, whose answer to the compare read has the form that the call's --jq asks for
BASE_GH = ('#!/bin/sh\ncase "$2" in\n  repos/*/commits/"$GITHUB_SHA") echo "$STUB_FIRST" ;;\n'
           '  repos/*/compare/*) l=${2#*/compare/}; l=${l%%...*}; case "$4" in *s=*) p=s= ;; *) p= ;; esac\n'
           '    if [ "$l" = "$GITHUB_SHA" ]; then echo "$p$STUB_FIRST"; else echo "$p$STUB_MAIN_BASE"; fi ;;\n'
           '  *) exit 1 ;;\nesac\n')
# a gh whose calls from the number $STUB_FROM on fail while the file t is younger than $STUB_UNTIL seconds, as gh api
# fails: with GitHub's error body in its output and $STUB_SAYS in its errors; each other call answers the first parent
FAILING_GH = ('#!/bin/sh\necho >> calls\nif [ $(wc -l < calls) -ge $STUB_FROM ] &&\n'
              '    [ $(($(date +%s) - $(stat -c %Y t 2>/dev/null || date +%s))) -lt $STUB_UNTIL ]; then\n'
              '  echo \'{"message":"planted"}\'; echo "$STUB_SAYS" >&2; exit 1\nfi\n'
              'case "$4" in *s=*) echo "s=$STUB_FIRST" ;; *) echo "$STUB_FIRST" ;; esac\n')


@unittest.skipUnless(CI_HERE, "no .github/workflows/ci.yml or buck2/internal/: the internal repository alone has them")
class CiYmlWorkflowTest(unittest.TestCase):
    """ci.yml's jobs as the plan of OSSV-1395 (task t1-ci) holds them: each job holds
    exactly CI_GRANTS' permissions, and the workflow's are {}; each job that makes git access starts with the stall
    guard, and but for container-cases and build-files, which check out the head alone, has next step b where it reads a
    pull request's base itself, the base guard and the base's checkout, in that order; no
    job with a write scope other than id-token: write makes git access; post is its own step b, the fixed read of
    fetch_module.py, its run and run.py post, with no job-level env:, defaults:, container: or services:; the container
    job and the reads job start with the stall guard, their own step b and post's fixed read and its run, and need no
    job; no step of the plan job after its base checkout has an if:, so a plan job that passed gives post its trees;
    each step of build after its base check that runs the base's code runs on that check's DUE, its STOP after a cancel
    too; build, which runs beside the plan job, checks its base and its leg's start rule after its checkout of the head,
    which holds no file, and before its copy of it; each job's if: names what it waits for; build copies the head with
    the base's s-copy whole right after a sparse checkout of it and its base check, with its fetch after it, where DUE
    holds, and no job restores a cache or checks out a whole tree."""

    def setUp(self):
        self.doc = workflow_yaml().load_file(CI)

    def test_each_job_holds_its_grant_exactly(self):
        self.assertEqual(grant_problems(self.doc), [])
        for job in ("drafts", "post", "build", "second", "ratchet", CONTAINER, BUILD_FILES, GATE):
            for grant in ({"pull-requests": "write"}, {"id-token": "write"}):
                with self.subTest(job=job, grant=grant):
                    doc = copy.deepcopy(self.doc)
                    self.assertNotEqual(doc["jobs"][job]["permissions"], doc["jobs"][job]["permissions"] | grant)
                    doc["jobs"][job]["permissions"].update(grant)
                    self.assertTrue(grant_problems(doc))
        doc = copy.deepcopy(self.doc)
        doc["permissions"] = {"contents": "read"}
        self.assertTrue(grant_problems(doc))

    def test_only_the_fetch_and_start_or_gate_steps_run_the_base_s_fetch_code(self):
        """Over ci.yml, and over routetable.py where C's route is on this tree (its file in buck2/internal/ci/); the
        planted routetable.py's rows run whether or not it is."""
        real = []
        if os.path.isfile(ROUTE_TABLE):
            with open(ROUTE_TABLE, encoding="utf-8") as f:
                real.append((ROUTE_TABLE, f.read()))
        self.assertEqual(fetch_code_problems(self.doc, real + [("planted", ROUTE_TABLE_FORM)]), [])
        for what, job, step, named in (
                ("run.py fetch in post", "post", {"run": "python3 -I m/run.py fetch"}, "ci.yml/post's step 4"),
                ("outside.py in plan", "plan", {"run": "python3 -I base/buck2/internal/ci/outside.py pins"},
                 "ci.yml/plan's step "),
                ("commit_archive.py in post", "post", {"run": "python3 -I m/commit_archive.py write"},
                 "ci.yml/post's step 4"),
                ("run.py inputs in plan", "plan", {"run": "python3 -I base/buck2/internal/ci/run.py inputs --out d"},
                 "ci.yml/plan's step "),
                ("run.py beside in the container job", CONTAINER, {"run": "python3 -I m/run.py beside"},
                 "ci.yml/%s's step " % CONTAINER),
                ("run.py finish in plan", "plan", {"run": "python3 -I m/run.py finish --limit 9"},
                 "ci.yml/plan's step "),
                ("a finish that also calls beside", "build", {
                    "run": "python3 -I m/run.py finish --limit 9 && python3 -I m/run.py beside"},
                 "ci.yml/build's step "),
                ("history_inputs.py in post", "post", {"run": "python3 -I m/history_inputs.py fetch --repo r"},
                 "ci.yml/post's step 4"),
                ("a quoted path", "plan", {"run": 'python3 -I "base/buck2/internal/ci/run.py" fetch --write'},
                 "ci.yml/plan's step "),
                ("a line that a backslash continues", "plan", {"run": "python3 -I m/run.py \\\n  fetch --write\n"},
                 "ci.yml/plan's step "),
                ("a command that the shell gives", "plan", {"run": 'python3 -I m/run.py "$C"'}, "ci.yml/plan's step "),
                ("an import in build, whose own steps run the programs", "build", {
                    "run": "cd base/buck2/internal/ci && python3 -c \"import run; run.main(['fetch', '--write'])\""},
                 "ci.yml/build's step ")):
            with self.subTest(plant=what):
                doc = copy.deepcopy(self.doc)
                doc["jobs"][job]["steps"].insert(-1, step)
                found = fetch_code_problems(doc)
                self.assertTrue([p for p in found if named in p], found)
        for run in ("cd base/buck2/internal/ci && python3 -c \"import run; run.main(['fetch', '--write'])\"",
                    "cd m && python3 -c 'from run import main; main([\"fetch\"])'",
                    "cd m && python3 -c 'from run import *'", "cd m && python3 -c 'from run import (main, plan)'",
                    "cd m && python3 -c 'import os, outside as o; o.main()'",
                    "cd m && python3 -c $'import os\\nimport commit_archive'",
                    "cd m && python3 - <<'E'\nimport sys\nimport run_inputs\nE\n",
                    "cd base && python3 -c 'from buck2.internal.ci import json, run'",
                    "cd m && python3 -c \"__import__(\\\"cas_client\\\")\"",
                    "cd m && python3 -c 'import importlib; importlib.import_module(\"history_inputs\")'",
                    "python3 -c \"import runpy; runpy.run_path('m/run.py')\"",
                    "cd m && python3 -m run fetch", "cd m && python3 -Bm history_inputs fetch --repo r",
                    "cd base && python3 -m buck2.internal.ci.run fetch"):
            with self.subTest(run=run):
                doc = copy.deepcopy(self.doc)
                doc["jobs"]["plan"]["steps"].append({"run": run})
                last = len(doc["jobs"]["plan"]["steps"])
                found = fetch_code_problems(doc)
                self.assertTrue([p for p in found if "ci.yml/plan's step %d runs" % last in p], found)
        for run in ("python3 -c \"from subprocess import run; run(['true'])\"", "python3 -m pip install x",
                    "python3 -I m/run.py plan",
                    "python3 -I m/test_run.py fetch", "mkdir -m 755 run"):
            with self.subTest(no_fetch_code=run):
                self.assertEqual(fetch_code_steps({"jobs": {"plan": {"steps": [{"run": run}]}}}), [])
        doc = copy.deepcopy(self.doc)
        for step in doc["jobs"]["build"]["steps"]:
            if "run.py finish" in str(step.get("run")):
                step["run"] = "true"
        self.assertEqual(fetch_code_problems(doc), ["ci.yml/build runs no run.py finish"])
        for job, command in (("build", "start"), ("build", "finish")):
            with self.subTest(reason=job), mock.patch.dict(CI_GRANTS, {"ci.yml/" + job: dict(
                    CI_GRANTS["ci.yml/" + job], **{"contents: read": "the checkouts"})}):
                found = fetch_code_problems(self.doc)
                self.assertTrue([p for p in found if "ci.yml/%s's contents: read does not name run.py %s" % (
                    job, command) in p], found)
        fetch = 'run.py", "fetch"), False, github_token=True)'
        gate = '"2100"), False, github_token=True)'
        plan = 'run.py", "plan"), False)'
        for what, old, new, named in (
                ("the merge-group row's fetch without the token", fetch, fetch.replace(", github_token=True", ""),
                 "row 'merge-group', step 1"),
                ("the merge-group row's gate without the token", gate, gate.replace(", github_token=True", ""),
                 "row 'merge-group', step 2"),
                ("another row's step with the token", plan, plan.replace("False)", "False, github_token=True)"),
                 "row 'other', step 1")):
            with self.subTest(plant=what):
                self.assertEqual(ROUTE_TABLE_FORM.count(old), 1, old)
                found = fetch_code_problems(self.doc, [("planted", ROUTE_TABLE_FORM.replace(old, new))])
                self.assertTrue([p for p in found if named in p], found)


def grant_problems(doc):
    jobs = doc.get("jobs") or {}
    keys = {"ci.yml/" + name for name in jobs}
    problems = ["the workflow's permissions are %r, not {}" % doc.get("permissions")] if doc.get(
        "permissions") != {} else []
    problems += ["%s: a job with no row of CI_GRANTS" % key for key in sorted(keys - set(CI_GRANTS))]
    problems += ["%s: a row of CI_GRANTS that names no job" % key for key in sorted(set(CI_GRANTS) - keys)]
    for name, job in jobs.items():
        want = CI_GRANTS.get("ci.yml/" + name)
        if want is None:
            continue
        given = job.get("permissions")
        held = sorted("%s: %s" % kv for kv in given.items()) if isinstance(given, dict) else [repr(given)]
        if held != sorted(want):
            problems.append("ci.yml/%s holds %s, not exactly %s" % (name, held, sorted(want)))
        problems += ["ci.yml/%s: no reason for %s" % (name, k) for k, why in want.items() if not str(why).strip()]
    return problems


def _ci_module(name):
    for folder in (CI_FOLDER, PROXY_FOLDER):
        if folder not in sys.path:
            sys.path.append(folder)
    return __import__(name)


# The base's fetch code: run.py's fetch, inputs, which makes fetch's reads in a job before a merge group's that holds no
# token, the beside that start and gate start, and finish, which makes an archive that the store lost
# again before it launches once more, through outside.py, commit_archive.py, run_inputs.py and
# history_inputs.py, which take the job's read-only GH_TOKEN for the git of this repository's commits, and
# cas_client.py, which writes into the store.  In ci.yml only FETCH_STEPS' steps run it, and each
# such job's contents: read reason in CI_GRANTS names them; on C's route the Job's steps of routetable.py's merge-group
# row that run fetch or gate alone take the token (github_token=True).
FETCH_STEPS = dict.fromkeys(("build", "second", "build-main"), ("fetch", "start", "finish"))
FETCH_COMMANDS = ("fetch", "inputs", "start", "gate", "beside", "finish")
FETCH_MODULES = ("run", "outside", "commit_archive", "run_inputs", "history_inputs", "cas_client")
# a program of them, and run.py's command
FETCH_RUN = re.compile(r"(?<![\w.-])(%s)\.py\b(?:[ \t]+([A-Za-z][\w-]*))?" % "|".join(FETCH_MODULES))
# a module that Python takes by its name: `from X import a, b`, `import X, Y as Z`, a call that imports, `-m X`
IMPORTED = re.compile(r"(?:from\s+([\w.]+)\s+)?import\s+([\w.,( \t]*)"
                      r"|(?:__import__|import_module|run_module)\(\s*([\w.]+)|\s-[A-Za-z]*m\s*([\w.]+)")
ROUTE_TABLE = os.path.join(CI_FOLDER, "routetable.py")
ROUTE_ROW, ROUTE_TOKEN_COMMANDS = "merge-group", ("fetch", "gate")


def fetch_modules_imported(text):
    """Each of FETCH_MODULES that text, a run without its quotes, imports or runs by its name, in the folder that holds
    it or as buck2.internal.ci's."""
    names = []
    for package, listed, called, module in IMPORTED.findall(text):
        taken = re.findall(r"(?:^|,)[\s(]*([\w.]+)", listed or called or module)
        names += [package, *("%s.%s" % (package, name) for name in taken)] if package else taken
    return [name for name in (n.rpartition("ci.")[2] for n in names) if name in FETCH_MODULES]


def fetch_code_steps(doc):
    """(job, step index, what) of each step of ci.yml whose run runs the fetch code: run.py with a command of
    FETCH_COMMANDS or with no word that is a command, another file of FETCH_MODULES with any, or one of those modules
    imported or run by its name (python3 -c, -m, a script on Python's input), whatever it then calls.

    It reads the text of the step's run alone, so it cannot see a name that the shell or Python puts together, such as
    $P.py, a wildcard or a joined path; what the step's env: gives; what a file that the step starts runs in turn, such
    as a script of the tree, container_cases.py, which imports commit_archive.py, or ratchet.py job, whose own builds
    run run.py's fetch and start; or the steps of an action or of a called workflow."""
    found = []
    for name, job in (doc.get("jobs") or {}).items():
        for i, s in enumerate(job.get("steps") or []):
            text = re.sub(r"\\\n|\\?[\"']", "", str(s.get("run", "")))
            for script, command in FETCH_RUN.findall(text):
                if script != "run":
                    found.append((name, i, script + ".py"))
                elif not command or command in FETCH_COMMANDS:
                    found.append((name, i, command or "run.py with a command that this rule cannot read"))
            found += [(name, i, "the module %s by its name" % module) for module in fetch_modules_imported(text)]
    return found


def route_table_problems(where, text):
    """Each step of routetable.py's rows (TEXT) whose github_token is not exactly whether it runs run.py's fetch or
    gate in the merge-group row, named."""
    with tempfile.TemporaryDirectory(prefix="oft-routetable-") as d:
        path = os.path.join(d, "routetable.py")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        name = "oft_routetable_%d" % id(text)
        spec = importlib.util.spec_from_file_location(name, path)
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        try:
            spec.loader.exec_module(module)
        finally:
            del sys.modules[name]
    problems = []
    for row in module.ROWS:
        for k, step in enumerate(row.steps, 1):
            argv = list(step.argv)
            at = [i for i, a in enumerate(argv) if os.path.basename(a) == "run.py"]
            command = argv[at[0] + 1] if at and at[0] + 1 < len(argv) else None
            wants = row.name == ROUTE_ROW and command in ROUTE_TOKEN_COMMANDS
            if step.github_token != wants:
                problems.append("%s: row %r, step %d (%s) %s" % (
                    where, row.name, k, " ".join(argv), "lacks github_token=True" if wants else
                    "holds github_token=True, and is no fetch or gate step of the merge-group row"))
    return problems


def fetch_code_problems(doc, route_tables=()):
    """FETCH_STEPS' rule over ci.yml and over each (where, text) of route_tables, routetable.py's."""
    found = fetch_code_steps(doc)
    problems = ["ci.yml/%s's step %d runs the base's fetch code (%s), which only %s run" % (
        job, i + 1, what, ", ".join("%s's run.py %s" % (j, " and ".join(c)) for j, c in FETCH_STEPS.items()))
        for job, i, what in found if what not in FETCH_STEPS.get(job, ())]
    for job, commands in FETCH_STEPS.items():
        reason = CI_GRANTS.get("ci.yml/" + job, {}).get("contents: read", "")
        for command in commands:
            if (job, command) not in {(j, w) for j, _, w in found}:
                problems.append("ci.yml/%s runs no run.py %s" % (job, command))
            if "run.py " + command not in reason:
                problems.append("CI_GRANTS' reason of ci.yml/%s's contents: read does not name run.py %s, which runs "
                                "the base's fetch code with that token" % (job, command))
    for where, text in route_tables:
        problems += route_table_problems(where, text)
    return problems


# a routetable.py in the form of C's: rows of Caller(name, steps), each step a Step(argv, optional, github_token)
ROUTE_TABLE_FORM = """import dataclasses


@dataclasses.dataclass(frozen=True)
class Step:
    argv: tuple
    optional: bool
    github_token: bool = False


@dataclasses.dataclass(frozen=True, kw_only=True)
class Caller:
    name: str
    steps: tuple


ROWS = (
    Caller(name="merge-group", steps=(
        Step(("python3", "-I", "{base}/buck2/internal/ci/run.py", "fetch"), False, github_token=True),
        Step(("python3", "-I", "{base}/buck2/internal/ci/run.py", "gate", "--limit", "2100"), False, github_token=True),
        Step(("python3", "-I", "{base}/buck2/internal/ci/run.py", "graph"), True))),
    Caller(name="other", steps=(Step(("python3", "-I", "{base}/buck2/internal/ci/run.py", "plan"), False),)),
)
"""


def parse_line(script, argv):
    """(command, options) of argv, the words after script in a run line, as script's own parser reads them."""
    got = []
    stack = contextlib.ExitStack()
    with stack:
        if script == "run.py":
            module = _ci_module("run")
            for name, function in (("plan", "plan"), ("base", "base_check"), ("fetch", "fetch"), ("start", "start"),
                                   ("finish", "finish"), ("stop", "stop"), ("gate", "gate"), ("graph", "graph"),
                                   ("post", "post")):
                stack.enter_context(mock.patch.object(module, function,
                                                      lambda a, name=name: got.append((name, a)) or 0))
        else:
            module = _ci_module("fetch_module")
            stack.enter_context(mock.patch.object(module, "read", lambda ref, since: got.append(
                ("read", (ref, since))) or {}))
            stack.enter_context(mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": INTERNAL, "GH_TOKEN": "t"}))
        stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
        stack.enter_context(contextlib.redirect_stderr(io.StringIO()))
        try:
            rc = module.main(argv)
        except SystemExit as e:
            rc = e.code
    if rc != 0 or len(got) != 1:
        raise AssertionError("%s %s: its parser refuses it (exit %s)" % (script, " ".join(argv), rc))
    return got[0]


@unittest.skipUnless(CI_HERE, "no .github/workflows/ci.yml or buck2/internal/: the internal repository alone has them")
class CiYmlExpressionsTest(unittest.TestCase):
    """ci.yml's expressions, computed with helpers.gh_value over the github, needs and steps contexts of a pull
    request into main, into another base and from a fork, a push to main and to another branch, a run by hand and a
    merge group: each job's base by the base rule, the container job's by its own step b, build's
    head, the plan job's outputs, each job's if: (test_facts_review_gate.evaluate) and the set of jobs that runs, and
    each line that calls a CI command, parsed by that command's own parser.  The events hold the fields of GitHub's
    payloads that ci.yml reads; a route never opens a pull request, so the first live run of a pull request's values
    comes after the merge, and this class stands for it until then."""

    def setUp(self):
        self.doc = workflow_yaml().load_file(CI)

    def test_post_runs_whatever_the_jobs_concluded_but_in_no_cancelled_run_no_merge_group_and_for_no_base_main(self):
        post = self.doc["jobs"]["post"]
        for what, github, posts in (("a pull request into main", ci_pull_request(), False),
                                    ("a pull request into a stacked branch", ci_pull_request("stack"), True),
                                    ("a push to main", ci_push(), True), ("a merge group", ci_merge_group(), False)):
            for result in ("success", "failure", "cancelled", "skipped"):
                for cancelled in (False, True):
                    with self.subTest(run=what, needed=result, cancelled=cancelled):
                        needs = {name: {"result": result, "outputs": {}} for name in post["needs"]}
                        self.assertEqual(evaluate(post["if"], needs, cancelled=cancelled, github=github),
                                         posts and not cancelled)
        self.assertEqual(post["needs"], ["plan", "build", "second", "build-main"])

    def test_the_gate_judges_each_run_into_main_whatever_ended_and_stands_under_its_name_there_alone(self):
        """GitHub counts a skipped check as a pass of a required one, so the gate's job is skipped only in a cancelled
        pull request's run, whose place another run took, and under another name for a base that is not main."""
        gate = self.doc["jobs"][GATE]
        for what, github, into_main in (("a pull request into main", ci_pull_request(), True),
                                        ("a pull request into a stacked branch", ci_pull_request("stack"), False),
                                        ("a push to main", ci_push(), True), ("a merge group", ci_merge_group(), True)):
            with self.subTest(run=what):
                self.assertEqual(gh_value(gate["name"], {"github": github}) == "ci-gate", into_main)
            for result in ("success", "failure", "cancelled", "skipped"):
                for cancelled in (False, True):
                    with self.subTest(run=what, needed=result, cancelled=cancelled):
                        needs = {name: {"result": result, "outputs": {}} for name in gate["needs"]}
                        self.assertEqual(evaluate(gate["if"], needs, cancelled=cancelled, github=github),
                                         into_main and not (cancelled and github["event_name"] == "pull_request"))

    def test_a_merge_group_is_built_whatever_its_drafts_concluded_and_no_other_run_is(self):
        job = self.doc["jobs"]["merge-group"]
        self.assertNotIn("needs", job)
        for github in (ci_pull_request(), ci_push(), ci_merge_group()):
            for cancelled in (False, True):
                with self.subTest(event=github["event_name"], cancelled=cancelled):
                    self.assertEqual(evaluate(job["if"], {}, cancelled=cancelled, github=github),
                                     github["event_name"] == "merge_group" and not cancelled)

    def test_a_pull_request_takes_our_machines_for_its_due_legs_and_the_ratchet_alone(self):
        ours = self.doc["jobs"]["build"]["runs-on"]
        self.assertFalse(ours.startswith("ubuntu-"), "a runner of GitHub's")
        for what, github, given, want in (
                ("no checker file", ci_pull_request(), {}, ["build", "ratchet"]),
                ("a checker file", ci_pull_request(), {"trees": BOTH_TREES}, ["build", "second", "ratchet"]),
                ("a plan that failed", ci_pull_request(), {"plan": "failure"}, ["build", "ratchet"]),
                ("a push", ci_push(), {}, ["plan", "build-main", "ratchet", "ratchet-main"]),
                ("a push with a checker file", ci_push(), {"trees": BOTH_TREES},
                 ["plan", "build-main", "ratchet", "ratchet-main"]),
                ("a merge group", ci_merge_group(), {}, [])):
            with self.subTest(run=what):
                self.assertEqual([name for name in ci_runs(self.doc, github, **given)
                                  if gh_value(self.doc["jobs"][name].get("runs-on"), {"github": github}) == ours], want)

    def bases(self, github, names=("plan", "build", "post")):
        """{job: the commit it takes as its base} for the run of github, step b run where its job has one."""
        found = {}
        with tempfile.TemporaryDirectory(prefix="oft-ci-yml-b-") as d:
            for name in names:
                steps = {"b": {"outputs": step_b(self.doc, name, github, os.path.join(d, name))}}
                scope = {"github": github, "steps": steps}
                job = self.doc["jobs"][name]
                rule = PLAN_BASE if name == "plan" else CI_BASE
                values = [s["env"][k] for s in job["steps"] for k in ("BASE", "B") if k in (s.get("env") or {})]
                values += [(s.get("with") or {})["ref"] for s in job["steps"]
                           if (s.get("with") or {}).get("path") == "base"]
                self.assertEqual(set(values), {rule}, name)
                found[name] = gh_value(rule, scope)
        return found

    def failing(self, step, d, begins, ends, says="gh: Server Error (HTTP 502)"):
        """step of post run in d, whose calls from the number begins on fail with says until ends seconds after the
        job's first call: its process."""
        return run_ci_step(self.doc, step, ci_pull_request(), d, FAILING_GH, STUB_FROM=str(begins),
                           STUB_UNTIL=str(ends), STUB_SAYS=says, STUB_FIRST=FIRST, B=FIRST)

    def test_post_makes_a_first_call_again_while_a_wait_can_cure_it_and_ends_at_once_where_none_can(self):
        """Each call of post's step b and of its read of fetch_module.py fails for 20 s: with a 5xx code, a 429, a rate
        limit's 403 or no answer the step makes it again, each pause longer than the one before, and takes nothing of a
        failed one, whose error body gh writes to its output. A 404, a 403 for another reason or a 422 ends the step at
        once, with an error that names the call and GitHub's answer."""
        b, read = self.doc["jobs"]["post"]["steps"][:2]
        for step, begins, wrote, holds, call in (
                (b, 1, "output", "s=%s\n" % FIRST, "commits/%s " % MERGE),
                (b, 2, "output", "s=%s\n" % FIRST, "compare/%s...%s " % (MERGE, FIRST)),
                (read, 1, "f.py", FIRST + "\n", "contents/buck2/internal/ci/fetch_module.py?ref=%s " % FIRST)):
            for says, cured in (("gh: Server Error (HTTP 502)", True), ("gh: slow down (HTTP 429)", True),
                                ("gh: You have exceeded a secondary rate limit. (HTTP 403)", True),
                                ("gh: API rate limit exceeded for installation ID 1. (HTTP 403)", True),
                                ("unexpected EOF", True), ("gh: Not Found (HTTP 404)", False),
                                ("gh: Resource not accessible by integration (HTTP 403)", False),
                                ("gh: No commit found for SHA: 0 (HTTP 422)", False)):
                with self.subTest(call=call, says=says), \
                        tempfile.TemporaryDirectory(prefix="oft-ci-yml-post-") as d:
                    r = self.failing(step, d, begins, 20, says)
                    self.assertEqual(r.returncode == 0, cured, r.stdout + r.stderr)
                    waits = os.path.join(d, "waits")
                    self.assertEqual(os.path.exists(waits), cured)
                    if cured:
                        with open(waits) as f:
                            self.assertEqual(f.read().split(), ["9", "18"])
                    else:
                        self.assertIn("::error::%s" % call, r.stderr)
                        self.assertIn(says, r.stderr)
                    with open(os.path.join(d, wrote)) as f:
                        self.assertEqual(f.read(), holds if cured else "")

    def test_post_s_first_reads_share_one_limit_of_15_minutes_from_the_job_s_first_call(self):
        """GitHub fails from the first, the second or the third of post's first reads on: step b's, the read of
        fetch_module.py and that module's own, each after the one before waited 10 minutes for its answer. The read
        ends the job with an error that names its last call, by the first try after 15 minutes from the job's first
        call, not 15 minutes after its own. An outage that step b waits out for almost 15 minutes fails none of them."""
        b, read, run_module = self.doc["jobs"]["post"]["steps"][:3]
        module, limit, last_pause = _ci_module("fetch_module"), 15 * 60, 160

        def of_the_module(d, answers):
            """The module's run in d as run_module's line gives it, its reads answered by answers: (its exit, its
            errors)."""
            clock, err = os.path.join(d, "t"), io.StringIO()

            def wait(seconds):
                os.utime(clock, (os.path.getmtime(clock) - seconds,) * 2)

            argv = [{"$B": FIRST, "m": os.path.join(d, "m"), "t": clock}.get(w, w)
                    for w in shlex.split(run_module["run"])[3:]]
            with mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": INTERNAL, "GH_TOKEN": "t"}), \
                    mock.patch.object(module.time, "sleep", wait), contextlib.redirect_stderr(err), \
                    mock.patch.object(module.urllib.request.OpenerDirector, "open", side_effect=answers):
                return module.main(argv), err.getvalue()

        for what, first, second, names in (
                ("the first read", 99999, None, "commits/%s" % MERGE),
                ("the second read", 600, 99999, "contents/buck2/internal/ci/fetch_module.py?ref=%s" % FIRST),
                ("the third read", 600, 0, "/graphql: "),
                ("none, once step b waited it out", 890, 0, None)):
            with self.subTest(fails=what), tempfile.TemporaryDirectory(prefix="oft-ci-yml-post-") as d:
                r = self.failing(b, d, 1, first)
                code, said = r.returncode, r.stderr
                if second is not None:
                    self.assertEqual(code, 0, said)
                    r = self.failing(read, d, 1, second)
                    code, said = r.returncode, r.stderr
                if what == "the third read":
                    self.assertEqual(code, 0, said)
                    code, said = of_the_module(d, module.urllib.error.URLError("planted outage"))
                took = time.time() - os.path.getmtime(os.path.join(d, "t"))
                self.assertLess(took, limit + last_pause)
                if names is None:
                    self.assertEqual(code, 0, said)
                    continue
                self.assertNotEqual(code, 0, said)
                self.assertGreaterEqual(took, limit)
                last = said.splitlines()[-1]
                self.assertTrue(last.startswith("::error::"), last)
                self.assertIn(names, last)

    def test_each_job_takes_its_base_by_the_base_rule(self):
        for what, github, want in (("a pull request into main", ci_pull_request(), FIRST),
                                   ("a pull request into a stacked branch", ci_pull_request("stack"), MAIN_BASE),
                                   ("a push to main", ci_push(), BEFORE)):
            with self.subTest(run=what):
                self.assertEqual(self.bases(github), dict.fromkeys(("plan", "build", "post"), want))
        stacked = self.bases(ci_pull_request("stack"))["plan"]
        self.assertNotEqual(stacked, ci_pull_request("stack")["event"]["pull_request"]["base"]["sha"])
        group = ci_merge_group()
        self.assertEqual(self.bases(group, ("plan",)), {"plan": GROUP_SHA},
                         "the plan job of a merge group would run the group's base's run.py, not the group's own")
        for what, github, want in (("a pull request into main", ci_pull_request(), FIRST),
                                   ("a pull request into a stacked branch", ci_pull_request("stack"), MAIN_BASE),
                                   ("a push to main", ci_push(), BEFORE), ("a merge group", group, GROUP_SHA)):
            with self.subTest(run=what):
                self.assertEqual(self.bases(github, (CONTAINER, "reads", GATE)),
                                 {CONTAINER: want, "reads": want, GATE: want})
        for github in (ci_pull_request(), ci_push()):
            [head] = [s.get("with") or {} for s in self.doc["jobs"]["build"]["steps"]
                      if (s.get("with") or {}).get("path") == "head"]
            self.assertEqual(gh_value(head.get("ref", "${{ github.sha }}"), {"github": github}), github["sha"])

    def lines(self, github):
        """[(job, script, command, options)] of each command, each part of a line between && and ;, of a job that runs
        for github that calls a CI command, its $NAME words from its step's, its job's and the workflow's env, as GitHub
        gives them for the run."""
        found = []
        runs = ci_runs(self.doc, github)
        with tempfile.TemporaryDirectory(prefix="oft-ci-yml-lines-") as d:
            for name in runs:
                job = self.doc["jobs"][name]
                b = step_b(self.doc, name, github, os.path.join(d, name)) if name in (
                    "plan", "build", "post", CONTAINER, "reads") else {}
                scope = {"github": github, "steps": {"b": {"outputs": b}}}
                for s in job.get("steps") or []:
                    text = s.get("run")
                    if not isinstance(text, str):
                        continue
                    self.assertNotIn("${{", text, "%s: a run: line reads an expression" % name)
                    env = dict(RUNNER, GITHUB_SHA=github["sha"])
                    for block in (self.doc.get("env"), job.get("env"), s.get("env")):
                        env.update({k: gh_text(gh_value(v, scope)) for k, v in (block or {}).items()})
                    words = shlex.split(text) if "STALL_GUARD" not in text else []
                    commands = [[]]
                    for w in words:
                        commands[-1:] = [commands[-1], []] if w in ("&&", ";") else [commands[-1] + [w]]
                    for command in commands:
                        command = [re.sub(r"\$\{?([A-Za-z_]\w*)\}?", lambda m: env.get(m.group(1), m.group(0)), w)
                                   for w in itertools.takewhile(lambda w: w not in (">", ">>", "|"), command)]
                        for k, word in enumerate(command):
                            script = os.path.basename(word)
                            if script in ("run.py", "fetch_module.py", "f.py"):
                                script = "fetch_module.py" if script == "f.py" else script
                                found.append((name, script) + parse_line(script, command[k + 1:]))
                                break
        return found


if __name__ == "__main__":
    unittest.main()
