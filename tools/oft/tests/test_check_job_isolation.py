"""What pr.yml's check job holds and takes besides the change's proofs, read from the workflow files (Dispatch issue
OSSV-909, R1).  The check job compiles the change's own proofs, so the change's code runs in it with the job's token:
the job holds contents: read and packages: read alone (a); no job of pr.yml can cancel a run, lint, check and made_from
among them (b); the check job's one Actions cache step restores main's object store before its checkout, and no step of
it saves an entry (c); and it downloads each draft binary itself, by the id of the artifact its own fetch-drafts leg
uploaded, never by a name that another job of the run can upload under (e).  No job of pr.yml, of release-check.yml,
of job-route-admission.yml in this repository's checkout, or of a workflow they call holds id-token: write unless
ID_TOKEN_ALLOWED names it with the reason it runs no file of the change (d); pr.yml's corpus_rows job, the one such job,
compares keys.checker of the base and of the head before it signs in (f).

In this repository pr.yml's job check_route checks each leg's build parts as a Job of the build cluster, through its
internal local action, which calls agent-infra's CI route (Dispatch issue OSSV-1011, R3).  The route job holds
contents: read and id-token: write alone (a), restores no Actions cache, in its steps or in its local action (c), takes
each draft binary by the id of its leg's artifact (e), and is named in ID_TOKEN_ALLOWED (d); and no token reaches the
inputs or the command the route gives the Job (g).

GitObjectsStoreTest holds where the object store of main that images.yml keeps is saved and restored, and what it
holds (Dispatch issue OSSV-1117).

Each test reads the workflows from WORKFLOWS when it starts, so that a control can point it at an edited copy.  They
are in a checkout only, so these tests skip in tools/oft alone (the runner image's copy)."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

from oft import yamlio
from oft.tests.helpers import (INTERNAL, NO_HOME, PUBLIC, REPO, child_environment, gh_text, gh_value, git, git_commit,
                               git_repo, with_scripts)
from oft.tests.test_facts_review_gate import evaluate

# The folder every read of a workflow goes through; the folder two levels above it is the root with_scripts reads
# .github/scripts/pr/ from
WORKFLOWS = os.path.join(REPO, ".github", "workflows")
NO_WORKFLOWS = "no .github/workflows: tools/oft without the checkout around it"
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
    "job-route-admission.yml/job-route-admission": (
        "it signs in through projects/805240912354/locations/global/workloadIdentityPools/rocq-callers/providers/"
        "github-merge-group as " + "@".join(("rocq-merge-queue", "theorem-agent-infra.iam.gserviceaccount.com"))
        + " for the cases of agent-infra's Job route (LINUX-2713), in a merge queue group whose head commit names "
        "job-route-admission, and runs only the base's copy of tools/publish/job-route-admission/, which it checks "
        "out at merge_group.base_sha and holds to that commit before the sign-in"),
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
NO_ROUTE = "no dev/stream/: the public repository, whose pr.yml the cut made without the route jobs"
# the workflows an event starts whose jobs (d) reads, each with every workflow it calls.  job-route-admission.yml, the
# merge queue's check of agent-infra's Job route, is internal: the cut removes it (release_tree.INTERNAL) but keeps
# this module, whose names other released tests import.  So (d) reads it where it exists, and always in a checkout of
# this repository (ROUTE_HERE), which fails without it; the public repository's checkout has neither
ADMISSION = os.path.join(WORKFLOWS, "job-route-admission.yml")
STARTED = ("pr.yml", "release-check.yml") + (
    (os.path.basename(ADMISSION),) if ROUTE_HERE or os.path.exists(ADMISSION) else ())
# a step's call of a local action, from this checkout or from the base's (the job's base/ worktree)
LOCAL_ACTION = re.compile(r"\./(?:base/)?(\.github/actions/[A-Za-z0-9_.-]+)")
# the step of the route job that packs the Job's inputs and writes its command (OSSV-1011, I2)
PR_INPUTS = re.compile(r"ossv-verdicts[\"']?\s+pr-inputs\b")
# what carries the job's token or a secret into a value: (g) holds the Job's inputs and command free of each
CREDENTIAL = re.compile(r"\bsecrets\s*[.\[]|\bgithub\s*(?:\.\s*token\b|\[\s*'token'\s*\])|\bGH_TOKEN\b"
                        r"|\bGITHUB_TOKEN\b", re.IGNORECASE)

# A token's grant as GitHub reads a permissions value: (the level of each scope it does not name, {scope: level}), each
# level an index of LEVELS.  A mapping sets every scope it does not name to none; write-all writes every scope, id-token
# among them; read-all reads every scope.
# https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#permissions
LEVELS = ("none", "read", "write")
NONE, READ, WRITE = range(len(LEVELS))
# the jobs reading (b) names: three of those that run the change's code, which held actions: write for the merge
# queue's watch until Dispatch issue INFRA-5358
THE_THREE = ("lint", "check", "made_from")
# a call of a workflow of this repository, which GitHub runs from the same commit as its caller
CALL = re.compile(r"\./\.github/workflows/([A-Za-z0-9_.-]+\.ya?ml)")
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
        if not os.path.isdir(WORKFLOWS):
            self.skipTest(NO_WORKFLOWS)
        self.folder = WORKFLOWS
        self.docs, self.nodes = {}, {}

    def workflow(self, name):
        """The workflow file NAME of the folder, each step that runs a script of .github/scripts/pr/ given that
        script's text."""
        if name not in self.docs:
            self.docs[name] = with_scripts(yamlio.load_file(os.path.join(self.folder, name)),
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
                self.nodes[workflow] = yamlio.compose(f.read())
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
        No job of pr.yml, release-check.yml, job-route-admission.yml in this repository's checkout (STARTED) or a
        workflow they call holds it, but a job ID_TOKEN_ALLOWED names with its reason.  Each job's grant is read as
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
        them names secrets., github.token or GH_TOKEN: no with: of check_route's step that calls the action; no env:
        or with: of a step whose outputs that with: reads, nor of the step that runs ossv-verdicts pr-inputs, which
        packs the inputs and writes the command, nor the env: of the job or of the workflow, which those steps see;
        and no env: or with: of a step of the local action, which passes them on to the route."""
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
# another; the three files that save or restore it
STORE_PREFIX = "git-objects-v1-"
PUBLIC_ID, INTERNAL_ID, OTHER_ID = "1430054678", "1425069221", "123456789"
STORE_FILES = ("images.yml", "pr.yml", "release-check.yml")
SAVE = re.compile(r"actions/cache(?:/save)?@", re.IGNORECASE)
RESTORE = re.compile(r"actions/cache(?:/restore)?@", re.IGNORECASE)
CHECKOUT = re.compile(r"actions/checkout@", re.IGNORECASE)
# a path that names a repository's .git folder
GIT_DIR = re.compile(r"(?:^|/)\.git(?:/|$)")
SECRETS = re.compile(r"\bsecrets\s*[.\[]")
# a call of a status function: an if: without one waits for every job it needs, and is skipped when one is skipped
STATUS_CALL = re.compile(r"\b(?:success|failure|always|cancelled)\s*\(")
# the steps of images.yml's git_objects that T3 and T7 run, by their names
FETCH_STEP = "main, one commit deep, in a repository with no working tree"
KEY_STEP = "today's key"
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
# GitHub's startsWith(), which ignores case, as test_pr_archive_check.py gives it: the one function the if: and env:
# values these tests read call beside those of helpers.gh_value and test_facts_review_gate.evaluate
STORE_FUNCTIONS = {"startsWith": lambda text, start: gh_text(text).lower().startswith(gh_text(start).lower())}
# T4's table: each step that restores the store, as (<file>, <job>, the step's name or id), and the runs on which it
# may: GUARDED, in the public repository a push to main and the release App's release pull request from a branch of
# that repository, and in the internal one every run (OSSV-1117's D1); EVERY, every run; QUEUE, a merge queue group
# (pr.yml's private_ids, whose job runs there alone: Dispatch issue OSSV-636); MAIN, a push to main and a run by hand
# (release-check.yml has no pull request trigger); SAVED, the runs on which git_objects keeps a store (store_saved).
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
# T6: the jobs of the workflows a pull request or a merge queue group starts that check out the whole tree, each after
# a restore of the store.  check, controls and made_from among them, check and made_from in each leg of their matrices
# (Dispatch issue OSSV-1029): their checkout's filter and sparse-checkout are the plan's outputs, which a base
# with no guard (tools/publish/checkout_inputs.py) leaves empty, so that each checks out the whole tree there, as
# before (plan-lint-gate.sh); made_from, check and controls restore there alone, where the plan writes no
# checkout_filter (T4)
WHOLE_TREE_JOBS = ("pr.yml/check", "pr.yml/controls", "pr.yml/lint", "pr.yml/made_from", "pr.yml/private_ids",
                   "pr.yml/whole_tree_lint")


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
        return github["event_name"] == "workflow_dispatch" or (github["event_name"] == "push"
                                                               and github["ref"] == "refs/heads/main")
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
        return {"github": github,
                "needs": {n: {"result": "success", "outputs": dict(outputs.get(n, {}))} for n in self.needs(job)}}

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

    def test_object_store_runner_legs(self):
        """The internal store is saved and checked on both backends; the public release remains hosted."""
        for name, hosted in (("git_objects", "ubuntu-24.04"), ("git_objects_used", "ubuntu-24.04-4core")):
            job = self.job("images.yml", name)
            for repository_id, wanted in ((PUBLIC_ID, [hosted]),
                                          (INTERNAL_ID, [hosted, "linux-16cpu-microvm"])):
                with self.subTest(job=name, repository=repository_id):
                    event = "push" if repository_id == PUBLIC_ID else "schedule"
                    github = {"repository_id": repository_id, "ref": "refs/heads/main", "event_name": event}
                    self.assertTrue(self.job_runs("images.yml", name, github))
                    if repository_id == INTERNAL_ID:
                        self.assertTrue(self.job_runs("images.yml", name, dict(github, event_name="workflow_dispatch")))
                    legs = cache_runner_legs(job, github)
                    self.assertCountEqual(legs, wanted)
                    self.assertIs(job["strategy"]["fail-fast"], False)
                    groups = [gh_value(job["concurrency"]["group"],
                                       {"github": dict(github, ref=ref), "matrix": {"runner": runner}})
                              for runner in legs for ref in ("refs/heads/main", "refs/heads/rehearsal")]
                    self.assertEqual(len(set(groups)), len(groups), "each runner and ref needs its own group")

    def test_object_writers_do_not_race_on_the_shared_fallback_cache(self):
        job = self.job("images.yml", "git_objects")
        self.assertEqual(job["strategy"].get("max-parallel"), 1,
                         "until routing is enabled, the second leg must look up the key after the first saves it")

    def test_a_failed_writer_does_not_skip_the_other_legs_restore_check(self):
        job = self.job("images.yml", "git_objects_used")
        for result, cancelled, wanted in (("success", False, True), ("failure", False, True),
                                          ("skipped", False, False), ("cancelled", True, False)):
            with self.subTest(result=result, cancelled=cancelled):
                needs = {"git_objects": {"result": result}}
                self.assertIs(evaluate(job.get("if") or "success()", needs, cancelled=cancelled), wanted)

    def test_cleanup_runs_only_on_the_hosted_main_leg(self):
        """GitHub's REST API cannot list the microVM leg's in-cluster cache entry."""
        _i, step, where = self.git_objects_step("today's store is the only one")
        for repo, ref, runner, wanted in (
                (PUBLIC_ID, "refs/heads/main", "ubuntu-24.04", True),
                (INTERNAL_ID, "refs/heads/main", "ubuntu-24.04", True),
                (INTERNAL_ID, "refs/heads/main", "linux-16cpu-microvm", False),
                (INTERNAL_ID, "refs/heads/rehearsal", "ubuntu-24.04", False)):
            with self.subTest(repo=repo, ref=ref, runner=runner):
                scope = {"github": {"ref": ref, "repository_id": repo}, "matrix": {"runner": runner}}
                self.assertIs(gh_value("${{ %s }}" % step["if"], scope), wanted, where)

    def test_guard_reads_its_own_writer_legs_key(self):
        """When writers start on different UTC dates, each guard still reads only its own backend's key."""
        writer = self.job("images.yml", "git_objects")
        guard = self.job("images.yml", "git_objects_used")
        _i, lookup, _at = self.git_objects_step("is today's store kept already")
        _i, save, _at = self.git_objects_step("keep it for today")
        self.assertIs(lookup["with"]["lookup-only"], True)
        restore = next(step for step in guard["steps"] if step.get("id") == "store")
        self.assertIn("git_objects", self.needs(guard))
        self.assertIs(restore["with"]["fail-on-cache-miss"], True)
        self.assertNotIn("restore-keys", restore["with"])
        keys = {"ubuntu-24.04": "git-objects-v1-2026-01-01",
                "linux-16cpu-microvm": "git-objects-v1-2026-01-02"}
        outputs = {}
        for runner, key in keys.items():
            scope = {"matrix": {"runner": runner}, "steps": {"key": {"outputs": {"key": key}}}}
            self.assertEqual(gh_value(lookup["with"]["key"], scope), key)
            self.assertEqual(gh_value(save["with"]["key"], scope), key)
            for name, expr in writer["outputs"].items():
                value = gh_value(expr, scope)
                if value:
                    self.assertNotIn(name, outputs, "the last writer must not overwrite the other leg's key")
                    outputs[name] = value
        for runner, writer_runner in (("ubuntu-24.04-4core", "ubuntu-24.04"),
                                      ("linux-16cpu-microvm", "linux-16cpu-microvm")):
            scope = {"matrix": {"runner": runner}, "needs": {"git_objects": {"outputs": outputs}}}
            self.assertEqual(gh_value(restore["with"]["key"], scope), keys[writer_runner], runner)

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
        on a merge queue branch (CI rule 9).  Each repository (the public one, the internal one, another), event and ref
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
        private-ids decides, in a merge queue group, where its job's if: runs it alone; release-check.yml's check on a
        push to main and on a run by hand; images.yml's two jobs where git_objects saves.  A restore the table does not
        name fails, so that a new one is classified before it lands.  Each row is read over each route of STORE_PLANS:
        under the first, a base with no guard and a lint that reads every file, it runs on those runs; under each other
        route it runs on the same runs but where that route names it, and then on none.  So each route is the others'
        control."""
        wrong = []
        for workflow, name, i, s in self.store_restores():
            if (workflow, name, label(s, i)) not in STORE_RESTORES:
                wrong.append("%s: %s/%s's step %r restores the object store, and STORE_RESTORES does not say where it "
                             "may" % (self.at(workflow, "jobs", name, "steps", i), workflow, name, label(s, i)))
        self.assertLessEqual(set().union(*(rows for _plan, _under, rows in STORE_PLANS)), set(STORE_RESTORES))
        events = store_events()
        for (workflow, name, step), row in STORE_RESTORES.items():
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

    def test_every_whole_tree_checkout_of_a_pull_request_job_starts_after_a_restore_of_the_store(self):
        """A whole-tree checkout with no store downloads every object of the tree.  So in every job of every workflow
        that a pull request or a merge queue group starts, each actions/checkout with no filter and no sparse-checkout
        comes after a step of the same job that restores the store, pr.yml's check among them, which compiles the
        change's proofs and restores the store alone (PrCheckIsolationWorkflowTest, (c)).  A filter or a sparse set
        that an expression gives is read as on a base with no guard, whose plan writes no checkout_filter and no
        checkout_<job> (PLAN_OUTPUTS): empty, the whole tree.  Those jobs are WHOLE_TREE_JOBS."""
        restores = {(workflow, name, i) for workflow, name, i, _s in self.store_restores()}
        found, wrong = [], []
        for workflow in self.workflow_files():
            doc = self.workflow(workflow)
            if not {"pull_request", "merge_group"} & set(self.events(workflow)):
                continue
            for name, job in (doc.get("jobs") or {}).items():
                scope = self.scope(job, {})
                for i, s in enumerate(job.get("steps") or []):
                    given = s.get("with") or {}
                    if not CHECKOUT.match(str(s.get("uses", "")).strip()) or any(
                            gh_text(gh_value(given.get(key), scope, STORE_FUNCTIONS)).strip()
                            for key in ("filter", "sparse-checkout")):
                        continue
                    here = "%s/%s" % (workflow, name)
                    found.append(here)
                    if not any((workflow, name, j) in restores for j in range(i)):
                        wrong.append("%s: %s's whole-tree checkout %r comes after no restore of the object store" % (
                            self.at(workflow, "jobs", name, "steps", i), here, label(s, i)))
        self.assertEqual(wrong, [], "whole-tree checkouts with no object store:\n" + "\n".join(wrong))
        self.assertEqual(sorted(set(found)), sorted(WHOLE_TREE_JOBS), "the jobs with a whole-tree checkout")

    def test_each_public_push_saves_a_store_of_its_own_commit_and_the_internal_repository_one_a_day(self):
        """A release's two pull requests merge on one day, so a public key of the date alone would keep the first
        push's store and skip the second's.  images.yml/git_objects' step "today's key", its env: given the public
        and the internal repository's id and a commit, and its script run as GitHub runs it, gives
        git-objects-v1-<today, UTC>-<the commit> in the public repository, and git-objects-v1-<today, UTC> in the
        internal one, whose cache holds one store alone; each starts with the prefix every restore asks for."""
        _i, step, where = self.git_objects_step(KEY_STEP)
        asked = sorted({k.strip() for _w, _n, _i, s in self.store_restores() for field in ("key", "restore-keys")
                        for k in str((s.get("with") or {}).get(field, "")).splitlines()
                        if k.strip() and "${{" not in k})
        self.assertTrue(asked, "no restore of the object store names a key prefix")
        sha = "ab" * 20
        wrong = []
        with tempfile.TemporaryDirectory(prefix="oft-git-objects-key-") as d:
            for repository_id, suffix in ((PUBLIC_ID, "-" + sha), (INTERNAL_ID, "")):
                output = os.path.join(d, "output-" + repository_id)
                open(output, "w").close()
                days = {time.strftime("%Y-%m-%d", time.gmtime())}
                r = self.run_step(step, {"repository_id": repository_id, "sha": sha}, d, GITHUB_OUTPUT=output)
                days.add(time.strftime("%Y-%m-%d", time.gmtime()))
                self.assertEqual(r.returncode, 0, "%s failed:\n%s" % (where, r.stdout + r.stderr))
                with open(output) as f:
                    lines = f.read().splitlines()
                want = sorted("key=%s%s%s" % (STORE_PREFIX, day, suffix) for day in days)
                if len(lines) != 1 or lines[0] not in want:
                    wrong.append("%s gives %s in the repository of id %s, not %s" % (where, lines, repository_id,
                                                                                    " or ".join(want)))
                wrong += ["%s gives %s, which does not start with %s, the prefix a restore asks for" % (
                    where, line, prefix) for line in lines for prefix in asked
                    if not line.removeprefix("key=").startswith(prefix)]
        self.assertEqual(wrong, [], "the keys of the object store:\n" + "\n".join(wrong))


if __name__ == "__main__":
    unittest.main()
