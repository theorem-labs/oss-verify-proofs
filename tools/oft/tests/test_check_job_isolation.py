"""What pr.yml's check job holds and takes besides the change's proofs, read from the workflow files (Dispatch issue
OSSV-909, R1).  The check job compiles the change's own proofs, so the change's code runs in it with the job's token:
the job holds contents: read and packages: read alone (a); no job of pr.yml can cancel a run, lint, check and made_from
among them (b); the check job restores no Actions cache, whose entries another job can write (c); and it downloads
each draft binary itself, by the id of the artifact its own fetch-drafts leg uploaded, never by a name that another job
of the run can upload under (e).  No job of pr.yml, of release-check.yml or of a workflow they call holds id-token:
write unless ID_TOKEN_ALLOWED names it with the reason it runs no file of the change (d); pr.yml's corpus_rows job,
the one such job, compares keys.checker of the base and of the head before it signs in (f).

In this repository pr.yml's job check_route checks each leg's build parts as a Job of the build cluster, through its
internal local action, which calls agent-infra's CI route (Dispatch issue OSSV-1011, R3).  The route job holds
contents: read and id-token: write alone (a), restores no Actions cache, in its steps or in its local action (c), takes
each draft binary by the id of its leg's artifact (e), and is named in ID_TOKEN_ALLOWED (d); and no token reaches the
inputs or the command the route gives the Job (g).

Each test reads the workflows from WORKFLOWS when it starts, so that a control can point it at an edited copy.  They
are in a checkout only, so these tests skip in tools/oft alone (the runner image's copy)."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

from oft import yamlio
from oft.tests.helpers import NO_HOME, REPO, child_environment, git, git_commit, git_repo, with_scripts

# The folder every read of a workflow goes through; the folder two levels above it is the root with_scripts reads
# .github/scripts/pr/ from
WORKFLOWS = os.path.join(REPO, ".github", "workflows")
NO_WORKFLOWS = "no .github/workflows: tools/oft without the checkout around it"
# the workflows an event starts whose jobs (d) reads, each with every workflow it calls
STARTED = ("pr.yml", "release-check.yml")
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

    def test_no_step_of_the_check_job_restores_a_cache(self):
        """(c) An Actions cache entry is written by any job that can save one under its key, so a restore would put
        another job's bytes in the check job: no step of pr.yml's check job, nor of a local action it calls, uses
        actions/cache, actions/cache/restore or actions/cache/save."""
        found, _read = self.cache_steps("check")
        self.assertEqual(found, [], "steps of pr.yml's check job that restore or save a cache:\n" + "\n".join(found))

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
        No job of pr.yml, release-check.yml or a workflow they call holds it, but a job ID_TOKEN_ALLOWED names with its
        reason.  Each job's grant is read as GitHub gives it: its own permissions, else its workflow's; write-all
        writes every scope; a called workflow's job never holds more than the job that calls it, and with no block
        of its own or of its workflow inherits that job's grant.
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


if __name__ == "__main__":
    unittest.main()
