"""Who may write the GitHub Actions cache, read from the workflow files (Dispatch issue OSSV-944, R1 and R2).

A later run or job restores a cache entry before any of its own steps run, so an entry that a run of a pull request
or of the merge queue saves can run code of the change in the steps that judge it.  So only a branch's own push,
schedule or run by hand writes the cache, but for one job: facts-review.yml's keep sets write-only, and on
pull_request_target it saves its own facts-review/ entries alone.  Every workflow sets cache-mode read or none at its
top (T1), but review.lock.yml (TOP_EXCEPTION), whose compiler has no key for it; each cache-mode is one of GitHub's
four values (T2); no job sets write-only but facts-review.yml's keep, and that job only while each trigger of its file
is pull_request_target or workflow_dispatch (WRITE_ONLY_EVENTS, T3); the if: of each job that sets write is an event
term and a branch term (T4, by the reader that T6 holds); a called workflow asks for no more than its caller allows
(T5); only a job that may write saves (T8); and each restore has such a writer (T9).  T7 holds that each rule fails a
wrong copy of the workflows.  T10 holds two facts of review.lock.yml, most of whose jobs set no cache-mode: its job
agent sets read, and no setup action of it turns its cache on.

problems(folder) gives every problem of the workflow files of a folder, so that a check can run it on other files.
Each test reads the workflows from WORKFLOWS when it starts, so that a control can point it at an edited copy.
https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching"""
import os
import re
import shutil
import tempfile
import unittest

from oft import yamlio
from oft.tests import test_check_job_isolation
# WORKFLOWS is the folder every test reads, a name of this module too, so that a control can point it elsewhere; the
# folder two levels above it is the root whose local actions its steps call
from oft.tests.helpers import NO_PR_YML, WORKFLOWS, folded, gh_tree, workflow_yaml
from oft.tests.test_check_job_isolation import CALL, RESTORE, SAVE, label
from oft.tests.test_facts_review_gate import evaluate

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/buck2/python/workflow_yaml.py",
    "/tools/oft/ci/project-models/action.yml",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/.github/actions",
    "/.github/workflows",
)
TEST_NAMED = (
    ".",
)
CUT_SKIP_REASONS = (
    "no .github/workflows/pr.yml beside tools/oft",
    "the folder has no facts-review.yml",
    "the folder lacks a file this row edits",
)

# GitHub's four values of cache-mode; those a workflow's top may set (R1); those that let a job save.
# https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax (cache-mode)
MODES = ("none", "read", "write-only", "write")
TOP_MODES = ("read", "none")
WRITERS = ("write", "write-only")
# GitHub's order of the modes for a caller's limit, as the modes within each: none < read < write and
# none < write-only < write, and read and write-only do not overlap.  GitHub counts each cache-mode of the called file,
# its top's and each job's.
# https://docs.github.com/en/actions/how-tos/reuse-automations/reuse-workflows ("Controlling cache access in reusable
# workflows")
WITHIN = {"none": ("none",), "read": ("none", "read"), "write-only": ("none", "write-only"), "write": MODES}
# {"<workflow file>/<job>": "<why>"}: the jobs that may set write-only (R1), each only while each trigger of its
# workflow is one of WRITE_ONLY_EVENTS (T3)
WRITE_ONLY_ALLOWED = {
    "facts-review.yml/keep": "it keeps the conversation of a review for the next push's review, and it holds no "
                             "permission, checks nothing out and runs no script (the top of that file)",
}
# The triggers on which a job of WRITE_ONLY_ALLOWED may set write-only (T3), the two of facts-review.yml.  The spec
# gives keep its exception because a pull_request_target event starts it: such a run saves only the pull request's own
# facts-review/ entries and runs no code of the change.  A run by hand is the other trigger.  T3 refuses every other
# trigger, among them pull_request, pull_request_review and pull_request_review_comment, which run on the pull
# request's merge ref; merge_group, which runs on a merge queue branch; issue_comment and workflow_run, which run on
# the default branch's ref; and push, which runs on the ref of the branch it pushes.  So no job of a pull_request or
# merge_group run saves: T3 holds it for write-only, and T4 for write.
WRITE_ONLY_EVENTS = ("pull_request_target", "workflow_dispatch")
# a step's call of a local action, ./<its folder>
LOCAL_CALL = re.compile(r"\./([^@\s]+)")
SETUP_GO = re.compile(r"actions/setup-go@", re.IGNORECASE)
# the cache input of each setup action that is on when a step leaves it out, by the action.yml of the pinned versions
CACHE_BY_DEFAULT = {"actions/setup-go": {"cache": True}, "actions/setup-node": {"package-manager-cache": True}}
# The one workflow file that T1 does not hold: gh-aw, which compiles it from review.md, has no key for a cache-mode at
# the top.  T8 holds this file too, so no step of it that uses actions/cache or actions/cache/save saves, and T10 holds
# what T8 does not read.
TOP_EXCEPTION = "review.lock.yml"

# R1's terms, as nodes of helpers.gh_tree.  An event test is github.event_name == '<e>' for a push, a schedule or a run
# by hand; a branch test is !startsWith(github.ref, 'refs/heads/gh-readonly-queue/') or github.ref ==
# 'refs/heads/main'.  An event term is an event test, an || each of whose parts is an event term, or an && one of whose
# parts is an event term; a branch term likewise.  Operands in the other order are no test.
EVENTS = ("push", "schedule", "workflow_dispatch")
EVENT_TESTS = tuple(("==", ("name", "github.event_name"), ("literal", e)) for e in EVENTS)
QUEUE_BRANCHES = "refs/heads/gh-readonly-queue/"
BRANCH_TESTS = (("not", ("call", "startsWith", [("name", "github.ref"), ("literal", QUEUE_BRANCHES)])),
                ("==", ("name", "github.ref"), ("literal", "refs/heads/main")))


def shown(value):
    """VALUE as a message gives it: a text as it is, any other value as Python writes it."""
    return value if isinstance(value, str) else repr(value)


def jobs(doc):
    """The jobs of the workflow DOC that are mappings, by id."""
    given = doc.get("jobs")
    return {name: job for name, job in given.items() if isinstance(job, dict)} if isinstance(given, dict) else {}


def events(doc):
    """The events of the on: of DOC, whether the file writes it as a word, a list or a mapping."""
    on = doc.get("on")
    if isinstance(on, dict):
        return list(on)
    return [on] if isinstance(on, str) else list(on) if isinstance(on, list) else []


def mode(doc, job):
    """The cache-mode JOB of the workflow DOC runs with: its own, else its workflow's top's; None when neither sets
    one."""
    return job["cache-mode"] if "cache-mode" in job else doc.get("cache-mode")


def within(value, limit):
    """Whether the cache-mode VALUE is within LIMIT by GitHub's order (WITHIN); a value GitHub does not read is within
    no limit, and no value is within one GitHub does not read."""
    return isinstance(limit, str) and isinstance(value, str) and value in WITHIN.get(limit, ())


def path_lines(value):
    """A path: input as T9 compares it, each line without the white space around it; None for no input."""
    return None if value is None else tuple(line.strip() for line in str(value).strip().splitlines())


def go_cache(given):
    """Whether the inputs GIVEN of an actions/setup-go step say cache: true, which is the action's default (its
    action.yml at the pinned d8cbb804, v7.1.0)."""
    return str(given.get("cache", True)).lower() == "true"


def condition(value):
    """(the tree of the if: VALUE, None), or (None, why VALUE has no form that R1 reads): no if:, a YAML value that is
    no text, a text that holds ${{ but is not one ${{ }} from its first character to its last, an empty one, or one
    that helpers.gh_tree cannot read.  GitHub reads a value of the third kind as a text, which is true.  The line break
    that a | or > block keeps at its end, or a space before or after the ${{ }}, makes such a value, so the test of it
    reads the value as YAML gives it, before the white space is joined.  A text with no ${{ is one expression, whatever
    white space it holds.
    https://codeql.github.com/codeql-query-help/actions/actions-if-expression-always-true-high/"""
    if value is None:
        return None, "is missing"
    if not isinstance(value, str):
        return None, "is the YAML value %r, no text" % (value,)
    if "${{" in value and not (value.startswith("${{") and value.endswith("}}") and "${{" not in value[3:]):
        return None, ("holds ${{ but is not one ${{ }} from its first character to its last (a line break or a space "
                      "outside it counts), so GitHub reads it as a text, which is true")
    text = " ".join(value.split())
    if not text:
        return None, "is empty"
    try:
        return gh_tree(text), None
    except ValueError as e:
        return None, "is no expression the reader reads (%s)" % e


def term(node, tests):
    """Whether NODE is a term of TESTS: one of them, an || each of whose parts is a term, or an && one of whose parts is
    a term."""
    if node in tests:
        return True
    if node[0] == "or":
        return all(term(part, tests) for part in node[1])
    return node[0] == "and" and any(term(part, tests) for part in node[1])


def writer_condition(value):
    """What R1 misses in VALUE, the if: of a job that sets write: [] when it is an event term and a branch term, else
    each way it is not."""
    tree, why = condition(value)
    if tree is None:
        return [why]
    return [what for what, tests in (("is no event term", EVENT_TESTS), ("is no branch term", BRANCH_TESTS))
            if not term(tree, tests)]


def without_line(problem):
    """PROBLEM without the line of its `<file>:<line>: `, which an edit of the file above it moves."""
    return re.sub(r"^([^:]*):[^:]*: ", r"\1: ", problem, count=1)


class Folder:
    """The workflow files directly in a folder (*.yml and *.yaml), each read once, and the root whose local actions
    their steps call: by default the folder two levels above it, the checkout whose .github/workflows it is.  unread
    holds a problem for each file that is no YAML mapping."""
    # `<file>:<line>` of the key at a path of keys, as test_check_job_isolation reads it (it reads self.folder and
    # keeps each file's node tree in self.nodes)
    at = test_check_job_isolation.PrCheckIsolationWorkflowTest.at

    def __init__(self, folder, root=None):
        self.folder, self.nodes, self.docs, self.unread, self.actions = folder, {}, {}, [], {}
        self.root = os.path.dirname(os.path.dirname(folder)) if root is None else root
        for name in sorted(os.listdir(folder)):
            path = os.path.join(folder, name)
            if not name.endswith((".yml", ".yaml")) or not os.path.isfile(path):
                continue
            doc = self.read(path, name)
            if isinstance(doc, dict):
                self.docs[name] = doc
            elif doc is not None:
                self.unread.append("%s:1: its top is no mapping" % name)

    def read(self, path, where):
        """The YAML of the file PATH, read by the workflow loader (helpers.workflow_yaml), or None with a problem in
        unread when it cannot read it."""
        with open(path, encoding="utf-8") as f:
            text = f.read()
        loader = workflow_yaml()
        try:
            return loader.load(text, where=where)
        except (yamlio.YamlError, getattr(loader, "WorkflowYamlError", yamlio.YamlError)) as e:
            line = re.search(r"\bline (\d+)", str(e))
            self.unread.append("%s:%s: no YAML this test reads: %s" % (where, line.group(1) if line else 1, e))
            return None

    def place(self, name, *keys):
        """`<file>:<line>` of the key at KEYS of the file NAME, or of the nearest one above it; line 1 for none."""
        where = self.at(name, *keys)
        return name + ":1" if where.endswith(":?") else where

    def action(self, uses):
        """(its folder from the root, its steps) for the local action that a step's USES calls (./<path>), read from
        <path>/action.yml or action.yaml under the root, and else from <path> without its first part (a checkout of
        this repository in a folder of the job's workspace: ./base/..., ./helpers/..., ./work/...); None when USES
        calls no local action or the root holds neither.  The steps are the action's runs.steps; a local action that
        they call is not read."""
        m = LOCAL_CALL.fullmatch(uses)
        if not m or m.group(1).endswith((".yml", ".yaml")):
            return None
        parts = [p for p in m.group(1).split("/") if p not in ("", ".")]
        for rel in (parts, parts[1:]):
            for name in ("action.yml", "action.yaml"):
                path = os.path.join(self.root, *rel, name)
                if not rel or not os.path.isfile(path):
                    continue
                if path not in self.actions:
                    doc = self.read(path, "/".join(rel + [name]))
                    runs = doc.get("runs") if isinstance(doc, dict) else None
                    own = runs.get("steps") if isinstance(runs, dict) else None
                    self.actions[path] = own if isinstance(own, list) else []
                return "/".join(rel), self.actions[path]
        return None

    def cache_steps(self, job):
        """[(index, what, step, inputs)]: each step of JOB, and each step of each local action one of them calls
        (Folder.action).  INDEX is that of the job's step, WHAT names the step, INPUTS is its with: (a mapping)."""
        out = []
        for i, s in enumerate(job.get("steps") or []):
            if not isinstance(s, dict):
                continue
            out.append((i, "step %r" % label(s, i), s))
            found = self.action(str(s.get("uses", "")).strip())
            if found:
                rel, own = found
                out += [(i, "step %r, through %s's step %r" % (label(s, i), rel, label(a, j)), a)
                        for j, a in enumerate(own) if isinstance(a, dict)]
        return [(i, what, s, s.get("with") if isinstance(s.get("with"), dict) else {}) for i, what, s in out]

    def every_job(self):
        """[(file, doc, job id, job)] of each workflow file, in the files' order."""
        return [(name, doc, job_id, job) for name, doc in self.docs.items() for job_id, job in jobs(doc).items()]

    def top_problems(self):
        """T1: each workflow sets cache-mode read or none at its top, but TOP_EXCEPTION."""
        out = []
        for name, doc in self.docs.items():
            if name == TOP_EXCEPTION:
                continue
            if "cache-mode" in doc:
                if doc["cache-mode"] not in TOP_MODES:
                    out.append("%s: its top sets cache-mode %s, not read or none" % (
                        self.place(name, "cache-mode"), shown(doc["cache-mode"])))
                continue
            where = self.place(name, "permissions" if "permissions" in doc else "jobs")
            out.append("%s: its top sets no cache-mode, so each of its jobs without a cache-mode of its own takes "
                       "GitHub's default, which writes on a trusted event" % where)
        return out

    def declarations(self, doc):
        """[(keys, what, value)]: each cache-mode of the workflow DOC, its top's and each job's, with the keys of the
        file's path to it, from which place() gives its line where a problem names it."""
        out = []
        if "cache-mode" in doc:
            out.append((("cache-mode",), "its top's cache-mode", doc["cache-mode"]))
        return out + [(("jobs", job_id, "cache-mode"), "job %s's cache-mode" % job_id, job["cache-mode"])
                      for job_id, job in jobs(doc).items() if "cache-mode" in job]

    def value_problems(self):
        """T2: each cache-mode is one of GitHub's four values, and none is an expression."""
        out = []
        for name, doc in self.docs.items():
            for keys, what, value in self.declarations(doc):
                if isinstance(value, str) and "${{" in value:
                    out.append("%s: %s %s holds an expression, which cache-mode does not take" % (
                        self.place(name, *keys), what, value))
                elif value not in MODES:
                    out.append("%s: %s %s is none of GitHub's four values (%s)" % (
                        self.place(name, *keys), what, shown(value), ", ".join(MODES)))
        return out

    def write_only_problems(self):
        """T3: no job sets write-only but those of WRITE_ONLY_ALLOWED, and each trigger of the workflow of each of those
        is one of WRITE_ONLY_EVENTS."""
        out = []
        for name, doc, job_id, job in self.every_job():
            if job.get("cache-mode") != "write-only":
                continue
            if "%s/%s" % (name, job_id) not in WRITE_ONLY_ALLOWED:
                out.append("%s: job %s sets cache-mode write-only, which only the jobs of WRITE_ONLY_ALLOWED may (R1)"
                           % (self.place(name, "jobs", job_id, "cache-mode"), job_id))
                continue
            out += ["%s: job %s sets cache-mode write-only, and its workflow runs on %s: only %s may start a job that "
                    "sets write-only (R1)" % (self.place(name, "on", e), job_id, shown(e),
                                              " and ".join(WRITE_ONLY_EVENTS))
                    for e in events(doc) if e not in WRITE_ONLY_EVENTS]
        return out

    def writer_problems(self):
        """T4: the if: of each job that sets cache-mode write is an event term and a branch term."""
        out = []
        for name, _doc, job_id, job in self.every_job():
            if job.get("cache-mode") != "write":
                continue
            missing = writer_condition(job.get("if"))
            if missing:
                out.append("%s: job %s sets cache-mode write, and its if: %s (R1: only a push, a schedule or a run by "
                           "hand on a branch that is no merge queue branch may write)" % (
                               self.place(name, "jobs", job_id, "if" if "if" in job else "cache-mode"), job_id,
                               " and ".join(missing)))
        return out

    def call_problems(self):
        """T5: for each call of a workflow of the folder (a job's uses: ./.github/workflows/<file>), the limit is the
        calling job's cache-mode, else its workflow's top's, and each cache-mode of the called file is within it.  A
        caller that sets neither declares no limit."""
        out = []
        for name, doc, job_id, job in self.every_job():
            m = CALL.fullmatch(str(job.get("uses", "")).strip())
            if not m:
                continue
            if "cache-mode" in job:
                limit, whose = job["cache-mode"], "%s's job %s" % (name, job_id)
            elif "cache-mode" in doc:
                limit, whose = doc["cache-mode"], "%s's top" % name
            else:
                continue
            called = m.group(1)
            if called not in self.docs:
                out.append("%s: job %s calls %s, which is no workflow file of the folder that this test reads" % (
                    self.place(name, "jobs", job_id, "uses"), job_id, called))
                continue
            out += ["%s: %s %s is not within %s, the limit of %s, which calls this file: GitHub starts no such run" % (
                self.place(called, *keys), what, shown(value), shown(limit), whose)
                for keys, what, value in self.declarations(self.docs[called]) if not within(value, limit)]
        return out

    def save_problems(self):
        """T8: each step that uses actions/cache/save or actions/cache, in a job or in a local action it calls, is in a
        job whose cache-mode is write or write-only."""
        out = []
        for name, doc, job_id, job in self.every_job():
            given = mode(doc, job)
            if given in WRITERS:
                continue
            words = "unset (neither the job nor its workflow's top sets one)" if given is None else shown(given)
            out += ["%s: job %s's %s saves a cache (%s), in a job whose cache-mode is %s, not write or write-only "
                    "(R2: only a writer saves)" % (self.place(name, "jobs", job_id, "steps", i, "uses"), job_id, what,
                                                    str(s["uses"]).strip().split("@")[0], words)
                    for i, what, s, _with in self.cache_steps(job) if SAVE.match(str(s.get("uses", "")).strip())]
        return out

    def restore_problems(self):
        """T9: each step that uses actions/cache/restore or actions/cache has a save step of a writer job (cache-mode
        write or write-only) with the same path:, and each actions/setup-go step with cache: true has a setup-go step of
        a writer job with cache: true and the same cache-dependency-path:."""
        saved, go = set(), set()
        for _name, doc, _job_id, job in self.every_job():
            if mode(doc, job) not in WRITERS:
                continue
            for _i, _what, s, given in self.cache_steps(job):
                uses = str(s.get("uses", "")).strip()
                if SAVE.match(uses):
                    saved.add(path_lines(given.get("path")))
                if SETUP_GO.match(uses) and go_cache(given):
                    go.add(path_lines(given.get("cache-dependency-path")))
        out = []
        for name, _doc, job_id, job in self.every_job():
            for i, what, s, given in self.cache_steps(job):
                uses, path, needed = str(s.get("uses", "")).strip(), path_lines(given.get("path")), None
                if RESTORE.match(uses) and path not in saved:
                    needed = "the path %r, and no save step of a writer job saves that path" % "\n".join(path or ())
                go_path = path_lines(given.get("cache-dependency-path"))
                if SETUP_GO.match(uses) and go_cache(given) and go_path not in go:
                    needed = ("the Go cache of actions/setup-go (cache-dependency-path %r), and no writer job has a "
                              "setup-go step with cache: true and that cache-dependency-path"
                              % "\n".join(go_path or ()))
                if needed:
                    out.append("%s: job %s's %s restores %s (R2: each restored cache has a writer)" % (
                        self.place(name, "jobs", job_id, "steps", i, "uses"), job_id, what, needed))
        return out


def problems(folder, root=None):
    """Every problem of the workflow files directly in FOLDER (*.yml, *.yaml), each `<file>:<line>: <what is wrong>`:
    a file no test reads, then those of T1, T2, T3, T4, T5, T8 and T9.  The local actions their steps call are read
    from ROOT, by default the folder two levels above FOLDER."""
    f = Folder(folder, root)
    return (f.unread + f.top_problems() + f.value_problems() + f.write_only_problems() + f.writer_problems()
            + f.call_problems() + f.save_problems() + f.restore_problems())


# T6: if: texts of a job that sets write that R1 accepts, each bare; the test reads each inside ${{ }} and folded over
# lines too
ACCEPTED = (
    # pr.yml's cache_in_main, as Dispatch issue OSSV-944's plan gives it
    "!cancelled() && github.event_name == 'push' && github.ref == 'refs/heads/main' && (needs.lint.result == 'success' "
    "|| needs.plan.result == 'skipped')",
    # images.yml's git_objects, as Dispatch issue OSSV-944's plan gives it
    "!startsWith(github.ref, 'refs/heads/gh-readonly-queue/') && github.repository_id == '1425069221' && "
    "(github.event_name == 'schedule' || github.event_name == 'workflow_dispatch')",
    # git_objects as pull request #4671 of this repository gives it (Dispatch issue OSSV-1117; spec R1): an event term
    # for each repository, inside an ||
    "!startsWith(github.ref, 'refs/heads/gh-readonly-queue/') && ((github.repository_id == '1425069221' && "
    "(github.event_name == 'schedule' || github.event_name == 'workflow_dispatch')) || (github.repository_id == "
    "'1430054678' && github.event_name == 'push'))",
    # release-check.yml's check, as Dispatch issue OSSV-944's plan gives it
    "!cancelled() && needs.plan.result == 'success' && needs.plan.outputs.units != '0' && "
    "(needs.fetch-drafts.result == 'success' || needs.fetch-drafts.result == 'skipped') && "
    "(github.event_name == 'push' || github.event_name == 'workflow_dispatch') && "
    "!startsWith(github.ref, 'refs/heads/gh-readonly-queue/')",
    # repo-pair-preview.yml's go-cache, as Dispatch issue OSSV-944's plan gives it
    "github.event_name == 'push' && github.ref == 'refs/heads/main'",
    # an || of event tests beside a branch test
    "(github.event_name == 'schedule' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'",
)
# T6: if: values of a job that sets write that R1 refuses, each with why
REFUSED = (
    ("github.event_name == 'push' || true", "an || whose second part is no event test"),
    ("github.ref == 'refs/heads/main'", "no event test"),
    ("github.event_name != 'pull_request' && github.ref == 'refs/heads/main'", "!= is no event test"),
    ("github.event_name == 'push'", "no branch test"),
    ("github.event_name == 'push' && github.ref == 'refs/heads/main' || github.event_name == 'pull_request'",
     "&& binds tighter than ||: an || whose second part is no event term"),
    ("github.event_name == 'pull_request' && github.ref == 'refs/heads/main'", "pull_request is no event of R1"),
    ("startsWith(github.ref, 'refs/heads/gh-readonly-queue/') && github.event_name == 'push'",
     "a merge queue branch alone"),
    ("github.ref != 'refs/heads/main' && github.event_name == 'push'", "!= is no branch test"),
    ("!(github.event_name == 'pull_request') && github.ref == 'refs/heads/main'", "a ! is no event test"),
    ("'push' == github.event_name && 'refs/heads/main' == github.ref", "operands in the other order"),
    ("github.event_name == 'push' && github.ref == 'refs/heads/main' || always()", "an || with always()"),
    ("${{ github.event_name == 'push' }} && ${{ github.ref == 'refs/heads/main' }}",
     "two ${{ }}: GitHub reads a text, which is true"),
    ("github.event_name == 'push' && ${{ github.ref == 'refs/heads/main' }}",
     "a ${{ }} inside: GitHub reads a text, which is true"),
    ("${{ github.event_name == 'push' && github.ref == 'refs/heads/main' }}\n",
     "a line break after the ${{ }}, which a | or > block keeps: GitHub reads a text, which is true"),
    (" ${{ github.event_name == 'push' && github.ref == 'refs/heads/main' }}",
     "a space before the ${{ }}: GitHub reads a text, which is true"),
    ("github.event_name == 'push' &&", "a text the reader cannot read"),
    ("", "an empty if:"),
    (None, "no if:"),
    (True, "a YAML boolean"),
)
# the refused rows that T7 gives a writer job of a copy: those that the negative control of Dispatch issue OSSV-944's
# check c1 names, and a ${{ }} with a line break after it, which yamlio.dump writes as an if: | block
WRITER_CONTROLS = tuple((text, dict(REFUSED)[text]) for text in (
    "github.event_name == 'push' || true",
    "github.ref == 'refs/heads/main'",
    "github.event_name != 'pull_request' && github.ref == 'refs/heads/main'",
    "github.event_name == 'push'",
    "github.event_name == 'push' && github.ref == 'refs/heads/main' || github.event_name == 'pull_request'",
    "${{ github.event_name == 'push' && github.ref == 'refs/heads/main' }}\n",
))


def edit_workflow(folder, name, change):
    """Apply CHANGE to the workflow file NAME of FOLDER, read and written again by yamlio (without its comments)."""
    doc = yamlio.load_file(os.path.join(folder, name))
    change(doc)
    add_workflow(folder, name, doc)


def add_workflow(folder, name, doc):
    with open(os.path.join(folder, name), "w", encoding="utf-8") as f:
        f.write(yamlio.dump(doc))


def probe(trigger, top=None, job=None):
    """A workflow of one job on TRIGGER, with cache-mode TOP at its top when given and JOB's keys in its job."""
    doc = {"name": "cache probe", "on": {trigger: None}, "permissions": {}}
    if top:
        doc["cache-mode"] = top
    doc["jobs"] = {"save": dict(job or {}, **{"runs-on": "ubuntu-24.04", "steps": [{"run": "true"}]})}
    return doc


def first_job(doc):
    return next(iter(jobs(doc).values()))


class CacheModeTest(unittest.TestCase):
    def setUp(self):
        self.workflows = Folder(WORKFLOWS)

    def assert_none(self, found, what):
        """FOUND, the problems of one rule, and those of each file no rule reads, are none."""
        found = self.workflows.unread + found
        self.assertEqual(found, [], "%s:\n%s" % (what, "\n".join(found)))

    def test_each_workflow_sets_read_or_none_at_its_top(self):
        """T1 (R1): a job without a cache-mode of its own takes its workflow's top's, and GitHub's default, which
        writes on a trusted event such as pull_request, when the top sets no cache-mode.  So each workflow file sets
        cache-mode read or none at its top, but TOP_EXCEPTION, review.lock.yml, whose compiler has no key for it."""
        self.assert_none(self.workflows.top_problems(), "workflows whose top sets no cache-mode read or none")

    def test_each_cache_mode_is_one_of_github_s_four_values(self):
        """T2 (R1, R2): each cache-mode, at a workflow's top or on a job, is read, write, write-only or none, and none
        holds ${{: cache-mode takes no expression, so a job that must write only on a push is a job of its own."""
        self.assert_none(self.workflows.value_problems(), "cache-mode values GitHub does not take")

    def test_only_facts_review_s_keep_sets_write_only(self):
        """T3 (R1): write-only saves too.  No job sets it but those of WRITE_ONLY_ALLOWED, facts-review.yml's keep,
        which is read only where the folder holds that file.  Each of those passes only while each trigger of its
        workflow is pull_request_target or workflow_dispatch (WRITE_ONLY_EVENTS); each other trigger gives a problem.
        So, with T1, T4, T5 and T8, no job of a pull_request or merge_group run saves any entry: review.lock.yml, which
        T1 does not hold, runs on neither event."""
        self.assert_none(self.workflows.write_only_problems(), "jobs that set cache-mode write-only")

    def test_keep_writes_only_on_the_triggers_of_its_exception(self):
        """T3 (R1), the tester's red test of round 3, after the ruling of Dispatch issue OSSV-944's architect of
        2026-12-04: keep's write-only exception holds only because pull_request_target or a run by hand starts it.  A
        copy of the folder whose facts-review.yml gains any other trigger gets a T3 problem that names keep and that
        trigger:
        pull_request_review and pull_request_review_comment run on the pull request's merge ref, as pull_request does;
        issue_comment and workflow_run run on the default branch's ref, and push on the ref of the branch it pushes."""
        if not os.path.isfile(os.path.join(WORKFLOWS, "facts-review.yml")):
            self.skipTest("the folder has no facts-review.yml")
        root = os.path.dirname(os.path.dirname(WORKFLOWS))
        for trigger in ("pull_request_review", "pull_request_review_comment", "issue_comment", "workflow_run", "push"):
            with self.subTest(trigger=trigger), tempfile.TemporaryDirectory(prefix="oft-cache-mode-") as d:
                folder = os.path.join(d, "workflows")
                shutil.copytree(WORKFLOWS, folder)
                edit_workflow(folder, "facts-review.yml", lambda w, trigger=trigger: w.update(
                    {"on": dict(dict.fromkeys(events(w)), **{trigger: None})}))
                found = [p for p in Folder(folder, root).write_only_problems() if "keep" in p and trigger in p]
                self.assertTrue(found, "facts-review.yml with a %s trigger: T3 gives no problem that names keep and %s"
                                % (trigger, trigger))

    def test_each_job_that_writes_runs_only_on_a_branch_s_own_event(self):
        """T4 (R1): each job whose own cache-mode is write has an if: that is an event term and a branch term, so it is
        false on every event but a push, a schedule and a run by hand, and on every merge queue branch, whatever the
        other values in it are (the reader of T6)."""
        self.assert_none(self.workflows.writer_problems(), "jobs that set cache-mode write outside a branch's own "
                                                           "push, schedule or run by hand")

    def test_main_cache_writer_runner_legs_keep_the_push_gate(self):
        """Both backends can save from a checked internal main push; only the hosted leg runs in the release."""
        if not os.path.exists(os.path.join(WORKFLOWS, "pr.yml")):
            self.skipTest(NO_PR_YML)
        doc = self.workflows.docs["pr.yml"]
        job = jobs(doc)["cache_in_main"]
        self.assertEqual(mode(doc, job), "write")
        for repository_id, runners in (
                (test_check_job_isolation.INTERNAL_ID, ["ubuntu-slim", "linux-16cpu-microvm"]),
                (test_check_job_isolation.PUBLIC_ID, ["ubuntu-slim"])):
            github = {"repository_id": repository_id, "event_name": "push", "ref": "refs/heads/main"}
            with self.subTest(repository=repository_id):
                self.assertCountEqual(test_check_job_isolation.cache_runner_legs(job, github), runners)
                self.assertIs(job["strategy"]["fail-fast"], False)
                for event, ref, lint, plan, wanted in (
                        ("push", "refs/heads/main", "success", "success", True),
                        ("push", "refs/heads/main", "skipped", "skipped", True),
                        ("push", "refs/heads/main", "failure", "success", False),
                        ("push", "refs/heads/branch", "success", "success", False),
                        ("pull_request", "refs/pull/1/merge", "success", "success", False),
                        ("merge_group", test_check_job_isolation.QUEUE_REF, "success", "success", False)):
                    needs = {"lint": {"result": lint}, "plan": {"result": plan}}
                    self.assertIs(evaluate(job["if"], needs, github=dict(github, event_name=event, ref=ref)), wanted)

    def test_each_called_workflow_asks_for_no_more_than_its_caller_allows(self):
        """T5 (R1): GitHub starts no run whose called workflow asks for more than its caller allows.  For each call of
        a workflow of the folder, the limit is the calling job's cache-mode, else its workflow's top's, and each
        cache-mode of the called file, its top's and each job's, is within it by GitHub's order (WITHIN)."""
        self.assert_none(self.workflows.call_problems(), "called workflows that ask for more than their caller allows")

    def test_the_term_reader(self):
        """T6 (R1): the terms read from helpers.gh_tree's tree.  Each if: of ACCEPTED is an event term and a branch
        term: bare; inside ${{ }}; bare and folded over lines, with the line break that a | block keeps at its end; and
        inside ${{ }} and folded over lines, without that line break, as a |- block gives it (folded ends its text with
        one).  Each value of REFUSED is not, or has no form the reader reads.  gh_tree reads a chain of && as one node,
        and gives one tree with and without ${{ }} and over lines."""
        chain = "github.event_name == 'push' && github.ref == 'refs/heads/main' && always()"
        self.assertEqual(gh_tree(chain), ("and", [EVENT_TESTS[0], BRANCH_TESTS[1], ("call", "always", [])]))
        for given in ("${{ %s }}" % chain, folded(chain, 30, "  "), folded("${{ %s }}" % chain, 30)):
            self.assertEqual(gh_tree(given), gh_tree(chain), "the tree of %r" % given)
        for text in ACCEPTED:
            for given in (text, "${{ %s }}" % text, folded(text, 50, "  "), folded("${{ %s }}" % text, 60)[:-1]):
                with self.subTest(accepted=given):
                    self.assertEqual(writer_condition(given), [], "R1 refuses %r" % given)
        for given, why in REFUSED:
            with self.subTest(refused=given, why=why):
                self.assertNotEqual(writer_condition(given), [], "R1 accepts %r (%s)" % (given, why))

    def test_each_wrong_copy_fails(self):
        """T7: each row below makes a copy of the folder that breaks one rule, and problems() of the copy holds a
        problem of that rule that the folder's own does not (each read without its line, which an edit moves):
        cache-mode write on pr.yml's lint; a new workflow on pull_request with no cache-mode; a writer job whose if:
        is each row of WRITER_CONTROLS (the refused rows of T6 that the negative control of OSSV-944's check c1 names,
        and a ${{ }} with a line break after it); platform-release.yml, whose top is none, calling a publish-gate.yml
        whose top is read, or one of whose jobs declares read; a caller whose limit is read calling a file set to
        write-only; a facts-review.yml with a pull_request, a pull_request_review or an issue_comment trigger too;
        and a copy of review.lock.yml under another name, which T1 holds as any other file.  A row that edits
        a file the folder lacks (the public repository has no facts-review.yml, platform-release.yml or
        publish-gate.yml) is skipped."""
        root = os.path.dirname(os.path.dirname(WORKFLOWS))
        head = {without_line(p) for p in problems(WORKFLOWS, root)}
        platform = os.path.join(WORKFLOWS, "platform-release.yml")
        gate = os.path.join(WORKFLOWS, "publish-gate.yml")
        facts_review = os.path.join(WORKFLOWS, "facts-review.yml")
        calls = os.path.isfile(platform) and os.path.isfile(gate)
        lock = os.path.isfile(os.path.join(WORKFLOWS, TOP_EXCEPTION))
        rows = [
            ("cache-mode: write on pr.yml's lint", os.path.isfile(os.path.join(WORKFLOWS, "pr.yml")),
             lambda d: edit_workflow(d, "pr.yml", lambda w: w["jobs"]["lint"].update({"cache-mode": "write"})),
             r"^pr\.yml: job lint sets cache-mode write, and its if: "),
            ("a new workflow with a pull_request trigger and no cache-mode", True,
             lambda d: add_workflow(d, "cache-probe.yml", probe("pull_request")),
             r"^cache-probe\.yml: its top sets no cache-mode"),
        ] + [
            ("a writer job whose if: is %r (%s)" % (text, why), True,
             lambda d, text=text: add_workflow(d, "cache-probe.yml", probe("push", "read", {
                 "if": text, "cache-mode": "write"})),
             r"^cache-probe\.yml: job save sets cache-mode write, and its if: ")
            for text, why in WRITER_CONTROLS
        ] + [
            ("platform-release.yml (none) calling a publish-gate.yml set to read", calls,
             lambda d: edit_workflow(d, "publish-gate.yml", lambda w: w.update({"cache-mode": "read"})),
             r"^publish-gate\.yml: its top's cache-mode read is not within none, the limit of "
             r"platform-release\.yml's top"),
            ("a called file whose job declares read under a caller's none", calls,
             lambda d: edit_workflow(d, "publish-gate.yml", lambda w: first_job(w).update({"cache-mode": "read"})),
             r"^publish-gate\.yml: job \S+'s cache-mode read is not within none, the limit of "
             r"platform-release\.yml's top"),
            ("a read caller calling a file set to write-only", True,
             lambda d: (edit_workflow(d, "release-check.yml",
                                      lambda w: w["jobs"]["fetch-drafts"].update({"cache-mode": "read"})),
                        edit_workflow(d, "fetch-drafts.yml", lambda w: w.update({"cache-mode": "write-only"}))),
             r"^fetch-drafts\.yml: its top's cache-mode write-only is not within read, the limit of "
             r"release-check\.yml's job fetch-drafts"),
        ] + [
            ("a facts-review.yml with a %s trigger too" % trigger, os.path.isfile(facts_review),
             lambda d, trigger=trigger: edit_workflow(d, "facts-review.yml", lambda w: w.update(
                 {"on": dict(dict.fromkeys(events(w)), **{trigger: None})})),
             r"^facts-review\.yml: job keep sets cache-mode write-only, and its workflow runs on %s: " % trigger)
            for trigger in ("pull_request", "pull_request_review", "issue_comment")
        ] + [
            ("a copy of review.lock.yml under another name", lock,
             lambda d: shutil.copyfile(os.path.join(d, TOP_EXCEPTION), os.path.join(d, "review-copy.lock.yml")),
             r"^review-copy\.lock\.yml: its top sets no cache-mode"),
        ]
        for what, present, change, want in rows:
            with self.subTest(what):
                if not present:
                    self.skipTest("the folder lacks a file this row edits")
                with tempfile.TemporaryDirectory(prefix="oft-cache-mode-") as d:
                    folder = os.path.join(d, "workflows")
                    shutil.copytree(WORKFLOWS, folder)
                    change(folder)
                    new = sorted({without_line(p) for p in problems(folder, root)} - head)
                    self.assertTrue([p for p in new if re.search(want, p)],
                                    "%s: no new problem matches %r; the problems the copy adds:\n%s" % (
                                        what, want, "\n".join(new)))

    def test_only_a_writer_job_saves(self):
        """T8 (R2): each step that uses actions/cache/save or actions/cache, in a job or in a local action that a step
        of it calls, is in a job whose cache-mode (its own, else its workflow's top's) is write or write-only.  An
        actions/setup-* step with a cache input is no save step: read or none refuses its post step's save, and in
        review.lock.yml, most of whose jobs set neither, T10 holds that no such step turns its cache on."""
        self.assert_none(self.workflows.save_problems(), "save steps outside a writer job")

    def test_each_restore_has_a_writer(self):
        """T9 (R2): once only a writer saves, an entry that no writer saves is never there.  Each step that uses
        actions/cache/restore or actions/cache has a save step of a writer job with the same path:, and each
        actions/setup-go step with cache: true a setup-go step of a writer job with cache: true and the same
        cache-dependency-path:."""
        self.assert_none(self.workflows.restore_problems(), "restores that no writer job saves for")

    def test_review_lock_yml_s_agent_reads_and_its_setup_actions_cache_nothing(self):
        """T10 (R1, R2): the job agent of review.lock.yml (TOP_EXCEPTION) reads text from outside authors, and the file
        runs on the default branch's ref.  So agent sets cache-mode read, and no setup action of any job there turns a
        cache on, by an input that the step gives or by one that it leaves out (CACHE_BY_DEFAULT)."""
        given = jobs(self.workflows.docs[TOP_EXCEPTION])
        self.assertEqual(given["agent"].get("cache-mode"), "read", "the cache-mode of the job agent")
        on = []
        for job_id, job in given.items():
            for _i, what, s, inputs in self.workflows.cache_steps(job):
                action = str(s.get("uses", "")).split("@")[0].strip().lower()
                if action.startswith("actions/setup-"):
                    inputs = dict(CACHE_BY_DEFAULT.get(action, {}), **inputs)
                    on += ["job %s's %s turns on %s" % (job_id, what, key) for key in ("cache", "package-manager-cache")
                           if str(inputs.get(key) or "").lower() not in ("", "false")]
        self.assertEqual(on, [], "setup actions of review.lock.yml that use a cache")


if __name__ == "__main__":
    unittest.main()
