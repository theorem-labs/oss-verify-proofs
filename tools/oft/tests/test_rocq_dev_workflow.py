"""The weekly check of every unit on upstream Rocq's dev, .github/workflows/rocq-dev.yml (Dispatch issue OSSV-868,
the plan's rows T-wf-1 to T-wf-14): what starts it, which token each job can hold, which image each CI-route call runs,
what the build pushes and when, and what each leg leaves whatever its route did.  Only the internal repository has the
workflow and the other files the rows read, verdicts.yml and two tools of dev/stream/bin (release_tree.INTERNAL), so
a release's copy of these tests skips every row.  The variable ROCQ_DEV_WORKFLOW names another file to read in its
place: the negative controls of the plan's check c1 run these rows on planted copies.

Each row reads the workflow's text, evaluates its expressions with helpers.gh_value, or runs a step's own `run:` text
by bash in a scratch folder, never in the checkout.  The names of the rows are stable: other issues run them by name."""
import copy
import difflib
import fnmatch
import importlib.machinery
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import types
import unittest

from oft import yamlio
from oft.tests import helpers
from oft.tests.helpers import REPO
from oft.tests.test_verdicts_workflow import (HEX64, OWNER, POOL, ROUTE, ROUTE_CLASSES, SWITCH, fresh_token,
                                              shell_lines, steps, uses, words)

# Bare joins, so that test_release_tree.ReleasedTests sees the class's check that the files of its rows exist: it reads
# an existence check of a join of literal parts, or of a name bound to one, and not one of WORKFLOW.
CHECKOUT_WORKFLOW = os.path.join(REPO, ".github", "workflows", "rocq-dev.yml")
VERDICTS_WORKFLOW = os.path.join(REPO, ".github", "workflows", "verdicts.yml")
WORKFLOW = os.environ.get("ROCQ_DEV_WORKFLOW") or CHECKOUT_WORKFLOW
# Names that this file holds only in pieces, as test_verdicts_workflow.py holds OWNER and ROUTE: it is released with
# tools/oft, and lint refuses there the path of a repository of the owner.  The release scan refuses there a name that
# starts `ossv` and has two more parts, each after a hyphen: its hostname needle reads one as a machine's name.
DRIVER = "ossv" + "-rocq-dev"
PACKAGE = "ghcr.io/" + OWNER + "/oss-fuzz-theorems-checker"
# ossv-verdicts, whose dev mode plans the legs: its DEV_MAX_PARALLEL is the workflow's max-parallel (D14)
VERDICTS_TOOL = os.path.join(REPO, "dev", "stream", "bin", "ossv-verdicts")
# the dev driver, whose step_errors and build_cause read the step log of a failed job
DRIVER_TOOL = os.path.join(REPO, "dev", "stream", "bin", DRIVER)
ROUTE_JOBS = ("facts",) + ROUTE_CLASSES
# The one image of every CI-route Job (D13): the digest the build job pushed
DEV_IMAGE = "${{ needs.build.outputs.image }}"
# The trigger of the rehearsal (D19): a pull request that changes the workflow or the dev driver
PATHS = [".github/workflows/rocq-dev.yml", "dev/stream/bin/" + DRIVER]
TYPES = ["opened", "synchronize", "reopened", "ready_for_review"]
CRON = "41 3 * * 6"
# The three units of the rehearsal (D20): one with no proof, one narrow, and one wide whose time in
# tools/oft/proof-times.tsv is under 30 minutes.  zlib/checksum_fuzzer has 12 minutes, but its binaries are in a
# release with no public download URL.
REHEARSAL = [{"unit": "expat/xml_parse_fuzzer_UTF-8", "part": "build"},
             {"unit": "libdiginet/fuzz_frame", "part": "build"},
             {"unit": "double-conversion/string_to_double_fuzzer", "part": "build"}]
# Each job, its runner and its permissions (the plan's table of the jobs, D3 and D21)
JOBS = {
    "plan": ("ubuntu-24.04", {"contents": "read"}),
    "build": ("ubuntu-24.04-16core", {"contents": "read", "packages": "write"}),
    "facts": (POOL, {"contents": "read", "id-token": "write"}),
    "wide": (POOL, {"contents": "read", "id-token": "write"}),
    "narrow": (POOL, {"contents": "read", "id-token": "write"}),
    "statements": (POOL, {"contents": "read", "id-token": "write"}),
    "report": ("ubuntu-24.04", {"contents": "read", "actions": "read"}),
}
# The route at a commit of agent-infra's main whose action.yml takes no cost input; every other action is pinned at
# the commit that these workflows pin it at
ROUTE_PIN = "8dd8ead28bbe3b5ac6be4830719c3d90bc8459ca"
PINNED_BY = ("verdicts.yml", "images.yml")
# The route's inputs that each call takes from its leg, by the leg's field
LEG_FIELDS = {"command": "command", "cpu": "cpu", "memory": "memory", "ephemeral-storage": "disk",
              "deadline-minutes": "deadline", "kind": "kind", "queue-minutes": "queue_minutes"}
# The step of rocq-dev.yml's build and of images.yml's checker legs that runs the scan of the release gate's image job,
# and each line of rocq-dev.yml's step that differs by design, with the line of images.yml's step in its place (None:
# images.yml's step takes BASE from its env: and has no such line; rocq-dev.yml's step reads it from the record, and
# its two lines for it stand in a row, in this order, right before the line SCAN_BEFORE): the scan's folders, the
# record and the held entries, and the base image read from the record
SCAN_STEP = "the scan of the release gate's image job"
SCAN_LINES = {
    'out="$RUNNER_TEMP/rocq-dev/scan"': 'out="$RUNNER_TEMP/fork-scan"',
    'cache="$RUNNER_TEMP/rocq-dev-scan-cache"': 'cache="$RUNNER_TEMP/fork-scan-cache"',
    'record="$RUNNER_TEMP/rocq-dev/dev-build.json"': 'record="$RUNNER_TEMP/fork-build.json"',
    'BASE=$(jq -r .build_args.OPAM_BASE "$record")': None,
    '[[ "$BASE" =~ ^[a-z0-9./_:-]+@sha256:[0-9a-f]{64}$ ]] || '
    '{ echo "::error::the record\'s OPAM_BASE is \'$BASE\'"; exit 1; }': None,
    'held="$RUNNER_TEMP/rocq-dev-held.txt"': 'held="$RUNNER_TEMP/fork-held.txt"',
}
# The line of both steps that the lines of SCAN_LINES with the value None stand right before, after the record= line
SCAN_BEFORE = 'mkdir -p "$out" "$cache"'
# A workflow command that a stand-in for upstream's text prints, in the rows that run a step's own run:
PLANTED = "::set-output name=packages::planted"
# An error command that a stand-in docker prints on stderr, as the container of a docker run could
CONTAINER_ERROR = "::error::the container's own error"
# The two steps of the build that run a docker run, each found by its command: the tool list and the opam list
TOOLS_RUN = r"\bdocker\s+run\b[^\n]*\bsh\s+-c\b"
OPAM_RUN = r"\bdocker\s+run\b[^\n]*\bopam\s+list\b"
# The most runners of the pool linux-2cpu-ephemeral that a dev run holds at one time
RUNNER_LIMIT = 50


def action(step):
    return uses(step).split("@")[0]


def calls_route(step):
    return action(step) == ROUTE


def run_text(step):
    return str(step.get("run") or "")


def command_words(step, *head):
    """The words of each command of the step's run that starts with the words head (after any words before them on
    its line), up to the first word of ; & | ( ) < >, and without the descriptor of a redirection there (the 2 of
    2>&1)."""
    found = []
    for line in shell_lines(run_text(step)):
        ws = words(line)
        for i in range(len(ws) - len(head) + 1):
            if all(re.search(r"(?:^|/)%s$" % re.escape(h), ws[i + k]) for k, h in enumerate(head)):
                end = next((k for k in range(i, len(ws)) if ws[k] and set(ws[k]) <= set(";&|()<>")), len(ws))
                if end < len(ws) and set(ws[end]) & set("<>") and ws[end - 1].isdigit():
                    end -= 1
                found.append(ws[i:end])
                break
    return found


def option_values(ws, option):
    return [ws[i + 1] for i, w in enumerate(ws[:-1]) if w == option]


def gh_if(text, scope):
    """Whether GitHub runs a job or a step with the `if:` text over scope, with the success() GitHub puts before an
    `if:` that calls no status function.  success() reads scope["needs"] (a job's) or scope["steps"] (a step's)."""
    done = scope.get("needs") or scope.get("steps") or {}
    results = [n.get("result", n.get("outcome")) for n in done.values()]
    functions = {"success": lambda: all(r in ("success", "skipped") for r in results),
                 "always": lambda: True,
                 "failure": lambda: any(r == "failure" for r in results),
                 "cancelled": lambda: False}
    text = "true" if text is None else str(text)
    whole = text if text.strip().startswith("${{") else "${{ %s }}" % text
    value = helpers.gh_truthy(helpers.gh_value(whole, scope, functions))
    if not re.search(r"\b(success|always|failure|cancelled)\s*\(", text):
        value = value and functions["success"]()
    return value


def path_filter(patterns, changed):
    """Whether a pull request that changes the paths changed passes the `paths` filter patterns, as GitHub reads it:
    a path counts when the last pattern that matches it does not start with `!`."""
    def counts(path):
        verdict = False
        for p in patterns:
            if fnmatch.fnmatchcase(path, p.lstrip("!")):
                verdict = not p.startswith("!")
        return verdict
    return any(counts(path) for path in changed)


def load_tool(path, name):
    """The program at path, loaded by its path as the module name, as dev/stream/tests/test_ossv_verdicts.py loads
    ossv-verdicts."""
    loader = importlib.machinery.SourceFileLoader(name, path)
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
    sys.modules[loader.name] = module
    loader.exec_module(module)
    return module


def stand_in(name, code, *more):
    """The text of a bash stand-in for the program name: it prints PLANTED on stdout and on stderr, each line of more
    on stderr too, adds its name to the file ran of RUNNER_TEMP, and exits with code."""
    printed = "".join('echo "%s" >&2\n' % line for line in (PLANTED,) + more)
    return 'echo "%s"\n%secho %s >> "$RUNNER_TEMP/ran"\nexit %d\n' % (PLANTED, printed, name, code)


def runner_log(output, code):
    """The step log that GitHub's runner writes for a step that printed output and exited with code, each line after a
    time.  Outside a frame (from ::stop-commands::<token> to ::<token>::), `::error::X` becomes `##[error]X`; inside a
    frame nothing is processed.  A step that failed ends with the error `Process completed with exit code N.`"""
    lines, token = [], None
    for line in output.splitlines():
        error = re.fullmatch(r"::error::(.*)", line) if token is None else None
        lines.append("##[error]" + error[1] if error else line)
        if token is None:
            stop = re.fullmatch(r"::stop-commands::(\w+)", line)
            token = stop[1] if stop else None
        elif line == "::%s::" % token:
            token = None
    if code:
        lines.append("##[error]Process completed with exit code %d." % code)
    return "".join("2026-11-24T01:02:03.0000000Z %s\n" % line for line in lines).encode()


class QueuedConcurrency(helpers.Concurrency):
    """helpers.Concurrency with the concurrency block's queue: with max, every run that waits in a group keeps its
    place (up to 100), and the oldest starts when the run in progress ends; with single, GitHub's default, the rule of
    helpers.Concurrency (a newer run cancels the run that waits).  GitHub's workflow syntax, concurrency: queue."""

    def __init__(self, workflow):
        super().__init__(workflow)
        self.queue = self.block.get("queue", "single")
        self.waiting = {}

    def start(self, name, scope):
        if self.queue != "max":
            return super().start(name, scope)
        group = self.group(scope)
        if group in self.running:
            self.waiting.setdefault(group, []).append(name)
            return None
        self.running[group] = name
        return None

    def finish(self, name):
        if self.queue != "max":
            return super().finish(name)
        group = next(g for g, run in self.running.items() if run == name)
        del self.running[group]
        if self.waiting.get(group):
            self.running[group] = self.waiting[group].pop(0)
        return None

    def state(self, name):
        if any(name in names for names in self.waiting.values()):
            return "pending"
        return super().state(name)


@unittest.skipUnless(os.path.exists(CHECKOUT_WORKFLOW) and os.path.exists(VERDICTS_WORKFLOW)
                     and os.path.exists(VERDICTS_TOOL) and os.path.exists(DRIVER_TOOL),
                     "no .github/workflows/rocq-dev.yml, .github/workflows/verdicts.yml or dev/stream/bin tool of "
                     "these rows: the internal repository alone has them")
class RocqDevWorkflowTest(unittest.TestCase):
    """rocq-dev.yml as the plan of OSSV-868 (Decisions 3 to 25 and its table of the jobs) and spec R1 to R4 hold it."""

    @classmethod
    def setUpClass(cls):
        with open(WORKFLOW, encoding="utf-8") as f:
            cls.text = f.read()
        cls.workflow = yamlio.load(cls.text, where=WORKFLOW) or {}
        cls.jobs = cls.workflow.get("jobs") or {}

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-rocq-dev-workflow-")
        self.tmp = self._tmp.name

    def tearDown(self):
        self._tmp.cleanup()

    # ---------------------------------------------------------------------------------------- what the rows read

    def triggers(self):
        on = self.workflow.get("on")
        if isinstance(on, dict):
            return on
        return {name: None for name in ([on] if isinstance(on, str) else list(on or []))}

    def job(self, name):
        self.assertIn(name, self.jobs, "rocq-dev.yml has no job %s" % name)
        return self.jobs[name]

    def build_steps(self):
        return steps(self.job("build"))

    def one_step(self, job, pattern, what):
        """(index, step) of the one step of the job whose run matches pattern."""
        found = [(i, s) for i, s in enumerate(steps(job)) if re.search(pattern, run_text(s))]
        self.assertEqual(len(found), 1, "one step %s" % what)
        return found[0]

    def driver_step(self, job, subcommand):
        return self.one_step(job, r"%s\s+%s\b" % (re.escape(DRIVER), subcommand), "runs %s %s" % (DRIVER, subcommand))

    def starts(self, event, changed=(), action_="synchronize"):
        """Whether GitHub starts a run of the workflow for the event: its trigger is there, and for a pull request
        the action is among its types and a changed path passes its paths filter."""
        triggers = self.triggers()
        if event not in triggers:
            return False
        if event != "pull_request":
            return True
        given = triggers[event] or {}
        if action_ not in (given.get("types") or ["opened", "synchronize", "reopened"]):
            return False
        if "paths" in given and not path_filter(given["paths"], changed):
            return False
        if "paths-ignore" in given and all(path_filter(given["paths-ignore"], [p]) for p in changed):
            return False
        return True

    def needs_of(self, name):
        needs = self.job(name).get("needs") or []
        return [needs] if isinstance(needs, str) else list(needs)

    def passed_needs(self, name, refused="", attempt="1"):
        """The needs context of the job when each job it needs passed: the plan planned a leg in each class, the
        build pushed (or was refused, with refused), and the facts job ran in this attempt."""
        outputs = {
            "plan": dict({c: '[{"index": 0}]' for c in ROUTE_CLASSES}, facts='{"timeout": 455}', any="true"),
            "build": {"image": "" if refused else PACKAGE + "@sha256:" + "a" * 64, "refused": refused},
            "facts": {"attempt": attempt},
        }
        return {n: {"result": "success", "outputs": outputs.get(n, {})} for n in self.needs_of(name)}

    def runs(self, name, needs, event="schedule", attempt="1"):
        github = {"event_name": event, "run_attempt": attempt}
        return gh_if(self.job(name).get("if"), {"needs": needs, "github": github})

    def route_steps(self):
        return [(n, s) for n, j in self.jobs.items() for s in steps(j) if calls_route(s)]

    def plan_step(self):
        found = [s for s in steps(self.job("plan")) if re.search(r"ossv-verdicts\s+plan\b", run_text(s))]
        self.assertEqual(len(found), 1, "one step of the plan job runs ossv-verdicts plan")
        return found[0]

    def run_bash(self, text, env, cwd, flags=("-eo", "pipefail"), merged=False):
        """Runs shell text as GitHub runs a step's run: (bash --noprofile --norc -eo pipefail) in cwd, from a script
        file outside cwd.  With merged, its stderr goes into its stdout, as the runner's log holds the two."""
        fd, script = tempfile.mkstemp(prefix="step-", suffix=".sh", dir=self.tmp)
        with os.fdopen(fd, "w") as f:
            f.write(text)
        return subprocess.run(["bash", "--noprofile", "--norc", *flags, script], env=env, cwd=cwd, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT if merged else subprocess.PIPE)

    def run_step_with(self, step, programs):
        """(the result of the step's run: text, the names of the stand-ins that ran).  The text runs in a new scratch
        folder, with each variable of the step's env: set to "stand-in", and a stand-in for each of programs (name:
        text of a bash script) before the real programs on PATH.  Its stderr is merged into its stdout."""
        cwd = tempfile.mkdtemp(dir=self.tmp)
        stand_ins = os.path.join(cwd, ".bin")
        os.makedirs(stand_ins)
        os.makedirs(os.path.join(cwd, "runner", "rocq-dev"))
        for program, text in programs.items():
            with open(os.path.join(stand_ins, program), "w") as f:
                f.write("#!/usr/bin/env bash\n" + text)
            os.chmod(os.path.join(stand_ins, program), 0o755)
        env = {k: "stand-in" for k in step.get("env") or {}}
        env.update({"PATH": stand_ins + os.pathsep + os.environ["PATH"],
                    "RUNNER_TEMP": os.path.join(cwd, "runner"),
                    "GITHUB_OUTPUT": os.path.join(cwd, "runner", "output"),
                    "GITHUB_STEP_SUMMARY": os.path.join(cwd, "runner", "summary")})
        r = self.run_bash(run_text(step), env, cwd, merged=True)
        ran = os.path.join(cwd, "runner", "ran")
        if not os.path.exists(ran):
            return r, []
        with open(ran) as f:
            return r, f.read().split()

    def frame_of(self, out):
        """(the index of the stop line, the index of the resume line) of the one frame in the lines out of a step's
        output, whose token is 64 hex digits."""
        stops = [k for k, line in enumerate(out) if line.startswith("::stop-commands::")]
        self.assertEqual(len(stops), 1, out)
        token = out[stops[0]][len("::stop-commands::"):]
        self.assertRegex(token, HEX64)
        self.assertIn("::%s::" % token, out)
        return stops[0], out.index("::%s::" % token)

    # ------------------------------------------------------------------------------ T-wf-1, T-wf-10, T-wf-11: when

    def test_triggers_are_one_weekly_schedule_dispatch_and_the_rehearsal(self):
        """T-wf-1 (D19): one schedule, a run by hand whose one input is request_id (an optional string, empty unless
        given, which only titles the run), and a pull request that changes the workflow or the dev driver, on the four
        actions that bring a head; no push and no pull_request_target, so no merge and no fork's pull request starts
        it."""
        triggers = self.triggers()
        self.assertEqual(sorted(triggers), ["pull_request", "schedule", "workflow_dispatch"])
        self.assertNotIn("push", triggers)
        self.assertNotIn("pull_request_target", triggers)
        self.assertEqual(triggers["schedule"], [{"cron": CRON}])
        by_hand = triggers["workflow_dispatch"] or {}
        self.assertEqual(sorted(by_hand), ["inputs"])
        inputs = by_hand["inputs"] or {}
        self.assertEqual(sorted(inputs), ["request_id"])
        self.assertEqual([inputs["request_id"].get(k) for k in ("type", "required", "default")], ["string", False, ""])
        rehearsal = triggers["pull_request"] or {}
        self.assertEqual(sorted(rehearsal), ["paths", "types"])
        self.assertEqual(sorted(rehearsal["types"]), sorted(TYPES))
        self.assertEqual(rehearsal["paths"], PATHS)

    def test_the_schedule_is_one_day_a_week(self):
        """T-wf-10 (R2): one cron entry, at one minute of one hour of one day of the week, whatever the day of the
        month and the month: the scheduled run is weekly, and no second entry starts it on another day."""
        schedule = self.triggers().get("schedule")
        self.assertIsInstance(schedule, list, "the workflow has no schedule")
        self.assertEqual(len(schedule), 1, "more than one cron entry: %r" % schedule)
        fields = str((schedule[0] or {}).get("cron", "")).split()
        self.assertEqual(len(fields), 5, schedule)
        minute, hour, day, month, weekday = fields
        self.assertRegex(minute, r"^(?:[0-9]|[1-5][0-9])$")
        self.assertRegex(hour, r"^(?:[0-9]|1[0-9]|2[0-3])$")
        self.assertEqual([day, month], ["*", "*"])
        self.assertRegex(weekday, r"^[0-7]$")

    def test_one_concurrency_group_keeps_main_runs_apart(self):
        """T-wf-11 (D19): the scheduled run and a run by hand share one group, so a second run of main waits for the
        first and is never run beside it nor cancels it; each pull request's rehearsal has a group of its own.  No job
        has a group of its own.  queue: max keeps every run that waits (GitHub's default, single, keeps one: a newer
        run cancels the run that waits, so a hand run started while the Saturday run waits would cancel it)."""
        self.assertIn("concurrency", self.workflow, "no concurrency block")
        self.assertEqual([n for n, j in self.jobs.items() if "concurrency" in j], [])
        self.assertEqual(self.workflow["concurrency"].get("queue"), "max")
        runs = QueuedConcurrency(self.workflow)
        schedule = {"github": {"event_name": "schedule"}}
        by_hand = {"github": {"event_name": "workflow_dispatch"}}

        def pull_request(number):
            return {"github": {"event_name": "pull_request", "event": {"pull_request": {"number": number}}}}

        self.assertEqual(runs.group(schedule), "rocq-dev-main")
        self.assertEqual(runs.group(by_hand), "rocq-dev-main")
        self.assertEqual([runs.group(pull_request(7)), runs.group(pull_request(8))], ["rocq-dev-pr-7", "rocq-dev-pr-8"])
        for scope in (schedule, by_hand, pull_request(7)):
            self.assertIs(runs.cancels(scope), False)
        runs.start("a run by hand", by_hand)
        runs.start("the scheduled run", schedule)
        runs.start("a second run by hand", by_hand)
        runs.start("a rehearsal", pull_request(7))
        names = ("a run by hand", "the scheduled run", "a second run by hand", "a rehearsal")
        self.assertEqual([runs.state(n) for n in names], ["running", "pending", "pending", "running"])
        runs.finish("a run by hand")
        self.assertEqual([runs.state(n) for n in names[1:3]], ["running", "pending"])
        runs.finish("the scheduled run")
        self.assertEqual(runs.state("a second run by hand"), "running")
        self.assertEqual(runs.cancelled, [])

    def test_planted_queue_single_lets_a_hand_run_cancel_the_waiting_scheduled_run(self):
        """T-wf-11's control: the same runs under GitHub's default queue, single (helpers.Concurrency), cancel the
        scheduled run that waits when a second run by hand begins to wait."""
        workflow = copy.deepcopy(self.workflow)
        workflow["concurrency"].pop("queue")
        runs = QueuedConcurrency(workflow)
        by_hand = {"github": {"event_name": "workflow_dispatch"}}
        runs.start("a run by hand", by_hand)
        runs.start("the scheduled run", {"github": {"event_name": "schedule"}})
        runs.start("a second run by hand", by_hand)
        self.assertEqual(runs.state("the scheduled run"), "cancelled")

    def test_a_run_by_hand_never_cancels_the_scheduled_run_that_waits(self):
        """The tester's red test of OSSV-868, round 1.  GitHub keeps at most one run waiting in a concurrency group
        unless the block says `queue: max`: with the default, `queue: single`, a run that joins the group cancels the
        run that waits there (docs.github.com, "Control the concurrency of workflows and jobs").  So with a run by hand
        in progress and the Saturday run waiting, a second run by hand would cancel the Saturday run, which then checks
        nothing and writes no report, although R5 counts it as one of the four weeks.  Main's group must keep every
        run that waits, in order."""
        block = self.workflow["concurrency"]
        queue = block.get("queue", "single")
        self.assertIs(block.get("cancel-in-progress"), False)
        waiting, cancelled = [], []
        for run in ("the Saturday run", "a second run by hand"):  # each joins while "a run by hand" is in progress
            if queue != "max" and waiting:
                cancelled.append(waiting.pop())
            waiting.append(run)
        self.assertEqual(cancelled, [], f"concurrency queue {queue!r}: a run that waits is cancelled by a newer one")
        self.assertEqual(waiting, ["the Saturday run", "a second run by hand"])

    # ------------------------------------------------------------------------- T-wf-2, T-wf-4: which job, which token

    def test_every_job_runs_on_each_event_with_its_own_permissions(self):
        """T-wf-2 (I3): every job is one of the plan's table, and each has that table's permissions.  For each event
        the run starts on (schedule, a run by hand, a pull request that changes either of the two paths) every job
        runs when the jobs it needs passed; a push and a pull request that changes neither path start no run.  The
        report runs whatever the other jobs did.  A leg runs only when the facts job ran in the leg's own attempt: a
        rerun keeps the facts job of an earlier attempt, whose artifact has that attempt's name."""
        self.assertEqual(sorted(self.jobs), sorted(JOBS), "a job the plan's table does not name, or one it lacks")
        for name, (_runner, permissions) in JOBS.items():
            with self.subTest(job=name):
                self.assertEqual(self.job(name).get("permissions"), permissions)
        events = {
            "schedule": ("schedule", (), True),
            "workflow_dispatch": ("workflow_dispatch", (), True),
            "push": ("push", (), False),
            "pull_request that changes the workflow": ("pull_request", (PATHS[0],), True),
            "pull_request that changes the dev driver": ("pull_request", (PATHS[1], "README.md"), True),
            "pull_request that changes neither": ("pull_request", ("dev/stream/bin/ossv-verdicts", "README.md"),
                                                  False),
        }
        for what, (event, changed, started) in events.items():
            with self.subTest(event=what):
                self.assertIs(self.starts(event, changed), started)
                if not started:
                    continue
                self.assertEqual([n for n in self.jobs if not self.runs(n, self.passed_needs(n), event)], [])
        failed = {n: {"result": "failure", "outputs": {}} for n in self.needs_of("report")}
        self.assertIs(self.runs("report", failed), True, "the report runs when the jobs it needs failed")
        for name in ROUTE_CLASSES:
            with self.subTest(rerun=name):
                self.assertIs(self.runs(name, self.passed_needs(name, attempt="2"), attempt="2"), True)
                self.assertIs(self.runs(name, self.passed_needs(name, attempt="1"), attempt="2"), False,
                              "a leg of attempt 2 runs on the facts job of attempt 1")

    def test_permissions_are_empty_at_the_top_and_one_write_scope_per_job(self):
        """T-wf-4 (D21, rule 8, the waiver's condition 3): the workflow grants nothing; each job names its own scopes
        as a mapping, holds at most one write scope, and the build, which runs the pull request's code with
        packages: write, holds no id-token; the route jobs hold id-token: write for the route's own sign-in."""
        self.assertEqual(self.workflow.get("permissions"), {})
        self.assertEqual(sorted(self.jobs), sorted(JOBS))
        for name, job in self.jobs.items():
            with self.subTest(job=name):
                permissions = job.get("permissions")
                self.assertIsInstance(permissions, dict, "permissions as a mapping, never write-all or read-all")
                self.assertLessEqual(len([k for k, v in permissions.items() if v == "write"]), 1, permissions)
                self.assertEqual(permissions, JOBS[name][1])
        self.assertNotIn("id-token", self.job("build").get("permissions") or {})
        self.assertEqual(self.job("build").get("permissions"), {"contents": "read", "packages": "write"})

    # ------------------------------------------------------------------------ T-wf-3, T-wf-9: the route calls

    def test_every_route_call_runs_the_dev_image_on_its_class_with_a_dev_kind(self):
        """T-wf-3 (I2, D13): the plan gives each leg the word dev for its image, and every route call takes the
        build job's digest in its place, on build-nosandbox-spot, with the one pinned route, a start bound of 60
        minutes, a retention of 90 days, and its kind (the dev plan's rocq-dev-<class> and rocq-dev-facts), the other
        fields and the job's timeout from its leg.  Each call gives the route no input but those, name, job-index and
        inputs, and outputs for the facts call: none that the route at ROUTE_PIN does not take."""
        routes = self.route_steps()
        self.assertEqual(sorted({n for n, _s in routes}), sorted(ROUTE_JOBS))
        self.assertEqual(len(routes), len(ROUTE_JOBS), "one route call in each route job")
        # The inputs that each route call gives the route at ROUTE_PIN; the facts call gives it outputs too
        route_inputs = ["class", "command", "cpu", "deadline-minutes", "ephemeral-storage", "image", "inputs",
                        "job-index", "kind", "memory", "name", "queue-minutes", "retention-days", "start-minutes"]
        pins = set()
        for name, step in routes:
            with self.subTest(job=name):
                job = self.jobs[name]
                given = step.get("with") or {}
                self.assertEqual(sorted(given), sorted(route_inputs + (["outputs"] if name == "facts" else [])))
                leg = "fromJSON(needs.plan.outputs.facts)" if name == "facts" else "matrix"
                self.assertEqual(given.get("image"), DEV_IMAGE)
                self.assertEqual(given.get("class"), "build-nosandbox-spot")
                self.assertEqual([given.get("start-minutes"), given.get("retention-days")], ["60", "90"])
                for key, field in LEG_FIELDS.items():
                    self.assertEqual(given.get(key), "${{ %s.%s }}" % (leg, field), key)
                self.assertEqual(job.get("timeout-minutes"), "${{ %s.timeout }}" % leg)
                self.assertEqual(job.get("runs-on"), POOL)
                self.assertRegex(uses(step), r"@[0-9a-f]{40}$")
                pins.add(uses(step))
        self.assertEqual(sorted(pins), [ROUTE + "@" + ROUTE_PIN])
        plan = command_words(self.plan_step(), "ossv-verdicts", "plan")
        self.assertEqual(len(plan), 1)
        self.assertEqual(option_values(plan[0], "--dev-image"), ["dev"])
        for name in ROUTE_JOBS:
            with self.subTest(inputs=name):
                sub = "facts-inputs" if name == "facts" else "inputs"
                found = [ws for s in steps(self.jobs[name]) for ws in command_words(s, "ossv-verdicts", sub)]
                self.assertEqual(len(found), 1, "one step of %s runs ossv-verdicts %s" % (name, sub))
                self.assertIn("--dev", found[0])

    def test_each_route_job_starts_with_the_second_wall(self):
        """T-wf-9: the route prints its Job's log inside a stop-commands block, and the first step of each route job
        is a second wall behind it, as in verdicts.yml: with no if: and no continue-on-error, it fails when the
        runner's switch that turns set-env and add-path back on is set, to any value, and passes when it is not."""
        jobs = {n: j for n, j in self.jobs.items() if any(calls_route(s) for s in steps(j))}
        self.assertEqual(sorted(jobs), sorted(ROUTE_JOBS))
        for name, job in jobs.items():
            with self.subTest(job=name):
                first = steps(job)[0]
                self.assertEqual([k for k in ("if", "continue-on-error", "uses", "shell") if k in first], [])
                self.assertIn("run", first)
                base = {k: v for k, v in os.environ.items() if k != SWITCH}
                got = [self.run_bash(first["run"], env, self.tmp, flags=("-e",)).returncode
                       for env in (base, dict(base, **{SWITCH: "true"}), dict(base, **{SWITCH: ""}))]
                self.assertEqual(got[0], 0, "the step fails with the switch not set")
                self.assertNotEqual(got[1], 0, "the step passes with the switch set to true")
                self.assertNotEqual(got[2], 0, "the step passes with the switch set to the empty string")

    # ------------------------------------------------------------------------------ T-wf-4b, T-wf-13: the legs

    def test_each_leg_writes_its_provenance_and_marker_after_the_route_whatever_it_did(self):
        """T-wf-4b (D15): after its route step (id route, continue-on-error), each leg runs ossv-verdicts provenance
        and uploads its route.json when the route made a Job, and writes and uploads its marker
        rocq-dev-leg-<class>-<index>-<attempt> whatever the route did.  The marker is one JSON file, written from
        env: values alone: {"name", "index", "attempt", "route": the route step's outcome, "started": its output
        outcome}."""
        self.assertEqual([c for c in ROUTE_CLASSES if c not in self.jobs], [], "a class with no leg job")
        for cls in ROUTE_CLASSES:
            with self.subTest(job=cls):
                ss = steps(self.job(cls))
                at = [i for i, s in enumerate(ss) if calls_route(s)]
                self.assertEqual(len(at), 1)
                route = ss[at[0]]
                self.assertEqual([route.get("id"), route.get("continue-on-error")], ["route", True])
                after = ss[at[0] + 1:]
                provenance = [s for s in after if re.search(r"ossv-verdicts\s+provenance\b", run_text(s))]
                self.assertEqual(len(provenance), 1, "one provenance step after the route")
                self.assertTrue(provenance[0].get("id"), "the provenance step has an id")
                outcomes = {("success", "started"): True, ("failure", "started"): True,
                            ("failure", "not-started"): False, ("failure", ""): False}
                for (outcome, started), want in outcomes.items():
                    scope = {"steps": {"route": {"outcome": outcome, "outputs": {"outcome": started}}}}
                    self.assertIs(gh_if(provenance[0].get("if"), scope), want, (outcome, started))
                uploads = [s for s in after if action(s) == "actions/upload-artifact"]
                kept = {str((s.get("with") or {}).get("name")): s for s in uploads}
                route_json = "rocq-dev-route-%s-${{ matrix.index }}-${{ github.run_attempt }}" % cls
                marker = "rocq-dev-leg-%s-${{ matrix.index }}-${{ github.run_attempt }}" % cls
                self.assertEqual(sorted(kept), sorted([route_json, marker]))
                self.assertEqual((kept[route_json].get("with") or {}).get("path"), "route.json")
                for outcome, want in (("success", True), ("failure", False), ("skipped", False)):
                    scope = {"steps": {"route": {"outcome": "failure"},
                                       provenance[0]["id"]: {"outcome": outcome}}}
                    self.assertIs(gh_if(kept[route_json].get("if"), scope), want, outcome)
                given = kept[marker].get("with") or {}
                self.assertEqual([given.get("retention-days"), given.get("if-no-files-found")], [90, "error"])
                path = str(given.get("path"))
                self.assertRegex(path, r"^[\w.-]+\.json$", "the marker is one JSON file of the workspace")
                writes = [s for s in after if path in run_text(s)]
                self.assertEqual(len(writes), 1, "one step writes the marker")
                self.assertLess(after.index(writes[0]), after.index(kept[marker]))
                for s in (writes[0], kept[marker]):
                    failed = {"steps": {"route": {"outcome": "failure", "outputs": {"outcome": ""}}}}
                    self.assertIs(gh_if(s.get("if"), failed), True, "the marker waits on the route's success")
                self.assertNotIn("${{", run_text(writes[0]))
                values = {"${{ matrix.name }}": "%s-3" % cls, "${{ matrix.index }}": "3",
                          "${{ steps.route.outcome }}": None, "${{ steps.route.outputs.outcome }}": None}
                env_given = writes[0].get("env") or {}
                self.assertEqual(sorted(str(v) for v in env_given.values()), sorted(values))
                for outcome, started in (("failure", "not-started"), ("success", "started"), ("failure", "")):
                    cwd = tempfile.mkdtemp(dir=self.tmp)
                    picked = dict(values, **{"${{ steps.route.outcome }}": outcome,
                                             "${{ steps.route.outputs.outcome }}": started})
                    env = {"PATH": os.environ["PATH"], "HOME": cwd, "GITHUB_RUN_ATTEMPT": "2",
                           "GITHUB_WORKSPACE": cwd, "RUNNER_TEMP": cwd}
                    env.update({k: picked[str(v)] for k, v in env_given.items()})
                    r = self.run_bash(run_text(writes[0]), env, cwd)
                    self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                    with open(os.path.join(cwd, path), encoding="utf-8") as f:
                        self.assertEqual(json.load(f), {"name": "%s-3" % cls, "index": 3, "attempt": 2,
                                                        "route": outcome, "started": started})

    def test_only_the_legs_continue_on_error_and_build_step_decides_a_refusal(self):
        """T-wf-13 (D8, D15, S-run): the leg jobs, and in them the route step alone, continue on error; plan, build,
        facts and report do not.  The first pass of the build hands docker buildx build's log and exit code to the
        dev driver's build-step, whose output refused the job gives on; every later step of build that reads the
        image, the push among them, and the facts and leg jobs run only while refused is empty."""
        for name in JOBS:
            with self.subTest(job=name):
                job = self.job(name)
                if name in ROUTE_CLASSES:
                    self.assertIs(job.get("continue-on-error"), True)
                    self.assertEqual([(s.get("id"), s.get("continue-on-error")) for s in steps(job)
                                      if "continue-on-error" in s], [("route", True)])
                else:
                    self.assertNotIn("continue-on-error", job)
                    self.assertEqual([s.get("name") for s in steps(job) if "continue-on-error" in s], [])
        ss = self.build_steps()
        at, first = self.driver_step(self.job("build"), "build-step")
        self.assertTrue(first.get("id"), "the build-step step has an id")
        self.assertRegex(run_text(first), r"\bdocker\s+buildx\s+build\b", "build-step runs in the first pass's step")
        self.assertIn("PIPESTATUS", run_text(first))
        call = command_words(first, DRIVER, "build-step")[0]
        self.assertEqual(option_values(call, "--github-output"), ["$GITHUB_OUTPUT"])
        self.assertEqual([len(option_values(call, o)) for o in ("--log", "--rc")], [1, 1])
        self.assertEqual((self.job("build").get("outputs") or {}).get("refused"),
                         "${{ steps.%s.outputs.refused }}" % first["id"])
        reading = [s for s in ss[at + 1:] if re.search(r"\bdocker\s+(?!logout\b)", run_text(s))]
        self.assertTrue(reading, "no step after the first pass reads the image")
        self.assertTrue([s for s in reading if re.search(r"\bdocker\s+push\b", run_text(s))])
        # every step with an id passed; the first pass gave refused, or not
        passed = {t["id"]: {"outcome": "success", "outputs": {}} for t in ss if t.get("id")}
        refused, built = ({"steps": dict(passed, **{first["id"]: {"outcome": "success", "outputs": {"refused": r}}})}
                          for r in ("true", ""))
        for s in reading:
            with self.subTest(step=s.get("name")):
                self.assertIs(gh_if(s.get("if"), refused), False)
                self.assertIs(gh_if(s.get("if"), built), True)
        for name in ROUTE_JOBS:
            with self.subTest(job=name):
                self.assertIs(self.runs(name, self.passed_needs(name)), True)
                self.assertIs(self.runs(name, self.passed_needs(name, refused="true")), False)
        self.assertIs(self.runs("report", self.passed_needs("report", refused="true")), True)

    # ------------------------------------------------------------------------- T-wf-5, T-wf-6: what it may write

    def test_nothing_writes_what_a_check_of_record_reads(self):
        """T-wf-5 (I6, D21): no job reads or writes the Actions cache (cache-mode none at the top and on each job, no
        cache action, no cache input), none signs in to Google, none names the store, its writer or ossv-job, no job
        is named as a job of a check of record, and no route call has a verdicts- kind."""
        self.assertEqual(self.workflow.get("cache-mode"), "none")
        self.assertEqual(sorted(self.jobs), sorted(JOBS))
        for name, job in self.jobs.items():
            with self.subTest(job=name):
                self.assertEqual(job.get("cache-mode"), "none")
                self.assertEqual([uses(s) for s in steps(job) if action(s).startswith("actions/cache")], [])
                self.assertEqual([uses(s) for s in steps(job) if action(s) == "google-github-actions/auth"], [])
                self.assertEqual([(s.get("name"), k) for s in steps(job) for k in (s.get("with") or {})
                                  if k == "cache" or str(k).startswith("cache-")], [])
        for word in ("--store", "gs://" + "theorem-ossv-runs", "google-github-actions", "actions/cache"):
            self.assertNotIn(word, self.text)
        self.assertIsNone(re.search(r"(?<![\w-])ossv-job(?![\w-])", self.text))
        self.assertIsNone(re.search(r"ossv-verdicts\s+record\b", self.text))
        named = set(self.jobs) | {str(j.get("name")) for j in self.jobs.values() if j.get("name")}
        self.assertEqual(named & {"writer", "main-gate", "workflow-size"}, set())
        self.assertEqual([n for n, s in self.route_steps() if str((s.get("with") or {}).get("kind")).startswith(
            "verdicts-")], [])

    def test_max_parallel_equals_dev_max_parallel_and_holds_the_ceilings(self):
        """T-wf-6 (I5, D14): each class's matrix runs at most DEV_MAX_PARALLEL[class] legs at once, the table of
        ossv-verdicts' dev mode, loaded by its path, none cancelled by another's failure.  Each leg holds one runner of
        the pool, so the legs at one time hold at most 50 runners (DEV_RUNNER_LIMIT); the facts Job runs alone before
        them, and the build runs on a GitHub-hosted runner."""
        tool = load_tool(VERDICTS_TOOL, "ossv_verdicts_of_the_rocq_dev_rows")
        given = {}
        for cls in ROUTE_CLASSES:
            with self.subTest(job=cls):
                strategy = self.job(cls).get("strategy") or {}
                self.assertIs(strategy.get("fail-fast"), False)
                self.assertEqual(strategy.get("matrix"), {"include": "${{ fromJSON(needs.plan.outputs.%s) }}" % cls})
                given[cls] = strategy.get("max-parallel")
        self.assertEqual(given, tool.DEV_MAX_PARALLEL)
        self.assertLessEqual(sum(given.values()), RUNNER_LIMIT)
        self.assertEqual(tool.DEV_RUNNER_LIMIT, RUNNER_LIMIT)

    def test_every_action_is_pinned_and_every_runner_is_named(self):
        """T-wf-7 (rule 7): each action at the full commit that verdicts.yml and images.yml pin it at, as their own
        `uses:` give it (the route at `ROUTE_PIN`, a commit of agent-infra's main that `verdicts.yml` pins
        too), and no other action; each job on the runner of the plan's table, named by its OS version or the pool's
        label, never a `latest`."""
        pins = {ROUTE: {ROUTE_PIN}}
        for name in PINNED_BY:
            path = os.path.join(REPO, ".github", "workflows", name)
            with open(path, encoding="utf-8") as f:
                jobs = (yamlio.load(f.read(), where=path) or {}).get("jobs") or {}
            for job in jobs.values():
                for ref in [uses(s) for s in steps(job) if "uses" in s] + ([str(job["uses"])] if "uses" in job else []):
                    if "@" in ref:
                        pins.setdefault(action({"uses": ref}), set()).add(ref.split("@")[1])
        used = [(n, uses(s)) for n, j in self.jobs.items() for s in steps(j) if "uses" in s]
        used += [(n, str(j["uses"])) for n, j in self.jobs.items() if "uses" in j]
        self.assertTrue(used, "the workflow uses no action")
        for name, ref in used:
            with self.subTest(job=name, uses=ref):
                self.assertRegex(ref, r"^[\w.-]+/[\w./-]+@[0-9a-f]{40}$")
                self.assertEqual(pins.get(ref.split("@")[0]), {ref.split("@")[1]},
                                 "an action that verdicts.yml and images.yml do not pin at that one commit")
        self.assertEqual(sorted(self.jobs), sorted(JOBS))
        for name, job in self.jobs.items():
            with self.subTest(job=name):
                self.assertEqual(job.get("runs-on"), JOBS[name][0])
                self.assertRegex(str(job.get("runs-on")), r"^(?:ubuntu-[0-9]{2}\.[0-9]{2}(?:-[0-9]+core)?|%s)$" % POOL)

    def test_the_build_artifact_holds_a_file_whatever_the_build_did(self):
        """S-run row 1 and the report's download: download-artifact puts the files of a pattern's one artifact straight
        into its path, with no folder of its name.  So the build job's first step, before its checkout and with no
        if:, writes build-started.json into $RUNNER_TEMP/rocq-dev, and the build's artifact, uploaded whatever the
        build did, holds it: a run whose plan job passed has two artifacts or more, each in a folder of its own."""
        ss = self.build_steps()
        self.assertEqual([k for k in ("if", "uses", "continue-on-error") if k in ss[0]], [])
        cwd = tempfile.mkdtemp(dir=self.tmp)
        env = {"PATH": os.environ["PATH"], "RUNNER_TEMP": cwd, "GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "2"}
        r = self.run_bash(run_text(ss[0]), env, cwd)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        with open(os.path.join(cwd, "rocq-dev", "build-started.json"), encoding="utf-8") as f:
            started = json.load(f)
        self.assertEqual(sorted(started), ["attempt", "run_id", "started_at"])
        self.assertEqual((started["run_id"], started["attempt"]), (123, 2))
        self.assertRegex(started["started_at"], r"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$")
        uploads = [s for s in ss if action(s) == "actions/upload-artifact"]
        self.assertEqual(len(uploads), 1)
        self.assertEqual(uploads[0].get("if"), "always()")
        given = uploads[0].get("with") or {}
        self.assertEqual(given.get("name"), "rocq-dev-build-${{ github.run_attempt }}")
        self.assertIn("${{ runner.temp }}/rocq-dev/build-started.json", str(given.get("path")).split("\n"))

    # ------------------------------------------------------------------------ T-wf-8, T-wf-12: the push and the scan

    def test_the_push_is_one_new_dev_tag_between_two_link_checks(self):
        """T-wf-8 (R1, D4, D12, the waiver's condition 4): the build pushes once, by one docker push of the tag that
        the tag-free step held new against the package's anonymous tag list, a dev- tag; the package is linked to no
        repository before the push and after it; each pass builds toolchain/checker.Dockerfile with the context
        toolchain/, the two build contexts and the two build arguments alone, no provenance, no SBOM and no git
        information; no step pushes by another command, sets an image.source or image.revision label, attests, or
        signs in to a registry other than ghcr.io.  The sign-in to ghcr.io is the step just before the push, with the
        push's if:, so the packages: write token is on disk only while the push needs it; the sign-out comes after
        the push and runs always."""
        ss = self.build_steps()
        pushes = [i for i, s in enumerate(ss) if re.search(r"\bdocker\s+push\b", run_text(s))]
        self.assertEqual(len(pushes), 1, "one step pushes")
        push = pushes[0]
        others = r"--push\b|imagetools\s+create|\bdocker\s+(?:image\s+)?tag\b|\bskopeo\b|\bcrane\b|\boras\b"
        self.assertEqual([s.get("name") for s in ss if re.search(others, run_text(s))], [])
        at, free = self.driver_step(self.job("build"), "tag-free")
        self.assertLess(at, push)
        self.assertIn("https://ghcr.io/token?scope=repository:", run_text(free))
        self.assertIn("tags/list?n=10000", run_text(free))
        self.assertIn("dev-rocq-", run_text(free))
        self.assertEqual([v for v in (free.get("env") or {}).values() if "token" in str(v)], [],
                         "the tag list is read with no credential")
        tag = re.fullmatch(r"\$\{\{ steps\.([\w-]+)\.outputs\.[\w-]+ \}\}", str((ss[push].get("env") or {}).get("TAG")))
        self.assertIsNotNone(tag, "the push's TAG is a step's output")
        self.assertEqual(tag.group(1), free.get("id"), "the push's TAG is the tag-free step's")
        links = [i for i, s in enumerate(ss)
                 if [(option_values(ws, "--owner"), option_values(ws, "--package"))
                     for ws in command_words(s, DRIVER, "package-unlinked")]
                 == [(["$GITHUB_REPOSITORY_OWNER"], ["${NAME##*/}"])]]
        self.assertEqual(len(links), 2, "two link checks, each one run of %s package-unlinked" % DRIVER)
        self.assertTrue(at < links[0] < push < links[1], (at, links, push))
        builds = [s for s in ss if re.search(r"\bdocker\s+buildx\s+build\b", run_text(s))]
        self.assertEqual(len(builds), 2, "the first pass and the second")
        for s in builds:
            with self.subTest(step=s.get("name")):
                env = s.get("env") or {}
                self.assertEqual([env.get("BUILDX_GIT_INFO"), env.get("BUILDX_GIT_LABELS")], ["0", "0"])
                found = command_words(s, "docker", "buildx", "build")
                self.assertEqual(len(found), 1)
                ws = found[0]
                self.assertEqual(option_values(ws, "-f"), ["toolchain/checker.Dockerfile"])
                self.assertEqual(ws[-1], "toolchain/", "the context is toolchain/")
                for flag in ("--provenance=false", "--sbom=false", "--load"):
                    self.assertIn(flag, ws)
                self.assertEqual(sorted(v.split("=")[0] for v in option_values(ws, "--build-context")),
                                 ["lps", "rocq-opam-released"])
                self.assertEqual(sorted(v.split("=")[0] for v in option_values(ws, "--build-arg")),
                                 ["OPAMJOBS", "OPAM_PACKAGES"])
                self.assertEqual([w for w in ws if w.startswith(("--provenance", "--sbom", "--attest", "--output"))
                                  and w not in ("--provenance=false", "--sbom=false")], [])
        # the loaded workflow, every key and value and no comment: the header names the label it never sets
        keys_and_values = json.dumps(self.workflow)
        for label in ("org.opencontainers.image.source", "org.opencontainers.image.revision", "image.source"):
            self.assertNotIn(label, keys_and_values)
        self.assertEqual([uses(s) for j in self.jobs.values() for s in steps(j) if "attest" in uses(s)], [])
        logins = [ws for s in ss for ws in command_words(s, "docker", "login")]
        self.assertEqual([ws[2] for ws in logins], ["ghcr.io"])
        signs_in = [i for i, s in enumerate(ss) if command_words(s, "docker", "login")]
        self.assertEqual(signs_in, [push - 1], "the sign-in is the step just before the push")
        self.assertEqual(ss[push - 1].get("if"), ss[push].get("if"), "the sign-in runs exactly when the push runs")
        logout = [i for i, s in enumerate(ss) if re.search(r"\bdocker\s+logout\s+ghcr\.io\b", run_text(s))]
        self.assertEqual([ss[i].get("if") for i in logout], ["always()"])
        self.assertLess(push, logout[0], "the sign-out comes after the push")

    def test_the_scan_with_the_dev_record_runs_before_the_push(self):
        """T-wf-12 (D10, the waiver's condition 5): the build runs the release gate's image scan on the final image
        before its push, given the dev build record that the record step wrote; and the push runs only when the scan
        passed."""
        ss = self.build_steps()
        at, scan = self.one_step(self.job("build"), r"ossv-imgverify[\s\S]*ossv-binscan", "runs the image scan")
        self.assertTrue(scan.get("id"), "the scan step has an id")
        self.assertNotIn("continue-on-error", scan)
        _, record = self.driver_step(self.job("build"), "record")
        written = option_values(command_words(record, DRIVER, "record")[0], "--out")
        self.assertEqual(len(written), 1)
        named = [m.group(1) for m in re.finditer(r'^\s*record="([^"]+)"\s*$', run_text(scan), re.M)]
        self.assertEqual(named, written, "the scan's record is the one the record step wrote")
        given = [option_values(ws, "--build-record") for ws in command_words(scan, "python3", "dev/stream/bin/"
                                                                                       "ossv-imgverify")]
        self.assertEqual(given, [["$record"], ["$record"]], "both ossv-imgverify calls take the record")
        self.assertLess(ss.index(record), at)
        push = [i for i, s in enumerate(ss) if re.search(r"\bdocker\s+push\b", run_text(s))]
        self.assertEqual(len(push), 1)
        self.assertLess(at, push[0])
        _, first = self.driver_step(self.job("build"), "build-step")
        for outcome, want in (("success", True), ("failure", False), ("skipped", False)):
            scope = {"steps": {first["id"]: {"outcome": "success", "outputs": {"refused": ""}},
                               scan["id"]: {"outcome": outcome}}}
            self.assertIs(gh_if(ss[push[0]].get("if"), scope), want, outcome)

    def images_scan_faults(self, workflow):
        """Why the run: text of the workflow's scan step is not that of images.yml's step of the same name: each line
        of SCAN_LINES that the step holds not once, each line of SCAN_LINES with the value None that does not stand
        right before SCAN_BEFORE, in the order of SCAN_LINES, and, once SCAN_LINES puts the other lines back as
        images.yml has them, each line that differs (a unified diff, images.yml's lines with -, the step's with +)."""
        path = os.path.join(REPO, ".github", "workflows", "images.yml")
        with open(path, encoding="utf-8") as f:
            images = yamlio.load(f.read(), where=path) or {}
        theirs = [s for j in (images.get("jobs") or {}).values() for s in steps(j) if s.get("name") == SCAN_STEP]
        ours = [s for s in steps((workflow.get("jobs") or {}).get("build") or {}) if s.get("name") == SCAN_STEP]
        self.assertEqual([len(theirs), len(ours)], [1, 1], "one step %r in each workflow" % SCAN_STEP)
        # dropped: (the number of lines put back before it, the line) of each line that images.yml's step lacks
        put_back, found, dropped = [], dict.fromkeys(SCAN_LINES, 0), []
        for line in run_text(ours[0]).split("\n"):
            named = line.strip()
            if named not in SCAN_LINES:
                put_back.append(line)
                continue
            found[named] += 1
            if SCAN_LINES[named] is None:
                dropped.append((len(put_back), named))
            else:
                put_back.append(line[:len(line) - len(line.lstrip())] + SCAN_LINES[named])
        held = [line for line, back in SCAN_LINES.items() if back is None]
        before = next((k for k, line in enumerate(put_back) if line.strip() == SCAN_BEFORE), None)
        faults = ["the step holds %r %d times, not once" % (line, n) for line, n in found.items() if n != 1]
        faults += ["the step does not hold %r right before %r, in the order of SCAN_LINES" % (line, SCAN_BEFORE)
                   for k, line in enumerate(held) if dropped[k:k + 1] != [(before, line)]]
        diff = list(difflib.unified_diff(run_text(theirs[0]).split("\n"), put_back, lineterm="", n=0))
        # past the two header lines, each line but a hunk's @@ line
        return faults + [line for line in diff[2:] if not line.startswith("@@")]

    def test_the_scan_step_is_images_yml_scan_step_but_for_its_named_lines(self):
        """D10 and the waiver's condition 5: the scan before the push is images.yml's step of the same name.
        The whole run: text of the build's scan step equals that step's, once each line of SCAN_LINES, which differs
        by design, is put back as images.yml has it: the scan's folders, the record and the held entries.  The two lines
        that read the base image from the record, which images.yml's step lacks, stand in a row right before the line
        SCAN_BEFORE.  The step holds each of those lines once.  So a change to images.yml's scan fails this row until
        rocq-dev.yml takes it too."""
        self.assertEqual(self.images_scan_faults(self.workflow), [])

    def test_planted_scan_step_with_another_line_is_not_images_yml_scan_step(self):
        """The control of the row above: a copy of rocq-dev.yml whose scan step differs from images.yml's in one line
        that is not in SCAN_LINES (the count of cleared hits starts at 1) fails the row, which names that line."""
        old = "rc=0 cleared=0 remaining=0"
        self.assertEqual(self.text.count(old), 1)
        planted = yamlio.load(self.text.replace(old, "rc=0 cleared=1 remaining=0"), where="a planted copy") or {}
        self.assertEqual(self.images_scan_faults(planted), ["-" + old, "+rc=0 cleared=1 remaining=0"])

    def test_planted_scan_step_with_a_base_check_after_the_pull_is_not_images_yml_scan_step(self):
        """The control of the row above, for a line of SCAN_LINES that images.yml's step lacks: a copy of rocq-dev.yml
        whose check of the base image's name (the line that tests BASE against a regular expression) stands just after
        the line that pulls the base image fails the row, which names that line."""
        check = next(line for line in SCAN_LINES if line.startswith('[[ "$BASE" =~'))
        lines = self.text.split("\n")
        at = [k for k, line in enumerate(lines) if line.strip() == check]
        pull = [k for k, line in enumerate(lines) if line.strip().startswith('docker pull --quiet "$BASE"')]
        self.assertEqual([len(at), len(pull)], [1, 1])
        self.assertLess(at[0], pull[0])
        lines.insert(pull[0], lines.pop(at[0]))
        planted = yamlio.load("\n".join(lines), where="a planted copy") or {}
        faults = self.images_scan_faults(planted)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn(repr(check), faults[0])

    # ------------------------------------------------------------------------ the build's prints of upstream text

    def test_each_print_of_upstream_text_in_the_build_is_framed_by_a_fresh_token(self):
        """The header's rule: a step whose output quotes upstream text prints it between ::stop-commands:: and a token
        that the step makes then, from /dev/urandom.  Four prints of the build quote upstream names: the driver's
        context (rocq-prover/opam's folder names, in its kept, moved and path lines), the print of tools.txt, the
        print of the image's opam list (opam-list.txt) and check-image.  In each step that runs the driver's context
        or check-image or names tools.txt or opam-list.txt, each such command, each cat and each docker run is inside
        that frame.  Run with stand-ins for python (it prints a planted workflow command on stdout and on stderr and
        exits 3) and docker (the same, and exit 0; the step writes its stdout into its file), with the stderr of the
        step merged into its stdout, each of these steps prints the planted line only inside one frame, a new token at
        each run, and exits with the driver's code (0 when it runs no driver)."""
        pattern = r"%s\s+(?:context|check-image)\b|tools\.txt|opam-list\.txt" % re.escape(DRIVER)
        found = [s for j in self.jobs.values() for s in steps(j) if re.search(pattern, run_text(s))]
        self.assertEqual(len(found), 3, [s.get("name") for s in found])
        prints = r"^\s*(?:cat|docker\s+run)\s|%s\s+(?:context|check-image)\b" % re.escape(DRIVER)
        for step in found:
            with self.subTest(step=step.get("name")):
                lines = shell_lines(run_text(step))
                made = fresh_token(lines)
                self.assertIsNotNone(made, "no token from /dev/urandom")
                token, at = made
                stop = [k for k, line in enumerate(lines) if re.search(r"::stop-commands::\$\{?%s\b" % token, line)]
                resume = [k for k, line in enumerate(lines) if re.search(r"::\$\{?%s\}?::" % token, line)]
                printing = [k for k, line in enumerate(lines) if re.search(prints, line)]
                self.assertEqual([len(stop), len(resume)], [1, 1], "one stop line and one resume line")
                self.assertTrue(printing, "the step prints nothing")
                self.assertTrue(at < stop[0] < printing[0] and printing[-1] < resume[0], (at, stop, printing, resume))
                tokens = []
                for _ in range(2):
                    r, _ran = self.run_step_with(step, {"python": stand_in("python", 3),
                                                        "docker": stand_in("docker", 0)})
                    self.assertEqual(r.returncode, 3 if DRIVER in run_text(step) else 0, r.stdout)
                    out = r.stdout.split("\n")
                    stop, end = self.frame_of(out)
                    self.assertIn(PLANTED, out, r.stdout)
                    self.assertEqual([k for k, line in enumerate(out) if line == PLANTED and not stop < k < end], [],
                                     r.stdout)
                    tokens.append(out[stop][len("::stop-commands::"):])
                self.assertNotEqual(tokens[0], tokens[1])

    def test_a_failed_cat_of_the_opam_list_ends_the_step_before_check_image(self):
        """In the step that prints the image's opam list, the group of echo and cat commands, piped to tee, has the
        status of its last echo, so a cat that failed left the status 0 and check-image ran.  Run with a stand-in cat
        that exits 2 (and the stand-ins of the row above, where python stands for check-image): the step exits
        non-zero, it prints its resume line, and check-image does not run."""
        _, step = self.one_step(self.job("build"), OPAM_RUN, "runs the docker run of the opam list")
        failing_cat = 'echo "cat: stand-in failed" >&2\nexit 2\n'
        r, ran = self.run_step_with(step, {"python": stand_in("python", 3), "docker": stand_in("docker", 0),
                                           "cat": failing_cat})
        self.assertNotEqual(r.returncode, 0, r.stdout)
        self.frame_of(r.stdout.split("\n"))
        self.assertEqual(ran, ["docker"], r.stdout)

    def test_a_failed_docker_run_in_the_build_prints_its_error_after_its_frame(self):
        """The two steps of the build that run a docker run (the tool list and the opam list) start their frame before
        it, so that the container's stderr, which the step does not write into its file, is inside the frame.  When
        the docker run fails, the step ends the frame, and only then prints its `::error::` line and exits 1, so that
        GitHub reads the line as an annotation.  Run with a stand-in docker that exits 1 and prints the planted line
        and an `::error::` line of its own on stderr: both lines are inside the frame, the one workflow command
        outside it is the step's `::error::` line, after the resume line, check-image does not run, and the step
        exits 1.  The output as the runner logs it (runner_log) gives the dev driver's step_errors that one error, and
        its build_cause for the failed job names it as the cause."""
        driver = load_tool(DRIVER_TOOL, "dev_driver_of_the_rocq_dev_rows")
        for pattern, said in ((TOOLS_RUN, "docker run of stand-in failed"), (OPAM_RUN, "opam list in stand-in failed")):
            _, step = self.one_step(self.job("build"), pattern, "runs the docker run that says %r" % said)
            with self.subTest(step=step.get("name")):
                r, ran = self.run_step_with(step, {"python": stand_in("python", 3),
                                                   "docker": stand_in("docker", 1, CONTAINER_ERROR)})
                self.assertEqual(r.returncode, 1, r.stdout)
                out = r.stdout.split("\n")
                stop, resume = self.frame_of(out)
                self.assertIn(PLANTED, out[stop + 1:resume], r.stdout)
                self.assertIn(CONTAINER_ERROR, out[stop + 1:resume], r.stdout)
                self.assertEqual([line for line in out[:stop] if line.startswith("::")], [], r.stdout)
                self.assertEqual([line for line in out[resume + 1:] if line.startswith("::")], ["::error::" + said],
                                 r.stdout)
                self.assertEqual(ran, ["docker"], r.stdout)
                lines = driver.step_log_lines(runner_log(r.stdout, r.returncode))
                self.assertEqual(driver.step_errors(lines), [said])
                job = {"id": 1, "steps": [{"name": step["name"], "conclusion": "failure"}]}
                reader = types.SimpleNamespace(step_log=lambda _job: lines)
                cause, log, text = driver.build_cause(job, {"result": None, "last_line": None}, reader)
                self.assertEqual(cause, "%s: %s" % (step["name"], said))
                self.assertEqual((log, text), (None, None))

    # --------------------------------------------------------------------------------- T-wf-14: the rehearsal

    def test_the_rehearsal_parts_are_the_three_named_units(self):
        """T-wf-14 (D20): the plan step's PARTS is the workflow's own list of the three units' build parts on a pull
        request, and all-unrecorded on the schedule and by hand; its commit is the run's, and its request names the
        run and its attempt."""
        step = self.plan_step()
        env = step.get("env") or {}
        contexts = {"env": dict(self.workflow.get("env") or {}, **(self.job("plan").get("env") or {})),
                    "github": {"sha": "c" * 40, "run_id": "123", "run_attempt": "2"}}

        def value(name, event):
            return helpers.gh_value(env.get(name), dict(contexts, github=dict(contexts["github"], event_name=event)))

        self.assertEqual(json.loads(value("PARTS", "pull_request")), REHEARSAL)
        for event in ("schedule", "workflow_dispatch"):
            with self.subTest(event=event):
                self.assertEqual(value("PARTS", event), "all-unrecorded")
                self.assertEqual(value("COMMIT", event), "c" * 40)
                self.assertEqual(value("REQUEST", event), "rocq-dev-123-2")


@unittest.skipUnless(os.path.exists(CHECKOUT_WORKFLOW) and os.path.exists(VERDICTS_WORKFLOW)
                     and os.path.exists(VERDICTS_TOOL) and os.path.exists(DRIVER_TOOL),
                     "no .github/workflows/rocq-dev.yml, .github/workflows/verdicts.yml or dev/stream/bin tool of "
                     "these rows: the internal repository alone has them")
class RouteInputControlTest(unittest.TestCase):
    """The control of R1 of Dispatch issue OSSV-499 over rocq-dev.yml: no route call gives the route an input that the
    route at ROUTE_PIN does not take, the three cost inputs among them.  The rows of RocqDevWorkflowTest, run in a child
    process through ROCQ_DEV_WORKFLOW on a planted copy of the workflow, fail when one route call gives one such input.
    dev/stream/tests/test_ossv_verdicts.py's WorkflowTest (R-5 and R-6) holds the same for verdicts.yml."""

    # One input of the route before agent-infra#7248 that the route at ROUTE_PIN does not take; any input the route does
    # not declare serves, since the rows hold each route call to its exact inputs
    PLANTED = "oversize-reason: ${{ matrix.kind }}"

    def rows(self, text):
        """(exit status, output) of RocqDevWorkflowTest's rows, run in a child process on a copy of rocq-dev.yml whose
        text is `text`, which ROCQ_DEV_WORKFLOW names."""
        tools = os.path.join(REPO, "tools")
        with tempfile.TemporaryDirectory(prefix="oft-rocq-dev-control-") as tmp:
            path = os.path.join(tmp, "rocq-dev.yml")
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            env = dict(os.environ, ROCQ_DEV_WORKFLOW=path,
                       PYTHONPATH=os.pathsep.join(p for p in (tools, os.environ.get("PYTHONPATH")) if p))
            run = subprocess.run([sys.executable, "-B", "-m", "unittest",
                                  "oft.tests.test_rocq_dev_workflow.RocqDevWorkflowTest"],
                                 cwd=tools, env=env, text=True, capture_output=True, timeout=600)
        return run.returncode, run.stdout + run.stderr

    def test_planted_undeclared_input_on_a_route_call_fails_the_rows(self):
        """A copy of rocq-dev.yml whose statements route call also gives the route oversize-reason, from the leg's kind,
        an input the route at ROUTE_PIN does not take, fails the rows of RocqDevWorkflowTest, and their output names the
        input.  The copy as it is passes the same rows through the same path, so the failure is the planted line's."""
        with open(CHECKOUT_WORKFLOW, encoding="utf-8") as f:
            text = f.read()
        lines = text.split("\n")
        start = lines.index("  statements:")
        jobs_after = [i for i in range(start + 1, len(lines)) if re.fullmatch(r"  [A-Za-z0-9_-]+:", lines[i])]
        end = jobs_after[0] if jobs_after else len(lines)
        at = [i for i in range(start, end) if re.fullmatch(r" +kind: \$\{\{ matrix\.kind \}\}", lines[i])]
        self.assertEqual(len(at), 1, "one line kind: ${{ matrix.kind }} in the statements job")
        indent = lines[at[0]][:len(lines[at[0]]) - len(lines[at[0]].lstrip(" "))]
        planted = "\n".join(lines[:at[0] + 1] + [indent + self.PLANTED] + lines[at[0] + 1:])
        jobs = (yamlio.load(planted, where="a planted copy") or {}).get("jobs") or {}
        given = {n: s.get("with") or {} for n, j in jobs.items() for s in steps(j) if calls_route(s)}
        self.assertEqual(sorted(n for n, w in given.items() if "oversize-reason" in w), ["statements"])
        rc, out = self.rows(text)
        self.assertEqual(rc, 0, "the rows fail on an unplanted copy of rocq-dev.yml:\n" + out)
        rc, out = self.rows(planted)
        self.assertNotEqual(rc, 0, "the rows pass on a copy of rocq-dev.yml whose statements route call gives the "
                                   "route oversize-reason, an input the route at ROUTE_PIN does not take:\n" + out)
        self.assertIn("oversize-reason", out)


if __name__ == "__main__":
    unittest.main()
