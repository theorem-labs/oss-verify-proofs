"""The weekly check of every unit on upstream Rocq's dev, .github/workflows/rocq-dev.yml (Dispatch issue OSSV-868,
the plan's rows T-wf-1 to T-wf-14): what starts it, which token each job can hold, which image each CI-route call runs,
what the build pushes and when, and what each leg leaves whatever its route did.  Only the internal repository has the
workflow and the two tools of dev/stream/bin that the rows read (release_tree.INTERNAL), so a release's copy of these
tests skips every row.  The variable ROCQ_DEV_WORKFLOW names another file to read in its place: the negative controls
of the plan's check c1 run these rows on planted copies.

Each row reads the workflow's text, evaluates its expressions with helpers.gh_value, or runs a step's own `run:` text
by bash in a scratch folder, never in the checkout.  The names of the rows are stable: other issues run them by name."""
import difflib
import json
import os
import re
import subprocess
import tempfile
import unittest

from oft import yamlio
from oft.tests import helpers
from oft.tests.helpers import POOL, REPO, ROUTE, ROUTE_CLASSES, shell_lines, steps, uses, words

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/.github/workflows/images.yml",
    "/tools/oft/fetch.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/plan.py",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_NAMED = (
    "/.github",
    "/dev",
    "/toolchain",
    "/toolchain/checker.Dockerfile",
    "/tools",
    "README.md",
)
CUT_SKIP_REASONS = (
    "no .github/workflows/rocq-dev.yml, check-route action or dev/stream/bin tool of these rows: the "
    "internal repository alone has them",
)

CHECKOUT_WORKFLOW = os.path.join(REPO, ".github", "workflows", "rocq-dev.yml")
WORKFLOW = os.environ.get("ROCQ_DEV_WORKFLOW") or CHECKOUT_WORKFLOW
# These tests ship in releases, whose scans refuse machine-like names.
DRIVER = "ossv" + "-rocq-dev"
# ossv-verdicts, whose dev mode plans the legs: its DEV_MAX_PARALLEL is the workflow's max-parallel (D14)
VERDICTS_TOOL = os.path.join(REPO, "dev", "stream", "bin", "ossv-verdicts")
# the dev driver, whose step_errors and build_cause read the step log of a failed job
DRIVER_TOOL = os.path.join(REPO, "dev", "stream", "bin", DRIVER)
# The local action of pr.yml's check_route, the other caller of the CI route
CHECK_ROUTE = os.path.join(REPO, ".github", "actions", "check-route", "action.yml")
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


@unittest.skipUnless(os.path.exists(CHECKOUT_WORKFLOW) and os.path.exists(VERDICTS_TOOL)
                     and os.path.exists(DRIVER_TOOL) and os.path.exists(CHECK_ROUTE),
                     "no .github/workflows/rocq-dev.yml, check-route action or dev/stream/bin tool of these rows: the "
                     "internal repository alone has them")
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

    def route_steps(self):
        return [(n, s) for n, j in self.jobs.items() for s in steps(j) if calls_route(s)]

    def run_bash(self, text, env, cwd, flags=("-eo", "pipefail"), merged=False):
        """Runs shell text as GitHub runs a step's run: (bash --noprofile --norc -eo pipefail) in cwd, from a script
        file outside cwd.  With merged, its stderr goes into its stdout, as the runner's log holds the two."""
        fd, script = tempfile.mkstemp(prefix="step-", suffix=".sh", dir=self.tmp)
        with os.fdopen(fd, "w") as f:
            f.write(text)
        return subprocess.run(["bash", "--noprofile", "--norc", *flags, script], env=env, cwd=cwd, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT if merged else subprocess.PIPE)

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

    # ------------------------------------------------------------------------ T-wf-8, T-wf-12: the push and the scan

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

    # ---------------------------------------------------------------- INFRA-3663: the facts Job's CPU and deadline

    def test_the_report_takes_the_facts_jobs_cpu_and_deadline_from_the_plan_output_its_route_step_takes(self):
        """INFRA-3663, O13: over one value of the plan's output facts, the facts job's route step takes a cpu and a
        deadline-minutes, and the report step, run by bash with a stand-in python3 that writes its arguments, gives
        the report that same value, whole, as the one word after --facts, whose cpu and deadline are the route step's.
        So the report has the facts Job's CPU and deadline with no read of the facts job's log."""
        plan = {"name": "facts", "cpu": "7", "deadline": "33", "timeout": 463,
                "command": "bash in/job.sh facts --in in; rc=$?; times; exit $rc"}
        scope = {"needs": {"plan": {"outputs": {"facts": json.dumps(plan)}}}, "github": {"token": "t"}}
        routes = [s for s in steps(self.job("facts")) if calls_route(s)]
        self.assertEqual(len(routes), 1, "one route step in the facts job")
        given = routes[0].get("with") or {}
        took = [helpers.gh_text(helpers.gh_value(given.get(k), scope)) for k in ("cpu", "deadline-minutes")]
        self.assertEqual(took, ["7", "33"])
        self.assertIn("plan", self.job("report").get("needs") or [])
        _, report = self.driver_step(self.job("report"), "report")
        self.assertNotIn("${{", run_text(report))
        cwd = tempfile.mkdtemp(dir=self.tmp)
        bin_dir, argv = os.path.join(cwd, "bin"), os.path.join(cwd, "argv")
        os.mkdir(bin_dir)
        with open(os.path.join(bin_dir, "python3"), "w") as f:
            f.write('#!/usr/bin/env bash\nprintf "%s\\0" "$@" > "$ARGV_FILE"\n')
        os.chmod(os.path.join(bin_dir, "python3"), 0o755)
        env = {"PATH": bin_dir + os.pathsep + os.environ["PATH"], "HOME": cwd, "ARGV_FILE": argv,
               "GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REPOSITORY": "acme/proofs"}
        env.update({k: helpers.gh_text(helpers.gh_value(v, scope)) for k, v in (report.get("env") or {}).items()})
        r = self.run_bash(run_text(report), env, cwd)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        with open(argv, encoding="utf-8") as f:
            words_given = f.read().split("\0")[:-1]
        self.assertEqual(words_given.count("--facts"), 1, words_given)
        value = words_given[words_given.index("--facts") + 1]
        self.assertEqual(value, json.dumps(plan))
        self.assertEqual([json.loads(value)[k] for k in ("cpu", "deadline")], took)


if __name__ == "__main__":
    unittest.main()
