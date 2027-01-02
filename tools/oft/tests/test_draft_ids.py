"""pr.yml's check job takes each draft binary only from the artifact that its own fetch-drafts leg uploaded in the same
run, found by that artifact's id (Dispatch issue OSSV-909, R1).  Each leg prints, for each file it uploaded, a
line `fetch-drafts artifact name=<name> id=<id> digest=<hex>` (fetch-drafts.yml's last step); pr.yml's draft_ids job
reads that line from the log of each leg of its own attempt, holds the id to the run's artifacts (that name, that
digest, not expired) and writes each id with its logged attempt; and the check job's step draft_files accepts an attempt
from 1 to this one, its download step takes the ids alone, and the next step moves the one regular file of each name into
ASSETS.  An artifact that another job of the run uploads under a draft's name gets another id, so it is never taken.
release-check.yml and publish-gate.yml still call the place-drafts action by name, and that action is main's.

The steps run as GitHub runs a step (bash --noprofile --norc -eo pipefail, with the step's env:).  DraftIdsTest's
stand-in gh answers the run's jobs, a leg's log and the run's artifacts from GitHub's answers for a release-check.yml
run, as dev/stream/tests/data/ossv909/drafts/ holds them (its README.md gives each command and its date), changed by
each test for its case.  They name the private repository, so those runs skip where dev/stream/ is not beside tools/.
Each test reads the workflows from WORKFLOWS, and the action from PLACE_DRAFTS, when it starts, so that a control can
point it at an edited copy."""
import copy
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest

from oft import yamlio
from oft.tests import helpers
from oft.tests.helpers import NO_HOME, NO_PR_YML, REPO, child_environment, gh_value, recipe_file

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/.github/actions/place-drafts/action.yml",
    "/.github/workflows/fetch-drafts.yml",
    "/.github/workflows/release-check.yml",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/.github/scripts/pr",
    "/workflow_steps/lps-pin",
)
TEST_NAMED = (
    "/.github",
    "/dev",
    "/tests",
    "data",
)
NO_ACTION_SKIP_REASONS = (
    "flock is not installed: the stand-in gh counts the log reads in flight under it",
)
CUT_SKIP_REASONS = ("no dev/stream/ beside tools/: the answers these runs give are GitHub's answers as captured, which "
                    "name the private repository, so they are kept internal (dev/stream/tests/data/ossv909/drafts/)",
                    "no .github/workflows/pr.yml beside tools/oft")

WORKFLOWS = os.path.join(REPO, ".github", "workflows")
PLACE_DRAFTS = os.path.join(REPO, ".github", "actions", "place-drafts", "action.yml")
# internal: the public release removes it (release_tree.INTERNAL), so the test reads it only where it is
PUBLISH_GATE = os.path.join(WORKFLOWS, "publish-gate.yml")
# The SHA-256 of .github/actions/place-drafts/action.yml: main's at its merge of pull request 3266, with OSSV-717's
# download-artifact v8.0.2, which puts the one artifact a pattern matches in the path itself.  The check job no longer
# calls it, and its other callers keep it as it is
PLACE_DRAFTS_ON_MAIN = "33fde2bb9f180146c3cfdf5ba60b6e16a3afe956a27e2d2ff61d6c48af0e2159"
# GitHub's answers for run 45052386162 of release-check.yml, captured; internal, as its README.md says
DATA = os.path.join(REPO, "dev", "stream", "tests", "data", "ossv909", "drafts")
NO_DATA = CUT_SKIP_REASONS[0]
NO_JQ = "jq is not installed: the steps run it, and the stand-in gh applies the step's own --jq with it"

# what the captured run holds: its ten fetch-drafts legs succeeded in attempt 2; leg 3's log was captured (its job, the
# file it uploaded, and that artifact's id and digest)
RUN_ID = "45052386162"
ATTEMPT = "2"
LEG, LEG_JOB = 3, 137310116277
FILE, ARTIFACT, DIGEST = ("libdiginet-bin.tar.zst", 14766932577,
                          "df8887cbc913d4064d189fb6abdfcc0549f381f774f1b54c50f2a1feebe7f0a8")
# two more legs of the run, (leg, its job of attempt 2, [(file, its artifact's id)]), each given a log written from
# the captured one; leg 5 is given two files, as a leg may hold up to six
MORE_LEGS = ((0, 137310116359, [("cgif-bin.tar.zst", 14767740820)]),
             (5, 137310116306, [("curl-bin.tar.zst", 14766954142), ("jsoncons-bin.tar.zst", 14766824210)]))
REPOSITORY = "acme/proofs"
TOKEN = "t0ken"
# an artifact that no leg of attempt 2 uploaded, and its digest
OTHER_ID, OTHER_DIGEST = 14700000001, "e1" * 32

# run 45101738129, a run of this change's fetch-drafts.yml as GitHub ran it (drafts/run-45101738129/README.md): its
# leg 0's job and the artifact that leg logged
REAL = os.path.join(DATA, "run-45101738129")
REAL_RUN_ID, REAL_LEG_JOB, REAL_ARTIFACT = "45101738129", 137454506496, 14785768210
DRAFT_IDS = "draft_ids"
DRAFT_IDS_STEP = "each draft file's artifact id and attempt, from the log of this attempt's job of its fetch-drafts leg"
ID_LINES_STEP = "each uploaded file's artifact name, id and digest, for the check job"
DRAFT_FILES = "draft_files"
REQUIRED_STEP = "the draft ids of each leg, when fetch-drafts ran"
COLLECT_STEP = "every job green, and something checked when the plan named anything"
# a leg's line, after its time prefix
ID_LINE = re.compile(r"(?m)^(\S+Z) (fetch-drafts artifact name=\S+ id=[0-9]+ digest=[0-9a-f]{64})$")
EXPRESSION = re.compile(r"\$\{\{(.*?)\}\}")
# the step's read of a leg's log, as the stand-in gh logs it: with --allow-escape-sequences, without which gh 2.97.0
# and later refuse a log (FAKE_GH says why)
LOG_READ = "gh api --allow-escape-sequences repos/%s/actions/jobs/%d/logs"

# A gh that logs each call, "gh <its arguments>", in FAKE/calls, and answers the four reads of the draft_ids step:
#   gh api --paginate repos/<repository>/actions/runs/<run>/attempts/<attempt>/jobs?per_page=30 --jq <filter>: the jobs
#     of FAKE/jobs.json whose run_attempt is the attempt asked for, as GitHub gives them (while FAKE/jobs-next.json is
#     there, a read answers FAKE/jobs.json and then makes FAKE/jobs-next.json the list)
#   gh api --paginate repos/<repository>/actions/runs/<run>/jobs?filter=all&per_page=30 --jq <filter>: FAKE/jobs.json
#   gh api --paginate repos/<repository>/actions/runs/<run>/artifacts?per_page=100 --jq <filter>: FAKE/artifacts.json
#     (each through the call's own filter, as gh applies --jq to each page)
#   gh api --allow-escape-sequences repos/<repository>/actions/jobs/<id>/logs: FAKE/log-<id>.log as it is (none:
#     GitHub's 404); without --allow-escape-sequences a log that holds an escape sequence is refused, as gh 2.97.0 and
#     later refuse it (the runner images' gh is 2.104.0), and a job's log holds them
# A read fails while FAKE/fail-<jobs|every-job|artifacts|log-<id>> holds a count above 0, which each read lowers by 1:
# exit 1, with the answer's body on standard output, as gh prints it.
# While FAKE/slow-jobs holds `<a sleep> <seconds>`, a read of this attempt's jobs takes that long.
# While FAKE/slow holds `<a sleep> <seconds>`, a log read takes that long, and the reads in flight are counted under the
# lock FAKE/lock: FAKE/in-flight holds the count, raised as a read starts and lowered before it answers, and
# FAKE/in-flight-seen each count a read raised it to.
FAKE_GH = r"""#!/usr/bin/env bash
echo "gh $*" >> "$FAKE/calls"
[ "${1:-}" = api ] || { echo "gh (stand-in): no answer for: $*" >&2; exit 64; }
shift
path= filter= paginate= escapes=
while [ $# -gt 0 ]; do
  case "$1" in
    --paginate) paginate=1 ;;
    --allow-escape-sequences) escapes=1 ;;
    --jq) filter=$2; shift ;;
    -*) echo "gh (stand-in): unknown option $1" >&2; exit 64 ;;
    *) [ -z "$path" ] || { echo "gh (stand-in): two paths" >&2; exit 64; }; path=$1 ;;
  esac
  shift
done
api="repos/$GITHUB_REPOSITORY/actions"
case "$path" in
  "$api/runs/$GITHUB_RUN_ID/attempts/"[1-9]"/jobs?per_page=30")
    what=jobs attempt=${path#"$api/runs/$GITHUB_RUN_ID/attempts/"}; attempt=${attempt%%/*} ;;
  "$api/runs/$GITHUB_RUN_ID/jobs?filter=all&per_page=30") what=every-job ;;
  "$api/runs/$GITHUB_RUN_ID/artifacts?per_page=100") what=artifacts ;;
  "$api/jobs/"*/logs) what=${path#"$api/jobs/"}; what=log-${what%/logs} ;;
  *) echo "gh (stand-in): no answer for: api $path" >&2; exit 64 ;;
esac
n=$(cat "$FAKE/fail-$what" 2> /dev/null || echo 0)
if [ "$n" -gt 0 ]; then
  echo $((n - 1)) > "$FAKE/fail-$what"
  echo "<html>502 Bad Gateway</html>"; echo "gh: HTTP 502: Bad Gateway" >&2; exit 1
fi
case $what in
  log-*)
    [ -z "$paginate$filter" ] || { echo "gh (stand-in): a log is read whole" >&2; exit 64; }
    [ -e "$FAKE/$what.log" ] || { echo "gh: Not Found (HTTP 404)" >&2; exit 1; }
    if [ -z "$escapes" ] && grep -q $'\x1b' "$FAKE/$what.log"; then
      echo "the response contains terminal escape sequences; pass --allow-escape-sequences to output it anyway" >&2
      exit 1
    fi
    if [ -e "$FAKE/slow" ]; then
      read -r pause seconds < "$FAKE/slow"
      { flock 9; n=$(($(cat "$FAKE/in-flight" 2> /dev/null || echo 0) + 1))
        echo "$n" > "$FAKE/in-flight"; echo "$n" >> "$FAKE/in-flight-seen"; } 9>> "$FAKE/lock"
      "$pause" "$seconds"
      { flock 9; echo $(($(cat "$FAKE/in-flight") - 1)) > "$FAKE/in-flight"; } 9>> "$FAKE/lock"
    fi
    exec cat "$FAKE/$what.log" ;;
  *)
    [ -n "$paginate" ] && [ -n "$filter" ] || {
      echo "gh (stand-in): a list is read with --paginate and --jq" >&2; exit 64; }
    if [ "$what" = jobs ]; then
      if [ -e "$FAKE/slow-jobs" ]; then read -r pause seconds < "$FAKE/slow-jobs"; "$pause" "$seconds"; fi
      jq -r --argjson attempt "$attempt" "(.jobs |= map(select(.run_attempt == \$attempt))) | $filter" \
        "$FAKE/jobs.json" || exit $?
      [ ! -e "$FAKE/jobs-next.json" ] || mv "$FAKE/jobs-next.json" "$FAKE/jobs.json"
      exit 0
    fi
    [ "$what" != every-job ] || what=jobs
    exec jq -r "$filter" "$FAKE/$what.json" ;;
esac
"""
# sleep takes no time here, and says that it was asked to
FAKE_SLEEP = '#!/usr/bin/env bash\necho "sleep $1" >> "$FAKE/calls"\n'

_LOADED = {}


def load(test, name):
    """The workflow NAME of WORKFLOWS, each step that runs a script of .github/scripts/pr/ given that script's text
    (helpers.with_scripts); the test skips where NAME is a pr.yml that the folder lacks."""
    path = os.path.join(WORKFLOWS, name)
    if name == "pr.yml" and not os.path.exists(path):
        test.skipTest(NO_PR_YML)
    st = os.stat(path)
    key = (path, st.st_mtime_ns, st.st_size)
    if key not in _LOADED:
        _LOADED[key] = helpers.with_scripts(yamlio.load_file(path))
    return copy.deepcopy(_LOADED[key])


def step_of(test, steps, key):
    """The one step of STEPS whose name or id is KEY."""
    found = [s for s in steps if key in (s.get("name"), s.get("id"))]
    test.assertEqual(len(found), 1, "steps named or with the id %r" % key)
    return found[0]


def expand(test, env, values):
    """ENV, a step's env:, as GitHub gives it: each ${{ <expression> }} replaced by VALUES[<expression>] (its text with
    single spaces).  An expression VALUES does not hold fails the test: the step reads something this test does not
    give it."""
    out = {}
    for name, value in (env or {}).items():
        def one(m, name=name):
            expression = " ".join(m.group(1).split())
            test.assertIn(expression, values, "the step's env %s reads ${{ %s }}" % (name, expression))
            return values[expression]
        out[name] = EXPRESSION.sub(one, str(value))
    return out


def run_bash(script, env, cwd):
    """(exit status, output) of SCRIPT run as GitHub runs a step's script: bash --noprofile --norc -eo pipefail."""
    path = os.path.join(cwd, "step.sh")
    with open(path, "w") as f:
        f.write(script)
    r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", path], env=env, cwd=cwd,
                       stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                       timeout=120)
    return r.returncode, r.stdout


def outputs(path):
    """{name: value} of a step's GITHUB_OUTPUT file of name=value lines."""
    with open(path) as f:
        return dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)


class DraftIdsTest(unittest.TestCase):
    """pr.yml's draft_ids job, its one step run as GitHub runs it, with a stand-in gh that answers the run's jobs, a
    leg's log and the run's artifacts as the captured run does (changed by each test for its case), that can fail a
    read a set number of times and make a log read take a while, and a stand-in sleep."""

    def setUp(self):
        self.jobs = load(self, "pr.yml").get("jobs") or {}
        self.assertIn(DRAFT_IDS, self.jobs, "pr.yml has no job %s" % DRAFT_IDS)
        self.job = self.jobs[DRAFT_IDS]
        self.step = step_of(self, self.job.get("steps") or [], DRAFT_IDS_STEP)
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-draft-ids-")
        self.dir = self._tmp.name
        self.fake, self.bin = os.path.join(self.dir, "fake"), os.path.join(self.dir, "bin")
        for d in (self.fake, self.bin):
            os.mkdir(d)
        for name, text in (("gh", FAKE_GH), ("sleep", FAKE_SLEEP)):
            path = os.path.join(self.bin, name)
            with open(path, "w") as f:
                f.write(text)
            os.chmod(path, 0o755)
        self.runs = 0

    def tearDown(self):
        self._tmp.cleanup()

    def data(self):
        """The captured answers: the jobs, the artifacts, leg 3's log as captured and with the id step's lines."""
        if not os.path.isdir(DATA):
            self.skipTest(NO_DATA)
        if not shutil.which("jq"):
            self.skipTest(NO_JQ)
        with open(os.path.join(DATA, "jobs.json"), encoding="utf-8") as f:
            self.captured_jobs = json.load(f)
        with open(os.path.join(DATA, "artifacts.json"), encoding="utf-8") as f:
            self.captured_artifacts = json.load(f)
        with open(os.path.join(DATA, "leg-%d.log" % LEG_JOB), encoding="utf-8", newline="") as f:
            self.captured_log = f.read()
        with open(os.path.join(DATA, "leg-%d-with-id-lines.log" % LEG_JOB), encoding="utf-8", newline="") as f:
            self.log_template = f.read()
        lines = ID_LINE.findall(self.log_template)
        self.assertEqual([line for _stamp, line in lines], [self.line(FILE, ARTIFACT, DIGEST)],
                         "the lines of the id step in the log with its lines")
        self.assertEqual(ID_LINE.findall(self.captured_log), [], "a line of the id step in the captured log")

    @staticmethod
    def name(file, attempt=ATTEMPT):
        return "drafts-%s-%s-%s" % (RUN_ID, file, attempt)

    def line(self, file, artifact, digest, attempt=ATTEMPT):
        return "fetch-drafts artifact name=%s id=%s digest=%s" % (self.name(file, attempt), artifact, digest)

    def digest(self, artifact):
        """The bare hex of the captured artifact ARTIFACT's digest."""
        found = [a["digest"] for a in self.captured_artifacts["artifacts"] if a["id"] == artifact]
        self.assertEqual(len(found), 1, "artifacts %d in the captured list" % artifact)
        self.assertTrue(found[0].startswith("sha256:"), found[0])
        return found[0][len("sha256:"):]

    def log(self, *lines, raw=(), base=None):
        """A leg's log: the captured log with the id step's lines (BASE, that log without them), its output line
        replaced by LINES, each after a time prefix, and then RAW's lines as they are."""
        text = self.log_template if base is None else base
        added = ["2026-11-22T18:32:32.%07dZ %s" % (9640512 + k, line) for k, line in enumerate(lines)] + list(raw)
        if base is None:
            m = ID_LINE.search(text)
            if not added:
                return text[:m.start()] + text[m.end() + 1:]
            return text[:m.start()] + "\n".join(added) + text[m.end():]
        at = text.index("Cleaning up orphan processes")
        at = text.rindex("\n", 0, at) + 1
        return text[:at] + "".join(line + "\n" for line in added) + text[at:]

    def leg_job(self, doc, leg, attempt=ATTEMPT):
        found = [j for j in doc["jobs"] if j["name"] == "fetch-drafts %d / fetch" % leg
                 and str(j["run_attempt"]) == str(attempt)]
        self.assertEqual(len(found), 1, "jobs of leg %d of attempt %s in the list" % (leg, attempt))
        return found[0]

    def artifact(self, doc, artifact_id, name, digest, expired=False):
        """DOC, an artifacts list, with an artifact of this id, name and digest added, otherwise as the captured
        list's first."""
        a = copy.deepcopy(self.captured_artifacts["artifacts"][0])
        a.update(id=artifact_id, name=name, digest="sha256:" + digest, expired=expired)
        doc["artifacts"].append(a)
        doc["total_count"] = len(doc["artifacts"])

    def answer(self, jobs=None, artifacts=None, logs=None, fail=None):
        """The stand-in gh's answers: JOBS and ARTIFACTS (the captured lists when None), each job's log in LOGS ({job
        id: text}; leg 3's log with the id step's lines when None), and FAIL ({what: the reads of it that fail})."""
        for name in os.listdir(self.fake):
            os.remove(os.path.join(self.fake, name))
        for name, doc in (("jobs", jobs or self.captured_jobs), ("artifacts", artifacts or self.captured_artifacts)):
            with open(os.path.join(self.fake, name + ".json"), "w") as f:
                json.dump(doc, f)
        for job, text in (logs if logs is not None else {LEG_JOB: self.log_template}).items():
            with open(os.path.join(self.fake, "log-%d.log" % job), "w", encoding="utf-8", newline="") as f:
                f.write(text)
        for what, n in (fail or {}).items():
            with open(os.path.join(self.fake, "fail-" + what), "w") as f:
                f.write("%d\n" % n)

    @staticmethod
    def legs(*legs):
        """The plan's draft_legs: each (index, [files]) a leg with a pin of each file."""
        return json.dumps([{"index": i, "pins": [{"release": "v2026.11.1", "file": f, "sha256": "b4" * 32}
                                                 for f in files]} for i, files in legs])

    def run_step(self, legs, fetch="success", attempt=ATTEMPT, run_id=RUN_ID, more_env=None):
        """(exit status, output, the step's output ids or None) of the step for LEGS, with fetch-drafts' result FETCH,
        in run attempt ATTEMPT of run RUN_ID; MORE_ENV, {name: value}, in place of the step's own env."""
        self.runs += 1
        temp = os.path.join(self.dir, "runner-temp-%d" % self.runs)
        os.mkdir(temp)
        output = os.path.join(temp, "github-output")
        open(output, "w").close()
        env = expand(self, self.step.get("env"), {"github.token": TOKEN, "needs.keys.outputs.draft_legs": legs,
                                                  "needs.fetch-drafts.result": fetch})
        env.update(more_env or {})
        full = child_environment(NO_HOME, PATH=self.bin + os.pathsep + os.environ["PATH"], FAKE=self.fake,
                                 RUNNER_TEMP=temp, GITHUB_OUTPUT=output, GITHUB_REPOSITORY=REPOSITORY,
                                 GITHUB_RUN_ID=run_id, GITHUB_RUN_ATTEMPT=attempt, **env)
        rc, out = run_bash(self.step["run"], full, temp)
        return rc, out, outputs(output).get("ids")

    def many_legs(self, n):
        """N legs of one file each, leg i's p<i>-bin.tar.zst: the stand-in gh answers a job of this attempt for each
        (and no other fetch-drafts job), each file's artifact and each job's log with its file's line, and each log
        read takes 0.3 s.  Gives the plan's draft_legs, the ids the step must give, and the legs' jobs."""
        if not shutil.which("flock"):
            self.skipTest("flock is not installed: the stand-in gh counts the log reads in flight under it")
        jobs = copy.deepcopy(self.captured_jobs)
        template = self.leg_job(jobs, LEG)
        jobs["jobs"] = [j for j in jobs["jobs"] if not j["name"].startswith("fetch-drafts ")]
        artifacts = copy.deepcopy(self.captured_artifacts)
        logs, want, legs = {}, {}, []
        for i in range(n):
            job = copy.deepcopy(template)
            job.update(id=LEG_JOB + 1000 + i, name="fetch-drafts %d / fetch" % i, run_attempt=int(ATTEMPT))
            jobs["jobs"].append(job)
            file, artifact, digest = "p%d-bin.tar.zst" % i, OTHER_ID + 1 + i, "%064x" % (i + 1)
            self.artifact(artifacts, artifact, self.name(file), digest)
            logs[job["id"]] = self.log(self.line(file, artifact, digest))
            want[file] = {"id": artifact, "attempt": int(ATTEMPT)}
            legs.append((i, [file]))
        self.answer(jobs=jobs, artifacts=artifacts, logs=logs)
        with open(os.path.join(self.fake, "slow"), "w") as f:
            f.write("%s 0.3\n" % shutil.which("sleep"))
        return self.legs(*legs), want, sorted(logs)

    def in_flight(self):
        """Each count of log reads in flight that a read raised it to, as the stand-in gh wrote them down."""
        with open(os.path.join(self.fake, "in-flight-seen")) as f:
            return [int(line) for line in f]

    def calls(self):
        path = os.path.join(self.fake, "calls")
        if not os.path.exists(path):
            return []
        with open(path) as f:
            return f.read().splitlines()

    def log_reads(self):
        return [c for c in self.calls() if c.startswith("gh api ") and c.endswith("/logs")]

    def waits(self):
        """(the reads of this attempt's jobs, the waits of 10 s)."""
        return sum("/attempts/" in c for c in self.calls()), self.calls().count("sleep 10")

    def test_it_takes_each_file_from_the_id_its_leg_logged(self):
        """Three legs, one of two files: each file's id is the one its own leg's line gives, and the line's bare hex
        is the artifact list's digest after `sha256:`.  Each leg's log is read once, and nothing is read again."""
        self.data()
        logs, want = {LEG_JOB: self.log_template}, {FILE: {"id": ARTIFACT, "attempt": int(ATTEMPT)}}
        for _leg, job, files in MORE_LEGS:
            logs[job] = self.log(*[self.line(f, a, self.digest(a)) for f, a in files])
            want.update({f: {"id": a, "attempt": int(ATTEMPT)} for f, a in files})
        self.assertEqual(self.digest(ARTIFACT), DIGEST)
        self.answer(logs=logs)
        rc, out, ids = self.run_step(self.legs((LEG, [FILE]), *[(leg, [f for f, _ in files])
                                                                  for leg, _job, files in MORE_LEGS]))
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(ids), want, out)
        self.assertEqual(sorted(self.log_reads()), sorted(LOG_READ % (REPOSITORY, job) for job in logs))
        self.assertEqual([c for c in self.calls() if c.startswith("sleep")], [])
        self.assertIn("%s: artifact %d (%s, sha256:%s)" % (FILE, ARTIFACT, self.name(FILE), DIGEST), out)

    def test_jobs_list_late_success(self):
        """GitHub lists the leg's success only at the second read (the captured list with the leg's job taken out,
        then the list as captured): the step waits 10 s once and gives the leg's id."""
        self.data()
        self.answer(jobs={"jobs": [j for j in self.captured_jobs["jobs"] if j["id"] != LEG_JOB]})
        with open(os.path.join(self.fake, "jobs-next.json"), "w") as f:
            json.dump(self.captured_jobs, f)
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids and json.loads(ids), self.waits()),
                         (0, {FILE: {"id": ARTIFACT, "attempt": int(ATTEMPT)}}, (2, 1)), out)

    def test_jobs_list_stays_incomplete(self):
        """Leg 3's job in the captured list never succeeds (conclusion None), beside two legs that do: 7 reads and 6
        waits in all, not 6 for each leg, then today's count diagnostic for leg 3, no ids and no log read."""
        self.data()
        jobs = copy.deepcopy(self.captured_jobs)
        self.leg_job(jobs, LEG)["conclusion"] = None
        self.answer(jobs=jobs)
        rc, out, ids = self.run_step(self.legs((LEG, [FILE]), (0, ["cgif-bin.tar.zst"]), (5, ["curl-bin.tar.zst"])))
        self.assertEqual((rc, ids, self.waits(), self.log_reads()), (1, None, (7, 6), []), out)
        self.assertIn("::error::leg %d: 0 jobs 'fetch-drafts %d / fetch' of attempt 2 succeeded, not one" % (LEG, LEG), out)

    def test_the_last_read_of_the_jobs_list_is_the_first_that_begins_after_its_time(self):
        """The case above, with reads of the jobs that take longer than LIST_SECONDS: the second begins after that time,
        so it is the last, and the error is the same.  The job's limit is 5 minutes, and a read of a second attempt's
        jobs can take most of one; one read alone would miss a success that GitHub lists late."""
        self.data()
        jobs = copy.deepcopy(self.captured_jobs)
        self.leg_job(jobs, LEG)["conclusion"] = None
        self.answer(jobs=jobs)
        with open(os.path.join(self.fake, "slow-jobs"), "w") as f:
            f.write("%s 1.2\n" % shutil.which("sleep"))
        self.assertEqual(str(self.step["env"]["LIST_SECONDS"]), "60")
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])), more_env={"LIST_SECONDS": "1"})
        self.assertEqual((rc, ids, self.waits(), self.log_reads()), (1, None, (2, 1), []), out)
        self.assertIn("::error::leg %d: 0 jobs 'fetch-drafts %d / fetch' of attempt 2 succeeded, not one" % (LEG, LEG), out)

    def test_the_step_reads_a_real_leg_s_log(self):
        """GitHub's answers for run 45101738129 as captured (drafts/run-45101738129/README.md): a release-check.yml run
        of this change's fetch-drafts.yml, whose one leg logged its artifact's id with this change's step.  Its log
        holds terminal escape sequences, as every job's log does, so a step that read it without
        --allow-escape-sequences would get gh's refusal; the step takes the id the leg logged, which the run's list
        holds under that name and digest."""
        if not os.path.isdir(REAL):
            self.skipTest(NO_DATA)
        if not shutil.which("jq"):
            self.skipTest(NO_JQ)
        with open(os.path.join(REAL, "jobs.json"), encoding="utf-8") as f:
            jobs = json.load(f)
        with open(os.path.join(REAL, "artifacts.json"), encoding="utf-8") as f:
            artifacts = json.load(f)
        with open(os.path.join(REAL, "leg-%d.log" % REAL_LEG_JOB), encoding="utf-8", newline="") as f:
            log = f.read()
        self.assertIn("\x1b[", log)
        self.answer(jobs=jobs, artifacts=artifacts, logs={REAL_LEG_JOB: log})
        rc, out, ids = self.run_step(self.legs((0, [FILE])), attempt="1", run_id=REAL_RUN_ID)
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(ids), {FILE: {"id": REAL_ARTIFACT, "attempt": 1}})
        self.assertEqual(self.log_reads(), [LOG_READ % (REPOSITORY, REAL_LEG_JOB)])

    def test_an_artifact_deleted_and_uploaded_again_under_the_same_name_is_not_taken(self):
        """Code of the change can delete the leg's artifact and upload another under its name, which gets another id:
        the list holds the name, with that other id and the same digest, and not the id the leg logged."""
        self.data()
        doc = copy.deepcopy(self.captured_artifacts)
        a = [a for a in doc["artifacts"] if a["id"] == ARTIFACT][0]
        a["id"] = OTHER_ID
        self.answer(artifacts=doc)
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids), (1, None), out)
        self.assertIn("::error::%s: this run has no artifact %d named %s" % (FILE, ARTIFACT, self.name(FILE)), out)

    def test_an_artifact_whose_digest_differs_from_the_logged_one_is_not_taken(self):
        """The list's digest for the id, or the logged digest, another: either way the two differ."""
        self.data()
        doc = copy.deepcopy(self.captured_artifacts)
        [a for a in doc["artifacts"] if a["id"] == ARTIFACT][0]["digest"] = "sha256:" + OTHER_DIGEST
        for name, artifacts, log in (("the list's", doc, self.log_template),
                                     ("the logged", None, self.log(self.line(FILE, ARTIFACT, OTHER_DIGEST)))):
            with self.subTest(digest=name):
                self.answer(artifacts=artifacts, logs={LEG_JOB: log})
                rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
                self.assertEqual((rc, ids), (1, None), out)
                self.assertIn("::error::%s: this run has no artifact %d" % (FILE, ARTIFACT), out)

    def test_a_leg_log_without_the_line_fails(self):
        """The log as captured, from before the id step: no line for the file."""
        self.data()
        self.answer(logs={LEG_JOB: self.captured_log})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids), (1, None), out)
        self.assertIn("::error::%s: the log of leg %d (job %d) has 0 lines" % (FILE, LEG, LEG_JOB), out)

    def test_a_leg_log_with_two_lines_for_one_file_fails(self):
        """The same line twice, or a second line with another id: which one is the leg's is not known."""
        self.data()
        for second in (self.line(FILE, ARTIFACT, DIGEST), self.line(FILE, OTHER_ID, OTHER_DIGEST)):
            with self.subTest(second=second):
                self.answer(logs={LEG_JOB: self.log(self.line(FILE, ARTIFACT, DIGEST), second)})
                rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
                self.assertEqual((rc, ids), (1, None), out)
                self.assertIn("::error::%s: the log of leg %d (job %d) has 2 lines" % (FILE, LEG, LEG_JOB), out)

    def test_the_run_header_and_the_env_lines_are_not_read_as_a_line(self):
        """The line's text where it is not a line the leg printed: the ##[group]Run header, a script line between
        its escape sequences, an env: line, the rest of an env: value of more than one line (no time prefix), and a
        line where the text comes later.  Next to the leg's own line the step reads one line and takes its id; with
        them alone it reads none and fails."""
        self.data()
        text, stamp = self.line(FILE, ARTIFACT, DIGEST), "2026-11-22T18:32:32.9566999Z "
        planted = [stamp + "##[group]Run " + text, stamp + "\x1b[36;1m" + text + "\x1b[0m", stamp + "  STEPS: " + text,
                   text, "  " + text, stamp + "echo " + text, stamp + " " + text]
        self.answer(logs={LEG_JOB: self.log(text, raw=planted)})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(ids), {FILE: {"id": ARTIFACT, "attempt": int(ATTEMPT)}})
        self.answer(logs={LEG_JOB: self.log(raw=planted, base=self.captured_log)})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids), (1, None), out)
        self.assertIn("has 0 lines", out)

    def test_a_later_attempt_s_line_alone_is_taken_and_beside_the_leg_s_own_is_ambiguous(self):
        """A future attempt's line beside the leg's own line makes the candidate count ambiguous; alone, it gives the
        file its artifact and attempt, which check-draft-ids.sh refuses in the check jobs."""
        self.data()
        doc = copy.deepcopy(self.captured_artifacts)
        self.artifact(doc, OTHER_ID, self.name(FILE, 99), OTHER_DIGEST)
        planted = self.line(FILE, OTHER_ID, OTHER_DIGEST, attempt=99)
        self.answer(artifacts=doc, logs={LEG_JOB: self.log(planted, self.line(FILE, ARTIFACT, DIGEST))})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids), (1, None), out)
        self.assertIn("has 2 lines", out)
        self.answer(artifacts=doc, logs={LEG_JOB: self.log(planted)})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids and json.loads(ids)), (0, {FILE: {"id": OTHER_ID, "attempt": 99}}), out)
        for attempt in ("0", "01", "x"):
            with self.subTest(attempt=attempt):
                self.answer(logs={LEG_JOB: self.log(self.line(FILE, ARTIFACT, DIGEST, attempt=attempt))})
                rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
                self.assertEqual((rc, ids), (1, None), out)
                self.assertIn("gives no attempt, id and digest", out)

    def earlier_success(self, fail=None):
        """The answers where only attempt 1's jobs hold a success for the leg, whose job, line and artifact are all
        there and agree; FAIL as `answer` takes it."""
        self.data()
        jobs = copy.deepcopy(self.captured_jobs)
        self.leg_job(jobs, LEG)["run_attempt"] = 1
        artifacts = copy.deepcopy(self.captured_artifacts)
        self.artifact(artifacts, OTHER_ID, self.name(FILE, 1), OTHER_DIGEST)
        self.answer(jobs=jobs, artifacts=artifacts, fail=fail,
                    logs={LEG_JOB: self.log(self.line(FILE, OTHER_ID, OTHER_DIGEST, attempt=1))})

    def every_job_reads(self):
        return sum("/jobs?filter=all" in c for c in self.calls())

    def test_a_leg_whose_success_is_of_an_earlier_attempt_fails_the_job(self):
        """This is attempt 2, and the leg succeeded in attempt 1 alone.  A draft is taken only from the leg's job of
        this attempt, whose list the step asks for, so the job fails, naming the leg before it reads the leg's log, with
        no whole-rerun remedy.  It reads every attempt's jobs once, for that text."""
        self.earlier_success()
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids), (1, None), out)
        self.assertIn("::error::leg %d ('fetch-drafts %d / fetch') succeeded in attempt 1, and this attempt's jobs list "
                      "holds no job of it: a check takes a draft only from the leg's job of this attempt" % (LEG, LEG), out)
        self.assertNotIn("re-run all jobs", out)
        self.assertEqual(self.log_reads(), [])
        self.assertEqual(self.waits(), (7, 6))
        self.assertEqual(self.every_job_reads(), 1)

    def test_an_earlier_success_that_cannot_be_read_fails_the_job_all_the_same(self):
        """The case above, where GitHub does not give every attempt's jobs: the error says that no job of this attempt
        succeeded."""
        self.earlier_success(fail={"every-job": 1})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids, self.log_reads()), (1, None, []), out)
        self.assertIn("::error::leg %d: 0 jobs 'fetch-drafts %d / fetch' of attempt 2 succeeded, not one" % (LEG, LEG), out)

    def test_two_successes_of_the_leg_in_this_attempt_fail_the_job(self):
        """Which of the two uploaded the draft is not known.  No earlier attempt matters, so none is read."""
        self.data()
        jobs = copy.deepcopy(self.captured_jobs)
        jobs["jobs"].append(dict(self.leg_job(jobs, LEG), id=LEG_JOB + 1000))
        self.answer(jobs=jobs)
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids, self.log_reads(), self.every_job_reads()), (1, None, [], 0), out)
        self.assertIn("::error::leg %d: 2 jobs 'fetch-drafts %d / fetch' of attempt 2 succeeded, not one" % (LEG, LEG), out)

    def test_retained_leg_attempt(self):
        """This attempt's leg job logs the attempt-1 artifact, and the check job gets its bytes.  The answers are the
        captures of run 45052386162 (RUN_ID), changed."""
        self.data()
        artifacts = copy.deepcopy(self.captured_artifacts)
        [a for a in artifacts["artifacts"] if a["id"] == ARTIFACT][0]["name"] = self.name(FILE, 1)
        self.answer(artifacts=artifacts, logs={LEG_JOB: self.log(self.line(FILE, ARTIFACT, DIGEST, attempt=1))})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids and json.loads(ids)), (0, {FILE: {"id": ARTIFACT, "attempt": 1}}), out)
        c = CheckDraftsTest("run_steps"); c.setUp(); self.addCleanup(c.tearDown)

        def lay_out(stage, what):
            with open(os.path.join(stage, FILE), "w") as f:
                f.write("artifact %d\n" % what[0][0])
        (rc, out), _, downloaded, third, assets = c.run_steps([FILE], ids, attempt="2", lay_out=lay_out)
        self.assertEqual((rc, downloaded, third and third[0], assets),
                         (0, [ARTIFACT], 0, {FILE: "artifact %d\n" % ARTIFACT}), out)

    def test_foreign_run_artifact(self):
        """A line naming another run's artifact, even one this run lists, is no line of this run: 0 lines."""
        self.data()
        artifacts = copy.deepcopy(self.captured_artifacts)
        self.artifact(artifacts, OTHER_ID, self.name(FILE).replace(RUN_ID, "1"), OTHER_DIGEST)
        self.answer(artifacts=artifacts,
                    logs={LEG_JOB: self.log(self.line(FILE, OTHER_ID, OTHER_DIGEST).replace(RUN_ID, "1"))})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids), (1, None), out)
        self.assertIn("has 0 lines", out)

    def test_an_artifact_of_an_earlier_attempt_is_not_taken_when_the_leg_ran_again(self):
        """The leg succeeded in attempt 1 and in attempt 2, each with its own job, line and artifact: attempt 2's job
        is the one whose log is read, and attempt 2's id is the one taken."""
        self.data()
        jobs = copy.deepcopy(self.captured_jobs)
        earlier = copy.deepcopy(self.leg_job(jobs, LEG))
        earlier.update(id=LEG_JOB - 1000, run_attempt=1)
        jobs["jobs"].append(earlier)
        artifacts = copy.deepcopy(self.captured_artifacts)
        self.artifact(artifacts, OTHER_ID, self.name(FILE, 1), OTHER_DIGEST)
        self.answer(jobs=jobs, artifacts=artifacts,
                    logs={LEG_JOB: self.log_template,
                          LEG_JOB - 1000: self.log(self.line(FILE, OTHER_ID, OTHER_DIGEST, attempt=1))})
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(ids), {FILE: {"id": ARTIFACT, "attempt": 2}})
        self.assertEqual(self.log_reads(), [LOG_READ % (REPOSITORY, LEG_JOB)])
        self.assertEqual(self.every_job_reads(), 0)

    def test_an_expired_artifact_is_not_taken(self):
        """GitHub keeps an expired artifact in the list, with its name, id and digest, and no bytes to download."""
        self.data()
        doc = copy.deepcopy(self.captured_artifacts)
        [a for a in doc["artifacts"] if a["id"] == ARTIFACT][0]["expired"] = True
        self.answer(artifacts=doc)
        rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
        self.assertEqual((rc, ids), (1, None), out)
        self.assertIn("that has not expired", out)

    def test_it_fails_when_fetch_drafts_did_not_succeed(self):
        """A leg that failed or was cancelled, or no result: the job fails, naming fetch-drafts, and reads nothing."""
        self.data()
        for result in ("failure", "cancelled", "skipped", ""):
            with self.subTest(result=result):
                self.answer()
                rc, out, ids = self.run_step(self.legs((LEG, [FILE])), fetch=result)
                self.assertEqual((rc, ids), (1, None), out)
                self.assertIn("::error::fetch-drafts did not succeed (%s)" % result, out)
                self.assertEqual(self.calls(), [])

    def test_a_log_read_that_fails_once_is_read_again(self):
        """GitHub can answer 404 for a job's log for a short time after the job ends: a read that fails once or twice
        is read again 10 s later, and the job passes."""
        self.data()
        for fails in (1, 2):
            with self.subTest(fails=fails):
                self.answer(fail={"log-%d" % LEG_JOB: fails})
                rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
                self.assertEqual(rc, 0, out)
                self.assertEqual(json.loads(ids), {FILE: {"id": ARTIFACT, "attempt": int(ATTEMPT)}})
                read = LOG_READ % (REPOSITORY, LEG_JOB)
                self.assertEqual([c for c in self.calls() if c == read or c.startswith("sleep")],
                                 [read, "sleep 10"] * fails + [read])

    def test_a_failed_read_fails_the_job(self):
        """The jobs list or the artifacts list that cannot be read once, or a leg's log three times in a row: the job
        fails, and writes no ids."""
        self.data()
        read = LOG_READ % (REPOSITORY, LEG_JOB)
        for what, n, said, reads in (("jobs", 1, "the jobs of run %s could not be read" % RUN_ID, []),
                                     ("artifacts", 1, "the artifacts of run %s could not be read" % RUN_ID, [read]),
                                     ("log-%d" % LEG_JOB, 3, "the log of leg %d (job %d) could not be read in 3 tries"
                                      % (LEG, LEG_JOB), [read, "sleep 10", read, "sleep 10", read])):
            with self.subTest(what=what):
                self.answer(fail={what: n})
                rc, out, ids = self.run_step(self.legs((LEG, [FILE])))
                self.assertEqual((rc, ids), (1, None), out)
                self.assertIn("::error::" + said, out)
                self.assertEqual([c for c in self.calls() if c == read or c.startswith("sleep")], reads)

    def test_each_entry_names_this_attempt(self):
        """Each entry's attempt is the attempt its leg's line names, as a number: 2 for the captured run, and 3 for the
        same run made attempt 3's (its legs' jobs, their lines and the artifacts' names)."""
        self.data()
        legs = self.legs((LEG, [FILE]), (0, ["cgif-bin.tar.zst"]))
        cgif = (MORE_LEGS[0][1], "cgif-bin.tar.zst", MORE_LEGS[0][2][0][1])
        for attempt in ("2", "3"):
            with self.subTest(attempt=attempt):
                jobs = copy.deepcopy(self.captured_jobs)
                for j in jobs["jobs"]:
                    if j["name"].startswith("fetch-drafts "):
                        j["run_attempt"] = int(attempt)
                artifacts = copy.deepcopy(self.captured_artifacts)
                for a in artifacts["artifacts"]:
                    a["name"] = re.sub(r"-2$", "-" + attempt, a["name"])
                self.answer(jobs=jobs, artifacts=artifacts, logs={
                    LEG_JOB: self.log(self.line(FILE, ARTIFACT, DIGEST, attempt)),
                    cgif[0]: self.log(self.line(cgif[1], cgif[2], self.digest(cgif[2]), attempt))})
                rc, out, ids = self.run_step(legs, attempt=attempt)
                self.assertEqual(rc, 0, out)
                self.assertEqual(json.loads(ids), {FILE: {"id": ARTIFACT, "attempt": int(attempt)},
                                                   cgif[1]: {"id": cgif[2], "attempt": int(attempt)}})

    def test_many_legs_logs_are_read_more_than_one_at_a_time_and_each_id_is_taken(self):
        """plan-drafts makes up to 256 legs, and the job has 5 minutes: the logs of 40 legs, each read taking a while,
        are read more than one at a time and never more than the step's READS_AT_ONCE at once; each log is read once,
        and each leg's id is taken."""
        self.data()
        legs, want, jobs = self.many_legs(40)
        rc, out, ids = self.run_step(legs)
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(ids), want, out)
        self.assertEqual(sorted(self.log_reads()), sorted(LOG_READ % (REPOSITORY, job) for job in jobs))
        seen = self.in_flight()
        self.assertEqual(len(seen), 40, seen)
        self.assertGreater(max(seen), 1, "the log reads in flight as each started: %s" % seen)
        self.assertLessEqual(max(seen), int(self.step["env"]["READS_AT_ONCE"]), seen)

    def test_the_step_s_env_bounds_the_log_reads_in_flight(self):
        """The bound is the step's env READS_AT_ONCE, 16: set to 1, the logs of 6 legs are read one at a time; set to
        3, those of 12 legs are read more than one at a time and never more than 3 at once."""
        self.assertEqual(str((self.step.get("env") or {}).get("READS_AT_ONCE")), "16")
        self.data()
        for bound, n in ((1, 6), (3, 12)):
            with self.subTest(bound=bound):
                legs, want, _ = self.many_legs(n)
                rc, out, ids = self.run_step(legs, more_env={"READS_AT_ONCE": str(bound)})
                self.assertEqual(rc, 0, out)
                self.assertEqual(json.loads(ids), want, out)
                seen = self.in_flight()
                self.assertEqual(len(seen), n, seen)
                self.assertLessEqual(max(seen), bound, seen)
                if bound > 1:
                    self.assertGreater(max(seen), 1, seen)


class FetchDraftsLogTest(unittest.TestCase):
    """fetch-drafts.yml's step that prints each uploaded file's artifact name, id and digest, run as GitHub runs it with
    a STEPS of the leg's steps context."""

    def setUp(self):
        self.steps = (load(self, "fetch-drafts.yml").get("jobs") or {}).get("fetch", {}).get("steps") or []
        self.step = step_of(self, self.steps, ID_LINES_STEP)
        if not shutil.which("jq"):
            self.skipTest(NO_JQ)
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-fetch-drafts-log-")
        self.dir = self._tmp.name

    def tearDown(self):
        self._tmp.cleanup()

    @staticmethod
    def context(uploads):
        """The steps context of a leg whose fetch step named UPLOADS' files at places 0, 1, ..., each (file, its upload
        step's outputs or None for a skipped step), and whose upload steps up to upload5 ran only for those."""
        steps = {"fetch": {"outputs": {}, "outcome": "success", "conclusion": "success"}}
        for k in range(6):
            steps["upload%d" % k] = {"outputs": {}, "outcome": "skipped", "conclusion": "skipped"}
        for k, (file, got) in enumerate(uploads):
            if file is not None:
                steps["fetch"]["outputs"].update({"file%d" % k: file, "name%d" % k: "drafts-7-%s-1" % file})
            if got is not None:
                steps["upload%d" % k] = {"outputs": got, "outcome": "success", "conclusion": "success"}
        return steps

    @staticmethod
    def uploaded(artifact, digest):
        return {"artifact-id": str(artifact), "artifact-digest": digest,
                "artifact-url": "https://github.com/acme/proofs/actions/runs/7/artifacts/%d" % artifact}

    def run_step(self, steps):
        env = expand(self, self.step.get("env"), {"toJSON(steps)": json.dumps(steps, indent=2)})
        temp = tempfile.mkdtemp(dir=self.dir)
        return run_bash(self.step["run"], child_environment(NO_HOME, RUNNER_TEMP=temp, **env), temp)

    def test_it_prints_one_line_per_uploaded_file(self):
        steps = self.context([("a-bin.tar.zst", self.uploaded(11, "a1" * 32)),
                              ("b-src.tar.zst", self.uploaded(12, "b2" * 32)),
                              (recipe_file(3), self.uploaded(13, "c3" * 32))])
        rc, out = self.run_step(steps)
        self.assertEqual(rc, 0, out)
        self.assertEqual(out.splitlines(), [
            "fetch-drafts artifact name=drafts-7-a-bin.tar.zst-1 id=11 digest=" + "a1" * 32,
            "fetch-drafts artifact name=drafts-7-b-src.tar.zst-1 id=12 digest=" + "b2" * 32,
            "fetch-drafts artifact name=drafts-7-%s-1 id=13 digest=%s" % (recipe_file(3), "c3" * 32)])

    def test_it_fails_when_a_name_has_no_id(self):
        """A name whose upload step gave no id, or no digest, and an id with no name: the leg fails, naming it."""
        good = ("a-bin.tar.zst", self.uploaded(11, "a1" * 32))
        for case, uploads, said in (
                ("no id", [good, ("b-bin.tar.zst", None)], "drafts-7-b-bin.tar.zst-1 has no artifact id from upload1"),
                ("no digest", [good, ("b-bin.tar.zst", dict(self.uploaded(12, "b2" * 32), **{"artifact-digest": ""}))],
                 "drafts-7-b-bin.tar.zst-1 has no artifact digest from upload1"),
                ("an id with no name", [good, (None, self.uploaded(12, "b2" * 32))],
                 "upload1 uploaded artifact '12', and the fetch step named no file for it")):
            with self.subTest(case=case):
                rc, out = self.run_step(self.context(uploads))
                self.assertEqual(rc, 1, out)
                self.assertIn("::error::" + said, out)

    def test_its_script_holds_no_expression(self):
        """GitHub prints a step's script in the log with its expressions filled in, which would put a line in the log
        a second time: the values come from the env alone."""
        self.assertNotIn("${{", self.step["run"])
        self.assertEqual(self.step.get("env"), {"STEPS": "${{ toJSON(steps) }}"})

    def test_it_runs_after_every_upload_step(self):
        """Its STEPS holds what each upload step gave only if it comes after them all: the six upload steps, upload0
        to upload5, are before it."""
        uploads = [i for i, s in enumerate(self.steps) if str(s.get("uses", "")).startswith("actions/upload-artifact@")]
        self.assertEqual(sorted(self.steps[i].get("id") for i in uploads), ["upload%d" % k for k in range(6)])
        self.assertGreater(self.steps.index(self.step), max(uploads))


class CheckDraftsTest(unittest.TestCase):
    """pr.yml's check job's three steps that put the group's draft binaries into ASSETS, run as GitHub runs them with a
    stand-in download: the ids of the first step's output laid out as download-artifact v8.0.2 lays them out, one id's
    file in the folder itself and two or more each in a folder of its artifact's name."""

    def setUp(self):
        self.doc = load(self, "pr.yml")
        self.check = (self.doc.get("jobs") or {}).get("check") or {}
        steps = self.check.get("steps") or []
        self.files_step = step_of(self, steps, DRAFT_FILES)
        downloads = [i for i, s in enumerate(steps) if str(s.get("uses", "")).startswith("actions/download-artifact@")]
        self.assertEqual(len(downloads), 1, "download steps of pr.yml's check job")
        self.at = downloads[0]
        self.download = steps[self.at]
        self.move = steps[self.at + 1] if self.at + 1 < len(steps) else {}
        self.assertLess(steps.index(self.files_step), self.at)
        self.assertIn("run", self.move, "the step after the download step runs no script")
        if not shutil.which("jq"):
            self.skipTest(NO_JQ)
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-check-drafts-")
        self.dir = self._tmp.name
        self.runs = 0

    def tearDown(self):
        self._tmp.cleanup()

    @staticmethod
    def ids(files, attempt=1, first=500):
        """draft_ids' output for FILES: each its id (FIRST, FIRST + 1, ...) of run attempt ATTEMPT."""
        return {f: {"id": first + k, "attempt": attempt} for k, f in enumerate(files)}

    def run_steps(self, drafts, ids, attempt="1", lay_out=None):
        """The three steps of a group whose plan entry names DRAFTS, with draft_ids' output IDS (a dict, or its text),
        in run attempt ATTEMPT: (the first step's exit status and output, the ids it gave, the download's ids, the
        third step's exit status and output or None, {file: bytes} of ASSETS).  The stand-in download lays out each id
        of the first step's output as v8.0.2 does, the artifact named for its file of IDS and holding that file, or
        LAY_OUT(folder, [(id, name, file)]) does instead."""
        self.runs += 1
        temp = os.path.join(self.dir, "runner-temp-%d" % self.runs)
        os.mkdir(temp)
        ids_text = ids if isinstance(ids, str) else json.dumps(ids)
        values = {"toJSON(matrix.job.drafts)": json.dumps(drafts), "needs.draft_ids.outputs.ids": ids_text,
                  "toJSON(matrix.route.drafts)": json.dumps(drafts),
                  "runner.temp": temp}

        def run(step, output, **more):
            open(output, "w").close()
            env = expand(self, step.get("env"), dict(values, **more))
            return run_bash(step["run"], child_environment(NO_HOME, RUNNER_TEMP=temp, GITHUB_OUTPUT=output,
                                                           GITHUB_RUN_ATTEMPT=attempt, **env), temp)

        rc1, out1 = run(self.files_step, os.path.join(temp, "output-1"))
        given = outputs(os.path.join(temp, "output-1")).get("ids")
        if rc1 != 0:
            return (rc1, out1), given, None, None, {}
        downloaded = [int(i) for i in given.split(",")]
        by_id = {v["id"]: f for f, v in (json.loads(ids_text) or {}).items()}
        what = [(i, "drafts-7-%s-%s" % (by_id[i], attempt), by_id[i]) for i in downloaded]
        stage = gh_value(self.download["with"]["path"], {"runner": {"temp": temp}})
        os.makedirs(stage)
        if lay_out:
            lay_out(stage, what)
        else:
            for i, name, file in what:
                folder = stage if len(what) == 1 else os.path.join(stage, name)
                os.makedirs(folder, exist_ok=True)
                with open(os.path.join(folder, file), "w") as f:
                    f.write("the bytes of %s\n" % file)
        third = run(self.move, os.path.join(temp, "output-3"), **{"steps.%s.outputs.ids" % DRAFT_FILES: given})
        assets, found = os.path.join(temp, "assets"), {}
        for name in sorted(os.listdir(assets)) if os.path.isdir(assets) else ():
            with open(os.path.join(assets, name)) as f:
                found[name] = f.read()
        return (rc1, out1), given, downloaded, third, found

    def test_it_downloads_only_the_ids_of_this_group_s_drafts(self):
        """draft_ids gives every leg's files; the group's plan entry names two of them, and only their ids, in the
        entry's order, are downloaded and put into ASSETS."""
        every = ["a-bin.tar.zst", "b-bin.tar.zst", "c-bin.tar.zst", "d-bin.tar.zst"]
        (rc, out), given, downloaded, third, assets = self.run_steps(["d-bin.tar.zst", "b-bin.tar.zst"],
                                                                     self.ids(every))
        self.assertEqual(rc, 0, out)
        self.assertEqual((given, downloaded), ("503,501", [503, 501]))
        self.assertEqual(third[0], 0, third[1])
        self.assertEqual(assets, {"b-bin.tar.zst": "the bytes of b-bin.tar.zst\n",
                                  "d-bin.tar.zst": "the bytes of d-bin.tar.zst\n"})

    def test_a_draft_with_no_id_fails(self):
        """A file of the group that draft_ids gave no id, or no output from draft_ids at all: the first step fails,
        naming it, and nothing is downloaded."""
        for case, ids, said in (("no entry", self.ids(["a-bin.tar.zst"]),
                                 "b-bin.tar.zst, a draft this group needs, has no artifact id from draft_ids"),
                                ("no output", "",
                                 "a-bin.tar.zst, a draft this group needs, has no artifact id from draft_ids")):
            with self.subTest(case=case):
                (rc, out), given, downloaded, _, assets = self.run_steps(["a-bin.tar.zst", "b-bin.tar.zst"], ids)
                self.assertEqual((rc, given, downloaded, assets), (1, None, None, {}), out)
                self.assertIn("::error::" + said, out)

    def test_only_attempts_from_one_to_this_one_give_an_id(self):
        """Both check jobs accept retained or current attempts, a retained one with a notice, and refuse any other.
        check_route is internal (a marked block of pr.yml that the release strips), so the test covers each of the two
        that the tree's pr.yml holds."""
        for name in [n for n in ("check", "check_route") if n in self.doc["jobs"]]:
            self.files_step = step_of(self, self.doc["jobs"][name]["steps"], DRAFT_FILES)
            for attempt in (1, 2, 3, 0, "x", None, 1.5):
                with self.subTest(job=name, attempt=attempt):
                    (rc, out), given, _, _, _ = self.run_steps([FILE], self.ids([FILE], attempt=attempt), attempt="2")
                    self.assertEqual((rc, given), (0, "500") if attempt in (1, 2) else (1, None), out)
                    if attempt == 3:
                        self.assertIn("::error::%s's artifact id is of run attempt '3', not one from 1 to this one (2)"
                                      % FILE, out)
                    if attempt in (1, 2):
                        notice = "::notice::%s's artifact is of run attempt 1: fetch-drafts keeps it 1 day" % FILE
                        self.assertEqual((notice in out, out.count("::notice::")), (attempt == 1, attempt == 1), out)

    def test_one_id_and_many_ids_both_put_each_file_into_assets(self):
        """v8.0.2 extracts one id into the folder itself and two or more each into a folder of its artifact's name:
        either way each file is put into ASSETS, and the step names the id it came from."""
        for files in (["a-bin.tar.zst"], ["a-bin.tar.zst", "b-src.tar.zst", recipe_file(2)]):
            with self.subTest(files=len(files)):
                (rc, out), given, downloaded, third, assets = self.run_steps(files, self.ids(files, attempt=1))
                self.assertEqual(rc, 0, out)
                self.assertEqual(third[0], 0, third[1])
                self.assertEqual(assets, {f: "the bytes of %s\n" % f for f in files})
                for k, f in enumerate(files):
                    self.assertIn("by artifact id %d: %s" % (500 + k, f), third[1])

    def test_a_link_or_a_second_file_of_the_name_fails(self):
        """The one entry of the file's name must be a regular file: a link to a file elsewhere (in place of the file,
        or as the artifact's folder), and a second file of the name in another folder, each fail the step, and no file
        is put into ASSETS."""
        elsewhere = os.path.join(self.dir, "elsewhere")
        os.makedirs(elsewhere, exist_ok=True)
        with open(os.path.join(elsewhere, "a-bin.tar.zst"), "w") as f:
            f.write("another file\n")

        def a_link(stage, what):
            os.symlink(os.path.join(elsewhere, "a-bin.tar.zst"), os.path.join(stage, "a-bin.tar.zst"))

        def a_linked_folder(stage, what):
            os.symlink(elsewhere, os.path.join(stage, what[0][1]))

        def a_second_file(stage, what):
            for folder in (os.path.join(stage, what[0][1]), os.path.join(stage, "planted")):
                os.makedirs(folder)
                with open(os.path.join(folder, "a-bin.tar.zst"), "w") as f:
                    f.write("a copy\n")

        for lay_out in (a_link, a_linked_folder, a_second_file):
            with self.subTest(lay_out=lay_out.__name__):
                (rc, out), _given, _downloaded, third, assets = self.run_steps(
                    ["a-bin.tar.zst"], self.ids(["a-bin.tar.zst"]), lay_out=lay_out)
                self.assertEqual(rc, 0, out)
                self.assertEqual(third[0], 1, third[1])
                self.assertIn("::error::a-bin.tar.zst: the artifact of id 500 gives", third[1])
                self.assertEqual(assets, {})

    def test_required_fails_naming_draft_ids_when_it_failed(self):
        """required needs draft_ids, and its step for it, before the step that collects every job's result, runs when
        draft_ids failed or was cancelled once fetch-drafts had succeeded, and fails naming it.  When fetch-drafts did
        not succeed, draft_ids fails too, and the step does not run: the collecting step names fetch-drafts."""
        required = (self.doc.get("jobs") or {}).get("required") or {}
        self.assertIn(DRAFT_IDS, required.get("needs") or [])
        steps = required.get("steps") or []
        s = step_of(self, steps, REQUIRED_STEP)
        self.assertLess(steps.index(s), steps.index(step_of(self, steps, COLLECT_STEP)))
        for fetch in ("success", "failure", "cancelled", "skipped"):
            for result in ("failure", "cancelled", "success", "skipped"):
                runs = fetch == "success" and result in ("failure", "cancelled")
                with self.subTest(fetch_drafts=fetch, draft_ids=result):
                    scope = {"needs": {"fetch-drafts": {"result": fetch}, DRAFT_IDS: {"result": result}}}
                    self.assertEqual(gh_value("${{ %s }}" % s["if"], scope), runs)
                    if runs:
                        env = expand(self, s.get("env"), {"needs.draft_ids.result": result})
                        rc, out = run_bash(s["run"], child_environment(NO_HOME, **env), self.dir)
                        self.assertEqual(rc, 1, out)
                        self.assertIn("::error::draft_ids did not pass (%s)" % result, out)


class PlaceDraftsCallersTest(unittest.TestCase):
    """The place-drafts action stays as it is for the callers other than pr.yml's check job."""

    def test_release_check_and_publish_gate_still_call_place_drafts_by_name(self):
        """release-check.yml's check job and publish-gate.yml's five steps keep their place-drafts calls (each with
        the group's drafts and ASSETS), and the action is byte for byte the one PLACE_DRAFTS_ON_MAIN names.
        publish-gate.yml is internal: where it is not there (a release's tree), it is not read."""
        def calls(doc, job=None):
            return [s for name, j in (doc.get("jobs") or {}).items() if job in (None, name)
                    for s in j.get("steps") or [] if re.search(r"(?:^|/)\.github/actions/place-drafts$",
                                                                str(s.get("uses", "")).strip())]
        found = calls(load(self, "release-check.yml"), "check")
        self.assertEqual(len(found), 1, "place-drafts calls of release-check.yml's check job")
        self.assertEqual(sorted(found[0].get("with") or {}), ["assets", "drafts"])
        if os.path.isfile(PUBLISH_GATE):
            found = calls(load(self, "publish-gate.yml"))
            self.assertEqual(len(found), 5, "place-drafts calls of publish-gate.yml")
            self.assertEqual([sorted(s.get("with") or {}) for s in found], [["assets", "drafts"]] * 5)
        with open(PLACE_DRAFTS, "rb") as f:
            self.assertEqual(hashlib.sha256(f.read()).hexdigest(), PLACE_DRAFTS_ON_MAIN)


if __name__ == "__main__":
    unittest.main()
