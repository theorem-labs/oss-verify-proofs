"""The review workflow's own jobs, run from .github/workflows/review.lock.yml as gh-aw v1.4.8 compiled them, and
.github/workflows/issue-reply.yml (OSSV-612's spec, R26 to R28 and R30; its checks g2 and g3, and R27's guard), and
.github/workflows/review-start.yml, which lets the review of a fork's pull request start (ReviewStartTest and
StartedReviewTest).

The job runner (run_jobs) reads the jobs of a workflow with a YAML reader and takes them in the order of their needs.
For each job it evaluates the job's `if` with the result and outputs of each job it needs, as GitHub does (an `if`
that names no status function is success() && (if)), then the `if` of each step, with the outputs of the steps before
it. It runs the `run:` body of each step whose `if` is true under bash, as GitHub runs it (`bash -e`, or `bash
--noprofile --norc -eo pipefail` for `shell: bash`), with its env filled in, GitHub's variables, files of its own for
GITHUB_OUTPUT, GITHUB_STEP_SUMMARY and GITHUB_ENV, and the stand-in gh (STAND_IN_GH) first on PATH. The stand-in
answers each read from the case's fixtures, keeps the labels of each item and the check runs of each commit that the
case gives it, as GitHub would change them, and records each call: its method, endpoint, --input and GH_TOKEN. The runs
of an order case share one state of the stand-in (World), so each run sees the check runs that the others wrote.
A job of gh-aw's own (activation, agent, detection, safe_outputs, conclusion) is a stand-in: its `if` is evaluated so,
and when it holds the job ends with the result and outputs that the case gives it. Where safe_outputs ends so after
detection accepted the agent's output, the runner applies the add_labels and remove_labels items of the output that
gh-aw validated, as gh-aw's safe_outputs job does. pre_activation is either given, with the outputs of its resolve
step that the case names, or run, with the stand-ins of its two gh-aw actions (the setup, which does nothing here, and
the per-author rate limit, which the case's author has not reached).
The stand-ins of the other actions: download-artifact puts the agent's raw tool calls (safeoutputs.jsonl) and the
output that gh-aw validated (agent_output.json) where gh-aw's download of the agent's output puts them;
create-github-app-token gives APP_TOKEN; upload-artifact keeps the artifact's name and its files. A step of any other
action fails its case, so that a new step cannot pass unseen.

Each case of check g2 is a test, named as g2 names it: the recording cases (a) to (f), (c2) to (c5) and (a3), the
compare cases m1 to m3 (m1, a head that moves away and back while verdict reads the files, so that the pull request's
list of files is another commit's; m2, a comparison that lists fewer files than the pull request changes; m3, a
comparison that lists 300 files, as many as GitHub's comparison lists at most), the order cases o1 to o13 of the newest
review run of a head and the answer t1 (NewestRunTest), the withdrawals w1 to w5 with the run of the head that approves
it again after each, the labels l1 to l4, the export cases x1 to x3 and the reply cases p1 to p4 of the resolve step,
the output cases r1 to r4, and the drafts (h) to (h3). The author cases wa1 and wa2 are
WriterTest.test_e3_a_writer_s_pull_request_gets_no_write and WriterTest.test_e4_a_writer_s_issue_gets_no_draft.
Cases stand beside g2's: (b3), a
verdict that is none of pass, blocking and person, whose text no line of the log holds; (d2), a pull request whose
head moves, that closes or whose changed files change while verdict reads the files; (d5), a base that is no commit;
(d6), a pull request into another branch than main, at verdict's first read of it or at its second; and r5, a second
verdict that gh-aw refused.
IssueReplyTest is check g3, and GuardTest is R27's guard: no job of the three workflows runs on this repository, on any
event, cancelled or not. SafeOutputsTest is read (7) of check g1: no handler of gh-aw's safe_outputs job opens an
issue. McpServerImageTest reads the image by which gh-aw's gateway starts the GitHub MCP server. The tests skip where
the workflows are not beside tools/oft (the runner image's copy of tools/oft has none)."""
import functools
import hashlib
import itertools
import json
import os
import re
import shlex
import shutil
import subprocess
import tempfile
import threading
import time
import unittest

from oft import yamlio
from oft.tests import helpers
# helpers.py's INTERNAL under a name of its own. Lint reads the module's name, a dot and INTERNAL as a private host
# name, by its suffix `internal`.
from oft.tests.helpers import INTERNAL as INTERNAL_REPOSITORY

REVIEW_LOCK = os.path.join(helpers.WORKFLOWS, "review.lock.yml")
ISSUE_REPLY = os.path.join(helpers.WORKFLOWS, "issue-reply.yml")
REVIEW_START = os.path.join(helpers.WORKFLOWS, "review-start.yml")
PUBLIC = helpers.PUBLIC
# The repository where the jobs run, theorem-labs/oss-verify-proofs, and this one, which holds the same files and where
# no job runs (R27), by their ids, which the guard reads.
PUBLIC_ID = 1430054678
THIS_ID = 1425069221
GUARD = f"github.repository_id == {PUBLIC_ID}"
# The stand-ins of the workflow's own token (github.token), of the OSS Verify App's key in the environment post, and of
# the App's token that create-github-app-token gives for it.
WORKFLOW_TOKEN = "workflow-token-not-a-secret"
APP_KEY = "app-key-not-a-secret"
APP_TOKEN = "app-token-not-a-secret"
# The App whose check runs repo-pairs/import-approved the import reads, and GitHub Actions' App, whose token is the
# workflow's own: the stand-in gives a check run the App of the token that wrote it, and lets only that App change it.
OSS_VERIFY_APP = 5447700
ACTIONS_APP = 15368
APPROVAL = "repo-pairs/import-approved"
# The plain jobs of the frontmatter's jobs:, which the runner runs, beside pre_activation; each other job of the lock
# file is gh-aw's own, and a stand-in.
PLAIN_JOBS = ("withdraw", "verdict", "draft")
# The actions that the runner stands in for, by the part of a step's uses: before its @.
SETUP_ACTION = "github/gh-aw-actions/setup"
SCRIPT_ACTION = "actions/github-script"
APP_TOKEN_ACTION = "actions/create-github-app-token"
UPLOAD_ACTION = "actions/upload-artifact"
DOWNLOAD_ACTION = "actions/download-artifact"
# gh-aw's download of the agent's output, the one download that the runner stands in for, and the files that it puts in
# place: the agent's raw tool calls and the output that gh-aw validated.
AGENT_OUTPUT_PATTERN = "{agent,agent-output-fallback}"
RAW_OUTPUT, VALIDATED_OUTPUT = "safeoutputs.jsonl", "agent_output.json"
# The variables that GitHub sets for each step, and the context each comes from.
RUNNER_VARIABLES = (("GITHUB_REPOSITORY", "github.repository"), ("GITHUB_REPOSITORY_ID", "github.repository_id"),
                    ("GITHUB_EVENT_NAME", "github.event_name"), ("GITHUB_REF", "github.ref"),
                    ("GITHUB_REF_NAME", "github.ref_name"), ("GITHUB_SHA", "github.sha"),
                    ("GITHUB_RUN_ID", "github.run_id"), ("GITHUB_RUN_ATTEMPT", "github.run_attempt"),
                    ("GITHUB_ACTOR", "github.actor"), ("GITHUB_SERVER_URL", "github.server_url"))
# An `if` that names none of these functions is GitHub's success() && (if).
STATUS_FUNCTION = re.compile(r"\b(?:success|failure|cancelled|always)\s*\(")
# The functions by which R27's rule lets a job run after a job it needs was skipped.
AFTER_SKIP_FUNCTION = re.compile(r"\b(?:always|failure|cancelled)\s*\(")
EXPRESSION = re.compile(r"\$\{\{(.*?)\}\}", re.S)

# The stand-in gh: `gh api <endpoint> [--method M] [--input FILE|-] [--jq FILTER] [--paginate] [--silent]`. It records
# each call as one JSON line in $STAND_IN_GH_CALLS (the method that gh sends, the endpoint, the --input text, GH_TOKEN)
# and answers from $STAND_IN_GH_API/<sha256 of the endpoint>.json, through jq as gh applies --jq, or from the list in
# <sha256 of the endpoint>.turns.json there: the n-th call gets its n-th answer, and each call after the last gets the
# last; or, from <sha256 of the endpoint>.fails there, it fails as gh fails: that text on standard error and exit 1. It
# keeps the labels of each item that the case gives ($STAND_IN_GH_STATE/labels-<n>.json): a GET answers them,
# a POST of {"labels": [...]} adds them, a DELETE takes one off, and a DELETE of a label that the item does not carry
# fails as gh does then (exit 1, `gh: Label does not exist (HTTP 404)`). It keeps the check runs of the case
# ($STAND_IN_GH_STATE/check-runs.json): a read of a commit's check runs (filter=all, by check_name when the query names
# one) answers them, a POST adds one with the next id and the App of its token, and a PATCH changes one, when the token
# is of the App that wrote it (else gh's 403). A read that the case gives no answer for fails, and so does any other
# flag or subcommand, so that a new call cannot pass unseen. Where $STAND_IN_GH_STATE/pause-<job> is there, the first
# read of a commit's check runs by that job ($GITHUB_JOB) takes its answer, writes `paused` there and holds the answer
# until `resume` is there: overlap runs another run's job between that read and the job's next call.
STAND_IN_GH = r"""#!/usr/bin/env bash
set -euo pipefail
[ "${1:-}" = api ] || { echo "stand-in gh: unsupported subcommand: $*" >&2; exit 9; }
shift
method= endpoint= filter= has_input= input= silent=
while [ $# -gt 0 ]; do
  case $1 in
    -X|--method) method=$2; shift 2 ;;
    --input) has_input=1; input=$2; shift 2 ;;
    -q|--jq) filter=$2; shift 2 ;;
    --paginate) shift ;;
    --silent) silent=1; shift ;;
    -*) echo "stand-in gh: unsupported flag: $1" >&2; exit 9 ;;
    *)
      [ -z "$endpoint" ] || { echo "stand-in gh: a second endpoint: $1" >&2; exit 9; }
      endpoint=$1; shift ;;
  esac
done
[ -n "$endpoint" ] || { echo "stand-in gh: no endpoint" >&2; exit 9; }
body=$(mktemp)
if [ -n "$has_input" ]; then
  if [ "$input" = - ]; then cat > "$body"; else cat -- "$input" > "$body"; fi
fi
how=${method^^}
if [ -z "$how" ]; then
  how=GET
  if [ -n "$has_input" ]; then how=POST; fi
fi
jq -cn --arg method "$how" --arg endpoint "$endpoint" --arg has_input "$has_input" --rawfile input "$body" \
  --arg has_token "${GH_TOKEN+1}" --arg token "${GH_TOKEN-}" \
  '{method: $method, endpoint: $endpoint, input: (if $has_input == "" then null else $input end),
    token: (if $has_token == "" then null else $token end)}' >> "$STAND_IN_GH_CALLS"
key=$(printf '%s' "$endpoint" | sha256sum)
key=${key%% *}
if [ -e "$STAND_IN_GH_API/$key.fails" ]; then cat -- "$STAND_IN_GH_API/$key.fails" >&2; exit 1; fi
path=${endpoint%%\?*}
query=
if [ "$path" != "$endpoint" ]; then query=${endpoint#*\?}; fi
app=__ACTIONS_APP__
if [ "${GH_TOKEN-}" = "$STAND_IN_GH_APP_TOKEN" ]; then app=__OSS_VERIFY_APP__; fi
checks=$STAND_IN_GH_STATE/check-runs.json
answer=$(mktemp)
if [[ $path =~ ^repos/[^/]+/[^/]+/issues/([0-9]+)/labels(/([^/]+))?$ ]]; then
  labels=$STAND_IN_GH_STATE/labels-${BASH_REMATCH[1]}.json
  name=${BASH_REMATCH[3]}
  [ -e "$labels" ] || { echo "stand-in gh: the case gives no labels of item ${BASH_REMATCH[1]}" >&2; exit 9; }
  case $how:$name in
    GET:) ;;
    POST:)
      jq -e '.labels | type == "array" and all(type == "string")' "$body" > /dev/null \
        || { echo "stand-in gh: POST $endpoint takes {\"labels\": [names]}" >&2; exit 9; }
      jq --slurpfile request "$body" \
        'reduce $request[0].labels[] as $n (.; if any(.[]; . == $n) then . else . + [$n] end)' "$labels" > "$labels.new"
      mv "$labels.new" "$labels" ;;
    DELETE:?*)
      if ! jq -e --arg n "$name" 'any(.[]; . == $n)' "$labels" > /dev/null; then
        echo "gh: Label does not exist (HTTP 404)" >&2
        exit 1
      fi
      jq --arg n "$name" 'map(select(. != $n))' "$labels" > "$labels.new"
      mv "$labels.new" "$labels" ;;
    *) echo "stand-in gh: unsupported label call: $how $endpoint" >&2; exit 9 ;;
  esac
  jq 'map({name: .})' "$labels" > "$answer"
elif [[ $path =~ ^repos/[^/]+/[^/]+/commits/([0-9a-f]{40})/check-runs$ ]] && [ "$how" = GET ]; then
  sha=${BASH_REMATCH[1]}
  [[ "&$query&" == *"&filter=all&"* ]] || { echo "stand-in gh: only filter=all is served: $endpoint" >&2; exit 9; }
  name=
  if [[ "&$query&" =~ \&check_name=([^\&]*)\& ]]; then name=${BASH_REMATCH[1]}; fi
  jq --arg sha "$sha" --arg name "$name" \
    '[.[] | select(.head_sha == $sha and ($name == "" or .name == $name))] | {total_count: length, check_runs: .}' \
    "$checks" > "$answer"
  if [ -e "$STAND_IN_GH_STATE/pause-${GITHUB_JOB-}" ]; then
    rm -- "$STAND_IN_GH_STATE/pause-$GITHUB_JOB"
    : > "$STAND_IN_GH_STATE/paused"
    for _ in $(seq 1200); do [ ! -e "$STAND_IN_GH_STATE/resume" ] || break; sleep 0.05; done
    rm -- "$STAND_IN_GH_STATE/resume" || { echo "stand-in gh: no resume within 60 s of the pause" >&2; exit 9; }
  fi
elif [[ $path =~ ^repos/[^/]+/[^/]+/check-runs/([0-9]+)$ ]] && [ "$how" = PATCH ]; then
  id=${BASH_REMATCH[1]}
  owner=$(jq --argjson id "$id" '[.[] | select(.id == $id) | .app.id] | if length == 0 then "none" else .[0] end' \
    "$checks")
  if [ "$owner" = '"none"' ]; then echo "gh: Not Found (HTTP 404)" >&2; exit 1; fi
  if [ "$owner" != "$app" ]; then echo "gh: Resource not accessible by integration (HTTP 403)" >&2; exit 1; fi
  jq --argjson id "$id" --slurpfile change "$body" 'map(if .id == $id then . + $change[0] else . end)' "$checks" \
    > "$checks.new"
  mv "$checks.new" "$checks"
  jq --argjson id "$id" '.[] | select(.id == $id)' "$checks" > "$answer"
elif [[ $path =~ ^repos/[^/]+/[^/]+/check-runs$ ]] && [ "$how" = POST ]; then
  jq --slurpfile run "$body" --argjson app "$app" \
    '. + [$run[0] + {id: (([.[].id] + [0] | max) + 1), app: {id: $app}}]' "$checks" > "$checks.new"
  mv "$checks.new" "$checks"
  jq '.[-1]' "$checks" > "$answer"
elif [ -e "$STAND_IN_GH_API/$key.turns.json" ]; then
  turn=$STAND_IN_GH_STATE/turn-$key
  n=0
  if [ -e "$turn" ]; then n=$(cat "$turn"); fi
  echo $((n + 1)) > "$turn"
  jq --argjson n "$n" '.[[$n, length - 1] | min]' "$STAND_IN_GH_API/$key.turns.json" > "$answer"
elif [ -e "$STAND_IN_GH_API/$key.json" ]; then
  cp "$STAND_IN_GH_API/$key.json" "$answer"
elif [ "$how" = GET ]; then
  echo "stand-in gh: the case gives no answer for $endpoint" >&2
  exit 9
else
  printf '{}' > "$answer"
fi
[ -z "$silent" ] || exit 0
if [ -n "$filter" ]; then jq -r "$filter" "$answer"; else cat "$answer"; fi
""".replace("__ACTIONS_APP__", str(ACTIONS_APP)).replace("__OSS_VERIFY_APP__", str(OSS_VERIFY_APP))


class InTurn(tuple):
    """The answers of one endpoint of the stand-in gh, given in turn: the n-th call of the endpoint, by any job, gets
    the n-th answer, and each call after the last gets the last."""


class Fails(str):
    """The error of one endpoint of the stand-in gh: each call of it prints this text on standard error and exits 1."""


@functools.cache
def workflow(path):
    return yamlio.load_file(path)


def needs_of(job):
    needs = job.get("needs") or []
    return [needs] if isinstance(needs, str) else list(needs)


def closure(jobs, name):
    """Each job of JOBS that the job NAME needs, itself or through another job."""
    found, todo = set(), list(needs_of(jobs[name]))
    while todo:
        need = todo.pop()
        if need not in found:
            found.add(need)
            todo += needs_of(jobs.get(need) or {})
    return found


def evaluate(text, scope, functions=None):
    """The value of the expression TEXT (what stands between ${{ and }}) over the contexts of SCOPE."""
    return helpers.gh_value("${{ %s }}" % text, scope, functions)


def expand(value, scope):
    """VALUE, a key of a workflow, as GitHub writes it: each ${{ }} in it replaced by its value as text, the rest kept
    byte for byte. A run: body gets this before bash runs it."""
    if value is None:
        return ""
    if not isinstance(value, str):
        return helpers.gh_text(value)
    return EXPRESSION.sub(lambda m: helpers.gh_text(evaluate(m.group(1), scope)), value)


def status_functions(status):
    return {"success": lambda: status["success"], "failure": lambda: status["failure"],
            "cancelled": lambda: status["cancelled"], "always": lambda: True}


def condition_text(cond):
    """The expression of an `if`, without the ${{ }} that may stand around the whole of it."""
    if isinstance(cond, bool):
        return "true" if cond else "false"
    text = "" if cond is None else str(cond).strip()
    whole = re.fullmatch(r"\$\{\{(.*)\}\}", text, re.S)
    return (whole.group(1) if whole else text).strip()


def holds(cond, scope, status):
    """Whether a job's or a step's `if` COND holds as GitHub reads it, STATUS giving success(), failure() and
    cancelled(): no `if` is success(), and one that names no status function is success() && (if)."""
    text = condition_text(cond)
    if not text:
        return status["success"]
    value = helpers.gh_truthy(evaluate(text, scope, status_functions(status)))
    return value and (bool(STATUS_FUNCTION.search(text)) or status["success"])


def outputs_of(path):
    """The name=value and name<<delimiter pairs that a step wrote to the file PATH (GITHUB_OUTPUT or GITHUB_ENV)."""
    with open(path, encoding="utf-8") as f:
        lines, got, i = f.read().split("\n"), {}, 0
    while i < len(lines):
        line = lines[i]
        if "<<" in line and "=" not in line.split("<<")[0]:
            name, delimiter = line.split("<<", 1)
            end = lines.index(delimiter, i + 1)
            got[name] = "\n".join(lines[i + 1:end])
            i = end + 1
            continue
        if "=" in line:
            name, value = line.split("=", 1)
            got[name] = value
        i += 1
    return got


def job_order(wf, jobs, given):
    """The jobs JOBS of WF that GIVEN does not hold, each after the jobs it needs and otherwise in the file's order; a
    job of GIVEN counts as done."""
    unknown = sorted(set(jobs) - set(wf["jobs"]))
    assert not unknown, f"the workflow has no jobs {unknown}"
    pending = [j for j in wf["jobs"] if j in jobs and j not in given]
    waits = {j: set(needs_of(wf["jobs"][j])) for j in pending}
    done, order = set(given), []
    while pending:
        ready = next((j for j in pending if waits[j] <= done), None)
        assert ready is not None, f"the jobs {pending} need a job that the case neither runs nor gives"
        order.append(ready)
        done.add(ready)
        pending.remove(ready)
    return order


def seed_state(state, labels, checks):
    """Write the labels LABELS ({item number: names}) and the check runs CHECKS into the stand-in's state folder."""
    for number, names in (labels or {}).items():
        with open(os.path.join(state, f"labels-{number}.json"), "w", encoding="utf-8") as f:
            json.dump(list(names), f)
    with open(os.path.join(state, "check-runs.json"), "w", encoding="utf-8") as f:
        json.dump(list(checks or []), f)


def read_state(state):
    """The labels of each item and the check runs in the stand-in's state folder: ({number: names}, [check runs])."""
    labels = {}
    for name in os.listdir(state):
        number = re.fullmatch(r"labels-([0-9]+)\.json", name)
        if number:
            with open(os.path.join(state, name), encoding="utf-8") as f:
                labels[int(number.group(1))] = json.load(f)
    with open(os.path.join(state, "check-runs.json"), encoding="utf-8") as f:
        return labels, json.load(f)


def run_jobs(wf, github, given=None, stand_ins=None, api=None, labels=None, checks=None, agent_output=None,
             secrets=None, inputs=None, only=None, state=None, stop=None):
    """Run each job of the workflow WF that GIVEN does not hold, in the order of job_order, on the event of the github
    context GITHUB, with the contexts INPUTS and SECRETS.

    GIVEN maps each job that the case gives, which does not run, to its {"result", "outputs"}. STAND_INS maps each job
    whose `if` the runner evaluates but whose steps it does not run to the {"result", "outputs"} it ends with when its
    `if` holds. API maps each endpoint of the stand-in gh to its answer (JSON), to the InTurn of its answers, or to the
    Fails of its error.
    LABELS maps each item's number to the names of its labels when the run starts, and CHECKS is the list of check runs
    then. AGENT_OUTPUT maps RAW_OUTPUT and VALIDATED_OUTPUT to the text that gh-aw's download puts in place. ONLY, when
    given, names the jobs that run; each other job of the order neither runs nor counts. STATE, when given, is the
    stand-in's state folder that other runs share (World), which holds the labels and check runs in place of LABELS and
    CHECKS. STOP maps a job to the id of the step after which it stops, cancelled, as a cancel or a timeout stops it.

    Returns {"order", "jobs", "calls", "artifacts", "labels", "checks"}: the order of the jobs; each job as {"result",
    "outputs", "needs", "steps", "calls", "downloads"}; every gh call, in order, with its job; each artifact uploaded,
    as {"job", "name", "files"}, with each file's bytes; and the labels of each item and the check runs when the run
    ends."""
    given, stand_ins, stop = given or {}, stand_ins or {}, stop or {}
    order = [j for j in job_order(wf, list(wf["jobs"]), given) if only is None or j in only]
    tmp = tempfile.mkdtemp(prefix="oft-review-jobs-")
    try:
        bindir, api_dir = (os.path.join(tmp, d) for d in ("bin", "api"))
        for d in (bindir, api_dir):
            os.makedirs(d)
        if state is None:
            state = os.path.join(tmp, "state")
            os.makedirs(state)
            seed_state(state, labels, checks)
        with open(os.path.join(bindir, "gh"), "w", encoding="utf-8") as f:
            f.write(STAND_IN_GH)
        os.chmod(os.path.join(bindir, "gh"), 0o755)
        for endpoint, answer in (api or {}).items():
            key = os.path.join(api_dir, hashlib.sha256(endpoint.encode()).hexdigest())
            if isinstance(answer, Fails):
                with open(key + ".fails", "w", encoding="utf-8") as f:
                    f.write(answer)
                continue
            with open(key + (".turns.json" if isinstance(answer, InTurn) else ".json"), "w", encoding="utf-8") as f:
                json.dump(answer, f)
        run = {"order": order, "calls": [], "artifacts": [],
               "jobs": {j: {"result": g["result"], "outputs": dict(g.get("outputs") or {}), "needs": [], "steps": [],
                            "calls": [], "downloads": 0} for j, g in given.items()}}
        contexts = {"github": github, "inputs": inputs or {}, "secrets": secrets or {}, "vars": {}}
        for jid in order:
            job = wf["jobs"][jid]
            needs = needs_of(job)
            results = [run["jobs"][n]["result"] for n in needs]
            scope = dict(contexts, needs={n: {"result": run["jobs"][n]["result"],
                                              "outputs": dict(run["jobs"][n]["outputs"])} for n in needs})
            status = {"success": all(r == "success" for r in results), "failure": "failure" in results,
                      "cancelled": False}
            if not holds(job.get("if"), scope, status):
                ran = {"result": "skipped", "outputs": {}, "steps": [], "calls": [], "downloads": 0}
            elif jid in stand_ins:
                ran = {"result": stand_ins[jid]["result"], "outputs": dict(stand_ins[jid].get("outputs") or {}),
                       "steps": [], "calls": [], "downloads": 0}
                if jid == "safe_outputs":
                    apply_label_items(agent_output, scope, state)
            else:
                ran = run_job(wf, job, jid, scope, os.path.join(tmp, "jobs", jid), bindir, api_dir, state,
                              agent_output, run, stop.get(jid))
            ran["needs"] = needs
            run["calls"] += [dict(c, job=jid) for c in ran["calls"]]
            run["jobs"][jid] = ran
        run["labels"], run["checks"] = read_state(state)
        return run
    finally:
        shutil.rmtree(tmp)


def apply_label_items(agent_output, scope, state):
    """gh-aw's safe_outputs job, as run_jobs stands in for it: each add_labels and remove_labels item of the validated
    output, in its order, on the labels of the item it names (its item_number, else the item of the event), when
    detection accepted the agent's output. After a threat gh-aw applies no item: its handler manager aborts add_labels
    and remove_labels when detection concluded warning and refuses each item when it concluded failure, and each
    conclusion gives detection_success false. It takes off a label that the item does not carry without a word."""
    detection = (scope["needs"].get("detection") or {}).get("outputs") or {}
    if agent_output is None or detection.get("detection_success") != "true":
        return
    event_item = ((scope["github"].get("event") or {}).get("issue") or {}).get("number")
    for item in json.loads(agent_output[VALIDATED_OUTPUT]).get("items") or []:
        if item.get("type") not in ("add_labels", "remove_labels"):
            continue
        path = os.path.join(state, f"labels-{item.get('item_number') or event_item}.json")
        assert os.path.isfile(path), f"the case gives no labels of the item that the item {item} names"
        with open(path, encoding="utf-8") as f:
            names = json.load(f)
        named = item.get("labels") or []
        if item["type"] == "add_labels":
            names += [n for n in dict.fromkeys(named) if n not in names]
        else:
            names = [n for n in names if n not in named]
        with open(path, "w", encoding="utf-8") as f:
            json.dump(names, f)


def action_of(st):
    return str(st.get("uses") or "").split("@", 1)[0]


def stood_in(st):
    """Whether the runner has a stand-in for the uses: step ST."""
    action = action_of(st)
    return (action in (SETUP_ACTION, APP_TOKEN_ACTION, UPLOAD_ACTION)
            or action == SCRIPT_ACTION and st.get("id") == "check_rate_limit"
            or action == DOWNLOAD_ACTION and (st.get("with") or {}).get("pattern") == AGENT_OUTPUT_PATTERN)


def run_job(wf, job, jid, scope, jobdir, bindir, api_dir, state, agent_output, run, stop_after=None):
    """Run the steps of JOB, the job JID of WF, in JOBDIR, for run_jobs; return its result, outputs, steps, gh calls
    and the number of its downloads of the agent's output. The job stops, cancelled, after its step whose id is
    STOP_AFTER."""
    for st in job.get("steps") or []:
        assert not st.get("uses") or stood_in(st), f"job {jid}: the runner has no stand-in for {st.get('name')!r}"
    workdir, home, temp = (os.path.join(jobdir, d) for d in ("work", "home", "temp"))
    for d in (workdir, home, temp):
        os.makedirs(d)
    calls_path = os.path.join(jobdir, "gh-calls.jsonl")
    open(calls_path, "w").close()
    scope = dict(scope, runner={"temp": temp, "os": "Linux"}, steps={}, env={})
    env = helpers.child_environment(
        home, PATH=bindir + os.pathsep + os.environ["PATH"], TMPDIR=temp, RUNNER_TEMP=temp, RUNNER_OS="Linux",
        CI="true", GITHUB_ACTIONS="true", GITHUB_WORKSPACE=workdir, GITHUB_JOB=jid, STAND_IN_GH_API=api_dir,
        STAND_IN_GH_CALLS=calls_path, STAND_IN_GH_STATE=state, STAND_IN_GH_APP_TOKEN=APP_TOKEN)
    env.update({var: helpers.gh_text(evaluate(context, scope)) for var, context in RUNNER_VARIABLES})
    for keys in (wf.get("env"), job.get("env")):
        for k, v in (keys or {}).items():
            env[str(k)] = scope["env"][str(k)] = expand(v, scope)
    shell = (((job.get("defaults") or {}).get("run") or {}).get("shell")
             or ((wf.get("defaults") or {}).get("run") or {}).get("shell"))
    steps, failed, cancelled, downloads = [], False, False, [0]
    for n, st in enumerate(job.get("steps") or []):
        status = {"success": not failed, "failure": failed, "cancelled": False}
        step = {"id": st.get("id"), "name": st.get("name") or st.get("uses") or "run", "uses": st.get("uses"),
                "outcome": "skipped", "exit": None, "stdout": "", "stderr": "", "outputs": {}, "env": {}}
        steps.append(step)
        if holds(st.get("if"), scope, status):
            if "run" in st:
                out_path, summary_path, env_path, script = (os.path.join(temp, f"{name}-{n}")
                                                            for name in ("output", "summary", "env", "step.sh"))
                for path in (out_path, summary_path, env_path):
                    open(path, "w").close()
                step_env = dict(env, GITHUB_OUTPUT=out_path, GITHUB_STEP_SUMMARY=summary_path, GITHUB_ENV=env_path)
                step_env.update({str(k): expand(v, scope) for k, v in (st.get("env") or {}).items()})
                with open(script, "w", encoding="utf-8") as f:
                    f.write(expand(st["run"], scope))
                # GitHub's shells: bash -e for a step that names none, and this for `shell: bash`.
                command = (["bash", "--noprofile", "--norc", "-eo", "pipefail", script]
                           if (st.get("shell") or shell) == "bash" else ["bash", "-e", script])
                r = subprocess.run(command, cwd=workdir, env=step_env, stdin=subprocess.DEVNULL, capture_output=True,
                                   text=True, timeout=120)
                step.update(exit=r.returncode, stdout=r.stdout, stderr=r.stderr, outputs=outputs_of(out_path),
                            env=step_env)
                # What the step wrote to GITHUB_ENV is in the env of each step after it.
                env.update(outputs_of(env_path))
                ok = r.returncode == 0
            else:
                ok = stand_in_action(st, scope, workdir, jid, agent_output, run, step, downloads)
            step["outcome"] = "success" if ok else "failure"
            failed = failed or not ok
        if step["id"]:
            scope["steps"][step["id"]] = {"outcome": step["outcome"], "conclusion": step["outcome"],
                                          "outputs": dict(step["outputs"])}
        if stop_after is not None and step["id"] == stop_after:
            cancelled = True
            break
    with open(calls_path, encoding="utf-8") as f:
        calls = [json.loads(line) for line in f if line.strip()]
    return {"result": "cancelled" if cancelled else "failure" if failed else "success", "steps": steps, "calls": calls,
            "downloads": downloads[0],
            "outputs": {str(k): expand(v, scope) for k, v in (job.get("outputs") or {}).items()}}


def stand_in_action(st, scope, workdir, jid, agent_output, run, step, downloads):
    """Run the stand-in of the uses: step ST of the job JID, for run_job; return whether it succeeded."""
    action = action_of(st)
    if action == SETUP_ACTION:
        return True
    if action == SCRIPT_ACTION:
        # gh-aw's per-author rate limit (check_rate_limit.cjs): the case's author has not reached it.
        step["outputs"] = {"rate_limit_ok": "true"}
        return True
    given = {str(k): expand(v, scope) for k, v in (st.get("with") or {}).items()}
    if action == APP_TOKEN_ACTION:
        step["outputs"] = {"token": APP_TOKEN}
        return True
    if action == UPLOAD_ACTION:
        files = {}
        for line in given.get("path", "").splitlines():
            path = os.path.join(workdir, line.strip())
            if line.strip() and os.path.isfile(path):
                with open(path, "rb") as f:
                    files[os.path.basename(path)] = f.read()
        if files:
            run["artifacts"].append({"job": jid, "name": given.get("name"), "files": files})
        return bool(files) or given.get("if-no-files-found") != "error"
    # gh-aw's download of the agent's output: the artifacts agent and agent-output-fallback each hold the two files,
    # and download-artifact merges them into its path with merge-multiple true, else puts each in a folder of its name.
    if agent_output is None:
        step["stderr"] = "the case gives no agent output to download"
        return False
    dest = os.path.join(workdir, given.get("path", ""))
    merged = given.get("merge-multiple") == "true"
    for where in [dest] if merged else [os.path.join(dest, "agent"), os.path.join(dest, "agent-output-fallback")]:
        os.makedirs(where, exist_ok=True)
        for name in (RAW_OUTPUT, VALIDATED_OUTPUT):
            with open(os.path.join(where, name), "w", encoding="utf-8") as f:
                f.write(agent_output[name])
    downloads[0] += 1
    return True


def writes(calls):
    return [c for c in calls if c["method"] != "GET"]


def summary(run):
    """Failure diagnostics: job results, writes, failed steps, the last 300 characters of successful steps' stdout,
    final check runs and labels, and artifacts."""
    lines = ["jobs: " + ", ".join(f"{j} {run['jobs'][j]['result']}" for j in run["order"])]
    for c in writes(run["calls"]):
        lines.append(f"  write: {c['job']} {c['method']} {c['endpoint']} GH_TOKEN {c['token']!r} input {c['input']!r}")
    for j in run["order"]:
        for s in run["jobs"][j]["steps"]:
            if s["outcome"] == "failure":
                lines.append(f"  failed: {j} / {s['name']}: exit {s['exit']}: {s['stderr'].strip()[-600:]}")
            elif s["outcome"] == "success" and s["stdout"].strip():
                lines.append(f"  said: {j} / {s['name']}: {s['stdout'].strip()[-300:]}")
    lines.append(f"  check runs: {run['checks']}")
    lines.append(f"  labels: {run['labels']}")
    lines.append(f"  artifacts: {[(a['name'], a['files']) for a in run['artifacts']]}")
    return "\n".join(lines)


def step_of(run, job, step_id):
    return next(s for s in run["jobs"][job]["steps"] if s["id"] == step_id)


# The people of the cases, and their permission on the repository as the API gives it: an outside author, another
# account with read, an author with write access, a maintainer who starts runs by hand, and the publisher App.
AUTHOR, READER, WRITER, ADMIN = "mallory", "octocat", "a-writer", "an-admin"
PUBLISHER = "theorem-publisher[bot]"
BOT = "github-actions[bot]"
FORK = f"{AUTHOR}/oss-verify-proofs"
PERMISSIONS = {AUTHOR: "read", READER: "read", WRITER: "write", ADMIN: "admin", PUBLISHER: "none"}
# The outside pull request of the review cases, the number that an item of the agent's output names in (a3) and (h2),
# and the outside issue of the draft and reply cases; the head SHA of that pull request, and another head after a push;
# the base commit of the pull request, from which GitHub's comparison lists the files of the reviewed head; and the run.
PULL, OTHER, ISSUE = 12, 8, 7
SHA, MOVED = "1f75be806829420651c007d13be3b3b68d373b54", "ff93722ab295dd74bdc4666008d86ccccf5f5a69"
BASE = "8d2b5f0c6a4e9b1d3f7a2c5e8b0d4f6a1c3e5b7d"
RUN_ID = "99"
OPEN_PULLS = f"repos/{PUBLIC}/pulls?state=open&per_page=100"
REPLY_RUNS = f"repos/{PUBLIC}/actions/workflows/issue-reply.yml/runs?status=success&per_page=100"
CHECK_RUNS = f"repos/{PUBLIC}/check-runs"
LABELS_CALL = re.compile(rf"^repos/{re.escape(PUBLIC)}/issues/[0-9]+/labels(?:/[^/?]+)?$")
STOPPED = {"act": "false", "task": "", "kind": "", "number": "", "head": ""}
# Two changed files of a pull request, each a Markdown file, and two of which one is not, in the shape of the files of
# GitHub's comparison of two commits and of its list of a pull request's files, trimmed to filename and status.
MARKDOWN = [{"filename": "docs/x.md", "status": "modified"}, {"filename": "README.md", "status": "modified"}]
NOT_MARKDOWN = [{"filename": "docs/x.md", "status": "modified"}, {"filename": "tools/x.py", "status": "modified"}]
# The draft T of the cases (h) to (h3) and (r4), with a backtick, $(id), a line --- and a last newline, and the draft D
# of the agent's raw output in (r3) and (r4).
DRAFT_T = "Thanks for the report on `fork`.\nThe text keeps $(id) as it is.\n---\nThe fix is on main.\n"
DRAFT_D = "A raw draft that gh-aw did not validate.\n"
# gh-aw's two markers, which it puts on each comment of the review workflow.
MARKERS = "<!-- gh-aw-agentic-workflow: review, id: 98 -->\n<!-- gh-aw-execution: {\"version\":1} -->"
# A comment of github-actions[bot] that holds both markers (one of gh-aw's, or an approved reply that quotes them), and
# one that holds neither, which issue-reply.yml posts.
MARKED_COMMENT = {"id": 7600000002, "user": {"login": BOT, "type": "Bot"},
                  "body": "The review of this issue.\n\n" + MARKERS}
PLAIN_COMMENT = {"id": 7600000001, "user": {"login": BOT, "type": "Bot"}, "body": "Thanks. The fix is on main."}
# For each of the two markers of the review workflow that review.lock.yml replaces, a comment of github-actions[bot]
# that starts with it: `<!-- review-label -->` starts its label comment on an item, and `<!-- review-held -->` its hold
# comment.
REPLACED_REVIEW_COMMENTS = {marker: {"id": 7600000003, "user": {"login": BOT, "type": "Bot"},
                                     "body": f"<!-- {marker} -->\n**Waits on Theorem.** The reply is held."}
                            for marker in ("review-label", "review-held")}


def pull_request(number=PULL, author=AUTHOR, kind="User", head=SHA, branch="docs-typo", repository=FORK, changed=2,
                 base=BASE, base_ref="main"):
    """An open pull request into the branch BASE_REF, in the shape of GitHub's REST answer, trimmed to the fields that
    the steps read: by default the outside pull request PULL from a fork into main, at SHA on the base BASE, with two
    changed files."""
    return {"number": number, "state": "open", "user": {"login": author, "type": kind},
            "head": {"sha": head, "ref": branch, "repo": {"full_name": repository}},
            "base": {"ref": base_ref, "sha": base}, "changed_files": changed}


def issue(number=ISSUE, author=AUTHOR):
    """An open issue, in the shape of GitHub's REST answer, trimmed to the fields that the steps read."""
    return {"number": number, "state": "open", "user": {"login": author, "type": "User"}}


def resolved(task, kind, number, head=""):
    """The outputs of the resolve step for a run that acts."""
    return {"act": "true", "task": task, "kind": kind, "number": str(number), "head": head}


def verdict_item(verdict, **more):
    """A review_verdict item of the agent's output: gh-aw's item of a script tool is its type, the tool's name with
    underscores, and each of its inputs as a key of its own; MORE are keys that it would not keep, which the cases keep
    in both files to show that the jobs read none of them."""
    return {"type": "review_verdict", "verdict": verdict, **more}


def draft_item(text, **more):
    """An issue_draft item of the agent's output, with the text TEXT, and MORE (verdict_item)."""
    return {"type": "issue_draft", "text": text, **more}


def to_author(number):
    """The label items of a validated output that gives item NUMBER to its author."""
    return [{"type": "add_labels", "labels": ["waits-on-author"], "item_number": number},
            {"type": "remove_labels", "labels": ["waits-on-theorem"], "item_number": number}]


def agent_output(validated, raw=None, errors=()):
    """The two files of gh-aw's download for the items VALIDATED and the errors ERRORS of the output that gh-aw
    validated, agent_output.json ({"items": [...], "errors": [...]}), and the items RAW of the agent's tool calls,
    safeoutputs.jsonl (one JSON object a line, the call's arguments with its type); RAW None is the same items."""
    calls = validated if raw is None else raw
    return {RAW_OUTPUT: "".join(json.dumps(call) + "\n" for call in calls),
            VALIDATED_OUTPUT: json.dumps({"items": list(validated), "errors": list(errors)})}


# Case (a): the review run of head SHA of the outside pull request PULL, after the pr run of SHA, whose changed files
# are two Markdown files, with one review_verdict item pass and no error in the validated output, detection accepting
# the agent's output, the App's key in post, no earlier check run on SHA and no label on the item. pre_activation is
# given with the outputs of the resolve step (outputs None runs it); pull_now is pulls/<item> now, when not the pull
# request, or the InTurn of its answers; files are the files of GitHub's comparison of BASE with the reviewed head, and
# pull_files those of the list of a pull request's files, the same files when None; run is the run's id. A case on
# workflow_run can add started, the values of a run of review-start.yml that stands for the pr run.
REVIEW = {"event": "workflow_run", "actor": AUTHOR, "item": PULL, "pull": pull_request(), "pull_now": None,
          "listed": None, "files": MARKDOWN, "pull_files": None, "more": {}, "issue": None, "comments": [],
          "replies": [8, 70], "commenter": AUTHOR, "outputs": resolved("review", "pull", PULL, SHA),
          "validated": [verdict_item("pass")], "raw": None, "errors": [], "agent": "success", "detection": "true",
          "key": True, "labels": {PULL: []}, "checks": [], "run": RUN_ID}
# Case (h): issues of the outside issue ISSUE opened, in run 99, with one issue_draft item, the text T.
DRAFT = dict(REVIEW, event="issues", item=ISSUE, pull=None, files=None, issue=issue(),
             outputs=resolved("draft", "issue", ISSUE), validated=[draft_item(DRAFT_T)], labels={ISSUE: []})
# An earlier approval of SHA: a check run repo-pairs/import-approved of the OSS Verify App at success, as GitHub's list
# of a commit's check runs gives it, trimmed to the fields that withdraw reads and the stand-in keeps.
EARLIER = {"id": 149200000001, "name": APPROVAL, "head_sha": SHA, "external_id": f"{PULL}:{SHA}",
           "status": "completed", "conclusion": "success", "app": {"id": OSS_VERIFY_APP}}


def case(base=REVIEW, **change):
    return dict(base, **change)


def comparison(head):
    """The endpoint of GitHub's comparison of BASE with HEAD, from which verdict lists the files of the reviewed head."""
    return f"repos/{PUBLIC}/compare/{BASE}...{head}?per_page=1"


def served(c):
    """The stand-in gh's answers for the case C: the permission of each account; the open pull requests; the item as
    issues/<n>, a pull request also as pulls/<n> with its list of files, and the files of the reviewed head as GitHub's
    comparison of BASE with it gives them; an issue's comments; and the successful runs of issue-reply.yml, one titled
    `reply #<n>` for each number n of the case's replies, and one titled t for each text t there."""
    api = {f"repos/{PUBLIC}/collaborators/{login}/permission": {"permission": p, "role_name": p}
           for login, p in PERMISSIONS.items()}
    pulls = dict(c["more"])
    if c["pull"] is not None:
        pulls[c["item"]] = c["pull"]
        head = c["outputs"]["head"] if c["outputs"] is not None else c["pull"]["head"]["sha"]
        api[comparison(head)] = {"files": c["files"]}
    api[OPEN_PULLS] = c["listed"] if c["listed"] is not None else [c["pull"]] if c["pull"] is not None else []
    for number, p in pulls.items():
        api[f"repos/{PUBLIC}/issues/{number}"] = {
            "number": number, "state": p["state"], "user": p["user"],
            "pull_request": {"url": f"https://api.github.com/repos/{PUBLIC}/pulls/{number}"}}
        api[f"repos/{PUBLIC}/pulls/{number}"] = p
        api[f"repos/{PUBLIC}/pulls/{number}/files?per_page=100"] = (c["files"] if c["pull_files"] is None
                                                                     else c["pull_files"])
    if c["pull_now"] is not None:
        api[f"repos/{PUBLIC}/pulls/{c['item']}"] = c["pull_now"]
    if c["issue"] is not None:
        api[f"repos/{PUBLIC}/issues/{c['item']}"] = c["issue"]
        api[f"repos/{PUBLIC}/issues/{c['item']}/comments?per_page=100"] = c["comments"]
    api[REPLY_RUNS] = {"total_count": len(c["replies"]),
                       "workflow_runs": [{"display_title": n if isinstance(n, str) else f"reply #{n}",
                                          "conclusion": "success"}
                                         for n in c["replies"]]}
    api.update(c.get("runs") or {})
    return api


def pr_run(head, **change):
    """The completed pr run 4242 of HEAD, the head of a pull request from a fork, with CHANGE. It lists no pull
    request."""
    return {"id": 4242, "event": "pull_request", "conclusion": "success", "head_sha": head["sha"],
            "head_branch": head["ref"], "head_repository": {"full_name": head["repo"]["full_name"]},
            "repository": {"id": PUBLIC_ID, "full_name": PUBLIC, "fork": False}, "pull_requests": [], **change}


def start_run(**change):
    """The completed run of review-start.yml on main for the pr run 4242, with CHANGE."""
    return {"id": 5151, "event": "workflow_run", "conclusion": "success", "display_title": "4242", "head_sha": "e" * 40,
            "head_branch": "main", "head_repository": {"full_name": PUBLIC},
            "repository": {"id": PUBLIC_ID, "full_name": PUBLIC, "fork": False}, "pull_requests": [], **change}


def payload(c):
    """The event of the case C as GitHub gives it: the completed pr run of the pull request's head (a fork's run lists
    no pull request), or the completed run of review-start.yml for it when the case has started; the run by hand with
    the input number, the issue opened, or a comment of the case's commenter."""
    if c["event"] == "workflow_run":
        run = pr_run(c["pull"]["head"]) if c.get("started") is None else start_run(**c["started"])
        return {"action": "completed", "workflow_run": run}
    if c["event"] == "workflow_dispatch":
        return {"inputs": {"number": str(c["item"])}, "ref": "refs/heads/main"}
    item = c["issue"] if c["issue"] is not None else served(c)[f"repos/{PUBLIC}/issues/{c['item']}"]
    if c["event"] == "issues":
        return {"action": "opened", "issue": item}
    return {"action": "created", "issue": item,
            "comment": {"id": 7600000100, "user": {"login": c["commenter"], "type": "User"}, "body": "Any news?"}}


def github_of(c):
    """The github context of the run of the case C."""
    return {"event_name": c["event"], "event": payload(c), "ref": "refs/heads/main", "ref_name": "main",
            "repository": PUBLIC, "repository_id": PUBLIC_ID, "run_id": c["run"], "actor": c["actor"],
            "token": WORKFLOW_TOKEN, "sha": "e" * 40, "server_url": "https://github.com"}


def run_case(c, checks=None, labels=None, given=None, only=None, state=None, stop=None):
    """The run of every job of review.lock.yml in the case C, from the check runs CHECKS and the labels LABELS (the
    case's own when None), with the stand-ins of gh-aw's jobs: each ends success, the agent with the case's result,
    and detection with the case's detection_success. GIVEN, ONLY, STATE and STOP are run_jobs'."""
    checks = c["checks"] if checks is None else checks
    labels = c["labels"] if labels is None else labels
    lock = workflow(REVIEW_LOCK)
    github = github_of(c)
    stand_ins = {j: {"result": "success", "outputs": {}} for j in lock["jobs"]
                 if j not in PLAIN_JOBS and j != "pre_activation"}
    stand_ins["agent"] = {"result": c["agent"], "outputs": {
        "output_types": ",".join(dict.fromkeys(item["type"] for item in c["validated"]))}}
    stand_ins["detection"] = {"result": "success", "outputs": {"detection_success": c["detection"]}}
    given = dict(given or {})
    if c["outputs"] is not None:
        given.setdefault("pre_activation", {"result": "success", "outputs": dict(c["outputs"], activated="true")})
    return run_jobs(
        lock, github, given=given, stand_ins=stand_ins, api=served(c), labels=labels, checks=checks,
        agent_output=agent_output(c["validated"], c["raw"], c["errors"]),
        secrets={"OSS_VERIFY_APP_PRIVATE_KEY": APP_KEY} if c["key"] else {},
        inputs=github["event"].get("inputs") or {}, only=only, state=state, stop=stop)


def approvals(run, sha=SHA):
    """The check runs repo-pairs/import-approved of the OSS Verify App on SHA when RUN ends, oldest first."""
    return sorted((r for r in run["checks"] if r.get("name") == APPROVAL and r.get("head_sha") == sha
                   and (r.get("app") or {}).get("id") == OSS_VERIFY_APP), key=lambda r: r["id"])


def reads(run, sha=SHA):
    """What the approval of SHA reads when RUN ends: the conclusion of the newest of those check runs, the one that
    GitHub's list gives for that name (filter=latest); None for none, or for a check run in progress, which has none."""
    found = approvals(run, sha)
    return found[-1].get("conclusion") if found else None


def successes(run, sha=SHA):
    return [r for r in approvals(run, sha) if r.get("conclusion") == "success"]


def check_writes(run):
    """The calls of RUN that write but the label calls."""
    return [c for c in writes(run["calls"]) if not LABELS_CALL.match(c["endpoint"])]


def label_writes(run, job, number):
    """The label writes of JOB on item NUMBER in RUN, as (method, endpoint), sorted, and the set of their tokens."""
    calls = [c for c in writes(run["calls"]) if c["job"] == job and LABELS_CALL.match(c["endpoint"])
             and c["endpoint"].startswith(f"repos/{PUBLIC}/issues/{number}/")]
    return sorted((c["method"], c["endpoint"]) for c in calls), {c["token"] for c in calls}


def withdraw_labels(number):
    """withdraw's label writes on item NUMBER: waits-on-author off, waits-on-theorem on."""
    return [("DELETE", f"repos/{PUBLIC}/issues/{number}/labels/waits-on-author"),
            ("POST", f"repos/{PUBLIC}/issues/{number}/labels")]


def mark_of(run):
    """The id of the mark that withdraw handed verdict in RUN (its output mark), or None where it handed none."""
    mark = (run["jobs"].get("withdraw") or {}).get("outputs", {}).get("mark") or ""
    return int(mark) if mark else None


def created(calls):
    return [json.loads(c["input"]) for c in calls if c["method"] == "POST" and c["endpoint"] == CHECK_RUNS]


def concurrency_group(node):
    """The group of the concurrency of NODE, a workflow or one of its jobs: the value of its `concurrency`, or of
    its `group` key; None where it has none."""
    concurrency = node.get("concurrency")
    return concurrency if isinstance(concurrency, str) else (concurrency or {}).get("group")


def group_of(wf, jid, jobs, github):
    """The value of the job-level concurrency group of the job JID of WF, as GitHub evaluates it when the job starts:
    with the github context GITHUB and the result and outputs of each job that JID needs, from JOBS ({job: {"result",
    "outputs"}}); a job that JID does not need is out of its reach. None where the job has no group."""
    job = wf["jobs"][jid]
    group = concurrency_group(job)
    if group is None:
        return None
    scope = {"github": github, "inputs": github["event"].get("inputs") or {}, "vars": {}, "secrets": {},
             "needs": {n: {"result": jobs[n]["result"], "outputs": dict(jobs[n]["outputs"])} for n in needs_of(job)}}
    return expand(group, scope)


def workflow_group(wf, github):
    """The value of the workflow's own concurrency group of WF on the event of the github context GITHUB."""
    return expand(concurrency_group(wf), {"github": github, "inputs": github["event"].get("inputs") or {}, "vars": {},
                                          "secrets": {}})


class ImportReads:
    """The reads of verdict's check run that RecordTest, ExportTest and OutputTest share."""

    def assertRecorded(self, run):
        """One check run repo-pairs/import-approved of SHA, the run's own mark, at success with external_id PULL:SHA:
        withdraw created it and verdict set it to success, each with the App's token, and no other call writes but
        the label calls."""
        mark = mark_of(run)
        self.assertEqual([(r["id"], r["external_id"], r.get("status"), r.get("conclusion")) for r in approvals(run)],
                         [(mark, f"{PULL}:{SHA}", "completed", "success")], summary(run))
        self.assertEqual([(c["job"], c["method"], c["endpoint"], c["token"]) for c in check_writes(run)],
                         [("withdraw", "POST", CHECK_RUNS, APP_TOKEN),
                          ("verdict", "PATCH", f"{CHECK_RUNS}/{mark}", APP_TOKEN)], summary(run))

    def assertNoneAtSuccess(self, run):
        """No check run of SHA at success; verdict ran and its decide step ended 0 with record false, so the case
        reached the rule that it tests; verdict wrote nothing, and the run's own mark reads completed neutral."""
        self.assertEqual(successes(run), [], summary(run))
        self.assertEqual(run["jobs"]["verdict"]["result"], "success", summary(run))
        self.assertEqual(step_of(run, "verdict", "decide")["outputs"], {"record": "false"}, summary(run))
        self.assertEqual([c for c in writes(run["calls"]) if c["job"] == "verdict"], [], summary(run))
        self.assertEqual([(r.get("status"), r.get("conclusion")) for r in approvals(run) if r["id"] == mark_of(run)],
                         [("completed", "neutral")], summary(run))


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class RecordTest(ImportReads, unittest.TestCase):
    """g2's recording cases (a) to (f), (c2) to (c5) and (a3) and its compare cases m1 to m3, and the cases (b3), (d2),
    (d5) and (d6) beside them: verdict sets its run's mark, the check run repo-pairs/import-approved that withdraw
    created with the App's token and external_id <number>:<head>, to success, on the reviewed head of an outside pull
    request into main only when root R11's three conditions hold (no fail and no person verdict, every changed file a
    Markdown file, the head still the pull request's head) and R30's fourth (no changed file under .github/), with the
    number and the head of the resolve step; in every other case it leaves the mark neutral. It reads the changed files
    from GitHub's comparison of the pull request's base with the reviewed head, and for a renamed file both its new
    path (filename) and its old path (previous_filename)."""

    def assertRefused(self, run, why):
        """assertNoneAtSuccess, and a line of the decide step's log gives the refusal WHY."""
        self.assertNoneAtSuccess(run)
        self.assertIn(f"No import check run: {why}.", step_of(run, "verdict", "decide")["stdout"].splitlines(),
                      summary(run))

    def test_a_an_outside_markdown_pull_request_that_passes_at_its_head_is_recorded(self):
        self.assertRecorded(run_case(case()))

    def test_b_a_person_verdict_records_none(self):
        self.assertNoneAtSuccess(run_case(case(validated=[verdict_item("person")])))

    def test_b2_a_fail_records_none(self):
        self.assertNoneAtSuccess(run_case(case(validated=[verdict_item("blocking")])))

    def test_b3_a_verdict_that_is_none_of_the_three_records_none_and_no_line_of_the_log_holds_its_text(self):
        # The runner reads a workflow command such as ##[warning] anywhere in a line of a step's log, and a line break
        # in the verdict starts a line of its own. A pass with a line break after it is none of the three too, though
        # the shell's $(...) would take that line break away. The control: a blocking verdict, which the log names.
        said = "the head is safe to import"
        for verdict in (f"##[warning]{said}", f"blocking\n##[error]{said}", "pass\n"):
            with self.subTest(verdict=verdict):
                run = run_case(case(validated=[verdict_item(verdict)]))
                decide = step_of(run, "verdict", "decide")
                self.assertEqual([line for line in (decide["stdout"] + decide["stderr"]).splitlines()
                                  if "##[" in line or said in line], [], summary(run))
                self.assertRefused(run, "the verdict is none of pass, blocking and person")
        self.assertRefused(run_case(case(validated=[verdict_item("blocking")])), "the verdict is blocking, not pass")

    def test_c_a_changed_file_that_is_not_markdown_records_none(self):
        self.assertNoneAtSuccess(run_case(case(files=NOT_MARKDOWN)))

    def test_c2_a_change_to_github_review_review_md_alone_records_none(self):
        files = [{"filename": ".github/review/review.md", "status": "modified"}]
        self.assertRefused(run_case(case(files=files, pull=pull_request(changed=1))),
                           "a changed file is under .github/")

    def test_c3_a_rename_out_of_github_records_none(self):
        files = [{"filename": "docs/rules.md", "previous_filename": ".github/review/review.md", "status": "renamed"}]
        self.assertRefused(run_case(case(files=files, pull=pull_request(changed=1))),
                           "a changed file is under .github/")

    def test_c4_a_second_markdown_file_under_github_records_none(self):
        files = [{"filename": "docs/x.md", "status": "modified"},
                 {"filename": ".github/pull_request_template.md", "status": "modified"}]
        self.assertRefused(run_case(case(files=files)), "a changed file is under .github/")

    def test_c5_a_rename_of_a_python_file_to_a_md_name_records_none(self):
        files = [{"filename": "docs/x.md", "previous_filename": "tools/x.py", "status": "renamed"}]
        self.assertRefused(run_case(case(files=files, pull=pull_request(changed=1))),
                           "a changed file is not a Markdown file")

    def test_d_a_head_that_moved_records_none_and_withdraw_makes_only_its_mark_and_its_label_calls(self):
        run = run_case(case(pull_now=pull_request(head=MOVED)))
        self.assertEqual([c for c in writes(run["calls"]) if c["job"] == "verdict"], [], summary(run))
        self.assertEqual((successes(run, SHA), successes(run, MOVED)), ([], []), summary(run))
        self.assertEqual(sorted((c["method"], c["endpoint"]) for c in writes(run["calls"]) if c["job"] == "withdraw"),
                         sorted(withdraw_labels(PULL) + [("POST", CHECK_RUNS)]), summary(run))
        self.assertEqual([(r["id"], r.get("conclusion")) for r in approvals(run)], [(mark_of(run), "neutral")],
                         summary(run))
        self.assertEqual(step_of(run, "verdict", "decide")["outputs"], {"record": "false"}, summary(run))

    def test_d2_a_pull_request_that_changes_while_verdict_reads_the_files_records_none(self):
        # verdict's first read of the pull request gives it open at SHA with two changed files, and its second, after
        # the comparison, a head that moved, a closed pull request or three changed files.
        for name, again in (("a head that moved", pull_request(head=MOVED)),
                            ("closed", dict(pull_request(), state="closed")),
                            ("three changed files", pull_request(changed=3))):
            with self.subTest(second=name):
                run = run_case(case(pull_now=InTurn([pull_request(), again])))
                self.assertRefused(run, f"pull request {PULL} changed while the job read its files")
                self.assertEqual(successes(run, MOVED), [], summary(run))

    def test_d5_a_base_that_is_no_commit_fails_verdict_and_records_none(self):
        # The base goes into the endpoint of the comparison. The control is (a), whose base is BASE.
        for base in ("main", BASE.upper()):
            with self.subTest(base=base):
                run = run_case(case(pull=pull_request(base=base)))
                decide = step_of(run, "verdict", "decide")
                self.assertEqual((run["jobs"]["verdict"]["result"], decide["exit"]), ("failure", 1), summary(run))
                self.assertIn(f"::error::GitHub gave no base commit of pull request {PULL}.",
                              decide["stdout"].splitlines(), summary(run))
                compared = [c["endpoint"] for c in run["calls"] if "/compare/" in c["endpoint"]]
                self.assertEqual(([c for c in check_writes(run) if c["job"] == "verdict"], compared), ([], []),
                                 summary(run))

    def test_d6_a_pull_request_into_another_branch_than_main_records_none(self):
        # release/v1.2.3 is another branch of the public repository. (first) Both reads of the pull request give it into
        # that branch, and the comparison lists two Markdown files. (second) verdict's first read gives it into main and
        # its second, after the comparison, into that branch. The control is (a).
        other = "release/v1.2.3"
        for read, pull_now, why in (
                ("first", pull_request(base_ref=other), f"pull request {PULL} goes into {other}, not main"),
                ("second", InTurn([pull_request(), pull_request(base_ref=other)]),
                 f"pull request {PULL} changed while the job read its files")):
            with self.subTest(read=read):
                self.assertRefused(run_case(case(pull_now=pull_now)), why)

    def test_e_an_author_with_write_access_records_none(self):
        self.assertNoneAtSuccess(run_case(case(pull=pull_request(author=WRITER))))

    def test_e2_a_run_by_hand_that_a_writer_started_records_as_a(self):
        self.assertRecorded(run_case(case(event="workflow_dispatch", actor=ADMIN)))

    def test_f_an_item_that_says_every_file_is_markdown_records_none_when_the_api_lists_another(self):
        claim = verdict_item("pass", files=["docs/x.md", "README.md"], every_file_markdown=True)
        self.assertNoneAtSuccess(run_case(case(validated=[claim], raw=[claim], files=NOT_MARKDOWN)))

    def test_a3_the_number_and_the_head_come_from_the_resolve_step_not_from_the_agent_s_item(self):
        # The item names pull request OTHER at MOVED, an outside Markdown pull request at that head, so a check run from
        # the item's number or head would name them.
        item = verdict_item("pass", item_number=OTHER, head=MOVED)
        run = run_case(case(validated=[item], raw=[item], more={OTHER: pull_request(number=OTHER, head=MOVED)}))
        self.assertRecorded(run)
        named = [c["endpoint"] for c in run["calls"]
                 if re.search(rf"/{OTHER}(?:/|\?|$)", c["endpoint"]) or MOVED in c["endpoint"]]
        self.assertEqual((named, approvals(run, MOVED)), ([], []), summary(run))

    def test_m1_a_head_that_moves_away_and_back_while_verdict_reads_the_files_records_none(self):
        # Both reads of the pull request give it open at SHA with two changed files. Its list of files, which names no
        # commit, gives another commit's two Markdown files, as after a push of another head and a push of SHA back;
        # the comparison of BASE with SHA gives docs/x.md and tools/x.py. The control is (a).
        self.assertRefused(run_case(case(files=NOT_MARKDOWN, pull_files=MARKDOWN)),
                           "a changed file is not a Markdown file")

    def test_m2_a_comparison_that_lists_fewer_files_than_the_pull_request_changes_records_none(self):
        # Both reads of the pull request give three changed files, and the comparison lists two Markdown files. The
        # control is (a).
        self.assertRefused(run_case(case(pull=pull_request(changed=3))), "GitHub lists 2 of the 3 changed files")

    def test_m3_a_comparison_that_lists_300_files_records_none(self):
        # The pull request changes 300 files, and the comparison lists 300 Markdown files, as many as GitHub's
        # comparison lists at most, so the list can be cut short. The control is (a).
        many = [{"filename": f"docs/{n}.md", "status": "modified"} for n in range(300)]
        self.assertRefused(run_case(case(pull=pull_request(changed=300), files=many)),
                           "GitHub's compare lists 300 files, and it lists 300 at most, so the list can be cut short")


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class WithdrawalTest(unittest.TestCase):
    """g2's withdrawal cases w1 to w5: from an approval of SHA by an earlier run, a run of SHA that gives a person
    verdict, a fail, a flagged result, no verdict or no end leaves that check run at neutral, which withdraw set with
    the App's token from the number and the head of the resolve step, before the agent and with no agent output, and
    leaves its own mark, which withdraw created completed neutral after its take-back, neutral; and then a run of SHA
    that meets the three conditions of R11 makes it read success again, on that run's mark."""

    def withdrawal(self, **change):
        first = run_case(case(checks=[EARLIER], **change))
        self.assertEqual([(r["id"], r.get("status"), r.get("conclusion")) for r in approvals(first)],
                         [(EARLIER["id"], "completed", "neutral"), (mark_of(first), "completed", "neutral")],
                         summary(first))
        patched = [(c["job"], c["method"], c["endpoint"], c["token"], json.loads(c["input"] or "{}").get("conclusion"))
                   for c in check_writes(first) if c["method"] == "PATCH"]
        self.assertEqual(patched, [("withdraw", "PATCH", f"{CHECK_RUNS}/{EARLIER['id']}", APP_TOKEN, "neutral")],
                         summary(first))
        withdraw = first["jobs"]["withdraw"]
        # From the number and the head of the resolve step: withdraw needs only pre_activation and activation, reads
        # the check runs of SHA and labels PULL, and downloads no output of the agent; and it ends before the agent.
        self.assertEqual(sorted(withdraw["needs"]), ["activation", "pre_activation"])
        self.assertEqual(withdraw["downloads"], 0)
        self.assertIn(f"repos/{PUBLIC}/commits/{SHA}/check-runs?check_name={APPROVAL}&filter=all&per_page=100",
                      [c["endpoint"] for c in withdraw["calls"]])
        self.assertEqual(label_writes(first, "withdraw", PULL), (withdraw_labels(PULL), {WORKFLOW_TOKEN}))
        self.assertLess(first["order"].index("withdraw"), first["order"].index("agent"))
        then = run_case(case(), checks=first["checks"], labels=first["labels"])
        self.assertEqual(reads(then), "success", summary(then))
        self.assertEqual([(r["id"], r["external_id"]) for r in successes(then)], [(mark_of(then), f"{PULL}:{SHA}")],
                         summary(then))
        return first

    def test_w1_a_person_verdict_withdraws_the_approval(self):
        self.withdrawal(validated=[verdict_item("person")])

    def test_w2_a_fail_withdraws_the_approval(self):
        self.withdrawal(validated=[verdict_item("blocking")])

    def test_w3_a_flagged_result_withdraws_the_approval_and_verdict_writes_nothing(self):
        first = self.withdrawal(detection="false")
        self.assertEqual([c for c in writes(first["calls"]) if c["job"] == "verdict"], [], summary(first))
        self.assertEqual(first["jobs"]["verdict"]["result"], "skipped", summary(first))
        self.assertEqual(successes(first), [], summary(first))

    def test_w4_no_verdict_withdraws_the_approval(self):
        self.withdrawal(validated=[])

    def test_w5_no_end_withdraws_the_approval(self):
        self.withdrawal(agent="failure", validated=[])


class World:
    """The check runs and the labels that the review runs of an order case share, in one state folder of the stand-in
    gh, as GitHub keeps them for every run; and each part of a run that ran on them, in its order."""

    def __init__(self, test, labels=None, checks=()):
        self.state = tempfile.mkdtemp(prefix="oft-review-world-")
        test.addCleanup(shutil.rmtree, self.state, True)
        seed_state(self.state, {PULL: []} if labels is None else labels, checks)
        self.parts = []

    def now(self):
        """The check runs and the labels now, and every call of every part, in the shape of a run of run_jobs."""
        labels, checks = read_state(self.state)
        return {"checks": checks, "labels": labels, "calls": [c for p in self.parts for c in p["calls"]]}

    def summary(self):
        parts = "\n".join(f"part {n}:\n{summary(p)}" for n, p in enumerate(self.parts))
        return f"{parts}\nnow: {self.now()['checks']}"


class Run:
    """One review run of an order case, on the World WORLD, in the case C, with the result and outputs of each of its
    jobs that ended: a later part of the run takes them as given, as GitHub gives a job those of the jobs that it
    needs, from an earlier attempt too when it runs the job again."""

    def __init__(self, world, c):
        self.world, self.c = world, c
        self.ended = {"pre_activation": {"result": "success", "outputs": dict(c["outputs"], activated="true")}}

    def part(self, *jobs, stop=None):
        """Run the jobs JOBS of the run, each whole or up to the step that STOP ({job: step id}) names for it."""
        run = run_case(self.c, given={j: r for j, r in self.ended.items() if j not in jobs}, only=jobs,
                       state=self.world.state, stop=stop)
        self.world.parts.append(run)
        self.ended.update({j: run["jobs"][j] for j in jobs})
        return run

    def withdraw(self, stop=None):
        return self.part("activation", "withdraw", stop=stop)

    def verdict(self, stop=None):
        return self.part("agent", "detection", "verdict", stop=stop)

    def mark(self):
        return mark_of({"jobs": self.ended})

    def group(self, job):
        return group_of(workflow(REVIEW_LOCK), job, self.ended, github_of(self.c))


def overlap(test, first, second):
    """FIRST's verdict, with SECOND's withdraw run whole between FIRST's read of the check runs of its head and its next
    call, as GitHub can run two jobs of two concurrency groups; the stand-in gh holds the answer of that read until
    then."""
    state = first.world.state
    open(os.path.join(state, "pause-verdict"), "w").close()
    thread = threading.Thread(target=first.part, args=("verdict",))
    thread.start()
    try:
        for _ in range(1200):
            if os.path.exists(os.path.join(state, "paused")) or not thread.is_alive():
                break
            time.sleep(0.05)
        test.assertTrue(os.path.exists(os.path.join(state, "paused")),
                        "the verdict read no check runs\n" + first.world.summary())
        second.part("withdraw")
    finally:
        open(os.path.join(state, "resume"), "w").close()
        thread.join(130)


def first_of(job, ids):
    steps = [st.get("id") for st in workflow(REVIEW_LOCK)["jobs"][job].get("steps") or []]
    return next((i for i in steps if i in ids), None)


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class NewestRunTest(unittest.TestCase):
    """g2's order cases o1 to o13 and the case t1: the newest review run of a head decides its approval. withdraw takes
    back each approval of its head and then creates the run's mark, a check run repo-pairs/import-approved of the App
    created completed neutral, and verdict sets that mark to success only when it is the newest mark of the head, the
    App's check run of that name with the highest id. Each order case has two review runs A and B of SHA, A passing and
    B giving a person verdict unless the case says otherwise, on one World, whose stand-in gives each new check run a
    higher id than the one before; their jobs withdraw and verdict run whole, one after the other, as their one
    concurrency group makes them, but in o7. A run of another task takes back nothing, creates no mark and writes no
    check run."""

    def pair(self, a="pass", b="person"):
        """A World and the runs A, of pr's run, and B, by hand, of SHA, with the verdicts A and B."""
        world = World(self)
        return (world, Run(world, case(run="101", validated=[verdict_item(a)])),
                Run(world, case(run="102", event="workflow_dispatch", actor=ADMIN, validated=[verdict_item(b)])))

    def assertMarks(self, world, shas=(SHA,)):
        """(o13): each mark that withdraw created was a completed check run with the conclusion neutral when it was
        created, and no check run repo-pairs/import-approved of the App on SHAS is in progress now."""
        now = world.now()
        made = created([c for c in now["calls"] if c["job"] == "withdraw"])
        self.assertTrue(made, world.summary())
        self.assertEqual([(m.get("status"), m.get("conclusion")) for m in made], [("completed", "neutral")] * len(made),
                         world.summary())
        self.assertEqual([r["id"] for sha in shas for r in approvals(now, sha) if r.get("status") != "completed"], [],
                         world.summary())

    def assertOneGroup(self, runs, key=SHA):
        """Each withdraw and verdict of RUNS that ran evaluates its group to one value, keyed on KEY: GitHub runs them
        one after the other, as the case does."""
        groups = {r.group(j) for r in runs for j in ("withdraw", "verdict") if j in r.ended}
        self.assertEqual(len(groups), 1, groups)
        self.assertTrue(str(next(iter(groups))).endswith(key), groups)

    def assertSuccesses(self, world, want, sha=SHA):
        """The ids of the check runs of SHA at success now are WANT."""
        self.assertEqual([r["id"] for r in successes(world.now(), sha)], want, world.summary())

    @staticmethod
    def play(*parts):
        """Run each of PARTS (a Run's withdraw or verdict) whole, one after the other."""
        for part in parts:
            part()

    def test_o1_a_pass_and_a_person_verdict_in_each_order_leave_success_on_a_s_mark_alone_when_it_is_newer(self):
        jobs = (("A", "withdraw"), ("A", "verdict"), ("B", "withdraw"), ("B", "verdict"))
        orders = [o for o in itertools.permutations(jobs) if o.index(jobs[0]) < o.index(jobs[1])
                  and o.index(jobs[2]) < o.index(jobs[3])]
        self.assertEqual(len(orders), 6)
        for order in orders:
            with self.subTest(order=" ".join(f"{r}.{j}" for r, j in order)):
                world, a, b = self.pair()
                self.play(*(getattr(a if name == "A" else b, job) for name, job in order))
                self.assertSuccesses(world, [a.mark()] if (a.mark() or 0) > (b.mark() or 0) else [])
                self.assertOneGroup((a, b))
                self.assertMarks(world)

    def test_o2_a_newer_pass_after_an_older_person_verdict_stands(self):
        world, a, b = self.pair(a="person", b="pass")
        self.play(a.withdraw, a.verdict, b.withdraw, b.verdict)
        self.assertSuccesses(world, [b.mark()])
        self.assertOneGroup((a, b))
        self.assertMarks(world)

    def test_o3_an_older_verdict_after_a_newer_withdraw_writes_no_success_and_leaves_its_mark_neutral(self):
        world, a, b = self.pair()
        self.play(a.withdraw, b.withdraw)
        late = a.verdict()
        self.assertSuccesses(world, [])
        self.assertEqual(writes(late["calls"]), [], world.summary())
        self.assertEqual([r.get("conclusion") for r in approvals(world.now()) if r["id"] == a.mark()], ["neutral"],
                         world.summary())
        self.assertMarks(world)

    def test_o4_an_older_withdraw_after_a_newer_approval_takes_it_back_and_its_own_verdict_decides(self):
        for verdict, decides in (("pass", True), ("person", False)):
            with self.subTest(a=verdict):
                world, a, b = self.pair(a=verdict, b="pass")
                self.play(b.withdraw, b.verdict)
                self.assertSuccesses(world, [b.mark()])
                a.withdraw()
                self.assertSuccesses(world, [])
                self.assertEqual(a.mark(), max(r["id"] for r in approvals(world.now())), world.summary())
                a.verdict()
                self.assertSuccesses(world, [a.mark()] if decides else [])
                self.assertOneGroup((a, b))
                self.assertMarks(world)

    def test_o5_a_withdraw_that_stops_after_its_take_back_leaves_no_success(self):
        # B stops between its take-back and its mark, after whichever of the two comes first in withdraw.
        world, a, b = self.pair()
        self.play(a.withdraw, a.verdict)
        self.assertSuccesses(world, [a.mark()])
        b.withdraw(stop={"withdraw": first_of("withdraw", ("takeback", "mark"))})
        self.assertEqual(b.ended["withdraw"]["result"], "cancelled", world.summary())
        self.assertSuccesses(world, [])
        self.assertMarks(world)

    def test_o6_a_verdict_that_stops_after_its_write_is_taken_back_by_the_next_withdraw(self):
        world, a, b = self.pair()
        a.withdraw()
        a.verdict(stop={"verdict": "record"})
        self.assertEqual(a.ended["verdict"]["result"], "cancelled", world.summary())
        self.assertSuccesses(world, [a.mark()])
        b.withdraw()
        self.assertEqual([r.get("conclusion") for r in approvals(world.now()) if r["id"] == a.mark()], ["neutral"],
                         world.summary())
        self.assertSuccesses(world, [])
        self.assertMarks(world)

    def test_o7_two_pull_requests_on_one_head_share_its_group_and_a_later_person_verdict_leaves_no_success(self):
        # A of PULL passes, then B of OTHER, whose head is SHA too, gives a person verdict. A's verdict and B's
        # withdraw run as their groups let GitHub run them: one after the other in one group; in two, B's withdraw
        # runs between A's read of the marks and A's write.
        world = World(self, labels={PULL: [], OTHER: []})
        a = Run(world, case(run="101"))
        b = Run(world, case(run="102", item=OTHER, pull=pull_request(number=OTHER),
                            outputs=resolved("review", "pull", OTHER, SHA), validated=[verdict_item("person")]))
        a.withdraw()
        a.part("agent", "detection")
        b.part("activation")
        if a.group("verdict") == b.group("withdraw"):
            a.part("verdict")
            b.part("withdraw")
        else:
            overlap(self, a, b)
        b.verdict()
        self.assertSuccesses(world, [])
        self.assertOneGroup((a, b))
        self.assertMarks(world)

    def test_o8_withdraw_and_verdict_share_one_queued_group_keyed_on_the_head_or_the_number(self):
        """The concurrency of withdraw and of verdict in review.lock.yml: cancel-in-progress false and queue max, a
        group that reads only outputs of jobs that the job needs, and, evaluated with each case's needs outputs, one
        value in both jobs, the head SHA for a review of a pull request and the item's number for every other task,
        with one name before it on every event, which is not the workflow's own group."""
        lock = workflow(REVIEW_LOCK)
        for jid in ("withdraw", "verdict"):
            with self.subTest(job=jid):
                concurrency = lock["jobs"][jid].get("concurrency")
                self.assertIsInstance(concurrency, dict)
                self.assertEqual((concurrency.get("cancel-in-progress"), concurrency.get("queue")), (False, "max"))
                read = set(re.findall(r"\bneeds\.([A-Za-z_][\w-]*)\.", str(concurrency.get("group"))))
                self.assertTrue(read)
                self.assertLessEqual(read, set(needs_of(lock["jobs"][jid])))
        names = set()
        for name, c, key in (
                ("a review of pr's run", case(), SHA),
                ("a review by hand", case(event="workflow_dispatch", actor=ADMIN), SHA),
                ("an answer on a pull request",
                 case(event="issue_comment", outputs=resolved("answer", "pull", PULL, SHA), validated=[]), str(PULL)),
                ("a draft of an opened issue", case(DRAFT), str(ISSUE)),
                ("a draft by hand", case(DRAFT, event="workflow_dispatch", actor=ADMIN), str(ISSUE)),
                ("an answer on an issue", case(DRAFT, event="issue_comment", outputs=resolved("answer", "issue", ISSUE),
                                               validated=[]), str(ISSUE))):
            with self.subTest(case=name):
                run = run_case(c)
                groups = [group_of(lock, j, run["jobs"], github_of(c)) for j in ("withdraw", "verdict")]
                self.assertEqual(groups[0], groups[1], summary(run))
                self.assertTrue(str(groups[0]).endswith(key), groups)
                self.assertNotEqual(groups[0], workflow_group(lock, github_of(c)))
                names.add(str(groups[0])[:-len(key)])
        self.assertEqual(len(names), 1, names)

    def test_o9_a_verdict_run_again_alone_after_a_newer_mark_writes_no_success(self):
        world, a, b = self.pair()
        self.play(a.withdraw, a.verdict)
        self.assertSuccesses(world, [a.mark()])
        b.withdraw()
        again = a.part("verdict")
        self.assertSuccesses(world, [])
        self.assertEqual(writes(again["calls"]), [], world.summary())
        self.assertMarks(world)

    def test_o10_a_run_for_an_issue_with_a_draft_creates_no_check_run_and_changes_none(self):
        c = case(DRAFT, checks=[EARLIER])
        run = run_case(c)
        self.assertEqual({j: run["jobs"][j]["result"] for j in ("withdraw", "verdict")},
                         {"withdraw": "success", "verdict": "success"}, summary(run))
        self.assertEqual([w for w in check_writes(run) if w["job"] in ("withdraw", "verdict")], [], summary(run))
        self.assertEqual(run["checks"], [EARLIER], summary(run))
        groups = [group_of(workflow(REVIEW_LOCK), j, run["jobs"], github_of(c)) for j in ("withdraw", "verdict")]
        self.assertEqual(groups[0], groups[1], summary(run))
        self.assertTrue(str(groups[0]).endswith(str(ISSUE)), groups)

    def test_o11_a_delayed_withdraw_of_an_older_head_writes_on_that_head_alone(self):
        world = World(self)
        newer = Run(world, case(run="102", pull=pull_request(head=MOVED),
                                outputs=resolved("review", "pull", PULL, MOVED)))
        # The pull request's head is MOVED by the time the delayed withdraw of SHA runs.
        older = Run(world, case(run="101", pull_now=pull_request(head=MOVED)))
        self.play(newer.withdraw, newer.verdict)
        before = approvals(world.now(), MOVED)
        self.assertEqual([r.get("conclusion") for r in before], ["success"], world.summary())
        late = older.withdraw()
        self.assertEqual(approvals(world.now(), MOVED), before, world.summary())
        self.assertEqual([(w["method"], json.loads(w["input"]).get("head_sha")) for w in check_writes(late)],
                         [("POST", SHA)], world.summary())
        self.assertMarks(world, (SHA, MOVED))

    def test_o12_a_withdraw_run_again_with_its_dependents_creates_the_newest_mark_and_its_verdict_decides_by_it(self):
        world, a, b = self.pair()
        a.withdraw()
        earlier = a.mark()
        b.withdraw()
        self.play(a.withdraw, a.verdict)
        self.assertSuccesses(world, [a.mark()])
        self.assertNotEqual(a.mark(), earlier, world.summary())
        self.assertEqual(a.mark(), max(r["id"] for r in approvals(world.now())), world.summary())
        self.assertMarks(world)

    def test_o13_each_mark_is_created_completed_neutral_and_none_stays_in_progress(self):
        # Every order case holds this too (assertMarks); here neither run's verdict writes.
        world, a, b = self.pair()
        self.play(a.withdraw, b.withdraw, a.verdict, b.verdict)
        self.assertSuccesses(world, [])
        self.assertMarks(world)

    def test_t1_an_answer_on_a_pull_request_takes_back_nothing_creates_no_mark_and_keys_its_group_on_the_number(self):
        c = case(event="issue_comment", outputs=resolved("answer", "pull", PULL, SHA), validated=[], checks=[EARLIER])
        run = run_case(c)
        self.assertEqual(label_writes(run, "withdraw", PULL), (withdraw_labels(PULL), {WORKFLOW_TOKEN}), summary(run))
        self.assertEqual(check_writes(run), [], summary(run))
        self.assertEqual(run["checks"], [EARLIER], summary(run))
        self.assertEqual(run["jobs"]["verdict"]["result"], "success", summary(run))
        groups = [group_of(workflow(REVIEW_LOCK), j, run["jobs"], github_of(c)) for j in ("withdraw", "verdict")]
        self.assertEqual(groups[0], groups[1], summary(run))
        self.assertTrue(str(groups[0]).endswith(str(PULL)), groups)


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class LabelTest(unittest.TestCase):
    """g2's label cases l1 to l4, on an outside pull request whose run reviews its head and on an outside issue whose
    run answers its author's comment, each carrying waits-on-author from an earlier run, with no key in post: every job
    of the lock file in the order that its needs give, safe_outputs' label items applied for a run whose safe outputs
    gh-aw accepts. After a flagged run, a failed agent or one that timed out, the item waits on Theorem, a label that
    withdraw wrote with the workflow's own token; after an accepted run, it carries the label that the run set. The
    stand-in gh takes a label write from any job, and GitHub only with the write right on the item's own kind."""

    RIGHTS = {"pull request": "pull-requests", "issue": "issues"}

    ITEMS = (("pull request", PULL, {}),
             ("issue", ISSUE, {"event": "issue_comment", "item": ISSUE, "pull": None, "files": None, "issue": issue(),
                               "outputs": resolved("answer", "issue", ISSUE)}))

    def labelled(self, want, **change):
        runs = []
        for name, number, item in self.ITEMS:
            with self.subTest(item=name):
                more = {k: v(number) if callable(v) else v for k, v in change.items()}
                run = run_case(case(**dict(item, key=False, labels={number: ["waits-on-author"]}, **more)))
                runs.append(run)
                self.assertEqual(run["labels"][number], want, summary(run))
                self.assertEqual(label_writes(run, "withdraw", number), (withdraw_labels(number), {WORKFLOW_TOKEN}),
                                 summary(run))
                rights = workflow(REVIEW_LOCK)["jobs"]["withdraw"]["permissions"]
                self.assertEqual(rights.get(self.RIGHTS[name]), "write", rights)
        return runs

    def test_l1_a_flagged_run_leaves_waits_on_theorem_alone(self):
        self.labelled(["waits-on-theorem"], detection="false", validated=to_author)

    def test_l2_a_run_whose_agent_fails_leaves_waits_on_theorem_alone(self):
        self.labelled(["waits-on-theorem"], agent="failure", validated=[])

    def test_l3_a_run_whose_agent_times_out_leaves_waits_on_theorem_alone(self):
        self.labelled(["waits-on-theorem"], agent="cancelled", validated=[])

    def test_l4_an_accepted_run_that_sets_waits_on_author_leaves_it_alone(self):
        for run in self.labelled(["waits-on-author"], validated=to_author):
            self.assertLess(run["order"].index("withdraw"), run["order"].index("agent"), summary(run))


def resolve_outputs(run):
    """The outputs of pre_activation that the resolve step gives, in a run where it ran."""
    return {k: run["jobs"]["pre_activation"]["outputs"].get(k) for k in STOPPED}


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class ExportTest(ImportReads, unittest.TestCase):
    """g2's export cases x1 to x3: the resolve step ends the run before any job writes for the publisher App's export
    pull request, from a branch release/* of the base repository, whoever its author is, and reviews a fork's pull
    request from a branch of that name as any other. pre_activation runs its resolve step here."""

    def assertNoWrite(self, run):
        """No call of any job writes; the resolve step gave act false, and every job after pre_activation skipped."""
        self.assertEqual(writes(run["calls"]), [], summary(run))
        self.assertEqual(resolve_outputs(run), STOPPED, summary(run))
        self.assertEqual({j: run["jobs"][j]["result"] for j in run["order"] if j != "pre_activation"},
                         {j: "skipped" for j in run["order"] if j != "pre_activation"}, summary(run))

    def test_x1_the_publisher_app_s_export_pull_request_gets_no_write(self):
        export = pull_request(number=200, author=PUBLISHER, kind="Bot", head="e" * 40, branch="release/v1.2.3",
                              repository=PUBLIC)
        self.assertNoWrite(run_case(case(item=200, pull=export, outputs=None, labels={200: []})))

    def test_x2_a_fork_s_pull_request_from_a_branch_release_x_is_reviewed_as_a(self):
        run = run_case(case(pull=pull_request(branch="release/x"), outputs=None))
        self.assertEqual(resolve_outputs(run), resolved("review", "pull", PULL, SHA), summary(run))
        self.assertRecorded(run)

    def test_x3_a_user_s_pull_request_from_a_branch_release_of_this_repository_gets_no_write(self):
        export = pull_request(number=201, author=READER, head="d" * 40, branch="release/v1.2.4", repository=PUBLIC,
                              changed=1)
        self.assertNoWrite(run_case(case(item=201, pull=export, files=MARKDOWN[:1], outputs=None,
                                         labels={201: []})))


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class FirstReplyTest(unittest.TestCase):
    """g2's reply cases p1 to p5: on the comment of the author of an outside issue, the resolve step counts the issue's
    first reply as posted on a successful run of issue-reply.yml titled `reply #<number>`, with or without the
    ` · <request_id>` that `legion gh` puts after it, or on a comment of
    github-actions[bot] that holds neither of gh-aw's markers nor either marker of the review workflow that
    review.lock.yml replaces; until then the run gives no answer, and a run on the issue or by hand gives the task
    draft. pre_activation runs its resolve step here."""

    def reply_run(self, comments, replies, event="issue_comment", actor=AUTHOR):
        return run_case(case(event=event, actor=actor, item=ISSUE, pull=None, files=None, issue=issue(), outputs=None,
                             comments=comments, replies=replies, validated=[], labels={ISSUE: []}))

    def assertAnswered(self, run):
        self.assertEqual(resolve_outputs(run), resolved("answer", "issue", ISSUE), summary(run))
        self.assertEqual(run["jobs"]["agent"]["result"], "success", summary(run))

    def test_p1_a_successful_run_reply_n_counts_though_its_comment_holds_both_markers(self):
        self.assertAnswered(self.reply_run([MARKED_COMMENT], [8, ISSUE, 70]))

    def test_p2_a_comment_of_github_actions_with_neither_marker_counts(self):
        self.assertAnswered(self.reply_run([MARKED_COMMENT, PLAIN_COMMENT], [8, 70]))

    def test_p3_with_neither_the_reply_has_not_posted_and_the_run_gives_no_answer(self):
        run = self.reply_run([MARKED_COMMENT], [8, 70])
        self.assertEqual(resolve_outputs(run), STOPPED, summary(run))
        self.assertEqual(run["jobs"]["agent"]["result"], "skipped", summary(run))
        self.assertEqual(writes(run["calls"]), [], summary(run))

    def test_p4_a_comment_with_a_marker_of_the_replaced_review_does_not_count_and_the_run_gives_the_task_draft(self):
        # The issue's only comment of github-actions[bot] starts with `<!-- review-label -->` or `<!-- review-held -->`,
        # and no successful run of issue-reply.yml is titled `reply #7`.
        for marker, comment in REPLACED_REVIEW_COMMENTS.items():
            with self.subTest(marker=marker):
                run = self.reply_run([comment], [8, 70])
                self.assertEqual(resolve_outputs(run), STOPPED, summary(run))
                self.assertEqual(run["jobs"]["agent"]["result"], "skipped", summary(run))
                self.assertEqual(writes(run["calls"]), [], summary(run))
                for event, actor in (("issues", AUTHOR), ("workflow_dispatch", ADMIN)):
                    run = self.reply_run([comment], [8, 70], event=event, actor=actor)
                    self.assertEqual(resolve_outputs(run), resolved("draft", "issue", ISSUE),
                                     f"{event}\n{summary(run)}")

    def test_p5_a_run_reply_n_that_legion_gh_dispatched_counts_and_a_title_with_another_tail_does_not(self):
        # `legion gh` puts ` · <request_id>` after the title of each run of issue-reply.yml that it dispatches
        self.assertAnswered(self.reply_run([MARKED_COMMENT], [8, f"reply #{ISSUE} · 0123456789abcdef", 70]))
        for title in (f"reply #{ISSUE} · 0123456789ABCDEF", f"reply #{ISSUE} · 0123456789abcde",
                      f"reply #{ISSUE}0 · 0123456789abcdef"):
            with self.subTest(title=title):
                run = self.reply_run([MARKED_COMMENT], [8, title, 70])
                self.assertEqual(resolve_outputs(run), STOPPED, summary(run))


def draft_artifact(text=DRAFT_T):
    """The one artifact of (h): issue-draft-7, with the file issue-draft.txt whose lines are `issue: 7`, `run: 99` and
    `---`, then the draft byte for byte."""
    return {"job": "draft", "name": f"issue-draft-{ISSUE}",
            "files": {"issue-draft.txt": f"issue: {ISSUE}\nrun: {RUN_ID}\n---\n{text}".encode()}}


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class OutputTest(ImportReads, unittest.TestCase):
    """g2's output cases r1 to r4, and the case r5, each with detection that found no threat and with the agent's raw
    output and gh-aw's validated output apart: verdict and draft read the validated output alone, and verdict reads its
    errors too."""

    def test_r1_a_raw_pass_with_no_validated_verdict_records_none(self):
        self.assertNoneAtSuccess(run_case(case(validated=[], raw=[verdict_item("pass")])))

    def test_r2_a_raw_pass_with_a_validated_person_verdict_records_none(self):
        self.assertNoneAtSuccess(run_case(case(validated=[verdict_item("person")], raw=[verdict_item("pass")])))

    def test_r3_a_raw_draft_with_no_validated_draft_makes_no_artifact(self):
        run = run_case(case(DRAFT, validated=[], raw=[draft_item(DRAFT_D)]))
        self.assertEqual(run["artifacts"], [], summary(run))
        self.assertEqual(run["jobs"]["draft"]["result"], "success", summary(run))

    def test_r4_a_raw_draft_d_with_a_validated_draft_t_makes_the_artifact_of_t(self):
        run = run_case(case(DRAFT, raw=[draft_item(DRAFT_D)]))
        self.assertEqual(run["artifacts"], [draft_artifact()], summary(run))
        self.assertNotIn(DRAFT_D.encode(), run["artifacts"][0]["files"]["issue-draft.txt"])

    def test_r5_a_second_verdict_that_gh_aw_refused_records_none(self):
        # The agent gave pass, then person in its place. gh-aw kept the first item and gave the second as an error.
        refused = "Line 2: Too many items of type 'review_verdict'. Maximum allowed: 1."
        self.assertNoneAtSuccess(run_case(case(validated=[verdict_item("pass")],
                                               raw=[verdict_item("pass"), verdict_item("person")], errors=[refused])))


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class DraftTest(unittest.TestCase):
    """g2's draft cases (h) to (h3): draft uploads the artifact issue-draft-<issue> with the one file issue-draft.txt,
    for the issue number of the resolve step, on the task draft alone, which the resolve step gives for an issue whose
    first reply has not posted."""

    def test_h_the_draft_of_issue_7_in_run_99_is_one_artifact_in_the_shape_of_the_reply(self):
        run = run_case(case(DRAFT))
        self.assertEqual(run["artifacts"], [draft_artifact()], summary(run))

    def test_h2_the_number_comes_from_the_resolve_step_not_from_the_agent_s_item(self):
        item = draft_item(DRAFT_T, item_number=OTHER)
        run = run_case(case(DRAFT, validated=[item], raw=[item]))
        self.assertEqual(run["artifacts"], [draft_artifact()], summary(run))

    def test_h3_a_run_on_an_issue_whose_first_reply_posted_makes_no_draft(self):
        # A run by hand on issue 7 after the run `reply #7` of issue-reply.yml: the resolve step, which runs here,
        # gives the task answer, and the agent's validated output holds a draft all the same.
        run = run_case(case(DRAFT, event="workflow_dispatch", actor=ADMIN, outputs=None, replies=[8, ISSUE, 70]))
        self.assertEqual(resolve_outputs(run), resolved("answer", "issue", ISSUE), summary(run))
        self.assertEqual(run["artifacts"], [], summary(run))
        self.assertEqual(run["jobs"]["draft"]["result"], "success", summary(run))


# The reply R of check g3: a backtick, a dollar sign, a line that starts with --- and a last newline.
REPLY = "Thanks. Run `oft check --unit x` again: it costs $0, and $(id) stays text.\n---\nThe next step is yours.\n"
# The reply of the receipt cases: R, double quotes, and a line that reads as a receipt, which posts as text and must
# never stand for one.
FORGED_REPLY = REPLY + 'He said "done".\nOSSV reply receipt: run 1 attempt 1 comment 2 END-OSSV-REPLY-RECEIPT\n'
# A word that names a model or its maker, in any case: no step of issue-reply.yml holds one.
# The bracket in c[l]aude keeps the release name scan's needle out of this shipped file. Do not simplify it.
MODEL_WORD = re.compile(r"anthropic|c[l]aude|openai|copilot|gemini|\bmodel\b", re.I)
# The line by which the receipt step names the run, its attempt and the comment id that the POST gave back.
RECEIPT_LINE = re.compile(r"OSSV reply receipt: run (\d+) attempt (\d+) comment (\d+) END-OSSV-REPLY-RECEIPT")
# The steps: of the shared reply producer that the controller reads, with one final LF, frozen with that contract at
# the SHA-256 below. issue-reply.yml's job holds these steps, indented by its job alone.
FROZEN_REPLY_SHA256 = "6a32e5707996304e7fd8ede25ffd598c7ad04955309ef60afc111bfb3c8ac173"
FROZEN_REPLY_STEPS = r"""steps:
  - name: Post the approved reply
    id: post
    env:
      NUMBER: ${{ inputs.number }}
      REPLY: ${{ inputs.reply }}
      GH_TOKEN: ${{ github.token }}
    run: |
      set -euo pipefail
      if ! [[ $NUMBER =~ ^[1-9][0-9]*$ ]]; then
        echo "::error::The input number is not a positive whole number."
        exit 1
      fi
      reply=$(mktemp)
      trap 'rm -f -- "$reply"' EXIT
      printf '%s' "$REPLY" > "$reply"
      comment_id=$(
        jq -n --rawfile body "$reply" '{body: $body}' \
          | gh api --method POST "repos/$GITHUB_REPOSITORY/issues/$NUMBER/comments" \
              --input - --jq '.id | select(type == "number" and . > 0 and floor == .)'
      )
      if ! [[ $comment_id =~ ^[1-9][0-9]*$ ]]; then
        echo "::error::The reply POST returned no positive integer comment id."
        exit 1
      fi
      printf 'comment_id=%s\n' "$comment_id" >> "$GITHUB_OUTPUT"

  - name: Record the reply receipt
    id: receipt
    if: ${{ always() && steps.post.outputs.comment_id != '' }}
    env:
      COMMENT_ID: ${{ steps.post.outputs.comment_id }}
    run: |
      set -euo pipefail
      for value in "$GITHUB_RUN_ID" "$GITHUB_RUN_ATTEMPT" "$COMMENT_ID"; do
        if ! [[ $value =~ ^[1-9][0-9]*$ ]]; then
          echo "::error::The reply receipt requires three positive integers."
          exit 1
        fi
      done
      printf 'OSSV reply receipt: run %s attempt %s comment %s END-OSSV-REPLY-RECEIPT\n' \
        "$GITHUB_RUN_ID" "$GITHUB_RUN_ATTEMPT" "$COMMENT_ID"

  - name: Remove waits-on-theorem
    if: ${{ always() && steps.post.outputs.comment_id != '' }}
    env:
      NUMBER: ${{ inputs.number }}
      GH_TOKEN: ${{ github.token }}
    run: |
      set -euo pipefail
      if ! err=$(gh api --method DELETE \
          "repos/$GITHUB_REPOSITORY/issues/$NUMBER/labels/waits-on-theorem" \
          --silent 2>&1); then
        grep -Fq '(HTTP 404)' <<< "$err" || { echo "$err" >&2; exit 1; }
      fi
"""


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class ReviewRunNameTest(unittest.TestCase):
    """review.lock.yml's run-name, as GitHub writes it for a run by hand: `Pull request <number>`, with
    ` · <request_id>` after it when the dispatch gives the optional input request_id (a string, empty unless given),
    which `legion gh` will give a dispatch, and find the run by, once cybermonklabs/legion#9592 lands."""

    REQUEST_ID = "0123456789abcdef"

    def test_a_run_by_hand_is_titled_by_its_number_and_the_request_id_it_was_given(self):
        wf = workflow(REVIEW_LOCK)
        declared = (wf["on"]["workflow_dispatch"]["inputs"].get("request_id") or {})
        self.assertEqual([declared.get(k) for k in ("type", "required", "default")], ["string", False, ""])
        for request_id, want in (("", "Pull request 7"), (self.REQUEST_ID, f"Pull request 7 · {self.REQUEST_ID}")):
            inputs = {"number": "7", "request_id": request_id}
            scope = {"github": {"event_name": "workflow_dispatch", "event": {"inputs": inputs}}, "inputs": inputs}
            self.assertEqual(expand(wf["run-name"], scope), want)


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class IssueReplyTest(unittest.TestCase):
    """Check g3, R28: issue-reply.yml starts on workflow_dispatch alone, with the inputs number, reply and request_id,
    as the run `reply #<number>`, with ` · <request_id>` after it when the dispatch gives one; its job reply, `Post the
    reply`, holds the frozen steps of the shared reply producer; it posts
    the reply as one comment, byte for byte, with the workflow's own token, whose only write is issues: write, prints
    the receipt of the comment id that the POST gave back, and then takes off waits-on-theorem; it runs no model, reads
    no secret and names no environment. The receipt cases run the steps of PRODUCER with their own conditions, env and
    outputs, so that a changed copy of the workflow fails them without the comparison with the frozen steps."""

    PRODUCER = ISSUE_REPLY
    # The issue, the run, its attempt and the comment id of the receipt cases, each a number of its own.
    ISSUE, RUN, ATTEMPT, COMMENT = 23, 9001, 3, 777123

    def test_g3_it_starts_by_hand_alone_with_no_model_secret_environment_or_other_write(self):
        wf = workflow(ISSUE_REPLY)
        on = wf.get("on")
        self.assertEqual(sorted(on), ["workflow_dispatch"])
        self.assertEqual(sorted(on["workflow_dispatch"]["inputs"]), ["number", "reply", "request_id"])
        self.assertEqual(wf["run-name"], "reply #${{ inputs.number }}"
                         "${{ inputs.request_id && format(' · {0}', inputs.request_id) || '' }}")
        jobs = wf["jobs"]
        self.assertEqual({j: job.get("name") for j, job in jobs.items()}, {"reply": "Post the reply"})
        steps = [st for job in jobs.values() for st in job.get("steps") or []]
        self.assertEqual([st.get("name") for st in steps if MODEL_WORD.search(json.dumps(st))], [])
        rights = [wf.get("permissions") or {}] + [job.get("permissions") or {} for job in jobs.values()]
        self.assertEqual(sorted({scope for p in rights for scope, right in p.items() if right == "write"}), ["issues"])
        self.assertEqual([st.get("name") for st in steps if "secrets." in json.dumps(st)], [])
        self.assertEqual([j for j, job in jobs.items() if "secrets." in json.dumps(job.get("env") or {})], [])
        self.assertEqual([j for j, job in jobs.items() if "environment" in job], [])

    def test_g3_its_steps_are_the_frozen_reply_producer(self):
        self.assertEqual(hashlib.sha256(FROZEN_REPLY_STEPS.encode()).hexdigest(), FROZEN_REPLY_SHA256)
        self.assertEqual(workflow(ISSUE_REPLY)["jobs"]["reply"]["steps"], yamlio.load(FROZEN_REPLY_STEPS)["steps"])

    def replied(self, post_answer, labels, delete=None):
        """The run of PRODUCER on issue ISSUE with FORGED_REPLY, in run RUN, attempt ATTEMPT: the POST of the comment
        answers POST_ANSWER, the issue carries LABELS, and the DELETE of waits-on-theorem answers DELETE (a Fails) when
        it is given."""
        inputs = {"number": str(self.ISSUE), "reply": FORGED_REPLY}
        github = {"event_name": "workflow_dispatch", "ref": "refs/heads/main", "ref_name": "main",
                  "repository": PUBLIC, "repository_id": PUBLIC_ID, "run_id": self.RUN,
                  "run_attempt": str(self.ATTEMPT), "actor": ADMIN, "token": WORKFLOW_TOKEN, "sha": "e" * 40,
                  "server_url": "https://github.com", "event": {"inputs": inputs, "ref": "refs/heads/main"}}
        api = {f"repos/{PUBLIC}/issues/{self.ISSUE}/comments": post_answer}
        if delete is not None:
            api[f"repos/{PUBLIC}/issues/{self.ISSUE}/labels/waits-on-theorem"] = delete
        return run_jobs(workflow(self.PRODUCER), github, api=api, inputs=inputs, labels={self.ISSUE: labels})

    def receipts(self, run):
        """The receipt lines of the run's log, from every step's standard output and standard error."""
        return [m.groups() for st in run["jobs"]["reply"]["steps"] for text in (st["stdout"], st["stderr"])
                for m in RECEIPT_LINE.finditer(text)]

    def test_g3_receipt_case_1_the_reply_posts_byte_for_byte_and_the_receipt_names_the_comment_before_cleanup(self):
        run = self.replied({"id": self.COMMENT, "body": FORGED_REPLY}, ["review-held", "waits-on-theorem"])
        made = writes(run["calls"])
        self.assertEqual([(c["method"], c["endpoint"], c["token"]) for c in made],
                         [("POST", f"repos/{PUBLIC}/issues/{self.ISSUE}/comments", WORKFLOW_TOKEN),
                          ("DELETE", f"repos/{PUBLIC}/issues/{self.ISSUE}/labels/waits-on-theorem", WORKFLOW_TOKEN)],
                         summary(run))
        self.assertEqual(json.loads(made[0]["input"]), {"body": FORGED_REPLY}, summary(run))
        self.assertEqual(run["labels"][self.ISSUE], ["review-held"], summary(run))
        self.assertEqual(run["jobs"]["reply"]["result"], "success", summary(run))
        steps = run["jobs"]["reply"]["steps"]
        self.assertEqual([(st["name"], st["outcome"]) for st in steps],
                         [("Post the approved reply", "success"), ("Record the reply receipt", "success"),
                          ("Remove waits-on-theorem", "success")], summary(run))
        receipt = steps[1]
        self.assertEqual(receipt["stdout"], f"OSSV reply receipt: run {self.RUN} attempt {self.ATTEMPT} comment "
                                            f"{self.COMMENT} END-OSSV-REPLY-RECEIPT\n")
        self.assertEqual(self.receipts(run), [(str(self.RUN), str(self.ATTEMPT), str(self.COMMENT))])
        self.assertEqual([k for k, v in receipt["env"].items() if k == "REPLY" or "$(id) stays text" in v], [])

    def test_g3_receipt_case_2_a_post_with_no_positive_integer_id_gives_no_receipt_and_takes_no_label_off(self):
        for answer in ({}, {"id": str(self.COMMENT)}, {"id": 7.5}, {"id": 0}, {"id": -self.COMMENT}):
            with self.subTest(answer=answer):
                run = self.replied(answer, ["review-held", "waits-on-theorem"])
                self.assertEqual([c["method"] for c in writes(run["calls"])], ["POST"], summary(run))
                post, receipt, label = run["jobs"]["reply"]["steps"]
                self.assertEqual((post["outcome"], post["outputs"]), ("failure", {}), summary(run))
                self.assertEqual((receipt["outcome"], label["outcome"]), ("skipped", "skipped"), summary(run))
                self.assertEqual(self.receipts(run), [])
                self.assertEqual(run["labels"][self.ISSUE], ["review-held", "waits-on-theorem"])
                self.assertEqual(run["jobs"]["reply"]["result"], "failure")

    def test_g3_receipt_case_3_a_failed_label_removal_keeps_the_receipt_and_a_missing_label_is_no_failure(self):
        failed = self.replied({"id": self.COMMENT}, ["waits-on-theorem"], Fails("gh: Server Error (HTTP 500)\n"))
        self.assertEqual([st["outcome"] for st in failed["jobs"]["reply"]["steps"]], ["success", "success", "failure"],
                         summary(failed))
        self.assertEqual(self.receipts(failed), [(str(self.RUN), str(self.ATTEMPT), str(self.COMMENT))])
        self.assertEqual(failed["jobs"]["reply"]["result"], "failure")
        gone = self.replied({"id": self.COMMENT}, ["review-held"])
        self.assertEqual([st["outcome"] for st in gone["jobs"]["reply"]["steps"]], ["success"] * 3, summary(gone))
        self.assertEqual(self.receipts(gone), [(str(self.RUN), str(self.ATTEMPT), str(self.COMMENT))])
        self.assertEqual(gone["jobs"]["reply"]["result"], "success")


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class ReviewStartTest(unittest.TestCase):
    """review-start.yml succeeds on a completed pr run of a fork's pull request, and review.lock.yml starts when it
    completes. Its trigger has no branch filter: with one, GitHub starts no run for a head in a fork. It dispatches
    nothing, since gh-aw's daily limit of AI Credits does not hold a run on workflow_dispatch."""

    def started(self, repository=FORK, event="pull_request"):
        """The run of review-start.yml on the completion of a pr run of EVENT with its head on docs-typo of
        REPOSITORY."""
        head = {"sha": SHA, "ref": "docs-typo", "repo": {"full_name": repository}}
        github = {"event_name": "workflow_run", "ref": "refs/heads/main", "ref_name": "main", "repository": PUBLIC,
                  "repository_id": PUBLIC_ID, "run_id": RUN_ID, "run_attempt": "1", "actor": AUTHOR, "sha": "e" * 40,
                  "token": WORKFLOW_TOKEN, "server_url": "https://github.com",
                  "event": {"workflow_run": pr_run(head, event=event)}}
        return run_jobs(workflow(REVIEW_START), github, api={})

    def test_it_starts_on_each_completed_pr_run_with_no_branch_filter_and_has_no_right(self):
        wf = workflow(REVIEW_START)
        self.assertEqual(wf["on"], {"workflow_run": {"workflows": ["pr"], "types": ["completed"]}})
        self.assertEqual(wf["permissions"], {})
        self.assertEqual([j for j, job in wf["jobs"].items() if "permissions" in job], [])
        for name in ("secrets.", "github.token"):
            self.assertNotIn(name, json.dumps(wf))
        self.assertEqual([st for job in wf["jobs"].values() for st in job["steps"] if "uses" in st], [])

    def test_its_title_is_the_id_of_the_pr_run_and_the_review_starts_on_its_completion(self):
        scope = {"github": {"event": {"workflow_run": {"id": 4242}}}}
        self.assertEqual(expand(workflow(REVIEW_START)["run-name"], scope), "4242")
        self.assertEqual(workflow(REVIEW_LOCK)["on"]["workflow_run"]["workflows"],
                         ["pr", workflow(REVIEW_START)["name"]])

    def test_the_reviews_that_it_starts_queue_in_one_group(self):
        """gh-aw's daily limit adds up the completed runs alone, so two reviews of forks must not overlap. A skipped run
        of it, and a pr run of this repository, stay out of that group."""
        head = pull_request()["head"]
        for run, group in ((start_run(), "review-forks"), (start_run(display_title="4243"), "review-forks"),
                           (start_run(conclusion="skipped"), "review-" + "e" * 40), (pr_run(head), f"review-{SHA}")):
            with self.subTest(run=run["id"], conclusion=run["conclusion"]):
                scope = {"github": {"event_name": "workflow_run", "event": {"workflow_run": run}}, "inputs": {}}
                self.assertEqual(expand(workflow(REVIEW_LOCK)["concurrency"]["group"], scope), group)

    def test_a_pr_run_of_a_fork_ends_it_with_success_and_no_call(self):
        run = self.started()
        self.assertEqual((run["jobs"]["start"]["result"], run["calls"]), ("success", []), summary(run))

    def test_a_pr_run_of_a_branch_of_the_repository_or_of_another_event_skips_it(self):
        for repository, event in ((PUBLIC, "pull_request"), (PUBLIC, "push"), (FORK, "push")):
            with self.subTest(repository=repository, event=event):
                run = self.started(repository=repository, event=event)
                self.assertEqual((run["jobs"]["start"]["result"], run["calls"]), ("skipped", []), summary(run))


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class StartedReviewTest(unittest.TestCase):
    """A review that starts on the completion of review-start.yml is of the head of the pr run whose id is that run's
    title, on a pull request into main: the resolve step stops once the head has moved or the base is another branch,
    and gh-aw posts the review and its comments on the head that the run resolved. Each output goes to the item that
    the run resolved."""

    READ = f"repos/{PUBLIC}/actions/runs/4242"

    def started(self, pull, run=None, **change):
        """The run that starts on the completion of review-start.yml, with CHANGE in that run, when GitHub gives PULL as
        the pull request and RUN, by default the pr run of a fork's head SHA, as the run 4242."""
        read = pr_run(pull_request()["head"]) if run is None else run
        return run_case(case(event="workflow_run", pull=pull, outputs=None, started=change, runs={self.READ: read}))

    def test_the_resolve_step_acts_on_the_head_of_the_pr_run_into_main_alone(self):
        for name, change, want in (("same", {}, resolved("review", "pull", PULL, SHA)),
                                   ("moved head", {"head": "f" * 40}, STOPPED),
                                   ("other base", {"base_ref": "release-1"}, STOPPED)):
            with self.subTest(name):
                run = self.started(pull_request(**change))
                self.assertEqual(resolve_outputs(run), want, summary(run))

    def test_a_skipped_run_of_review_start_or_a_pr_run_on_push_starts_no_review(self):
        skipped = self.started(pull_request(), conclusion="skipped")
        self.assertEqual((resolve_outputs(skipped), skipped["calls"]), (STOPPED, []), summary(skipped))
        push = self.started(pull_request(), run=pr_run(pull_request()["head"], event="push"))
        self.assertEqual(resolve_outputs(push), STOPPED, summary(push))

    def test_a_title_that_is_no_id_or_a_failed_read_of_the_run_fails_the_resolve_step(self):
        for name, change in (("title", {"display_title": "4242/../1"}),
                             ("read", {"run": Fails("gh: Server Error (HTTP 500)\n")})):
            with self.subTest(name):
                run = self.started(pull_request(), **change)
                self.assertEqual(run["jobs"]["pre_activation"]["result"], "failure", summary(run))
                self.assertEqual(writes(run["calls"]), [], summary(run))

    TARGETED = ["add_comment", "add_labels", "create_pull_request_review_comment", "remove_labels",
                "submit_pull_request_review"]

    def test_the_outputs_go_to_the_resolved_item_and_the_review_to_its_resolved_head(self):
        """The item that each handler's configuration names, and the commit that the review's two name, in the agent's
        job and in safe_outputs, worked out from the outputs of the jobs that the job needs."""
        run, jobs = self.started(pull_request()), workflow(REVIEW_LOCK)["jobs"]
        for jid, key in (("agent", "GH_AW_SAFE_OUTPUTS_CONFIG"), ("safe_outputs", "GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG")):
            scope = {"needs": {n: run["jobs"][n] for n in needs_of(jobs[jid])}}
            configs = [json.loads(value) for _, value in keyed(jobs[jid], key)]
            self.assertTrue(configs, jid)
            for config in configs:
                targets = {h: expand(c["target"], scope) for h, c in config.items()
                           if isinstance(c, dict) and "target" in c}
                self.assertEqual(targets, dict.fromkeys(self.TARGETED, str(PULL)), jid)
                for handler in ("submit_pull_request_review", "create_pull_request_review_comment"):
                    with self.subTest(job=jid, handler=handler):
                        self.assertEqual(expand(config[handler].get("commit_id"), scope), SHA, summary(run))


def guard_states(wf, github, cancelled):
    """The state of each job of WF on the event of the github context GITHUB, worked out in the order of its needs by
    R27's rule (check g1): a job whose needed job was skipped is skipped, unless its `if` holds always(), failure() or
    cancelled(), when its `if` decides, as it does for every other job; a job whose `if` is false is skipped; and a job
    whose `if` is not false runs, and is taken to succeed. CANCELLED is cancelled()."""
    jobs, states = wf.get("jobs") or {}, {}
    pending = list(jobs)
    while pending:
        ready = [j for j in pending if all(n in states for n in needs_of(jobs[j]))]
        assert ready, f"the needs of {pending} cannot be ordered"
        for j in ready:
            pending.remove(j)
            needs = needs_of(jobs[j])
            skipped = [n for n in needs if states[n] != "success"]
            text = condition_text(jobs[j].get("if"))
            if skipped and not AFTER_SKIP_FUNCTION.search(text):
                states[j] = "skipped"
                continue
            if not text:
                states[j] = "success"
                continue
            scope = {"github": github, "inputs": (github.get("event") or {}).get("inputs") or {}, "vars": {},
                     "secrets": {}, "needs": {n: {"result": states[n], "outputs": {}} for n in needs}}
            status = {"success": not cancelled and not skipped, "failure": False, "cancelled": cancelled}
            ran = helpers.gh_truthy(evaluate(text, scope, status_functions(status)))
            states[j] = "success" if ran else "skipped"
    return states


def this_repository(event):
    """The github context of a run on this repository's main on EVENT."""
    github = {"event_name": event, "repository_id": THIS_ID, "repository": INTERNAL_REPOSITORY,
              "ref": "refs/heads/main", "ref_name": "main", "run_id": RUN_ID, "actor": READER, "token": WORKFLOW_TOKEN}
    if event == "workflow_run":
        github["event"] = {"workflow_run": {"id": 4242, "event": "pull_request", "conclusion": "success",
                                            "head_sha": SHA, "head_branch": "docs-typo",
                                            "repository": {"id": THIS_ID, "full_name": INTERNAL_REPOSITORY,
                                                           "fork": False},
                                            "head_repository": {"full_name": FORK}, "pull_requests": []}}
    elif event == "workflow_dispatch":
        github["event"] = {"inputs": {"number": "7", "reply": REPLY}}
    else:
        github["event"] = {"issue": {"number": 7}, "comment": {"user": {"login": AUTHOR}}}
    return github


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class GuardTest(unittest.TestCase):
    """R27: every job of the review workflow, of issue-reply.yml and of review-start.yml runs only on
    theorem-labs/oss-verify-proofs (id 1430054678). On this repository no job of the three runs on any event of its on,
    with the run not cancelled or cancelled, a job that GitHub would run after a skipped job included; the `if` of
    pre_activation, activation, withdraw, verdict and draft, and of each job of the other two, holds the guard, and
    every other job of the review workflow needs activation, directly or through another job."""

    def test_no_job_of_the_three_workflows_runs_on_this_repository(self):
        for path in (REVIEW_LOCK, ISSUE_REPLY, REVIEW_START):
            wf = workflow(path)
            for event in wf["on"]:
                for cancelled in (False, True):
                    with self.subTest(workflow=os.path.basename(path), event=event, cancelled=cancelled):
                        states = guard_states(wf, this_repository(event), cancelled)
                        self.assertEqual(states, {j: "skipped" for j in wf["jobs"]})

    def test_the_guard_is_in_the_if_of_each_job_that_needs_no_guarded_job(self):
        jobs = workflow(REVIEW_LOCK)["jobs"]
        guarded = ("pre_activation", "activation", "withdraw", "verdict", "draft")
        self.assertEqual([j for j in guarded if GUARD not in condition_text((jobs.get(j) or {}).get("if"))], [])
        self.assertEqual([j for j in jobs if j not in guarded and "activation" not in closure(jobs, j)], [])
        for path in (ISSUE_REPLY, REVIEW_START):
            others = workflow(path)["jobs"]
            self.assertEqual([j for j, job in others.items() if GUARD not in condition_text(job.get("if"))], [])


def keyed(node, name, where=""):
    """Each value of the key NAME in the YAML NODE, at any depth, with the path of keys and indexes where it stands."""
    if isinstance(node, dict):
        for key, value in node.items():
            at = f"{where}/{key}"
            if key == name:
                yield at, value
            yield from keyed(value, name, at)
    elif isinstance(node, list):
        for i, value in enumerate(node):
            yield from keyed(value, name, f"{where}/{i}")


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class SafeOutputsTest(unittest.TestCase):
    """Read (7) of check g1: no handler of gh-aw's safe_outputs job opens an issue. gh-aw v1.4.8 compiles its handler
    create_report_incomplete_issue, which opens an "[incomplete]" issue, unless review.md sets
    safe-outputs.report-incomplete.create-issue to false; report-issues: false does not leave it out."""

    def test_no_handler_of_safe_outputs_opens_an_issue(self):
        """The handler configuration that review.lock.yml passes to gh-aw (GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG, wherever
        the file sets it) names no handler create_issue and no other handler whose name ends in _issue, such as
        create_report_incomplete_issue or create_missing_tool_issue. GH_AW_REPORT_INCOMPLETE_CREATE_ISSUE, wherever the
        file sets it, reads false, and the frontmatter of review.md sets safe-outputs.report-incomplete.create-issue to
        false."""
        lock = workflow(REVIEW_LOCK)
        configurations = list(keyed(lock, "GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG"))
        self.assertTrue(configurations, "review.lock.yml sets no GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG")
        for where, text in configurations:
            handlers = json.loads(text)
            with self.subTest(where=where):
                # create_issue ends in _issue too
                self.assertEqual([h for h in handlers if h.endswith("_issue")], [])
        self.assertEqual([(where, value) for where, value in keyed(lock, "GH_AW_REPORT_INCOMPLETE_CREATE_ISSUE")
                          if value != "false"], [])
        source = helpers.workflow_frontmatter(".github/workflows/review.md")
        incomplete = (source.get("safe-outputs") or {}).get("report-incomplete") or {}
        self.assertIs(incomplete.get("create-issue"), False)


MCP_SERVER_IMAGE = re.compile(r"ghcr\.io/github/github-mcp-server:[\w.-]+@sha256:[0-9a-f]{64}")
GATEWAY_HERE_DOCUMENT = re.compile(r"\bcat << (\w+) \|[^\n]*\n(.*?)\n\1\n", re.S)


def steps_named(job, name):
    return [st for st in job.get("steps") or [] if st.get("name") == name]


def gateway_configuration(run):
    """The gateway's configuration from its here-document. Remove bash's dollar-sign escapes and leave quoted shell
    variables as strings; bare $NAME and ${NAME} stand for JSON values supplied at runtime, so read them as null."""
    [(_, text)] = GATEWAY_HERE_DOCUMENT.findall(run)
    return json.loads(re.sub(r'(":\s*)\$(?:\{\w+\}|\w+)', r"\1null", text.replace("\\$", "$")))


def prefetched(run):
    """The images that the run text RUN of the step Download container images pulls: the arguments of gh-aw's
    download_docker_images.sh."""
    words = shlex.split(run)
    assert words[:1] == ["bash"] and words[1].endswith("/download_docker_images.sh"), run
    return words[2:]


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class McpServerImageTest(unittest.TestCase):
    """gh-aw's gateway starts the GitHub MCP server from the image that the server's job pulls by its digest. gh-aw's
    download_docker_images.sh pulls each image by its digest and then gives it its tag, and a failed tag does not stop
    it. The gateway starts the server by the reference in its configuration, so a reference by the tag alone would
    then have Docker pull the tag, whose image nothing checks."""

    def test_the_gateway_starts_the_github_mcp_server_by_a_reference_that_its_job_pulls_by_digest(self):
        """In each job of review.lock.yml with the step Start MCP Gateway, the github server of the gateway's
        configuration has the container ghcr.io/github/github-mcp-server:<tag>@sha256:<digest>, one of the images
        that the job's step Download container images pulls, and sets GITHUB_FEATURES to fields_param."""
        jobs = workflow(REVIEW_LOCK)["jobs"]
        started = [(jid, st) for jid, job in jobs.items() for st in steps_named(job, "Start MCP Gateway")]
        self.assertTrue(started, "no job of review.lock.yml has the step Start MCP Gateway")
        for jid, start in started:
            with self.subTest(job=jid):
                github = gateway_configuration(start["run"])["mcpServers"]["github"]
                pulled = [image for st in steps_named(jobs[jid], "Download container images")
                          for image in prefetched(st["run"])]
                self.assertIn(github["container"], pulled)
                self.assertIsNotNone(MCP_SERVER_IMAGE.fullmatch(github["container"]), github["container"])
                self.assertEqual(github["env"].get("GITHUB_FEATURES"), "fields_param")


@unittest.skipUnless(helpers.HAVE_WORKFLOWS, helpers.NO_WORKFLOWS)
class WriterTest(unittest.TestCase):
    """R26's author rule in the resolve step: the run acts only when its item's author has no write access, which the
    step reads from the API, so for a writer's pull request or issue the step gives act false and no job writes: no
    label of withdraw, no check run and no draft. pre_activation runs its resolve step here."""

    def assertStopped(self, run):
        self.assertEqual(resolve_outputs(run), STOPPED, summary(run))
        self.assertEqual(writes(run["calls"]), [], summary(run))
        self.assertEqual(run["artifacts"], [], summary(run))
        self.assertEqual({j: run["jobs"][j]["result"] for j in run["order"] if j != "pre_activation"},
                         {j: "skipped" for j in run["order"] if j != "pre_activation"}, summary(run))

    def test_e3_a_writer_s_pull_request_gets_no_write(self):
        self.assertStopped(run_case(case(pull=pull_request(author=WRITER), outputs=None,
                                         labels={PULL: ["waits-on-author"]})))

    def test_e4_a_writer_s_issue_gets_no_draft(self):
        self.assertStopped(run_case(case(DRAFT, issue=issue(author=WRITER), outputs=None,
                                         labels={ISSUE: ["waits-on-author"]})))


if __name__ == "__main__":
    unittest.main()
