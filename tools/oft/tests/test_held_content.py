"""The held-content check: .github/workflows/held-content.yml, which scans a pull request with the patterns of
detectors.tsv, .github/workflows/held-content-private.yml, which scans the open pull requests of the public repository
with the patterns of the variable too and writes each match and each fault to an issue of the repository it runs in, the
scanner they run (.github/held/held_content_scan.py), and the self-tests of the scripts of the three public checks.

A job runs as GitHub runs it: its `if:`, then each step's own `run:` text, read with yamlio, under
`bash --noprofile --norc -eo pipefail` (what `shell: bash` runs), with its `env` computed from the workflow's own
${{ }} expressions by helpers.gh_value, in a checkout of a scratch origin that holds main and refs/pull/<n>/head.
FAKE_GH, the stand-in gh that those steps call, and the pieces that run a job are here for test_public_guards too.
A step finds the stand-in GitHub API (StandInApi, which answers each request by HTTP with FAKE_GH) at GITHUB_API_URL,
as a step on GitHub's runner finds the GitHub API.  The scan step of the private workflow reads a pull request from
that API by HTTP, and the other steps call the stand-in gh.  The stand-in keeps the labels, the issues, the comments
and the artifacts that the steps write, as GitHub keeps them.  So the tests of the private workflow tell the stand-in
which pull requests are open, and hold every number the scan writes to `git log --reverse` and `git diff --raw
--no-renames`, run on the scratch repository.
Each class skips, with a reason, when a file of .github/ that it reads is absent: tools/oft alone, as the runner image
carries it, has no .github, and a release carries no held-content-private.yml."""
import ast
import collections
import contextlib
import copy
import fnmatch
import hashlib
import importlib.util
import http.server
import io
import json
import os
import random
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import zipfile
from unittest import mock

from oft import yamlio
from oft.tests.helpers import (NO_HOME, REPO, Concurrency, child_environment, drop_hook_samples, expression_contexts,
                               gh_text, gh_truthy, gh_value, git, git_repo, inline_scripts, workflow_expressions)

PUBLIC = "theorem-labs/oss-verify-proofs"   # the public repository, whose open pull requests the private workflow scans
SELF = "made-up-owner/made-up-private"      # the repository that the private workflow runs in, made up
TOKEN = "stand-in-token"    # the github.token of a run, made up
HELD = os.path.join(REPO, ".github", "held")
SCANNER = os.path.join(HELD, "held_content_scan.py")
DETECTORS = os.path.join(HELD, "detectors.tsv")
HELD_FILES = tuple(os.path.join(HELD, name) for name in
                   ("held_content_scan.py", "detectors.tsv", "must-pass-lines.txt", "private-detectors.sha256"))
WORKFLOWS = os.path.join(REPO, ".github", "workflows")
HELD_CONTENT = os.path.join(WORKFLOWS, "held-content.yml")
PRIVATE = os.path.join(WORKFLOWS, "held-content-private.yml")
FREEZE_WORKFLOW = os.path.join(WORKFLOWS, "statement-freeze.yml")
PINS_WORKFLOW = os.path.join(WORKFLOWS, "pin-coherence.yml")
STATEMENT_FREEZE = os.path.join(REPO, ".github", "guards", "statement_freeze.py")
PIN_COHERENCE = os.path.join(REPO, ".github", "guards", "pin_coherence.py")
# the steps of held-content.yml, by name: the demonstrate job's, the scan job's two, and the job held-content's
PLANT = "plant one fresh canary per detector, and require a refusal"
LEGS = "whether the base's scanner takes --leg"
SCAN = "nothing this change adds is held content"
GATE = "every leg of the scan passed, and no demonstration ran"
# the steps of held-content-private.yml, by name
PATTERNS = "the patterns and their self-test"
PULLS = "the pull requests to scan"
API_SCAN = "nothing these pull requests add is held content"
REPORT = "write the verdicts to the issue"
PLANT_ALL = "plant one fresh sample per pattern, and require a refusal"
LABEL = "held-content-private"      # the name of the private workflow, and the label of its issue
# The actions that the private workflow uses, each pinned by its commit as held-refscan.yml pins it.  They are here
# and not read from held-refscan.yml, because a release carries this file and no internal workflow.
CHECKOUT = "actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683"
UPLOAD = "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"
DOWNLOAD = "actions/download-artifact@9000827ccba6bdab643e8b6fd33ac0654aef8333"


def absent(*paths):
    """A skip reason that names each of paths that is not there, or "" when every one is there."""
    gone = [os.path.relpath(p, REPO) for p in paths if not os.path.exists(p)]
    return "no %s beside tools/oft" % ", ".join(gone) if gone else ""


HELD_ABSENT = absent(*HELD_FILES)
HELD_CONTENT_ABSENT = absent(HELD_CONTENT, *HELD_FILES)
# The release cut removes the private workflow (release_tree.INTERNAL), so each test that reads it skips in a release.
# The check is a direct os.path.isfile call on PRIVATE, the form that test_release_tree.ReleasedTests counts.
PRIVATE_ABSENT = absent(*HELD_FILES) if os.path.isfile(PRIVATE) else absent(PRIVATE, *HELD_FILES)
# The checks of the other workflows of the public checks, which do not skip when the private workflow is absent
PUBLIC_WORKFLOWS_ABSENT = absent(HELD_CONTENT, FREEZE_WORKFLOW, PINS_WORKFLOW)
GUARDS_ABSENT = absent(STATEMENT_FREEZE, PIN_COHERENCE)

# A stand-in for `gh api`: <dir>/gh runs <dir>/gh.py, which answers from <dir>/state.json, from <dir>/store.json and
# from the scratch git repository that state["git"] names, read with git plumbing only (rev-parse, rev-list,
# merge-base, ls-tree, cat-file), and adds each call to <dir>/calls.jsonl as one JSON object: its arguments, its
# method, its endpoint, every field it posts (-f, -F, --field, --raw-field) with its value, the JSON body it read with
# `--input -` (`body`, None without one), its headers, the number of pages it served, the HTTP status it answered,
# and `http`: None for a call of gh, and {"bearer": whether the Authorization header was Bearer and the token of the
# run} for a request that came by HTTP (StandInApi).  store.json keeps what GitHub keeps of the writes: the labels,
# the issues, the comments and the artifacts (install_gh, Job.upload).  Endpoints, of any repository:
#   repos/<owner>/<repo>: the repository, with its visibility, state["visibility"] (private when absent).
#   repos/<owner>/<repo>/pulls/<n>/reviews: state["reviews"][<n>], each {"login", "state", "at"}, where `at` is a
#       revision of the repository that `git rev-parse` turns into the review's commit_id.
#   repos/<owner>/<repo>/pulls and .../pulls/<n>: the open pull requests, state["pulls"], each {"number", "head"}
#       with "base" (a branch, main when absent) and "labels".  state["moved"][<n>] = {"after": k, "head": id} gives
#       pull request n that other head from its read number k + 1 on: a head that moved during a run.
#   repos/<owner>/<repo>/compare/<base>...<head>, each a commit or a branch: the status (identical, ahead, behind or
#       diverged, as GitHub says how head stands to base), ahead_by and behind_by, the merge base, the count of the
#       commits of base..head (plus state["miscount"]) and one page of them, with message, parents, committer date
#       and tree.  The commits are in an order that is not git's: by committer date, then by id.
#   repos/<owner>/<repo>/git/trees/<id>: one folder.  With state["cut_listings"] it lacks its last entry and says
#       `truncated: true`.  A recursive read always does, as GitHub's does on a large tree.
#   repos/<owner>/<repo>/git/blobs/<id>: the bytes with the raw media type, else GitHub's JSON with base64.  The
#       size that a folder lists for a blob is state["sizes"][<id>] when that is given.
#   GET repos/<owner>/<repo>/labels/<name>: the label, or 404.  POST repos/<owner>/<repo>/labels: a new label, or
#       GitHub's 422 with the error code already_exists when the label is there.
#   GET repos/<owner>/<repo>/issues: the issues with the label of the query's `labels`, in the state of its `state`
#       (open when absent, `all` for both), newest first.  POST .../issues makes an open issue with the next number,
#       and PATCH .../issues/<n> changes its state, its title or its body.
#   GET repos/<owner>/<repo>/issues/<n>/comments: its comments, oldest first.  POST .../issues/<n>/comments adds one
#       as state["actor"], github-actions[bot] of the type Bot when absent (an actor that ends in [bot] is a Bot, and
#       each other one a User).
#   GET repos/<owner>/<repo>/actions/artifacts: the artifacts with the query's `name`, newest id first, one page of
#       per_page (30 when absent, 100 at most), as {"total_count", "artifacts"}.  GET .../actions/runs/<id>: the run
#       that store["runs"] holds, else 404.  GET .../actions/artifacts/<id>/zip: a zip of the files of the artifact,
#       each at its root.
#   rate_limit: state["rate"], {"limit", "remaining"}, each 15000 when absent.
# state["refuse"], each {"endpoint": a regular expression, "status", "message"}, with "method" for a refusal of that
# method alone and "body" for a refusal of a request whose JSON body matches that regular expression, makes the
# stand-in refuse a request as gh shows a refusal of GitHub: the body on stdout, `gh: <message> (HTTP <status>)` on
# stderr, exit 1.  state["hang"], each {"endpoint": a regular expression, "seconds"}, makes the stand-in hang on a
# request, as a read that GitHub never answers: it records the call with "hung": seconds, waits that long, and exits 1
# with no answer.
# A list is paged as GitHub pages it: per_page of the query (30 when it has none), and no more than
# state["page_size"] (100 when absent) on a page, so a test can serve two pages with two items.  As gh does: without
# --paginate one page is read (the query's `page`, 1 when it has none); with --paginate every page is read, and the
# pages of a list are printed as one list; with --paginate --slurp they are printed as one list of pages.  It refuses
# --slurp with --jq or --template, as gh 2.98.0 does, and it applies no --jq (the tests have no jq), so it refuses
# every --jq.  An endpoint it does not serve is GitHub's 404.
# The stand-in writes JSON as Python's json module does by default: backspace, tab, newline, form feed and carriage
# return as short escapes, and each other control character as a \u00XX escape, as GitHub's answers do.  Unlike gh
# 2.98.0, the stand-in called as gh changes no control character to its caret pair.  It gives a raw blob and a zip as
# their bytes.
# Each call of the stand-in is a process of its own, so an import costs it time at each of the calls of a run.  In the
# pod, a python process that did no more than import the ten modules that this script imported (base64, io, json, os,
# re, subprocess, sys, time, urllib.parse and zipfile) took 0.2 s, and one that imports the six that every call needs
# took 0.1 s, of which 0.06 s is the start of python.  So base64, io, subprocess and zipfile are imported where an
# endpoint uses them.
FAKE_GH = r'''import json, os, re, sys, time, urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
CALLS, STORE = os.path.join(HERE, "calls.jsonl"), os.path.join(HERE, "store.json")
with open(os.path.join(HERE, "state.json")) as f:
    state = json.load(f)
argv = sys.argv[1:]
# {"bearer": ...} for a request by HTTP, from StandInApi, and None for a call of gh
by_http = json.loads(os.environ["STAND_IN_HTTP"]) if "STAND_IN_HTTP" in os.environ else None
call = {"argv": argv, "method": None, "endpoint": None, "fields": {}, "body": None, "headers": [], "pages": 0,
        "status": 200, "http": by_http}


def emit(answer):
    """Print answer as JSON, as GitHub writes it."""
    sys.stdout.buffer.write((json.dumps(answer) + "\n").encode())


def record():
    with open(CALLS, "a") as f:
        f.write(json.dumps(call) + "\n")


def fail(message, status=1):
    record()
    sys.stderr.write(message + "\n")
    sys.exit(status)


def refuse(status, message):
    call["status"] = status
    emit({"message": message, "status": str(status)})
    fail("gh: %s (HTTP %d)" % (message, status))


def earlier():
    if not os.path.exists(CALLS):
        return []
    with open(CALLS) as f:
        return [json.loads(line) for line in f if line.strip()]


def git(*args, text=True):
    import subprocess
    done = subprocess.run(["git", "-C", state["git"]] + list(args), capture_output=True)
    if done.returncode:
        refuse(404, "Not Found")
    return done.stdout.decode().strip() if text else done.stdout


def reviews(number):
    return [{"id": n, "user": {"login": r["login"]}, "state": r["state"], "body": "",
             "commit_id": git("rev-parse", "--verify", r["at"] + "^{commit}")}
            for n, r in enumerate(state.get("reviews", {}).get(number, []), 1)]


def pull(p):
    return {"number": p["number"], "state": "open", "head": {"sha": p["head"], "ref": "a-branch"},
            "base": {"ref": p.get("base", "main")}, "labels": [{"name": name} for name in p.get("labels", [])]}


def pulls():
    return [pull(p) for p in state.get("pulls", [])]


def one_pull(number):
    found = [p for p in state.get("pulls", []) if str(p["number"]) == number]
    if not found:
        refuse(404, "Not Found")
    moved = state.get("moved", {}).get(number)
    asked = sum(c["method"] == "GET" and c["endpoint"] == call["endpoint"] for c in earlier())
    return pull(dict(found[0], head=moved["head"]) if moved and asked >= moved["after"] else found[0])


def load():
    with open(STORE) as f:
        return json.load(f)


def save(store):
    with open(STORE, "w") as f:
        json.dump(store, f)


def repository():
    visibility = state.get("visibility", "private")
    return {"full_name": url.path.strip("/").split("/", 1)[1], "visibility": visibility,
            "private": visibility != "public"}


def label(name):
    if urllib.parse.unquote(name) not in load()["labels"]:
        refuse(404, "Not Found")
    return {"name": urllib.parse.unquote(name), "color": "b60205", "description": ""}


def make_label():
    store = load()
    if call["body"]["name"] in store["labels"]:
        call["status"] = 422
        emit({"message": "Validation Failed", "status": "422",
              "errors": [{"resource": "Label", "code": "already_exists", "field": "name"}]})
        fail("gh: Validation Failed (HTTP 422)")
    store["labels"].append(call["body"]["name"])
    save(store)
    return {"name": call["body"]["name"], "color": call["body"].get("color", ""),
            "description": call["body"].get("description", "")}


def issue_answer(issue):
    return dict(issue, labels=[{"name": name} for name in issue["labels"]])


def issues():
    wanted, which = query.get("labels"), query.get("state", "open")
    return [issue_answer(i) for i in sorted(load()["issues"], key=lambda i: -i["number"])
            if (wanted is None or wanted in i["labels"]) and which in ("all", i["state"])]


def make_issue():
    store = load()
    store["issues"].append({"number": 1 + max([i["number"] for i in store["issues"]], default=0), "state": "open",
                            "title": call["body"]["title"], "body": call["body"].get("body", ""),
                            "labels": list(call["body"].get("labels", []))})
    save(store)
    return issue_answer(store["issues"][-1])


def the_issue(store, number):
    found = [i for i in store["issues"] if str(i["number"]) == number]
    if not found:
        refuse(404, "Not Found")
    return found[0]


def change_issue(number):
    store = load()
    issue = the_issue(store, number)
    issue.update({key: v for key, v in call["body"].items() if key in ("state", "title", "body")})
    save(store)
    return issue_answer(issue)


def comment_answer(c):
    return {key: c[key] for key in ("id", "body", "user", "created_at")}


def comments(number):
    store = load()
    the_issue(store, number)
    return [comment_answer(c) for c in store["comments"] if str(c["issue"]) == number]


def make_comment(number):
    store = load()
    the_issue(store, number)
    actor = state.get("actor", "github-actions[bot]")
    store["comments"].append({"id": 1 + max([c["id"] for c in store["comments"]], default=0), "issue": int(number),
                              "body": call["body"]["body"],
                              "user": {"login": actor, "type": "Bot" if actor.endswith("[bot]") else "User"},
                              "created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
    save(store)
    return comment_answer(store["comments"][-1])


def artifacts():
    found = sorted((a for a in load()["artifacts"] if query.get("name") in (None, a["name"])), key=lambda a: -a["id"])
    size, page = min(int(query.get("per_page", 30)), 100), int(query.get("page", 1))
    return {"total_count": len(found), "artifacts": [{key: a[key] for key in ("id", "name", "created_at", "expired",
                                                                             "workflow_run")}
                                                     for a in found[(page - 1) * size:page * size]]}


def run(number):
    found = load()["runs"].get(number)
    if found is None:
        refuse(404, "Not Found")
    return dict(found, id=int(number))


def archive(number):
    import io, zipfile
    found = [a for a in load()["artifacts"] if str(a["id"]) == number]
    if not found:
        refuse(404, "Not Found")
    data = io.BytesIO()
    with zipfile.ZipFile(data, "w") as z:
        for name, text in found[0]["files"].items():
            z.writestr(name, text)
    return data.getvalue()


def commit(sha):
    head, _, message = git("cat-file", "commit", sha, text=False).partition(b"\n\n")
    fields = [line.split(" ", 1) for line in head.decode().split("\n")]
    when = int(next(v for k, v in fields if k == "committer").rsplit(" ", 2)[1])
    return {"sha": sha, "parents": [{"sha": v} for k, v in fields if k == "parent"],
            "commit": {"message": message.decode().rstrip("\n"),
                       "tree": {"sha": next(v for k, v in fields if k == "tree")},
                       "committer": {"date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(when))}}}


def compare(base, head):
    base = git("rev-parse", "--verify", urllib.parse.unquote(base) + "^{commit}")
    head = git("rev-parse", "--verify", urllib.parse.unquote(head) + "^{commit}")
    commits = [commit(sha) for sha in git("rev-list", "%s..%s" % (base, head)).split()]
    commits.sort(key=lambda c: (c["commit"]["committer"]["date"], c["sha"]))
    size, page = int(query.get("per_page", 30)), int(query.get("page", 1))
    merge_base = git("merge-base", base, head)
    status = ("identical" if base == head else "ahead" if merge_base == base else "behind" if merge_base == head
              else "diverged")
    answer = {"status": status, "ahead_by": len(commits),
              "merge_base_commit": commit(merge_base),
              "total_commits": len(commits) + state.get("miscount", 0),
              "commits": commits[(page - 1) * size:page * size]}
    if page == 1:
        answer["files"] = []
    return answer


def tree(sha):
    recursive = "recursive" in query
    listed = git("ls-tree", "-z", "-l", *(["-r", "-t"] if recursive else []), sha, text=False)
    entries = []
    for item in listed.split(b"\0")[:-1]:
        meta, _, path = item.partition(b"\t")
        mode, kind, oid, size = meta.decode().split()
        entries.append({"path": path.decode(), "mode": mode, "type": kind, "sha": oid})
        if kind == "blob":
            entries[-1]["size"] = state.get("sizes", {}).get(oid, int(size))
    cut = recursive or state.get("cut_listings", False)
    return {"sha": sha, "tree": entries[:-1] if cut else entries, "truncated": bool(cut)}


def blob(sha):
    import base64
    data = git("cat-file", "blob", sha, text=False)
    if any(h.replace(" ", "").lower() == "accept:application/vnd.github.raw" for h in call["headers"]):
        return data
    return {"sha": sha, "size": len(data), "encoding": "base64", "content": base64.encodebytes(data).decode()}


def rate_limit():
    core = dict({"limit": 15000, "remaining": 15000}, **state.get("rate", {}))
    return {"resources": {"core": core}, "rate": core}


REPOSITORY = r"repos/[^/]+/[^/]+"
SERVED = (("GET", REPOSITORY, repository),
          ("GET", REPOSITORY + r"/pulls/(\d+)/reviews", reviews),
          ("GET", REPOSITORY + r"/pulls", pulls),
          ("GET", REPOSITORY + r"/pulls/(\d+)", one_pull),
          ("GET", REPOSITORY + r"/compare/(.+?)\.\.\.([^/]+)", compare),
          ("GET", REPOSITORY + r"/git/trees/([0-9a-f]+)", tree),
          ("GET", REPOSITORY + r"/git/blobs/([0-9a-f]+)", blob),
          ("GET", REPOSITORY + r"/labels/([^/]+)", label),
          ("POST", REPOSITORY + r"/labels", make_label),
          ("GET", REPOSITORY + r"/issues", issues),
          ("POST", REPOSITORY + r"/issues", make_issue),
          ("PATCH", REPOSITORY + r"/issues/(\d+)", change_issue),
          ("GET", REPOSITORY + r"/issues/(\d+)/comments", comments),
          ("POST", REPOSITORY + r"/issues/(\d+)/comments", make_comment),
          ("GET", REPOSITORY + r"/actions/artifacts", artifacts),
          ("GET", REPOSITORY + r"/actions/runs/(\d+)", run),
          ("GET", REPOSITORY + r"/actions/artifacts/(\d+)/zip", archive),
          ("GET", r"rate_limit", rate_limit))

if argv[:1] != ["api"]:
    fail("gh: this stand-in serves `gh api` alone", 9)
paginate = slurp = False
jq = None
words, at = argv[1:], 0
while at < len(words):
    word = words[at]
    if word == "--paginate":
        paginate = True
    elif word == "--slurp":
        slurp = True
    elif word in ("--jq", "-q", "--template", "-t"):
        jq, at = words[at + 1], at + 1
    elif word in ("--method", "-X"):
        call["method"], at = words[at + 1], at + 1
    elif word in ("-f", "-F", "--field", "--raw-field"):
        key, _, value = words[at + 1].partition("=")
        call["fields"][key], at = value, at + 1
    elif word in ("-H", "--header"):
        call["headers"].append(words[at + 1])
        at += 1
    elif word == "--input":
        source = words[at + 1]
        with (sys.stdin if source == "-" else open(source)) as f:
            call["body"] = json.load(f)
        at += 1
    elif word.startswith("-"):
        fail("gh: this stand-in does not know the option " + word, 9)
    else:
        call["endpoint"] = word
    at += 1
call["method"] = call["method"] or ("POST" if call["fields"] or call["body"] is not None else "GET")
if slurp and jq is not None:
    fail("the `--slurp` option is not supported with `--jq` or `--template`")
if jq is not None:
    fail("gh: this stand-in applies no --jq", 9)
url = urllib.parse.urlsplit(call["endpoint"] or "")
query = dict(urllib.parse.parse_qsl(url.query))
for hang in state.get("hang", []):
    if re.search(hang["endpoint"], call["endpoint"] or ""):
        call["hung"] = hang["seconds"]
        record()
        time.sleep(hang["seconds"])
        sys.stderr.write("gh: no answer came in %d seconds\n" % hang["seconds"])
        sys.exit(1)
for refusal in state.get("refuse", []):
    if (re.search(refusal["endpoint"], call["endpoint"] or "")
            and refusal.get("method", call["method"]) == call["method"]
            and re.search(refusal.get("body", ""), json.dumps(call["body"]))):
        refuse(refusal["status"], refusal["message"])
for method, pattern, answer in SERVED:
    found = re.fullmatch(pattern, url.path.strip("/"))
    if found and call["method"] == method:
        body = answer(*found.groups())
        break
else:
    refuse(404, "Not Found")
if isinstance(body, bytes):
    call["pages"] = 1
    record()
    sys.stdout.buffer.write(body)
    sys.exit(0)
if isinstance(body, list):
    size = min(int(query.get("per_page", 30)), int(state.get("page_size", 100)))
    pages = [body[i:i + size] for i in range(0, len(body), size)] or [[]]
    if paginate:
        call["pages"], printed = len(pages), pages if slurp else [item for page in pages for item in page]
    else:
        page = int(query.get("page", 1))
        call["pages"], printed = 1, pages[page - 1] if page <= len(pages) else []
else:
    call["pages"], printed = 1, [body] if slurp else body
record()
emit(printed)
'''


def install_gh(directory, state):
    """FAKE_GH in directory, answering from state (`git`, the scratch repository it reads, and the answers of its
    endpoints); the directory, to put first on PATH.  The first install in a directory makes the store of what GitHub
    keeps, from the labels (names), issues (each {"number", "state", "title", "body", "labels"}), comments (each
    {"issue", "body", "user"}, made by given_comment), artifacts (each as record_artifact makes it) and runs ({id:
    {"path", "event", "head_branch"}}) that state gives.  A later install in the same directory changes state alone,
    and the store keeps what the jobs wrote."""
    os.makedirs(directory, exist_ok=True)
    state, kept = dict(state), ("labels", "issues", "comments", "artifacts", "runs")
    given = {key: state.pop(key) for key in kept if key in state}
    with open(os.path.join(directory, "state.json"), "w") as f:
        json.dump(state, f)
    path = os.path.join(directory, "store.json")
    if not os.path.exists(path):
        made = {key: given.get(key, {} if key == "runs" else []) for key in kept}
        made["comments"] = [dict(c, id=n, created_at="2026-11-01T00:%02d:00Z" % (n % 60))
                            for n, c in enumerate(made["comments"], 1)]
        store(directory, made)
    with open(os.path.join(directory, "gh.py"), "w") as f:
        f.write(FAKE_GH)
    with open(os.path.join(directory, "gh"), "w") as f:
        f.write('#!/bin/sh\nexec %s %s "$@"\n'
                % (shlex.quote(sys.executable), shlex.quote(os.path.join(directory, "gh.py"))))
    os.chmod(os.path.join(directory, "gh"), 0o755)
    return directory


def gh_calls(directory):
    """Each call of the stand-in in directory, as gh or by HTTP, in order, as the dict it recorded."""
    path = os.path.join(directory, "calls.jsonl")
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def stored(directory):
    """What the stand-in in directory keeps of GitHub: {"labels", "issues", "comments", "artifacts", "runs"}."""
    with open(os.path.join(directory, "store.json")) as f:
        return json.load(f)


def store(directory, kept):
    """Write kept, what stored() gives, as what the stand-in in directory keeps of GitHub."""
    with open(os.path.join(directory, "store.json"), "w") as f:
        json.dump(kept, f)


class StandInApi(http.server.BaseHTTPRequestHandler):
    """The stand-in GitHub API of api_server().  Each GET runs FAKE_GH, the gh.py in the server's `directory`, with the
    arguments `api -H "Accept: <the Accept header>" <the path and the query, with no leading slash>` and with
    STAND_IN_HTTP set.  So FAKE_GH answers as GitHub does, and it records the call as one by HTTP, with whether its
    Authorization header was `Bearer <the server's token>`.  An exit 0 is a 200 answer with its stdout.  A refusal,
    `gh: <message> (HTTP <status>)` on stderr, is that status with the body on stdout.  Another exit is a 502 with no
    body.  A request that FAKE_GH hangs on waits as long.  state["redirect"], each {"endpoint": a regular expression,
    "location"}, makes the server answer each request whose endpoint matches with a 302 to that location, and run no
    FAKE_GH.  A call of the stand-in gh reads no redirect."""

    def do_GET(self):
        directory, endpoint = self.server.directory, self.path.lstrip("/")
        with open(os.path.join(directory, "state.json")) as f:
            state = json.load(f)
        for redirect in state.get("redirect", []):
            if re.search(redirect["endpoint"], endpoint):
                return self.answer(302, b"", {"Location": redirect["location"]})
        accept = self.headers.get("Accept", "")
        bearer = self.headers.get("Authorization") == "Bearer " + self.server.token
        process = subprocess.Popen([sys.executable, os.path.join(directory, "gh.py"), "api", "-H", "Accept: " + accept,
                                    endpoint], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   env=child_environment(NO_HOME, GIT_CONFIG_NOSYSTEM="1",
                                                         STAND_IN_HTTP=json.dumps({"bearer": bearer})))
        self.server.processes.append(process)
        stdout, stderr = process.communicate()
        refused = re.search(rb"\(HTTP (\d{3})\)", stderr)
        if process.returncode == 0:
            raw = accept.replace(" ", "").lower() == "application/vnd.github.raw"
            self.answer(200, stdout, {"Content-Type": "application/vnd.github.raw" if raw else "application/json"})
        elif refused:
            self.answer(int(refused.group(1)), stdout, {"Content-Type": "application/json"})
        else:
            self.answer(502, b"", {})

    def answer(self, status, body, headers):
        try:
            self.send_response(status)
            for name, text in headers.items():
                self.send_header(name, text)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        except OSError:
            pass        # the client stopped waiting, as the scan does when a read hangs

    def log_message(self, *args):
        pass            # a test reads the calls that FAKE_GH records, and no log of the server


class Recorder(http.server.BaseHTTPRequestHandler):
    """A server that adds each connection it gets to its list `got`, and answers each GET with 404."""

    def handle(self):
        self.server.got.append(self.client_address)
        super().handle()

    def do_GET(self):
        self.send_error(404)

    def log_message(self, *args):
        pass


class SlowAnswer(http.server.BaseHTTPRequestHandler):
    """A server that answers each GET with HTTP `status` and a Content-Length of 1 MiB.  It sends one byte at once,
    then one byte every 0.1 seconds for its `seconds` seconds, and then no byte more until the cleanup of http_server
    sets the event `release` of the server.  It waits for the event 30 seconds at most, and then it ends, so the client
    gets an answer shorter than its Content-Length."""

    status = 200

    def do_GET(self):
        try:
            self.send_response(self.status)
            self.send_header("Content-Length", str(1 << 20))
            self.end_headers()
            self.wfile.write(b"x")
            stop = time.monotonic() + self.server.seconds
            while time.monotonic() < stop:
                time.sleep(0.1)
                self.wfile.write(b"x")
            self.server.release.wait(30)
        except OSError:
            pass        # the client stopped waiting

    def log_message(self, *args):
        pass


class SlowRefusal(SlowAnswer):
    """A SlowAnswer with HTTP 403 that names no rate limit: no header of a rate limit, and no such text in its body."""

    status = 403


def http_server(test, handler, **attributes):
    """A threaded HTTP server on a free port of 127.0.0.1 that handler answers, with `attributes` for the handler to
    read and an event `release` of its own for the handler to wait for; its address.  The cleanup of test stops it:
    first each stand-in that it still runs and each wait for `release`, so that a request that hangs ends, and then
    the server."""
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    server.processes, server.release = [], threading.Event()
    for name, data in attributes.items():
        setattr(server, name, data)
    thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True)
    thread.start()

    def stop():
        for process in server.processes:
            if process.poll() is None:
                process.kill()
        server.release.set()        # a handler that waits for the event ends
        server.shutdown()
        server.server_close()
        thread.join()

    test.addCleanup(stop)
    return "http:" + "//%s:%d" % server.server_address        # in two parts, so that this file holds no link


def api_server(test, directory, token):
    """A StandInApi that answers from the stand-in in directory and takes `Bearer <token>` as the token of the run; its
    address, which a step reads as GITHUB_API_URL.  A test gets one server for each directory and token: the server
    keeps nothing between two requests, and each of the jobs of a run asks for one.  Stopping a server waits for the
    next poll of its thread: 0.04 s (0.004 s to start and 0.038 s to stop) for each job that made a server of its
    own."""
    servers = test.__dict__.setdefault("api_servers", {})
    if (directory, token) not in servers:
        servers[directory, token] = http_server(test, StandInApi, directory=directory, token=token)
    return servers[directory, token]


def checkout(bare, work, ref, patterns, cone, git_command=None):
    """A fresh actions/checkout-style checkout of BARE, including REF by id before the sparse checkout.  A REF that
    names a branch of BARE is that branch's tip, which actions/checkout checks out as a local branch of that name; any
    other REF is checked out detached."""
    if git_command is None:
        git_command = git
    git_command(os.path.dirname(work), "init", "-q", "--template=", work)
    git_command(work, "remote", "add", "origin", "file://" + bare)
    git_command(work, "fetch", "-q", "--filter=blob:none", "origin", "+refs/heads/*:refs/remotes/origin/*")
    git_command(work, "fetch", "-q", "--filter=blob:none", "origin", ref)
    git_command(work, "sparse-checkout", "set", "--cone" if cone else "--no-cone", *patterns)
    if git_command(work, "for-each-ref", "refs/remotes/origin/" + ref):
        git_command(work, "checkout", "-q", "-B", ref, "refs/remotes/origin/" + ref)
    else:
        git_command(work, "checkout", "-q", "--detach", ref)


class Origin:
    """A scratch repository that a test makes its commits in (`src`, on branch main, its first commit `base` holding
    `files`), and the bare repository a job's checkout and fetches read as origin (`bare`).  publish() points the
    bare repository's main at the base, refs/pull/<n>/head at a head and refs/pull/<n>/merge at the merge commit of the
    two, as GitHub keeps the head of a pull request in the base repository, fork or not, and the merge commit it builds
    for the pull request's runs.  checkout() makes the checkout of a job, and keeps it for the next job."""

    def __init__(self, root, files):
        self._place(root)
        os.makedirs(self.src)
        for rel, data in files.items():
            self.write(rel, data)
        self.base = git_repo(self.src)
        git(root, "init", "-q", "--bare", self.bare)
        # the blobless fetches of a job read this origin as they read GitHub
        git(self.bare, "config", "uploadpack.allowFilter", "true")
        # a scratch repository need not survive a crash, and a fetch into it took 0.16 s with the syncs of its files
        # and 0.09 s without them
        git(self.bare, "config", "core.fsync", "none")

    def _place(self, root):
        """Put this origin's two repositories in root, with no checkout made yet."""
        self.root, self.checkouts = root, {}
        self.src, self.bare = os.path.join(root, "src"), os.path.join(root, "origin.git")


    def checkout(self, work, ref, patterns, cone):
        """The folder `work` as actions/checkout makes it: every branch of the bare repository with no blob (fetch-depth
        0, filter blob:none), and the commit of `ref` by its id, as actions/checkout fetches a commit that no branch
        holds (the merge commit GitHub builds for a pull request, refs/pull/<n>/merge); then the sparse-checkout
        `patterns` (in cone mode when cone), and a checkout of `ref` as checkout() makes it: detached, or a local branch
        when `ref` names a branch.  The first checkout of a state of the branches, a ref and patterns is made by git, in
        seven processes (the five before the fetch by id took 0.2 to 0.4 s in the pod).  Each later one is a copy of
        that checkout, which took 0.04 s: a run of the private workflow checks out three times and a test runs it many
        times, always the same files of main.  A copy is a folder of its own, so what a step writes in it reaches no
        other job.  The state of the branches is read at each call, so a branch that a test moved or made since is a
        new checkout.  The repository is made with no template, which leaves out the 14 sample hooks that git copies
        into each new repository and that no step runs: a copy of 21 files took 0.04 s, and of 37 files 0.08 s."""
        branches = git(self.bare, "for-each-ref", "--format=%(objectname) %(refname)", "refs/heads")
        key = (branches, ref, tuple(patterns), cone)
        if key in self.checkouts:
            shutil.copytree(self.checkouts[key], work, symlinks=True, dirs_exist_ok=True)
            return
        checkout(self.bare, work, ref, patterns, cone)
        self.checkouts[key] = shutil.copytree(work, os.path.join(self.root, "checkout-%d" % len(self.checkouts)),
                                              symlinks=True)

    def duplicate(self, root):
        """A new Origin in root that holds what this one holds, by a copy of its two repositories.  Neither names a
        path of its own: src has no remote, and bare is a bare repository that nothing fetches into but a test."""
        other = copy.copy(self)
        other._place(root)
        shutil.copytree(self.src, other.src, symlinks=True)
        shutil.copytree(self.bare, other.bare, symlinks=True)
        return other

    def write(self, rel, data):
        path = os.path.join(self.src, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb" if isinstance(data, bytes) else "w") as f:
            f.write(data)

    def commit(self, message, files=(), gitlinks=()):
        """Write files ({path: text}), add each of gitlinks ({path: commit}) as a submodule entry (mode 160000) with an
        empty folder at its path, as an uninitialised submodule has, and commit it all; the new commit."""
        for rel, data in dict(files).items():
            self.write(rel, data)
        git(self.src, "add", "-A")
        for rel, commit in dict(gitlinks).items():
            os.makedirs(os.path.join(self.src, rel))
            git(self.src, "update-index", "--add", "--cacheinfo", "160000,%s,%s" % (commit, rel))
        git(self.src, "commit", "-q", "--allow-empty", "-m", message)
        return git(self.src, "rev-parse", "HEAD")

    def publish(self, head, number=7, main=None):
        """Point the bare repository's main at main (the base when none is given), refs/pull/<n>/head at head, and
        refs/pull/<n>/merge at the merge commit GitHub builds for the pull request: main and head merged, with main as
        its first parent.  A merge with a conflict fails the test, since GitHub builds none."""
        main = main or self.base
        merge = git(self.src, "commit-tree", git(self.src, "merge-tree", "--write-tree", main, head),
                    "-p", main, "-p", head, "-m", "Merge %s into %s" % (head, main))
        # The origin fetches from src, and src pushes nothing: a push from a machine of ours runs a leak check that
        # refuses the samples these tests plant, even into a scratch repository.
        git(self.src, "update-ref", "refs/published/base", main)
        git(self.src, "update-ref", "refs/published/head", head)
        git(self.src, "update-ref", "refs/published/merge", merge)
        git(self.bare, "fetch", "-q", self.src, "+refs/published/base:refs/heads/main",
            "+refs/published/head:refs/pull/%d/head" % number, "+refs/published/merge:refs/pull/%d/merge" % number)

    def ref(self, name, commit):
        """Point the ref `name` of the bare repository at commit, by a fetch, as publish() does."""
        git(self.src, "update-ref", "refs/published/one", commit)
        git(self.bare, "fetch", "-q", self.src, "+refs/published/one:" + name)

    def places(self, head, base=None):
        """(the commits of `git log --reverse <base>..<head>`, the paths of `git diff --raw --no-renames <base>
        <head>`), each in git's order: commit K and path K of the scanner are their K-th entries.  base is the
        first commit when none is given."""
        base = base or self.base
        commits = git(self.src, "log", "--reverse", "--format=%H", "%s..%s" % (base, head)).split("\n")
        raw = git(self.src, "diff", "--raw", "--no-renames", base, head).split("\n")
        return commits, [line.split("\t", 1)[1] for line in raw if line]


def pull_request(origin, head, number=7, labels=(), event="pull_request", repository=PUBLIC):
    """The github context of a pull_request (or pull_request_review) event of pull request `number` into main of
    origin, at head, after origin.publish(): github.sha is the merge commit GitHub built for it (refs/pull/<n>/merge),
    and the event's base is that commit's first parent.  github.base_ref is the base branch, main, on a pull_request
    event, and empty on any other, as GitHub's documentation gives it."""
    merge = git(origin.bare, "rev-parse", "refs/pull/%d/merge" % number)
    pr = {"number": number, "base": {"ref": "main", "sha": git(origin.bare, "rev-parse", merge + "^1")},
          "head": {"ref": "a-branch", "sha": head}, "labels": [{"name": label} for label in labels]}
    payload = {"action": "submitted" if event == "pull_request_review" else "synchronize", "number": number,
               "pull_request": pr}
    if event == "pull_request_review":
        payload["review"] = {"commit_id": head}
    return {"event_name": event, "repository": repository, "token": TOKEN, "sha": merge,
            "ref": "refs/pull/%d/merge" % number, "base_ref": "main" if event == "pull_request" else "",
            "event": payload}


# an object filter of GitHub's expressions: `a.b.*.c`, the c of each item of the array a.b
OBJECT_FILTER = re.compile(r"([A-Za-z_][A-Za-z0-9_.-]*)\.\*\.([A-Za-z_][A-Za-z0-9_-]*)")


def _contains(search, item):
    """GitHub's contains(): an item of an array, or a part of a string, without regard to case."""
    if isinstance(search, list):
        return any(gh_text(x).lower() == gh_text(item).lower() for x in search)
    return gh_text(item).lower() in gh_text(search).lower()


def value(text, scope, functions=None):
    """The value of a workflow key over scope, by helpers.gh_value, with the things these workflows use that gh_value
    does not read: an object filter, contains(), fromJSON(), each of `functions`, and a key of several expressions
    with text between them, which is that text with each value written into it."""
    if not isinstance(text, str):
        return text
    scope = dict(scope)

    def lift(found):
        items = scope
        for part in found.group(1).split("."):
            items = items.get(part) if isinstance(items, dict) else None
        name = "filtered%d" % len(scope)
        scope[name] = [item.get(found.group(2)) for item in items or [] if isinstance(item, dict)]
        return name

    text = OBJECT_FILTER.sub(lift, text)
    functions = dict({"contains": _contains, "fromJSON": json.loads}, **(functions or {}))
    # gh_value takes a key that starts with `${{` and ends with `}}` for one expression, from its first to its last
    pieces = re.split(r"(\$\{\{.*?\}\})", text, flags=re.S)
    if len(pieces) > 3:
        return "".join(gh_text(gh_value(piece, scope, functions)) if piece.startswith("${{") else piece
                       for piece in pieces)
    return gh_value(text, scope, functions)


def condition(text, scope, functions=None):
    """Whether a job's or a step's `if:` holds.  GitHub reads it as an expression whether or not it is written in
    ${{ }}.  To an `if:` that names no status function GitHub adds success(): Job.run() does that for a step."""
    if text is None:
        return True
    text = str(text).strip()
    if not (text.startswith("${{") and text.endswith("}}")):
        text = "${{ %s }}" % text
    return gh_truthy(value(text, scope, functions))


# a status function in an `if:`, which GitHub then evaluates also after a step or a job that it needs failed
STATUS_FUNCTION = re.compile(r"\b(?:always|cancelled|failure|success)\s*\(")


def job_runs(job, scope):
    """Whether the `if:` of job holds over scope, as GitHub judges a job's condition.  An `if:` that names no status
    function gets success() before it.  The status functions read the results of the jobs that scope["needs"] names:
    success() when each succeeded, failure() when one failed, cancelled() when one was cancelled (GitHub stopped it),
    and always()."""
    results = [need.get("result") for need in (scope.get("needs") or {}).values()]
    functions = {"always": lambda: True, "success": lambda: all(r == "success" for r in results),
                 "failure": lambda: "failure" in results, "cancelled": lambda: "cancelled" in results}
    text = str(job.get("if") or "").strip()
    if text.startswith("${{") and text.endswith("}}"):
        text = text[3:-2]
    if not STATUS_FUNCTION.search(text):
        text = "success() && (%s)" % text if text else "success()"
    return condition(text, scope, functions)


# the workflows that Job has parsed, by the file and its version
WORKFLOWS_PARSED = {}


def load_workflow(path):
    """The workflow at path, as yamlio.load_file reads it, in a copy that the caller may change.  The file is parsed
    once for each version of it: a run of the private workflow makes five jobs, and parsing its 958 lines took 9 ms,
    where a copy of the parsed workflow takes 0.3 ms."""
    stat = os.stat(path)
    key = (path, stat.st_mtime_ns, stat.st_size)
    if key not in WORKFLOWS_PARSED:
        WORKFLOWS_PARSED[key] = yamlio.load_file(path)
    return copy.deepcopy(WORKFLOWS_PARSED[key])


class Job:
    """One job of a workflow, run as GitHub runs it on one event, against an Origin.  run() takes the steps in order;
    after a step fails, each later one is skipped, as GitHub skips a step with no status function in its `if:`, and a
    step whose `if:` names one (always(), cancelled(), failure(), success()) is judged by it.  A step with
    `continue-on-error: true` that fails does not fail the job.  The checkout step is emulated: every branch of origin
    with no blob (fetch-depth 0, filter blob:none), and the commit of the step's own `ref` by its id, as
    actions/checkout fetches a commit that no branch holds (the merge commit GitHub builds for a pull request, say);
    then the step's own sparse-checkout patterns, and a checkout of that `ref`: detached, or a local branch of that
    name when it names a branch of origin, at that branch's tip, as actions/checkout makes it.  An upload-artifact step
    keeps its one file in the store of the stand-in, as an artifact of the run github["run_id"] with the fields of
    record_artifact, and the run as {"path", "event", "head_branch"}.  It honours if-no-files-found and overwrite, as
    upload-artifact v4 does.  A download-artifact step copies the artifacts of the same run whose name matches its
    `pattern` as download-artifact v8.0.2 (DOWNLOAD) does: each into <path>/<name>/ when two or more match, the one
    into <path> itself when one matches or with merge-multiple (its src/download-artifact.ts gives the path
    `resolvedPath` when `inputs.mergeMultiple || artifacts.length === 1`), and nothing, with success, when none
    matches.  A step that uses any other action fails the test.  A `run:` step runs its own text, or the text that
    `edits` gives for its name, in that checkout, with the workflow's, the job's and the step's `env`, the stand-in gh
    first on PATH, and GITHUB_API_URL at a StandInApi of the same stand-in, which the first `run:` step starts.  Each
    step is {name, outcome, conclusion, status, stdout, stderr, calls} in `steps`, where `calls` holds the calls of the
    stand-in that the step made, as gh or by HTTP, and `calls` of the job holds those of every step.

    The stand-in gh is a new one that answers from gh_state, or the one in the directory `gh`, which several jobs
    then share.  When gh_state names no pulls, the new one serves the pull request of a pull_request or
    pull_request_review event as open, into the event's base branch, as GitHub has it while the run runs.  needs,
    matrix, strategy and vars are the job's contexts of those names, and runner.temp is the job's RUNNER_TEMP.
    variables are more variables of every step's environment, under the workflow's own.  With cancelled, the job has
    the job status `cancelled` from its first step, as when a person cancels the run while the job runs: for each step,
    cancelled() is true, success() and failure() are false, and a step with no status function in its `if:` is
    skipped, as GitHub's runner does."""

    def __init__(self, test, workflow, name, github, origin, gh_state=None, inputs=None, gh=None, needs=None,
                 matrix=None, vars=None, variables=None, cancelled=False, strategy=None):
        self.test, self.origin, self.path = test, origin, workflow
        self.workflow = load_workflow(workflow)
        self.job = self.workflow["jobs"][name]
        self.dir = tempfile.mkdtemp()
        test.addCleanup(shutil.rmtree, self.dir)
        self.work, self.temp, self.home = (os.path.join(self.dir, d) for d in ("work", "runner-temp", "home"))
        os.makedirs(self.temp)
        os.makedirs(self.home)
        self.scope = {"github": github, "inputs": inputs or {}, "env": {}, "steps": {}, "needs": needs or {},
                      "matrix": matrix or {}, "strategy": strategy or {}, "vars": vars or {},
                      "runner": {"temp": self.temp, "os": "Linux"}}
        state = dict(gh_state or {}, git=origin.bare)
        pull = (github.get("event") or {}).get("pull_request")
        if pull and "pulls" not in state:
            state["pulls"] = [{"number": pull["number"], "head": pull["head"]["sha"], "base": pull["base"]["ref"]}]
        self.gh = gh or install_gh(os.path.join(self.dir, "bin"), state)
        self.variables = dict(variables or {})
        self.cancelled = cancelled
        self.edits, self.steps, self.calls, self.api = {}, [], [], None

    def runs(self):
        return job_runs(self.job, self.scope)

    def outputs(self):
        """The job's outputs, as a job that needs it reads them."""
        return {key: gh_text(value(text, self.scope)) for key, text in (self.job.get("outputs") or {}).items()}

    def failed(self):
        return any(s["conclusion"] == "failure" for s in self.steps)

    def run(self):
        self.test.assertTrue(self.runs(), "the job's if: does not hold")
        for block in (self.workflow.get("env"), self.job.get("env")):
            for key, text in (block or {}).items():
                self.scope["env"][key] = gh_text(value(text, self.scope))
        seen = len(gh_calls(self.gh))
        for step in self.job["steps"]:
            name = step.get("name") or step["uses"]
            # the job status, as GitHub's runner gives it to the status functions of the step
            status = "cancelled" if self.cancelled else "failure" if self.failed() else "success"
            functions = {"always": lambda: True, "cancelled": lambda: status == "cancelled",
                         "failure": lambda: status == "failure", "success": lambda: status == "success"}
            judged = STATUS_FUNCTION.search(str(step.get("if") or ""))
            if (status != "success" and not judged) or not condition(step.get("if"), self.scope, functions):
                self.steps.append({"name": name, "outcome": "skipped", "conclusion": "skipped", "status": None,
                                   "stdout": "", "stderr": "", "calls": []})
                continue
            if "uses" in step:
                status, stdout, stderr, outputs = self.action(step), "", "", {}
            else:
                status, stdout, stderr, outputs = self.shell(step)
            outcome = "failure" if status else "success"
            calls = gh_calls(self.gh)
            self.steps.append({"name": name, "outcome": outcome, "status": status, "stdout": stdout,
                               "conclusion": "success" if step.get("continue-on-error") is True else outcome,
                               "stderr": stderr, "calls": calls[seen:]})
            seen = len(calls)
            if step.get("id"):
                self.scope["steps"][step["id"]] = {"outputs": outputs, "outcome": outcome}
        self.calls = [c for s in self.steps for c in s["calls"]]
        return self

    def step(self, name):
        found = [s for s in self.steps if s["name"] == name]
        self.test.assertEqual(len(found), 1, (name, [s["name"] for s in self.steps]))
        return found[0]

    def outcomes(self):
        return [(s["name"], s["outcome"]) for s in self.steps]

    def output(self):
        """Everything the job's steps printed."""
        return "".join(s["stdout"] + s["stderr"] for s in self.steps)

    def action(self, step):
        for prefix, emulated in (("actions/checkout@", self.checkout), ("actions/upload-artifact@", self.upload),
                                 ("actions/download-artifact@", self.download)):
            if step["uses"].startswith(prefix):
                return emulated(step)
        self.test.fail("a step uses %s, which Job does not run" % step["uses"])

    def given(self, step, keys):
        """The `with:` of step, each value as GitHub writes it into the action's input; keys are the inputs Job
        reads, and another input fails the test."""
        given = {key: gh_text(value(text, self.scope)) for key, text in (step.get("with") or {}).items()}
        self.test.assertLessEqual(set(given), set(keys), step["uses"])
        return given

    def checkout(self, step):
        given = step.get("with") or {}
        cone = given.get("sparse-checkout-cone-mode", True) not in (False, "false")
        self.origin.checkout(self.work, gh_text(value(given["ref"], self.scope)), str(given["sparse-checkout"]).split(),
                             cone)
        return 0

    def upload(self, step):
        given = self.given(step, ("name", "path", "if-no-files-found", "retention-days", "overwrite"))
        github, path = self.scope["github"], given["path"]
        if not os.path.isfile(path):
            return 1 if given.get("if-no-files-found") == "error" else 0
        run_id, kept = int(github["run_id"]), stored(self.gh)
        same = [a for a in kept["artifacts"] if a["name"] == given["name"] and a.get("run_id") == run_id]
        if same and given.get("overwrite") != "true":
            return 1        # upload-artifact v4 refuses a second artifact of one name in one run
        branch = github["ref"][len("refs/heads/"):] if github["ref"].startswith("refs/heads/") else github["ref"]
        with open(path, encoding="utf-8") as f:
            text = f.read()
        kept["artifacts"] = [a for a in kept["artifacts"] if a not in same] + [{
            "id": 1 + max([a["id"] for a in kept["artifacts"]], default=1000), "name": given["name"],
            "run_id": run_id, "created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "expired": False,
            "retention_days": int(given.get("retention-days") or 90),
            "workflow_run": {"id": run_id, "repository_id": 1, "head_repository_id": 1, "head_branch": branch,
                             "head_sha": github["sha"]},
            "files": {os.path.basename(path): text}}]
        kept["runs"][str(run_id)] = {"path": os.path.relpath(self.path, REPO), "event": github["event_name"],
                                     "head_branch": branch}
        store(self.gh, kept)
        return 0

    def download(self, step):
        given = self.given(step, ("pattern", "path", "merge-multiple"))
        run_id = int(self.scope["github"]["run_id"])
        found = [artifact for artifact in stored(self.gh)["artifacts"]
                 if artifact.get("run_id") == run_id and fnmatch.fnmatchcase(artifact["name"], given["pattern"])]
        for artifact in found:
            # download-artifact v8.0.2 makes no folder of the name for the one artifact that its pattern matches
            merged = given.get("merge-multiple") == "true" or len(found) == 1
            folder = given["path"] if merged else os.path.join(given["path"], artifact["name"])
            os.makedirs(folder, exist_ok=True)
            for name, text in artifact["files"].items():
                with open(os.path.join(folder, name), "w", encoding="utf-8") as f:
                    f.write(text)
        return 0

    def shell(self, step):
        text = self.edits.get(step.get("name"), step["run"])
        self.test.assertNotIn("${{", text, "a run: text with an expression in it")
        output = os.path.join(self.temp, "output-%d" % len(self.steps))
        github = self.scope["github"]
        if self.api is None:
            self.api = api_server(self.test, self.gh, github["token"])
        env = child_environment(self.home, PATH=self.gh + os.pathsep + os.environ["PATH"], GIT_CONFIG_NOSYSTEM="1",
                                CI="true", RUNNER_TEMP=self.temp, GITHUB_OUTPUT=output, GITHUB_WORKSPACE=self.work,
                                GITHUB_REPOSITORY=github["repository"], GITHUB_EVENT_NAME=github["event_name"],
                                GITHUB_API_URL=self.api)
        env.update(self.variables)
        env.update(self.scope["env"])
        env.update({key: gh_text(value(v, self.scope)) for key, v in (step.get("env") or {}).items()})
        os.makedirs(self.work, exist_ok=True)       # the workspace is there for a job that checks nothing out too
        r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", text], cwd=self.work, env=env,
                           capture_output=True, text=True)
        outputs = {}
        if os.path.exists(output):
            with open(output) as f:
                outputs = dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)
        return r.returncode, r.stdout, r.stderr, outputs


def load_scanner(path=SCANNER):
    spec = importlib.util.spec_from_file_location("held_content_scan_under_test", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def draw(n, alphabet):
    """n bytes of alphabet from os.urandom, as the scanner's self-test draws a canary from /dev/urandom."""
    return bytes(alphabet[c % len(alphabet)] for c in os.urandom(n))


def sample(name):
    """A fresh sample of the row `name` of detectors.tsv, drawn from its canary template, which the row's own
    pattern finds: the text a pull request must not add."""
    scanner = load_scanner()
    with open(DETECTORS, encoding="utf-8") as f:
        rows = {d.name: d for d in scanner.parse_table(f.read(), "detectors.tsv")}
    text = scanner.draw_canary(rows[name].canary, draw)
    assert rows[name].rx.search(text), name
    return text.decode("ascii")


# hit lines, as the scanner prints them
HIT = re.compile(r"^  (\S.*?)  (detector \S+ \(\S+\)|private row \d+)$")


def hits(stdout):
    """(place, detector) of each hit line of the scanner's output."""
    return [found.groups() for found in map(HIT.match, stdout.split("\n")) if found]


class Covers:
    def assertCovers(self, stdout):
        """The first line says that the run covers the patterns of detectors.tsv only, and that the private table runs
        in a workflow that no release carries, whose output is not public."""
        first = stdout.split("\n")[0]
        for word in ("detectors.tsv", " only", "no release carries", "not public"):
            self.assertIn(word, first, stdout)


def held_origin(test, files):
    """An Origin in a scratch folder that test deletes after it.  Its first commit holds the files of .github/held and
    files ({path: text}), which may change one of those files."""
    root = tempfile.mkdtemp()
    test.addCleanup(shutil.rmtree, root)
    held = {}
    for path in HELD_FILES:
        with open(path, "rb") as f:
            held[".github/held/" + os.path.basename(path)] = f.read()
    return Origin(os.path.join(root, "repository"), dict(held, **files))


def scan_legs(test, origin, github, inputs=None):
    """The jobs of the scan job of held-content.yml on the event of github, not run: one for each entry of its matrix,
    in its order, each with the strategy context that GitHub gives it (job-index, from 0, and job-total)."""
    legs = load_workflow(HELD_CONTENT)["jobs"]["scan"]["strategy"]["matrix"]["leg"]
    return [Job(test, HELD_CONTENT, "scan", github, origin, inputs=inputs, matrix={"leg": leg},
                strategy={"job-index": k, "job-total": len(legs)}) for k, leg in enumerate(legs)]


def check_job(test, origin, github, scan, demonstrate, inputs=None):
    """The job held-content of held-content.yml on the event of github, not run, after a scan job whose result is scan
    and a demonstrate job whose result is demonstrate (success, failure, cancelled or skipped)."""
    return Job(test, HELD_CONTENT, "held-content", github, origin, inputs=inputs,
               needs={"scan": {"result": scan, "outputs": {}}, "demonstrate": {"result": demonstrate, "outputs": {}}})


def public_run(test, origin, github, inputs=None, edits=None):
    """One run of held-content.yml on the event of github, job by job as GitHub runs them: each job of scan_legs and the
    demonstrate job, each when its `if:` holds, each step with the text that edits ({step name: text}) gives for its
    name; then the job held-content (check_job), when its `if:` holds, with the result of each as its needs.  With the
    scan job's fail-fast, true when its strategy does not set it, a leg that fails cancels each leg after it, which
    then runs no step, as GitHub cancels each job of a matrix that has not ended.  A matrix job's result is failure
    when one of its jobs failed, else cancelled when one was cancelled, success when each passed, and skipped when none
    ran.  Returns (the scan jobs whose `if:` holds, in the order of their legs, the demonstrate job, the job
    held-content), each run when its `if:` holds."""
    legs = [leg for leg in scan_legs(test, origin, github, inputs) if leg.runs()]
    demonstrate = Job(test, HELD_CONTENT, "demonstrate", github, origin, inputs=inputs)
    fail_fast = bool(legs) and legs[0].job["strategy"].get("fail-fast", True) is not False
    ended, stopped = [], []
    for leg in legs:
        leg.edits.update(edits or {})
        if fail_fast and any(job.failed() for job in ended):
            stopped.append(leg)
        else:
            ended.append(leg.run())
    demonstrated = demonstrate.runs()
    if demonstrated:
        demonstrate.edits.update(edits or {})
        demonstrate.run()
    scan = ("skipped" if not legs else "failure" if any(job.failed() for job in ended)
            else "cancelled" if stopped else "success")
    shown = "skipped" if not demonstrated else "failure" if demonstrate.failed() else "success"
    check = check_job(test, origin, github, scan, shown, inputs)
    if check.runs():
        check.run()
    return legs, demonstrate, check


@unittest.skipIf(HELD_CONTENT_ABSENT, HELD_CONTENT_ABSENT)
class HeldContentWorkflow(Covers, unittest.TestCase):
    """held-content.yml with no HELD_CONTENT_RULES, run job by job (public_run): the `if:` of each job; the legs of the
    scan job, each with its checkout of the merge commit GitHub built (sparse, .github/held alone), the move to its
    first parent, the base, its test of the base's scanner, its range step and its scan step; the demonstrate job; and
    the job held-content, the check, which joins them."""

    FILES = {"README.md": "A scratch repository of the held-content tests.\n", "docs/a.txt": "the first line\n"}

    def setUp(self):
        self.origin = held_origin(self, self.FILES)

    def workflow_run(self, head, labels=(), edits=None):
        """public_run on a pull_request event of pull request 7, from main of self.origin to head."""
        self.origin.publish(head)
        return public_run(self, self.origin, pull_request(self.origin, head, labels=labels), edits=edits)

    def branch(self, name):
        """The commits that follow go on a branch `name` of their own, from the first commit."""
        git(self.origin.src, "checkout", "-q", "-b", name, self.origin.base)

    def assertPasses(self, check, passes=True):
        self.assertEqual(check.step(GATE)["outcome"], "success" if passes else "failure", check.output())

    def test_it_starts_on_pull_request_with_no_secret_and_runs_in_the_public_repository_alone(self):
        workflow = yamlio.load_file(HELD_CONTENT)
        self.assertEqual(workflow["name"], "held-content")
        self.assertNotIn("pull_request_target", workflow["on"])
        self.assertEqual(workflow["on"]["pull_request"],
                         {"types": ["opened", "synchronize", "reopened", "labeled", "unlabeled"]})
        with open(HELD_CONTENT, encoding="utf-8") as f:
            self.assertNotIn("secrets.", f.read())
        head = self.origin.commit("a clean change", {"docs/b.txt": "nothing held here\n"})
        self.origin.publish(head)
        merge_group = {"event_name": "merge_group", "token": TOKEN, "sha": head,
                       "ref": "refs/heads/gh-readonly-queue/main/pr-7-" + self.origin.base,
                       "event": {"merge_group": {"base_sha": self.origin.base, "head_sha": head}}}
        dispatch = {"event_name": "workflow_dispatch", "token": TOKEN, "sha": head, "ref": "refs/heads/main",
                    "event": {"inputs": {}}}
        # Each event runs the legs or the demonstration, never both and never neither: the input of a run by hand or
        # the label makes it the demonstration.  The check runs after any result of the legs (always()).  In any
        # other repository no job runs, the check neither.
        for event, github, inputs, demonstrates in (
                ("a pull request", pull_request(self.origin, head), None, False),
                ("a pull request with the label", pull_request(self.origin, head, labels=("prove-it-can-fail",)),
                 None, True),
                ("a merge group", merge_group, None, False),
                ("a run by hand", dispatch, {"demonstrate_a_refusal": False}, False),
                ("a run by hand with the input", dispatch, {"demonstrate_a_refusal": True}, True)):
            for repository in (PUBLIC, "acme/proofs"):
                with self.subTest(event=event, repository=repository):
                    github, public = dict(github, repository=repository), repository == PUBLIC
                    legs = scan_legs(self, self.origin, github, inputs)
                    self.assertGreater(len(legs), 1)
                    self.assertEqual({leg.runs() for leg in legs}, {public and not demonstrates})
                    self.assertEqual(Job(self, HELD_CONTENT, "demonstrate", github, self.origin, inputs=inputs).runs(),
                                     public and demonstrates)
                    for scan in ("success", "failure", "cancelled", "skipped"):
                        self.assertEqual(check_job(self, self.origin, github, scan, "skipped", inputs).runs(), public)

    def test_a_clean_change_passes_and_says_it_covers_detectors_tsv_only(self):
        head = self.origin.commit("a clean change", {"docs/b.txt": "nothing held here\n"})
        legs, demonstrate, check = self.workflow_run(head)
        # each leg K of the N legs gives the base's scanner --leg K/N, and each passes
        for k, leg in enumerate(legs):
            with self.subTest(leg=k):
                # the checkout, the base step, the test of the scanner, the range step and the scan
                self.assertEqual([o for _, o in leg.outcomes()], ["success"] * 5, leg.output())
                # the scanner ran at the base, the merge commit's first parent
                self.assertEqual(git(leg.work, "rev-parse", "HEAD"), self.origin.base, leg.output())
                scan = leg.step(SCAN)
                self.assertEqual((leg.failed(), scan["status"]), (False, 0), leg.output())
                self.assertCovers(scan["stdout"])
                self.assertIn("HELD CONTENT: clean", scan["stdout"])
                self.assertIn(" of leg %d/%d of the commits up to head %s " % (k, len(legs), head), scan["stdout"])
        self.assertFalse(demonstrate.runs())
        self.assertPasses(check)

    def test_a_sample_fails_the_scan_which_names_its_place_by_number_alone(self):
        in_message, in_name, in_line = sample("github-token"), sample("aws-key"), sample("slack-token")
        first = self.origin.commit("a first, clean commit", {"docs/b.txt": "clean\n"})
        head = self.origin.commit("a second commit\n\nIt quotes %s here.\n" % in_message, {
            "notes/%s.txt" % in_name: "clean\n", "docs/a.txt": "the first line\n%s\n" % in_line})
        legs, _, check = self.workflow_run(head)
        commits, paths = self.origin.places(head)
        name, line = paths.index("notes/%s.txt" % in_name) + 1, paths.index("docs/a.txt") + 1
        # each hit is named as a scan of the whole change names it, by the leg whose share holds its place: the
        # message by leg 0, and path P by leg P % N
        owners = {("commit %d" % (commits.index(head) + 1), "detector github-token (secret)"): 0,
                  ("path %d" % name, "detector aws-key (secret)"): name % len(legs),
                  ("path %d line 2" % line, "detector slack-token (secret)"): line % len(legs)}
        for k, leg in enumerate(legs):
            with self.subTest(leg=k):
                scan = leg.step(SCAN)
                own = sorted(hit for hit, owner in owners.items() if owner == k)
                self.assertEqual((scan["status"], sorted(hits(scan["stdout"]))), (3 if own else 0, own), leg.output())
                self.assertCovers(scan["stdout"])
                self.assertIn(head, scan["stdout"])
                # the scan names the head and no other commit
                for other in (first, self.origin.base):
                    self.assertNotIn(other[:7], scan["stdout"] + scan["stderr"])
        self.assertPasses(check, False)
        output = "".join(job.output() for job in legs + [check])
        for withheld in (in_message, in_name, in_line, "notes/", "docs/a.txt"):
            self.assertNotIn(withheld, output)

    def test_a_submodule_is_a_path_with_no_text(self):
        in_name = sample("aws-key")
        head = self.origin.commit("two submodules", gitlinks={"vendor/lib": self.origin.base,
                                                              "vendor/%s" % in_name: self.origin.base})
        legs, _, check = self.workflow_run(head)
        _, paths = self.origin.places(head)
        self.assertEqual(paths, ["vendor/%s" % in_name, "vendor/lib"])
        # path 1 is leg 1's
        self.assertEqual([(leg.step(SCAN)["status"], hits(leg.step(SCAN)["stdout"])) for leg in legs],
                         [(3, [("path 1", "detector aws-key (secret)")]) if k == 1 % len(legs) else (0, [])
                          for k in range(len(legs))], "".join(leg.output() for leg in legs))
        self.assertPasses(check, False)
        self.assertNotIn(in_name, "".join(job.output() for job in legs + [check]))

    def test_the_check_passes_only_when_every_leg_passed_and_no_demonstration_ran(self):
        # A matrix job's result is failure when a leg failed, cancelled when one was cancelled, and skipped when no leg
        # ran: then nothing was read.  The demonstration fails whatever it finds.
        head = self.origin.commit("a clean change", {"docs/b.txt": "nothing held here\n"})
        self.origin.publish(head)
        github = pull_request(self.origin, head)
        for scan, demonstrate, passes in (("success", "skipped", True), ("failure", "skipped", False),
                                          ("cancelled", "skipped", False), ("skipped", "skipped", False),
                                          ("skipped", "failure", False), ("skipped", "cancelled", False),
                                          ("success", "success", False)):
            with self.subTest(scan=scan, demonstrate=demonstrate):
                self.assertPasses(check_job(self, self.origin, github, scan, demonstrate).run(), passes)

    def test_where_the_base_s_scanner_takes_no_leg_leg_0_scans_the_whole_change_alone(self):
        # On a base whose scanner takes no --leg, leg 0 scans the whole change with no --leg, and each other leg reads
        # nothing, says so, and passes, so that the check passes or fails as leg 0 does.  A sample in path 1, which
        # leg 1 would read, is found by leg 0.
        # The answer of the test made `false`, with this checkout's scanner: the scan step's own text for that answer.
        edits = {LEGS: 'echo "legs=false" >> "$GITHUB_OUTPUT"'}
        for what, line in (("clean", "nothing held here"), ("held", sample("slack-token"))):
            with self.subTest(head=what):
                self.branch(what)
                head = self.origin.commit("a %s change" % what, {"docs/a.txt": "the first line\n%s\n" % line})
                legs, _, check = self.workflow_run(head, edits=edits)
                whole = [] if what == "clean" else [("path 1 line 2", "detector slack-token (secret)")]
                self.assertGreater(len(legs), 1)
                for k, leg in enumerate(legs):
                    scan = leg.step(SCAN)
                    if k == 0:
                        self.assertEqual((scan["status"], hits(scan["stdout"])), (3 if whole else 0, whole),
                                         leg.output())
                        self.assertCovers(scan["stdout"][scan["stdout"].index("HELD CONTENT"):])
                        self.assertIn(" of the commits up to head %s" % head, scan["stdout"])
                        self.assertNotIn(" of leg ", scan["stdout"])
                    else:
                        self.assertEqual(scan["status"], 0, leg.output())
                        self.assertIn("takes no --leg", scan["stdout"])
                        self.assertNotIn("HELD CONTENT", scan["stdout"] + scan["stderr"])
                self.assertPasses(check, not whole)
                output = "".join(job.output() for job in legs + [check])
                for withheld in [line, "docs/"] if whole else ["docs/"]:
                    self.assertNotIn(withheld, output)

    def test_a_base_scanner_that_cannot_be_read_fails_each_leg_and_is_not_taken_for_one_without_legs(self):
        with open(SCANNER, "rb") as f:
            scanner = f.read()
        for why, broken in (("a line that is no Python", scanner + b"\nthis line is no Python\n"),
                            ("no records_for_commits", scanner + b"\ndel records_for_commits\n")):
            with self.subTest(why=why):
                self.origin = held_origin(self, dict(self.FILES, **{".github/held/held_content_scan.py": broken}))
                head = self.origin.commit("a clean change", {"docs/b.txt": "nothing held here\n"})
                legs, _, check = self.workflow_run(head)
                for leg in legs:
                    self.assertEqual(leg.step(LEGS)["outcome"], "failure", leg.output())
                    self.assertTrue(leg.failed())
                    self.assertNotIn("takes no --leg", leg.output())
                self.assertPasses(check, False)

    def test_the_demonstration_plants_every_pattern_of_detectors_tsv_and_ends_red(self):
        head = self.origin.commit("a clean change", {"docs/b.txt": "nothing held here\n"})
        legs, demonstrate, check = self.workflow_run(head, labels=("prove-it-can-fail",))
        # one job scans, whole, and no leg of the scan job runs
        self.assertEqual(legs, [])
        step = demonstrate.step(PLANT)
        self.assertEqual(step["outcome"], "failure", demonstrate.output())
        self.assertIn("::error::HELD CONTENT:", step["stdout"], demonstrate.output())
        self.assertIn(" of the commits up to head ", step["stdout"])
        self.assertNotIn(" of leg ", step["stdout"])
        # the scan's exit 3 does not end the step: the step reports it, and then ends red on purpose
        lines = step["stdout"].split("\n")
        self.assertIn("The scan of the planted commit exited 3 (3 is a refusal).", lines, demonstrate.output())
        self.assertIn("::error::demonstration: the check refused the planted canaries, as it must. This run is red "
                      "on purpose.", lines, demonstrate.output())
        self.assertEqual(step["status"], 1, demonstrate.output())
        self.assertCovers(step["stdout"])
        with open(DETECTORS, encoding="utf-8") as f:
            public = {d.name for d in load_scanner().parse_table(f.read(), "detectors.tsv")}
        found = {d.split()[1] for _, d in hits(step["stdout"])}
        self.assertEqual(public - found, set(), "a pattern of detectors.tsv the demonstration did not plant")
        self.assertPasses(check, False)


# the files that one change of the next class changes
MANY = 12


def fetches(trace):
    """The count of the `git fetch` processes in trace, a file that GIT_TRACE2_EVENT names: each git process writes
    one `start` event there, with its arguments."""
    with open(trace, encoding="utf-8") as f:
        events = [json.loads(line) for line in f if line.strip()]
    return sum(1 for event in events if event.get("event") == "start" and "fetch" in event.get("argv", ()))


@unittest.skipIf(HELD_CONTENT_ABSENT, HELD_CONTENT_ABSENT)
class HeldContentFetches(Covers, unittest.TestCase):
    """Each leg of the scan of held-content.yml gets the blobs of its share of a change of MANY files into its blobless
    checkout with ONE `git fetch`, and a leg whose share holds no path makes none.  Without that fetch, `git cat-file
    --batch` fetches each missing blob with a `git fetch` of its own, two for each changed path, so a large pull request
    can run past the time of the job.  A step runs its own text with GIT_TRACE2_EVENT set, and the test counts the
    fetches in the trace.  Each leg's verdict is the one that the same leg gives in a full clone of the same origin, and
    the full clone makes no fetch: its remote is gone.  The demonstration reads its one planted commit alone, whose blob
    its clone has, and makes no fetch."""

    def setUp(self):
        self.origin = held_origin(self, {"docs/f%02d.txt" % k: "the first line of file %d\n" % k
                                         for k in range(1, MANY + 1)})
        # GitHub gives an object of the repository by its id, which is how a partial clone asks for a blob
        git(self.origin.bare, "config", "uploadpack.allowAnySHA1InWant", "true")

    def change(self, lines=None):
        """A head that adds a second line to each of the MANY files: lines[k] to file k when lines has k."""
        lines = lines or {}
        return self.origin.commit("a change of %d files" % MANY, {
            "docs/f%02d.txt" % k: "the first line of file %d\n%s\n" % (k, lines.get(k, "a second line"))
            for k in range(1, MANY + 1)})

    def traced(self, job, name):
        """Run job, and the count of the fetches of its step `name`.  That step runs its own text (or the text of
        job.edits) with GIT_TRACE2_EVENT set.  The range step fetches the head, and the count leaves that fetch out."""
        trace = os.path.join(job.temp, "trace2.json")
        text = job.edits.get(name) or next(s for s in job.job["steps"] if s.get("name") == name)["run"]
        job.edits[name] = "export GIT_TRACE2_EVENT=%s\n%s" % (shlex.quote(trace), text)
        job.run()
        return fetches(trace)

    def scan(self, head):
        """The scan step of each leg of the scan job on a pull request from main to head, with the count of its
        fetches, in the order of the legs."""
        self.origin.publish(head)
        scans = []
        for leg in scan_legs(self, self.origin, pull_request(self.origin, head)):
            count = self.traced(leg, SCAN)
            scans.append((leg.step(SCAN), count))
        return scans

    def full_clone_scans(self, head, legs):
        """The scan step's command in a full clone of origin that holds head, with GIT_TRACE2_EVENT set, after the
        clone's remote is gone, once for each of legs: (K, N) for `--leg K/N`, or None for a scan of the whole change.
        Each result, with the count of its fetches."""
        d = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, d)
        clone = os.path.join(d, "clone")
        git(d, "clone", "-q", "-b", "main", "file://" + self.origin.bare, clone)
        git(clone, "fetch", "-q", "origin", "refs/pull/7/head:refs/held-content/head")
        git(clone, "remote", "set-url", "origin", "file://" + os.path.join(d, "gone.git"))
        base = git(clone, "merge-base", self.origin.base, head)
        scans = []
        for at, leg in enumerate(legs):
            trace = os.path.join(d, "trace2-%d.json" % at)
            r = subprocess.run([sys.executable, ".github/held/held_content_scan.py", "--public-only",
                                *(("--leg", "%d/%d" % leg) if leg else ()), "--commits", base, head], cwd=clone,
                               capture_output=True, text=True,
                               env=child_environment(NO_HOME, GIT_CONFIG_NOSYSTEM="1", GIT_TRACE2_EVENT=trace))
            scans.append((r, fetches(trace)))
        return scans

    @staticmethod
    def fetches_of(k, n):
        """The fetches of leg k of n: one when its share holds a path of the MANY, else none."""
        return 1 if any(p % n == k for p in range(1, MANY + 1)) else 0

    def test_a_clean_change_of_many_files_is_read_with_one_fetch_and_passes_as_in_a_full_clone(self):
        head = self.change()
        scans = self.scan(head)
        n = len(scans)
        full = self.full_clone_scans(head, [None] + [(k, n) for k in range(n)])
        self.assertEqual([(r.returncode, count) for r, count in full], [(0, 0)] * (n + 1),
                         "".join(r.stdout + r.stderr for r, _ in full))
        for k, (scan, count) in enumerate(scans):
            with self.subTest(leg=k):
                self.assertEqual(scan["status"], 0, scan["stdout"] + scan["stderr"])
                self.assertIn("HELD CONTENT: clean", scan["stdout"])
                self.assertEqual(count, self.fetches_of(k, n), "the git fetches of leg %d of %d" % (k, n))
                self.assertEqual(scan["stdout"], full[k + 1][0].stdout)

    def test_a_sample_in_a_change_of_many_files_is_read_with_one_fetch_and_gets_the_hits_of_a_full_clone(self):
        head = self.change({1: sample("slack-token"), MANY: sample("github-token")})
        scans = self.scan(head)
        n = len(scans)
        _, paths = self.origin.places(head)
        whole = [("path %d line 2" % (paths.index("docs/f01.txt") + 1), "detector slack-token (secret)"),
                 ("path %d line 2" % (paths.index("docs/f%02d.txt" % MANY) + 1), "detector github-token (secret)")]
        full = self.full_clone_scans(head, [None] + [(k, n) for k in range(n)])
        self.assertEqual((full[0][0].returncode, full[0][1], hits(full[0][0].stdout)), (3, 0, whole),
                         full[0][0].stdout + full[0][0].stderr)
        found = []
        for k, (scan, count) in enumerate(scans):
            with self.subTest(leg=k):
                leg, leg_count = full[k + 1]
                self.assertEqual((scan["status"], count, leg_count), (leg.returncode, self.fetches_of(k, n), 0),
                                 scan["stdout"] + scan["stderr"])
                self.assertEqual(scan["stdout"], leg.stdout)
                found += hits(scan["stdout"])
        # the legs give each hit of the whole scan once
        self.assertEqual(sorted(found), sorted(whole))

    def test_the_demonstration_reads_its_one_planted_commit_alone_and_fetches_nothing_after_main_moved(self):
        # Main moved after the head branched off, and main's own commit adds a fresh sample.  The demonstration checks
        # out main's tip, the base branch by name, and plants its commit on it.  It reads that commit alone: not main's
        # commit, which the merge base of the pull request would bring in, and not the pull request.  The planted blob
        # is in the clone, so the scan fetches nothing.  GitHub's merge commit is built on the moved main: main's line
        # goes before the line the head adds after it, so the two merge.
        first, held = self.origin.base, sample("slack-token")
        head = self.change()
        git(self.origin.src, "checkout", "-q", "-b", "moved", first)
        moved = self.origin.commit("main moves", {"docs/f01.txt": "%s\nthe first line of file 1\n" % held})
        self.origin.publish(head, main=moved)
        github = pull_request(self.origin, head, labels=("prove-it-can-fail",))
        # the event names the base before main moved, which the demonstration does not read
        github["event"]["pull_request"]["base"]["sha"] = first
        job = Job(self, HELD_CONTENT, "demonstrate", github, self.origin)
        count = self.traced(job, PLANT)
        step = job.step(PLANT)
        self.assertEqual(step["status"], 1, job.output())
        self.assertIn("The scan of the planted commit exited 3 (3 is a refusal).", step["stdout"].split("\n"),
                      job.output())
        # the planted commit is the one child of main's tip, its one path is the planted file, and the scan names it
        planted = git(job.work, "rev-parse", "HEAD")
        self.assertEqual(git(job.work, "rev-parse", planted + "^"), moved)
        self.assertEqual(git(job.work, "diff", "--name-only", "--no-renames", moved, planted),
                         ".github/held/demonstration/planted.txt")
        self.assertIn(" of the commits up to head %s." % planted, step["stdout"])
        # one hit place for each planted line, all of path 1, and none for main's sample
        with open(os.path.join(job.work, ".github", "held", "demonstration", "planted.txt"), "rb") as f:
            lines = f.read().split(b"\n")[:-1]
        with open(DETECTORS, encoding="utf-8") as f:
            public = {d.name for d in load_scanner().parse_table(f.read(), "detectors.tsv")}
        self.assertEqual(len(lines), len(public))
        found = hits(step["stdout"])
        self.assertEqual({place for place, _ in found}, {"path 1 line %d" % k for k in range(1, len(lines) + 1)},
                         step["stdout"])
        self.assertEqual(public - {d.split()[1] for _, d in found}, set(), step["stdout"])
        self.assertEqual(count, 0, job.output())
        # no secret, and no planted or held text in the public log
        self.assertCovers(step["stdout"])
        for withheld in lines + [held.encode(), b"docs/"]:
            self.assertNotIn(withheld, job.output().encode())


def pin_of(table):
    """The text of private-detectors.sha256 that names table: its sha256, of the text as the scanner normalises it,
    and its row count."""
    text = table.replace("\r\n", "\n").rstrip("\n") + "\n"
    rows = [line for line in text.split("\n") if line.strip() and not line.lstrip().startswith("#")]
    return "%s %d\n" % (hashlib.sha256(text.encode()).hexdigest(), len(rows))


# A made-up private table in the variable's format.  A comment and a blank line come first, so that a row's number, its
# line in the text, is not its place among the rows.  Its names and its category are words that no other output holds.
MADE_UP_TABLE = ("# a made-up private table\n\n"
                 "made-up-first\tmade-up-kind\t-\t\\bqzvx[0-9a-f]{16}\\b\tqzvx{16:hex}\n"
                 "made-up-second\tmade-up-kind\ti\t\\bwqkj-[a-z0-9-]{12}\twqkj-{12:lowerdash}\n")

# tools/oft/ci/pr-steps.sh, which a release carries: the rehearsal of a pull request's pr.yml run
PR_STEPS = os.path.join(REPO, "tools", "oft", "ci", "pr-steps.sh")


@unittest.skipIf(HELD_ABSENT, HELD_ABSENT)
class ScannerSelfTest(Covers, unittest.TestCase):
    """held_content_scan.py with the real detectors.tsv and must-pass-lines.txt, and with a scratch copy of
    .github/held whose pin names a made-up private table; and the legs of --commits (--leg K/N)."""

    def scan(self, held, *args, rules=None, cwd=None, **variables):
        env = child_environment(NO_HOME, **variables)
        if rules is not None:
            env["HELD_CONTENT_RULES"] = rules
        return subprocess.run([sys.executable, os.path.join(held, "held_content_scan.py"), *args], env=env, cwd=cwd,
                              capture_output=True, text=True)

    def held_with(self, table):
        """A scratch copy of .github/held whose pin names table (pin_of)."""
        d = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, d)
        for path in HELD_FILES:
            shutil.copyfile(path, os.path.join(d, os.path.basename(path)))
        with open(os.path.join(d, "private-detectors.sha256"), "w") as f:
            f.write(pin_of(table))
        return d

    def test_the_public_table_passes_its_self_test_with_public_only(self):
        r = self.scan(HELD, "--self-test", "--public-only")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertCovers(r.stdout)

    def test_without_public_only_a_missing_variable_stops_the_run(self):
        r = self.scan(HELD, "--self-test")
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("HELD_CONTENT_RULES is not set", r.stderr)

    def test_a_made_up_private_table_that_matches_its_pin_passes(self):
        r = self.scan(self.held_with(MADE_UP_TABLE), "--self-test", rules=MADE_UP_TABLE)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        for withheld in ("made-up-first", "made-up-second", "made-up-kind", "qzvx", "wqkj"):
            self.assertNotIn(withheld, r.stdout + r.stderr)

    def test_a_private_row_that_cannot_work_is_named_by_its_number_alone(self):
        for why, row in (
                ("it misses its own canary", "made-up-missing\tmade-up-kind\t-\t\\bqzvy[0-9]{20}\tqzvy{4:hex}"),
                ("it does not compile", "made-up-broken\tmade-up-kind\t-\tqzvy(\tqzvy{4:hex}"),
                ("it repeats a name", "made-up-first\tmade-up-kind\t-\t\\bqzvy[0-9a-f]{8}\tqzvy{8:hex}")):
            with self.subTest(why=why):
                table = MADE_UP_TABLE + row + "\n"
                r = self.scan(self.held_with(table), "--self-test", rules=table)
                self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
                self.assertIn("private row 5", r.stdout + r.stderr)   # line 5 of the table's text
                for withheld in (row.split("\t")[0], "made-up-kind", "qzvy"):
                    self.assertNotIn(withheld, r.stdout + r.stderr)

    def test_a_hit_of_a_private_row_names_no_row_and_no_category_and_never_its_text(self):
        held = self.held_with(MADE_UP_TABLE)
        root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, root)
        origin = Origin(root, {"README.md": "A scratch repository.\n"})
        planted = load_scanner().draw_canary("qzvx{16:hex}", draw).decode("ascii")
        head = origin.commit("a change", {"docs/b.txt": "clean\n%s\n" % planted})
        # HELD_CONTENT_SHOW_MATCHES shows the text with --files alone
        r = self.scan(held, "--commits", origin.base, head, rules=MADE_UP_TABLE, cwd=origin.src,
                      HELD_CONTENT_SHOW_MATCHES="1")
        self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
        self.assertEqual(hits(r.stdout), [("path 1 line 2", "private row 3")])
        for withheld in (planted, "made-up-first", "made-up-kind", "docs/b.txt", origin.base[:12]):
            self.assertNotIn(withheld, r.stdout + r.stderr)
        self.assertIn(head, r.stdout)

    def test_a_leg_that_is_not_k_of_n_legs_of_commits_stops_the_run_before_it_reads_anything(self):
        # A leg K of N legs of --commits scans its share of the change, and a clean share passes.  Any other --leg
        # stops the run with exit 2 before it prints or reads anything, so no run passes on a share that it was not
        # given.
        root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, root)
        origin = Origin(root, {"README.md": "A scratch repository.\n"})
        head = origin.commit("a clean change", {"docs/b.txt": "clean\n"})
        commits, verdict = ["--commits", origin.base, head], os.path.join(root, "verdict.json")

        def run(*words):
            return self.scan(HELD, "--public-only", *words, cwd=origin.src)

        # --leg can stand before the mode or after its arguments
        for words in (commits + ["--leg", "1/2"], ["--leg", "1/2"] + commits):
            with self.subTest(words=words):
                r = run(*words)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertIn("HELD CONTENT: clean: ", r.stdout)
                self.assertIn(" of leg 1/2 of the commits up to head %s " % head, r.stdout)
        # A K as large as N or larger, no legs, a K below 0, a number with a sign, a space, a leading zero or a digit
        # that is not ASCII, no slash, no number, two slashes, an empty K/N and none at all; then two legs, and a leg
        # of each other mode.
        cases = [commits + ["--leg", leg]
                 for leg in ("2/2", "3/2", "0/0", "-1/2", "+1/2", " 1/2", "1/2 ", "01/2", "\u0661/2", "1", "x", "0/x",
                             "/2", "1/", "1/2/3", "")]
        cases += [commits + ["--leg"], commits + ["--leg", "0/2", "--leg", "1/2"]]
        cases += [mode + ["--leg", "0/2"]
                  for mode in (["--self-test"], ["--files", "README.md"],
                               ["--pull-request", PUBLIC, head, "7", "--verdict", verdict])]
        for words in cases:
            with self.subTest(words=words):
                r = run(*words)
                self.assertEqual((r.returncode, r.stdout), (2, ""), r.stdout + r.stderr)
        self.assertFalse(os.path.exists(verdict))

    def test_the_legs_of_a_change_give_each_hit_of_the_whole_scan_once_by_its_whole_number(self):
        # The head deletes path 1 and adds path 3 as a submodule, two paths with a name and no text, and it adds a line
        # to paths 2, 4 and 5.  A sample in the message, in the names of paths 1 and 3 and in the new line of paths 2, 4
        # and 5 gives each of three legs two hits: leg 0 the message and path 3, leg 1 paths 1 and 4, and leg 2 paths 2
        # and 5, each named as the scan with no --leg names it.  Each leg runs in a blobless clone of its own: it
        # fetches the blobs of its own paths in one `git fetch`, and no other blob, and leg 0, which reads no blob,
        # makes no fetch.
        names, lines = [sample("aws-key") for _ in range(2)], [sample("slack-token") for _ in range(3)]
        root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, root)
        deleted, submodule = "a-%s.txt" % names[0], "c-%s" % names[1]
        origin = Origin(root, {deleted: "a deleted file\n", "b.txt": "b's first line\n", "e.txt": "e's first line\n"})
        os.remove(os.path.join(origin.src, deleted))
        head = origin.commit("a change\n\nIt quotes %s here.\n" % sample("github-token"), {
            "b.txt": "b's first line\n%s\n" % lines[0], "d.txt": "d's first line\n%s\n" % lines[1],
            "e.txt": "e's first line\n%s\n" % lines[2]}, gitlinks={submodule: origin.base})
        self.assertEqual(origin.places(head)[1], [deleted, "b.txt", submodule, "d.txt", "e.txt"])
        aws, slack = "detector aws-key (secret)", "detector slack-token (secret)"
        message, path1, path2, path3, path4, path5 = (("commit 1", "detector github-token (secret)"), ("path 1", aws),
                                                      ("path 2 line 2", slack), ("path 3", aws),
                                                      ("path 4 line 2", slack), ("path 5 line 2", slack))
        whole = self.scan(HELD, "--public-only", "--commits", origin.base, head, cwd=origin.src)
        self.assertEqual((whole.returncode, hits(whole.stdout)), (3, [message, path1, path2, path3, path4, path5]),
                         whole.stdout + whole.stderr)
        legs = ([message, path3], [path1, path4], [path2, path5])

        def blob(commit, path):
            return git(origin.src, "rev-parse", "%s:%s" % (commit, path))

        # the blobs that the records of each path read: none for the deleted path 1 and the submodule path 3
        reads = {1: set(), 2: {blob(origin.base, "b.txt"), blob(head, "b.txt")}, 3: set(), 4: {blob(head, "d.txt")},
                 5: {blob(origin.base, "e.txt"), blob(head, "e.txt")}}
        git(origin.bare, "config", "uploadpack.allowAnySHA1InWant", "true")
        origin.publish(head)
        for k, want in enumerate(legs):
            with self.subTest(leg=k):
                clone, trace = os.path.join(root, "leg-%d" % k), os.path.join(root, "trace-%d.json" % k)
                git(root, "clone", "-q", "--no-checkout", "--filter=blob:none", "file://" + origin.bare, clone)
                git(clone, "fetch", "-q", "origin", "refs/pull/7/head")
                r = self.scan(HELD, "--public-only", "--commits", origin.base, head, "--leg", "%d/3" % k, cwd=clone,
                              GIT_CONFIG_NOSYSTEM="1", GIT_TRACE2_EVENT=trace)
                self.assertEqual((r.returncode, hits(r.stdout)), (3, want), r.stdout + r.stderr)
                # --missing=print lists each object that the clone does not have, and fetches none of them
                missing = {line[1:] for line in git(clone, "rev-list", "--objects", "--missing=print", head).split("\n")
                           if line.startswith("?")}
                own = set().union(*(reads[p] for p in reads if p % 3 == k))
                other = set().union({blob(origin.base, deleted)}, *(reads[p] for p in reads if p % 3 != k))
                self.assertEqual((own & missing, other - missing), (set(), set()))
                self.assertEqual(fetches(trace), 1 if own else 0)

    def test_cloud_signature_finds_the_signature_of_a_signed_link_in_any_case(self):
        """cloud-signature and cloud-signature-form refuse each line of `found`, each by the row it names, and no line
        of `clean` (Dispatch issue OSSV-591).  A signed link's signature lets anyone who holds it read or write the
        object until the link expires, and the tools that print a signed link write it in each of these forms, its
        name in any letter case.  Each clean line is a near miss that a row must not refuse."""
        scanner = load_scanner()
        cloud, form = "detector cloud-signature (secret)", "detector cloud-signature-form (secret)"
        html = ('<a href="https://storage.googleapis.com/b/o?x-goog-date=20261224T000000Z&amp;x-goog-signature%s'
                '{64:hex}">')
        escaped = "&lt;input name=%sx-goog-signature%s value=%s{64:hex}%s&gt;"

        def apart(gap, value_first=False):
            """A form input with `gap` spaces between its name and its value."""
            if value_first:
                return '<input value="{64:hex}"%sname="x-goog-signature">' % (" " * gap)
            return '<input name="x-goog-signature"%svalue="{64:hex}">' % (" " * gap)
        # Each line is drawn from its template as a canary is: {N:hex} is N fresh lowercase hex digits.  Each line
        # that must be refused has the row that must refuse it.
        found = {
            "a gcloud link":
                (cloud, "https://storage.googleapis.com/b/o?x-goog-expires=3120&x-goog-signature={512:hex}"),
            "an S3 link in lower case":
                (cloud, "https://b.s3.amazonaws.com/o?X-Amz-Expires=60&x-amz-signature={64:hex}"),
            "the canary's form": (cloud, "X-Goog-Signature={32:hex}"),
            "a link in another link's query, %3D": (cloud, "https://example.invalid/r?to=https%3A%2F%2Fstorage."
                                                           "googleapis.com%2Fb%2Fo%3Fx-goog-signature%3D{64:hex}"),
            "a link in a link in a link, %253D": (cloud, "https://example.invalid/r?to=https%253A%252F%252Fstorage."
                                                         "googleapis.com%252Fb%252Fo%253Fx-goog-signature%253D"
                                                         "{64:hex}"),
            "a link three links deep, %25253D": (cloud, "https://example.invalid/r?to=o%25253Fx-goog-signature%25253D"
                                                        "{64:hex}"),
            "Gson's JSON, \\u003d": (cloud, '{"url": "https://storage.googleapis.com/b/o?x-goog-date=20261224T000000Z'
                                            '\\u0026x-goog-signature\\u003d{64:hex}"}'),
            "JSON's \\u0026 before the name": (cloud, '"https://storage.googleapis.com/b/o?x-goog-date=20261224T000000Z'
                                                      '\\u0026x-goog-signature={64:hex}"'),
            "a JavaScript string, \\x3d": (cloud, '"https://storage.googleapis.com/b/o?x-goog-date\\x3d20261224T000000Z'
                                                  '\\x26x-goog-signature\\x3d{64:hex}"'),
            **{"HTML, %s" % equals: (cloud, html % equals)
               for equals in ("&#61;", "&#x3d;", "&#X3D;", "&#061;", "&#x03d;", "&equals;")},
            "HTML's &amp; before the name": (cloud, html % "="),
            "a JSON field": (cloud, '  "x-goog-signature": "{64:hex}",'),
            "a JSON field with no space": (cloud, '{"X-Goog-Signature":"{64:hex}"}'),
            "a header": (cloud, "X-Goog-Signature: {64:hex}"),
            "a header, a quoted value": (cloud, 'X-Goog-Signature: "{64:hex}"'),
            "YAML, a quoted value": (cloud, "  x-goog-signature: '{64:hex}'"),
            "YAML, a quoted key": (cloud, '  "x-goog-signature": {64:hex}'),
            "a Python dict": (cloud, "{'x-goog-signature': '{64:hex}'}"),
            "a JSON field, its value in single quotes": (cloud, '{"x-goog-signature": \'{64:hex}\'}'),
            "JSON in a JSON string": (cloud, '{"body":"{\\"x-goog-signature\\":\\"{64:hex}\\"}"}'),
            "a JSON array": (cloud, '{"x-goog-signature": ["{64:hex}"]}'),
            "Go's url.Values": (cloud, "map[x-goog-algorithm:[GOOG4-RSA-SHA256] x-goog-signature:[{64:hex}]]"),
            "Python's parse_qs": (cloud, "{'x-goog-algorithm': ['GOOG4-RSA-SHA256'], "
                                         "'x-goog-signature': ['{64:hex}']}"),
            "TOML": (cloud, 'x-goog-signature = "{64:hex}"'),
            "TOML, a quoted key": (cloud, '"x-goog-signature" = "{64:hex}"'),
            "Ruby's CGI.parse": (cloud, '{"x-goog-algorithm"=>["GOOG4-RSA-SHA256"], "x-goog-signature"=>["{64:hex}"]}'),
            "Ruby 3.4's CGI.parse": (cloud, '{"x-goog-algorithm" => ["GOOG4-RSA-SHA256"], '
                                            '"x-goog-signature" => ["{64:hex}"]}'),
            # drawn here, so it holds no placeholder: with the flag `i`, [0-9a-f] takes A-F too
            "uppercase hex digits":
                (cloud, "x-goog-signature=" + scanner.draw_canary("F{63:hex}", draw).decode("ascii").upper()),
            "a POST policy's form input": (form, '<input type="hidden" name="x-goog-signature" value="{64:hex}">'),
            "a form input in single quotes": (form, "<input name='x-goog-signature' value='{64:hex}'>"),
            "a form input, spaces around =": (form, '<input name = "x-goog-signature" value = "{64:hex}">'),
            "a form input, value before name": (form, '<input value="{64:hex}" name="x-goog-signature">'),
            "a form input, another attribute between": (form, '<input name="X-Goog-Signature" type="hidden" '
                                                              'value="{64:hex}"/>'),
            "a form input in a JSON string": (form, '{"html": "<input name=\\"x-goog-signature\\" '
                                                    'value=\\"{64:hex}\\">"}'),
            "a form input in Gson's JSON": (form, '{"html":"\\u003cinput type\\u003d\\"hidden\\" name\\u003d\\"'
                                                  'x-goog-signature\\" value\\u003d\\"{64:hex}\\"\\u003e"}'),
            "a form input in Gson's JSON, \\u0027 quotes": (form, '{"html":"\\u003cinput name\\u003d\\u0027'
                                                                 'x-goog-signature\\u0027 value\\u003d\\u0027'
                                                                 '{64:hex}\\u0027\\u003e"}'),
            **{"an HTML-escaped form input, %s" % quote: (form, escaped % ((quote,) * 4))
               for quote in ("&quot;", "&#34;", "&#x22;", "&apos;", "&#39;", "&#x27;")},
            "a form input, 1,000 characters between": (form, apart(1000)),
            "a form input, value first, 1,000 characters between": (form, apart(1000, value_first=True)),
        }
        clean = {
            "31 hex digits after =": "https://storage.googleapis.com/b/o?x-goog-signature={31:hex}",
            "31 hex digits after %3d": "https://example.invalid/r?to=o%3Fx-goog-signature%3d{31:hex}",
            "a JSON field of 31 hex digits": '  "x-goog-signature": "{31:hex}",',
            "a quoted header value of 31 hex digits": 'X-Goog-Signature: "{31:hex}"',
            "a value that is no hex digits": "https://iamcredentials.googleapis.com/v1/x?x-goog-signature=secret",
            "a header with a stand-in": "X-Goog-Signature: <redacted>",
            "prose with = and no hex digit": "x-goog-signature = something that the link carries",
            "a TOML value of 31 hex digits": '"x-goog-signature" = "{31:hex}"',
            "a Ruby value of 31 hex digits": '{"x-goog-signature"=>["{31:hex}"]}',
            "a form input's template": '<input name="x-goog-signature" value="{{ signature }}">',
            "a name and a value in two tags": '<input name="x-goog-signature"><input value="{64:hex}">',
            "40 letters from g to z, no hex digit": "x-goog-signature=" + "ghijklmnopqrstuvwxyz" * 2,
            "a form input with 31 hex digits": '<input name="x-goog-signature" value="{31:hex}">',
            "a form input, 1,001 characters between": apart(1001),
            "a form input, value first, 1,001 characters between": apart(1001, value_first=True),
        }
        lines = [scanner.draw_canary(template, draw).decode("ascii")
                 for template in (*(template for _, template in found.values()), *clean.values())]
        root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, root)
        origin = Origin(root, {"README.md": "A scratch repository.\n"})
        head = origin.commit("a change", {"docs/b.txt": "signed links\n%s\n" % "\n".join(lines)})
        # The scan step's form for one whole change, with no --leg.  held-content.yml's step gives each leg --leg K/N,
        # and the legs give each hit of this form once, at the same place (the test
        # test_the_legs_of_a_change_give_each_hit_of_the_whole_scan_once_by_its_whole_number).  Here path 1 and its hits
        # are all in leg 1.
        r = self.scan(HELD, "--public-only", "--commits", origin.base, head, cwd=origin.src)
        # each hit as (the name of its line's case, its row): one hit on each line of `found`, by its row.  With no
        # limit on the diff, a failure names every case that differs.
        self.maxDiff = None
        names = {"path 1 line %d" % k: name for k, name in enumerate([*found, *clean], 2)}
        self.assertEqual((r.returncode, [(names.get(place, place), row) for place, row in hits(r.stdout)]),
                         (3, [(name, row) for name, (row, _) in found.items()]), r.stdout + r.stderr)

    # The long lines of test_no_row_takes_long_on_a_long_line: about 100 KB each, and the most seconds of this thread's
    # CPU time that one row may take on one of them.
    LONG_LINE = 100_000
    LONG_LINE_SECONDS = 1.0

    def test_no_row_takes_long_on_a_long_line(self):
        """Each row of detectors.tsv searches each of these lines of about 100 KB in at most LONG_LINE_SECONDS of CPU
        time.  A line is one record of the scan, and a pull request can add a line as long as a file: a row whose time
        grows with the square of the line's length lets one line run held-content.yml's legs past their time limit
        (Dispatch issue OSSV-591).  At 100 KB such a row takes four times its time at 50 KB and a linear row twice, so
        the bound sits far from both.  The bound is this thread's CPU time, which other processes on a loaded machine
        do not add to.  Each line matches no row, so each search reads the whole line, through the row's compiled
        pattern, as scan() does."""
        scanner = load_scanner()
        with open(DETECTORS, encoding="utf-8") as f:
            rows = scanner.parse_table(f.read(), "detectors.tsv")
        units = {
            "value attributes": scanner.draw_canary('value="{40:hex}" ', draw),
            "name attributes": b'name="x-goog-signature" ',
            "x-goog-signature repeated": b"x-goog-signature",
            "a quoted name and => before 1,000 spaces": b'"x-goog-signature" =>' + b" " * 1000,
            "name attributes in escaped quotes": b'name=\\"x-goog-signature\\" name=&quot;x-goog-signature&quot; ',
            "name attributes in Gson's escapes": b"name\\u003d\\u0027x-goog-signature\\u0027 ",
            "the scheme and host of a URL repeated": b"http://example.invalid",
            "letters and dashes, no ://": b"a-",
            "one letter": b"a",
            "password= repeated": b"password=",
            "PASSWORD=$ repeated": b"PASSWORD=$",
            "words of 1,000 letters": b"filler " + b"x" * 1000 + b" ",
            "eyJ- repeated": b"eyJ-",
        }
        slow = []
        for label, unit in units.items():
            line = unit * (self.LONG_LINE // len(unit))
            for row in rows:
                start = time.thread_time()
                found = row.rx.search(line)
                took = time.thread_time() - start
                self.assertIsNone(found, (row.name, label))
                if took > self.LONG_LINE_SECONDS:
                    slow.append("%s on %s: %.1f s" % (row.name, label, took))
        self.assertEqual(slow, [])

    def test_no_private_row_takes_long_on_a_long_line_of_its_words(self):
        """With HELD_CONTENT_RULES set to the private table that private-detectors.sha256 pins, each private row
        searches each line of about 100 KB made of the words of the private rows in at most LONG_LINE_SECONDS of CPU
        time, for the reason test_no_row_takes_long_on_a_long_line gives: a word with a space after it, a word alone,
        and a row's words with spaces between, each repeated (Dispatch issue OSSV-591).  A word is a run of letters of
        a row's pattern outside an escape and a class.  This file holds no private text, so the lines come from the
        rows that the scanner loads, and a slow row is named by its number alone.  CI's test jobs do not set it, so the
        test runs only where a person sets it."""
        if not os.environ.get("HELD_CONTENT_RULES"):
            self.skipTest("HELD_CONTENT_RULES is not set")
        _public, private = load_scanner().load_detectors()
        units = []
        for row in private:
            text = re.sub(r"\[[^\]]*\]", " ", re.sub(r"\\.", " ", row.pattern))
            words = re.findall(r"[A-Za-z][A-Za-z0-9_]+", text)
            units += [word + gap for word in words for gap in (" ", "")] + [" ".join(words) + " "]
        slow = []
        for row in private:
            for k, unit in enumerate(units, 1):
                line = unit.encode() * (self.LONG_LINE // len(unit))
                start = time.thread_time()
                row.rx.search(line)
                took = time.thread_time() - start
                if took > self.LONG_LINE_SECONDS:
                    slow.append("%s on line %d: %.1f s" % (row.label, k, took))
                    break
        self.assertEqual(slow, [])

    def test_quoted_password_finds_a_value_after_each_key_word_of_its_list(self):
        """quoted-password refuses a quoted value after each key word of its own list, in each spelling the list
        allows (Dispatch issue OSSV-591).  Two lookaheads come before the list, its first letters and its first words,
        and are there for time alone (detectors.tsv says why): a word of the list that either lookahead lacks would be
        missed with no error.  The words are read from the row, after its lookbehind, so a word added to the list is
        tested too."""
        scanner = load_scanner()
        with open(DETECTORS, encoding="utf-8") as f:
            row, = (d for d in scanner.parse_table(f.read(), "detectors.tsv") if d.name == "quoted-password")
        listed = re.search(r"\(\?<!\[a-z0-9_\]\{41\}\)\(\?:([^()]*)\)", row.pattern)
        self.assertTrue(listed, row.pattern)
        spellings = [word.replace("[_-]?", gap) for word in listed.group(1).split("|") for gap in ("_", "-", "")]
        self.assertEqual([w for w in spellings if not re.fullmatch(r"[a-z]+(?:[_-][a-z]+)?", w)], [])
        missed = sorted({word for word in spellings
                         if not row.rx.search(scanner.draw_canary(word + ' = "p{7:nsq}"', draw))})
        self.assertEqual(missed, [])

    @unittest.skipIf(absent(PR_STEPS), absent(PR_STEPS))
    def test_pr_steps_sh_passes_the_public_scan(self):
        """`held_content_scan.py --public-only --files tools/oft/ci/pr-steps.sh` exits 0.  OSSV-664 R19, check C23:
        a release carries tools/oft/ci/pr-steps.sh, so its stand-in values must match no public detector
        (environment-password matched the ones from before #4801).  Negative control: OFT_PR_STEPS names another copy
        of the file in place of this checkout's; the file from before #4801 exits 3, with four hits of
        environment-password."""
        r = self.scan(HELD, "--public-only", "--files", os.environ.get("OFT_PR_STEPS") or PR_STEPS)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)


@unittest.skipIf(GUARDS_ABSENT, GUARDS_ABSENT)
class GuardSelfTests(unittest.TestCase):
    """The self-tests of statement_freeze.py and pin_coherence.py pass, as their workflows run them before a change."""

    def test_each_guard_passes_its_self_test(self):
        for script in (STATEMENT_FREEZE, PIN_COHERENCE):
            with self.subTest(script=os.path.basename(script)):
                r = subprocess.run([sys.executable, script, "--self-test"], env=child_environment(NO_HOME),
                                   capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)


# The made-up private table of the private workflow's tests: one row for each letter of ROWS, after a comment and a
# blank line, so that row k (from 0) is line k + 3 of the text.  A sample of a row is `qzv`, the row's letter and 12
# hex digits.  No letter is a hex digit, so no row finds the sample of another row.
ROWS = "ghjkmnpqrstv"
PRIVATE_TABLE = "# a made-up private table\n\n" + "".join(
    "made-up-%s\tmade-up-kind\t-\t\\bqzv%s[0-9a-f]{12}\\b\tqzv%s{12:hex}\n" % (letter, letter, letter)
    for letter in ROWS)
# github.server_url of a run.  The address is in two parts, so that this file holds no link.
SERVER = "https:" + "//github.com"
# The artifacts of the private workflow: the record of judged pull requests, and the verdict of each head
RECORD_NAME = "held-content-private-record"
VERDICT_NAME = "held-content-private-verdict-%s"
# The run faults of the private workflow: find writes the first three, and report writes FIND when find did not finish
LIST = "the open pull requests of the public repository could not be listed"
RECORD = "the record of judged pull requests could not be read"
DEMONSTRATE = "demonstrate_pull_request names no open pull request of the public repository"
FIND = "the job that lists the pull requests did not finish"
# the head fault of a pull request whose scan job left no verdict that the report job could read
NO_VERDICT = "the scan job left no verdict that the report job could read"
# The comments of the report job.  The first line of each holds the address of the run.
MATCH = "Held content in a public pull request (held-content-private, run %s)"
MATCH_END = ("Commit K is the K-th commit of `git log --reverse <merge base>..<head>`. Path K is the K-th line of "
             "`git diff --raw --no-renames <merge base> <head>`.",
             "Decide in private. A public action on an outside author's pull request tells that author that a name "
             "matched.")
DEMONSTRATION = "Demonstration: planted samples, not held content (held-content-private, run %s)"
DEMONSTRATION_END = ("The samples are fresh random text that this run added to the scan. No public pull request "
                     "holds them.",)
HEAD_FAULT = "Fault in a scan of a public pull request (held-content-private, run %s)"
AGAIN = "The next run scans it again."
NOT_AGAIN = "No run scans it again until the pull request has a new head."
RUN_FAULT = "Fault of a run (held-content-private, run %s): %s"
BOT = "github-actions[bot]"     # the account that GitHub writes the comments of a workflow as, of the type Bot


def row(k):
    """How the scanner names row k (from 0) of PRIVATE_TABLE."""
    return "private row %d" % (k + 3)


def mark(k):
    """A fresh sample of row k (from 0) of PRIVATE_TABLE: text that a pull request must not add."""
    return "qzv%s%s" % (ROWS[k], draw(12, b"0123456789abcdef").decode("ascii"))


def made_up_head(n):
    """A made-up head: find reads no commit, and a test whose scan step writes a given verdict reads none either."""
    return "%040x" % n


def link(number):
    """How a comment links public pull request `number`: through redirect.github.com, so that GitHub writes no
    backlink on that pull request.  In two parts, so that this file holds no link."""
    return "https:" + "//redirect.github.com/%s/pull/%d" % (PUBLIC, number)


def place_line(number, head, place, name):
    """The line of a match comment or of a Demonstration comment for one place and the row `name` that matched."""
    return "- pull request %d (%s), head %s: %s %s" % (number, link(number), head, place, name)


def fault_line(number, head, fault):
    """The line of a head-fault comment for pull request `number` on head."""
    return "- pull request %d (%s), head %s: %s" % (number, link(number), head, fault)


def match_comment(url, lines):
    return "\n".join((MATCH % url,) + tuple(lines) + MATCH_END)


def demonstration_comment(url, lines):
    return "\n".join((DEMONSTRATION % url,) + tuple(lines) + DEMONSTRATION_END)


def fault_comment(url, lines, last=AGAIN):
    return "\n".join((HEAD_FAULT % url,) + tuple(lines) + (last,))


def given_comment(issue, body, login=BOT, kind="Bot"):
    """A comment of issue `issue` that the stand-in keeps before a run (install_gh)."""
    return {"issue": issue, "body": body, "user": {"login": login, "type": kind}}


def given_issue(number, state="open", labels=(LABEL,)):
    """An issue that the stand-in keeps before a run (install_gh)."""
    return {"number": number, "state": state, "title": "a made-up issue %d" % number, "body": "",
            "labels": list(labels)}


def verdict_file(head, *pull_requests, demonstration=False):
    """The verdict on head that the scanner writes, with the object of each of pull_requests (failure, error,
    success)."""
    states = {p["state"] for p in pull_requests}
    return {"head": head, "state": next((s for s in ("failure", "error", "success") if s in states), "moved"),
            "demonstration": demonstration, "pull_requests": list(pull_requests)}


def failure(number, *places):
    return {"number": number, "state": "failure", "places": [list(place) for place in places]}


def error(number, fault):
    return {"number": number, "state": "error", "fault": fault}


def success(number):
    return {"number": number, "state": "success"}


def stamp(days=0):
    """The time `days` days before now, as the record writes a time."""
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - days * 86400))


def entry(head, number, verdict="pass", since=None):
    """An entry of the record: pull request `number` on head was judged `verdict` at `since` (now by default)."""
    return {"head": head, "pull_request": number, "verdict": verdict, "since": since or stamp()}


# the run that uploads a record artifact, as GitHub gives it: a run of the private workflow on main
RECORD_RUN = {"path": ".github/workflows/held-content-private.yml", "event": "schedule", "head_branch": "main"}


def record_artifact(id, entries, created_at="2026-11-20T00:00:00Z", expired=False, branch="main", fork=False,
                    text=None):
    """A record artifact that the stand-in keeps before a run, of the run `id` (the stand-in's runs must name it),
    with the record of entries in record.json, or with text there."""
    record = {"format": 1, "entries": sorted(entries, key=lambda e: (e["head"], e["pull_request"]))}
    return {"id": id, "name": RECORD_NAME, "created_at": created_at, "expired": expired,
            "workflow_run": {"id": id, "repository_id": 1, "head_repository_id": 2 if fork else 1,
                             "head_branch": branch, "head_sha": "0" * 40},
            "files": {"record.json": json.dumps(record) if text is None else text}}


def verdict_of(job):
    """The verdict file that the scan step of the scan job `job` wrote."""
    with open(os.path.join(job.temp, "verdict", "verdict.json")) as f:
        return json.load(f)


def run_url(run):
    """The address of the run (a Run, or a Job of a run), as each comment of the run names it."""
    job = run.find if isinstance(run, Run) else run
    return "%s/%s/actions/runs/%s" % (SERVER, SELF, job.scope["github"]["run_id"])


def strings(node, where=()):
    """(the path of keys, the text) of each string of a loaded workflow."""
    if isinstance(node, dict):
        for key, item in node.items():
            yield from strings(item, where + (key,))
    elif isinstance(node, list):
        for at, item in enumerate(node):
            yield from strings(item, where + (at,))
    elif isinstance(node, str):
        yield where, node


def context_reads(workflow):
    """(the path, the read) of each read of the vars or the secrets context in a loaded workflow, by the package's one
    reader of workflow expressions (helpers.workflow_expressions and helpers.expression_contexts, whose comment says
    where GitHub reads an expression and how).  A read is lowercased: `vars`, `vars.name`, `secrets` or
    `secrets.name`, the name the one it reads first, as in `vars.NAME` or `vars['NAME']`, and none when it reads the
    context whole, as `toJSON(vars)` does; a job's `secrets:` key reads `secrets`.  An expression the grammar does not
    know reads `unparsed: <the rest>`, which no guard allows."""
    for path, expression in workflow_expressions(workflow):
        for kind, name, prop in expression_contexts(expression):
            if kind == "unparsed":
                yield path, "unparsed: " + name
            elif name.lower() in ("vars", "secrets"):
                yield path, (name + ("." + prop if prop is not None else "")).lower()
    for job, body in (workflow.get("jobs") or {}).items():
        if isinstance(body, dict) and "secrets" in body:
            yield "jobs.%s.secrets" % job, "secrets"


# A scan step that writes the verdict that a test gives for the head of its job, from the JSON file {head: verdict}
# that %s names, in place of the scanner's verdict: the tests of the report job give each verdict as they need it.  A
# head that the file does not name gets no verdict, and the step ends 1.
GIVEN_VERDICT = ('mkdir -p "$RUNNER_TEMP/verdict"\n'
                 'python3 -c \'import json, os, sys; json.dump(json.load(open(sys.argv[1]))[os.environ["HEAD"]], '
                 'open(os.path.join(os.environ["RUNNER_TEMP"], "verdict", "verdict.json"), "w"))\' %s\n')


class Run:
    """One run of held-content-private.yml on one event, job by job as GitHub runs them: find, when its `if:` holds;
    then, when the `if:` of scan holds, one scan job for each entry of find's matrix, but for a head of `stopped`,
    whose job GitHub stopped before it wrote a verdict: that job runs no step and its result is `cancelled`; then
    report and demonstrate, each when its `if:` holds.  With cancelled, a person cancelled the run while the report job
    ran: the report job has the job status `cancelled` (Job).  Each job of the run has the needs that GitHub gives it.
    Every job calls the stand-in in the directory `gh`, as gh and by HTTP.  rules is the value of the variable
    HELD_CONTENT_RULES, "" for a repository that has none.  No job prints the token of the run."""

    def __init__(self, test, github, origin, gh, rules, inputs=None, variables=None, edits=None, stopped=(),
                 cancelled=False):
        def job(name, **contexts):
            made = Job(test, PRIVATE, name, github, origin, gh=gh, inputs=inputs, variables=variables,
                       vars={"HELD_CONTENT_RULES": rules}, **contexts)
            made.edits.update(edits or {})
            return made

        self.find, self.scans, self.stopped = job("find"), [], []
        found = {"result": "skipped", "outputs": {}}
        if self.find.runs():
            found = {"result": "failure" if self.find.run().failed() else "success", "outputs": self.find.outputs()}
        plan = job("scan", needs={"find": found})
        if plan.runs():
            for entry_ in value(plan.job["strategy"]["matrix"]["include"], plan.scope):
                if entry_["head"] in stopped:
                    self.stopped.append(entry_)
                else:
                    self.scans.append(job("scan", needs={"find": found}, matrix=entry_).run())
        # the result of a matrix job: failure when one job failed, else cancelled when one was cancelled
        results = ["failure" if scan.failed() else "success" for scan in self.scans] + ["cancelled"] * len(self.stopped)
        scanned = next((r for r in ("failure", "cancelled", "success") if r in results), "skipped")
        self.report = job("report", needs={"find": found, "scan": {"result": scanned, "outputs": {}}},
                          cancelled=cancelled)
        if self.report.runs():
            self.report.run()
        self.demonstrate = job("demonstrate")
        if self.demonstrate.runs():
            self.demonstrate.run()
        # The scan step sends the token to the stand-in GitHub API, and the other steps give it to gh.
        test.assertNotIn(github["token"], self.output())

    def jobs(self):
        return [self.find] + self.scans + [self.report, self.demonstrate]

    def output(self):
        """Everything the jobs of the run printed."""
        return "".join(job.output() for job in self.jobs())

    def calls(self):
        """Each call of the stand-in that a job of the run made, in the order of the jobs."""
        return [c for job in self.jobs() for c in job.calls]


class Private(unittest.TestCase):
    """What the tests of the private workflow share: a scratch origin whose main holds .github/held with a pin for a
    made-up private table, the open pull requests that the stand-in gh serves, a run of the workflow, what the
    stand-in keeps of its writes, and what git says the scan must print."""

    @classmethod
    def setUpClass(cls):
        """A folder for the scratch origins that repository() builds once for the class and copies for each test."""
        super().setUpClass()
        cls.prototypes, cls.prototype_root = {}, tempfile.mkdtemp()
        cls.addClassCleanup(shutil.rmtree, cls.prototype_root)

    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        self.gh = os.path.join(self.root, "gh")
        self.run_ids = iter(range(4242, 1 << 30))     # each run has a run_id of its own

    def repository(self, files=(), table=PRIVATE_TABLE, name="repository"):
        """A scratch origin (self.origin) whose first commit, which main is at, holds the four files of .github/held,
        the pin among them naming table, and `files`.  The class builds each origin once, in git processes that took
        0.55 s in the pod, and each test gets a copy of it, which took 0.19 s: no test writes the one that the class
        keeps."""
        held = {}
        for path in HELD_FILES:
            with open(path, "rb") as f:
                held[".github/held/" + os.path.basename(path)] = f.read()
        held[".github/held/private-detectors.sha256"] = pin_of(table)
        held["README.md"] = "A scratch repository of the private held-content tests.\n"
        held.update(files)
        key = tuple(sorted(held.items()))
        if key not in self.prototypes:
            # a folder of its own, which no later build gets: a build that fails leaves its folder behind, and a name
            # by the count of the origins made would give the next build of the class that folder
            prototype = Origin(tempfile.mkdtemp(prefix="origin-", dir=self.prototype_root), held)
            prototype.ref("refs/heads/main", prototype.base)
            drop_hook_samples(os.path.join(prototype.src, ".git"), prototype.bare)
            self.prototypes[key] = prototype
        self.origin = self.prototypes[key].duplicate(os.path.join(self.root, name))
        return self.origin

    def clean_heads(self, count):
        """A scratch origin and `count` heads, each one clean commit on a branch of its own from the first commit."""
        origin, heads = self.repository({"docs/a.txt": "the first line\n"}), []
        for n in range(1, count + 1):
            git(origin.src, "checkout", "-q", "-B", "topic-%d" % n, origin.base)
            heads.append(origin.commit("a clean change %d" % n, {"docs/change-%d.txt" % n: "nothing held here\n"}))
        git(origin.src, "checkout", "-q", "main")
        return origin, heads

    def two_heads(self, name, clean, held, first=(("docs/a.txt", "the first line\n"),)):
        """A scratch origin whose first commit holds the files `first`, and two heads of one commit each over that
        commit, on branches of their own: clean and held, each (message, files).  Returns (the origin, the head clean,
        the head held)."""
        origin = self.repository(first, name=name)
        heads = []
        for branch, (message, files) in (("clean", clean), ("held", held)):
            git(origin.src, "checkout", "-q", "-B", branch, origin.base)
            heads.append(origin.commit(message, files))
        git(origin.src, "checkout", "-q", "main")
        return origin, heads[0], heads[1]

    def verdicts(self, origin, clean, held, sample, gh):
        """Scan the head clean (pull request 7) and the head held (pull request 8) of origin in one scheduled run:
        held's hits and the places of its verdict are git's places of sample, held gets `failure` and clean gets
        `success`.  The run."""
        gh = self.serve({"number": 7, "head": clean}, {"number": 8, "head": held}, gh=os.path.join(self.root, gh))
        run = self.run_workflow(gh=gh)
        scans = {job.scope["matrix"]["head"]: job for job in run.scans}
        expected = sorted(self.expected(held, origin.base, {0: sample}))
        self.assertEqual(sorted(hits(scans[held].step(API_SCAN)["stdout"])), expected, run.output())
        found = {head: verdict_of(job) for head, job in scans.items()}
        self.assertEqual(found[clean], verdict_file(clean, success(7)), run.output())
        ((number, state, places),) = [(p["number"], p["state"], p.get("places")) for p in found[held]["pull_requests"]]
        self.assertEqual((found[held]["state"], number, state, sorted(map(tuple, places))),
                         ("failure", 8, "failure", expected), run.output())
        return run

    def serve(self, *pulls, gh=None, **state):
        """Make the stand-in gh (in self.gh, or in gh) serve the open pull requests `pulls`, each {"number", "head"}
        with "base" and "labels", and the rest of `state`.  The head of each goes to refs/pull/<n>/head of origin, as
        GitHub keeps it, fork or not."""
        for p in pulls:
            self.origin.ref("refs/pull/%d/head" % p["number"], p["head"])
        return install_gh(gh or self.gh, dict(state, pulls=list(pulls), git=self.origin.bare))

    def github(self, event, ref="refs/heads/main", repository=SELF):
        """The github context of a run on event, which GitHub starts from main, with a run_id of its own."""
        return {"event_name": event, "repository": repository, "token": TOKEN, "ref": ref,
                "sha": git(self.origin.bare, "rev-parse", "refs/heads/main"), "server_url": SERVER,
                "run_id": str(next(self.run_ids)), "event": {}}

    def inputs(self, event, inputs):
        """The inputs context of a run on event: on workflow_dispatch, the defaults of the two inputs under inputs."""
        if event != "workflow_dispatch":
            return dict(inputs or {})
        return dict({"demonstrate_pull_request": "", "demonstrate_a_refusal": False}, **(inputs or {}))

    def run_workflow(self, event="schedule", rules=PRIVATE_TABLE, gh=None, inputs=None, variables=None, edits=None,
                     stopped=(), cancelled=False, **github):
        """One Run on event.  The scanner waits no time between its requests: the tests of its spacing are apart."""
        return Run(self, self.github(event, **github), self.origin, gh or self.gh, rules,
                   inputs=self.inputs(event, inputs),
                   variables=dict({"HELD_CONTENT_REQUEST_GAP": "0"}, **(variables or {})), edits=edits, stopped=stopped,
                   cancelled=cancelled)

    def job(self, name, event="schedule", rules=PRIVATE_TABLE, gh=None, inputs=None, needs=None, cancelled=False,
            **github):
        """The job `name` of a run on event, not run yet."""
        return Job(self, PRIVATE, name, self.github(event, **github), self.origin, gh=gh or self.gh,
                   inputs=self.inputs(event, inputs), needs=needs, vars={"HELD_CONTENT_RULES": rules},
                   variables={"HELD_CONTENT_REQUEST_GAP": "0"}, cancelled=cancelled)

    def judge(self, verdicts, pulls=None, event="schedule", gh=None, inputs=None, stopped=(), cancelled=False,
              **state):
        """One Run on event whose scan jobs write verdicts ({head: verdict}) in place of the scanner's (GIVEN_VERDICT),
        with the stand-in in self.gh, or in gh.  It serves the open pull requests `pulls`, by default the pull requests
        of verdicts on their heads, and the rest of state.  The heads are made-up ones (made_up_head)."""
        handle, path = tempfile.mkstemp(suffix=".json", dir=self.root)
        with os.fdopen(handle, "w") as f:
            json.dump(verdicts, f)
        if pulls is None:
            pulls = [{"number": p["number"], "head": head} for head, v in verdicts.items() for p in v["pull_requests"]]
        install_gh(gh or self.gh, dict(state, pulls=pulls, git=self.origin.bare))
        return self.run_workflow(event, gh=gh, inputs=inputs, stopped=stopped, cancelled=cancelled,
                                 edits={API_SCAN: GIVEN_VERDICT % shlex.quote(path)})

    def comments(self, gh=None):
        """The body of each comment that the stand-in keeps, oldest first."""
        return [c["body"] for c in stored(gh or self.gh)["comments"]]

    def record(self, gh=None):
        """(head, pull request, verdict) of each entry of the newest record artifact, or None when there is none."""
        found = [a for a in stored(gh or self.gh)["artifacts"] if a["name"] == RECORD_NAME]
        if not found:
            return None
        newest = max(found, key=lambda a: a["id"])
        return [(e["head"], e["pull_request"], e["verdict"])
                for e in json.loads(newest["files"]["record.json"])["entries"]]

    def assertNoWrite(self, run):
        """No call of the run writes: no label, no issue, no comment, no other call but a GET."""
        self.assertEqual([(c["method"], c["endpoint"]) for c in run.calls() if c["method"] != "GET"], [],
                         run.output())

    def blob(self, oid):
        done = subprocess.run(["git", "-C", self.origin.src, "cat-file", "blob", oid], capture_output=True, check=True)
        return done.stdout.decode("latin-1")

    def expected(self, head, base, marks):
        """What git says the scan must print for base..head, as a set of (place, row): for each of marks ({row from
        0: sample}), the commits of `git log --reverse` whose message holds it, the paths of `git diff --raw
        --no-renames` whose name holds it, and the lines that hold it and are new in a path.  A file with a zero
        byte is left to the test."""
        src, out = self.origin.src, set()

        def find(place, text):
            out.update((place, row(k)) for k, sample in marks.items() if re.search(r"\b%s\b" % sample, text))

        for k, commit in enumerate(filter(None, self.origin.places(head, base)[0]), 1):
            find("commit %d" % k, git(src, "log", "-1", "--format=%B", commit))
        raw = git(src, "diff", "--raw", "--no-renames", "--abbrev=40", base, head)
        for k, line in enumerate(raw.split("\n") if raw else [], 1):
            meta, path = line.split("\t", 1)
            old_mode, new_mode, old, new = meta.lstrip(":").split()[:4]
            find("path %d" % k, path)
            absent_or_submodule = ("000000", "160000")
            text = "" if new_mode in absent_or_submodule else self.blob(new)
            if "\0" in text:
                continue
            before = set() if old_mode in absent_or_submodule else set(self.blob(old).split("\n"))
            for n, new_line in enumerate(text.split("\n"), 1):
                if new_line not in before:
                    find("path %d line %d" % (k, n), new_line)
        return out


class StandInAnswers(unittest.TestCase):
    """The answers of FAKE_GH have keys that GitHub's answers have, and each key that the private workflow reads.  The
    key sets below were read from GitHub on 2026-11-24 with the command above each, and they hold no value of an
    answer.  "the internal repository" stands in each command for the repository that runs held-content-private.yml:
    a release carries this file, so it names no private repository."""

    # gh api 'repos/<the internal repository>/actions/artifacts?name=held-refscan-report&per_page=3'
    ARTIFACTS = {"artifacts", "total_count"}
    ARTIFACT = {"archive_download_url", "created_at", "digest", "expired", "expires_at", "id", "name", "node_id",
                "size_in_bytes", "updated_at", "url", "workflow_run"}
    WORKFLOW_RUN = {"head_branch", "head_repository_id", "head_sha", "id", "repository_id"}
    # gh api repos/<the internal repository>/actions/runs/45327933702
    RUN = {"actor", "artifacts_url", "cancel_url", "check_suite_id", "check_suite_node_id", "check_suite_url",
           "conclusion", "created_at", "display_title", "event", "head_branch", "head_commit", "head_repository",
           "head_sha", "html_url", "id", "jobs_url", "logs_url", "name", "node_id", "path", "previous_attempt_url",
           "pull_requests", "referenced_workflows", "repository", "rerun_url", "run_attempt", "run_number",
           "run_started_at", "status", "triggering_actor", "updated_at", "url", "workflow_id", "workflow_url"}
    # gh api repos/<the internal repository>/actions/artifacts/14890443949/zip gave a zip whose one file is at its root
    # gh api 'repos/<the internal repository>/issues?labels=held-public-ref&state=all&per_page=2'
    ISSUE = {"active_lock_reason", "assignee", "assignees", "author_association", "body", "closed_at", "closed_by",
             "comments", "comments_url", "created_at", "events_url", "html_url", "id", "issue_dependencies_summary",
             "issue_field_values", "labels", "labels_url", "locked", "milestone", "node_id", "number",
             "performed_via_github_app", "pinned_comment", "reactions", "repository_url", "state", "state_reason",
             "status", "sub_issues_summary", "timeline_url", "title", "type", "updated_at", "url", "user"}
    ISSUE_LABEL = {"archived_at", "archived_by", "color", "default", "description", "id", "name", "node_id", "url"}
    # gh api 'repos/<the internal repository>/issues/2986/comments?per_page=2', comments of the workflow held-refscan.
    # The user of an issue of the command above has the same keys.
    COMMENT = {"author_association", "body", "created_at", "html_url", "id", "issue_url", "minimized", "node_id",
               "performed_via_github_app", "pin", "reactions", "updated_at", "url", "user"}
    USER = {"avatar_url", "events_url", "followers_url", "following_url", "gists_url", "gravatar_id", "html_url", "id",
            "login", "node_id", "organizations_url", "received_events_url", "repos_url", "site_admin", "starred_url",
            "subscriptions_url", "type", "url", "user_view_type"}
    # gh api repos/<the internal repository>
    REPOSITORY = {
        "allow_auto_merge", "allow_forking", "allow_merge_commit", "allow_rebase_merge", "allow_squash_merge",
        "allow_update_branch", "archive_url", "archived", "assignees_url", "blobs_url", "branches_url", "clone_url",
        "collaborators_url", "comments_url", "commits_url", "compare_url", "contents_url", "contributors_url",
        "created_at", "custom_properties", "default_branch", "delete_branch_on_merge", "deployments_url", "description",
        "disabled", "downloads_url", "events_url", "fork", "forks", "forks_count", "forks_url", "full_name",
        "git_commits_url", "git_refs_url", "git_tags_url", "git_url", "has_discussions", "has_downloads", "has_issues",
        "has_pages", "has_projects", "has_pull_requests", "has_wiki", "homepage", "hooks_url", "html_url", "id",
        "is_template", "issue_comment_url", "issue_events_url", "issues_url", "keys_url", "labels_url", "language",
        "languages_url", "license", "merge_commit_message", "merge_commit_title", "merges_url", "milestones_url",
        "mirror_url", "name", "network_count", "node_id", "notifications_url", "open_issues", "open_issues_count",
        "organization", "owner", "permissions", "private", "pull_request_creation_policy", "pulls_url", "pushed_at",
        "releases_url", "size", "squash_merge_commit_message", "squash_merge_commit_title", "ssh_url",
        "stargazers_count", "stargazers_url", "statuses_url", "subscribers_count", "subscribers_url",
        "subscription_url", "svn_url", "tags_url", "teams_url", "temp_clone_token", "topics", "trees_url",
        "updated_at", "url", "use_squash_pr_title_as_default", "visibility", "watchers", "watchers_count",
        "web_commit_signoff_required"}
    # gh api repos/<the internal repository>/labels/held-public-ref, and the 404 of
    # gh api repos/<the internal repository>/labels/held-content-private
    LABEL_KEYS = {"archived_at", "archived_by", "color", "default", "description", "id", "name", "node_id", "url"}
    NOT_FOUND = {"documentation_url", "message", "status"}
    # gh api 'repos/theorem-labs/oss-verify-proofs/pulls?state=open&per_page=2'
    PULL = {"_links", "active_lock_reason", "assignee", "assignees", "author_association", "auto_merge", "base", "body",
            "closed_at", "comments_url", "commits_url", "created_at", "diff_url", "draft", "head", "html_url", "id",
            "issue_url", "labels", "locked", "merge_commit_sha", "merged_at", "milestone", "node_id", "number",
            "patch_url", "requested_reviewers", "requested_teams", "review_comment_url", "review_comments_url",
            "state", "statuses_url", "title", "updated_at", "url", "user"}
    BRANCH = {"label", "ref", "repo", "sha", "user"}
    # gh api rate_limit
    RATE = {"rate", "resources"}
    RESOURCES = {"actions_runner_registration", "audit_log", "audit_log_streaming", "code_scanning_autofix",
                 "code_search", "copilot_usage_records", "core", "dependency_sbom", "dependency_snapshots",
                 "enterprise_token_inventory", "graphql", "integration_manifest", "scim", "search", "source_import"}
    CORE = {"limit", "remaining", "reset", "used"}
    # The 422 answer to a label that is there, as GitHub's REST documentation gives it and as the function
    # already_exists of dev/stream/bin/ossv-refscan reads it.  No label was made to read it.
    INVALID = {"documentation_url", "errors", "message", "status"}
    INVALID_ERROR = {"code", "field", "resource"}

    def test_the_stand_in_answers_carry_the_keys_that_github_gives(self):
        root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, root)
        gh = install_gh(os.path.join(root, "gh"), {
            "git": os.path.join(root, "no-repository"), "pulls": [{"number": 7, "head": made_up_head(1)}],
            "labels": [LABEL], "issues": [given_issue(3)], "comments": [given_comment(3, "a made-up comment")],
            "artifacts": [record_artifact(11, [entry(made_up_head(1), 7)])], "runs": {"11": RECORD_RUN}})

        def answer(endpoint, *options, body=None):
            done = subprocess.run([os.path.join(gh, "gh"), "api", *options, endpoint], capture_output=True,
                                  input=None if body is None else json.dumps(body).encode())
            return done.stdout if endpoint.endswith("/zip") else json.loads(done.stdout)

        def write(method, endpoint, body):
            return answer(endpoint, "--method", method, "--input", "-", body=body)

        listed = answer("repos/%s/actions/artifacts?name=%s&per_page=100" % (SELF, RECORD_NAME))
        made_issue = write("POST", "repos/%s/issues" % SELF,
                           {"title": "a made-up issue", "body": "", "labels": [LABEL]})
        refused = write("POST", "repos/%s/labels" % SELF, {"name": LABEL, "color": "b60205", "description": ""})
        rate = answer("rate_limit")
        pull = answer("repos/%s/pulls?state=open&per_page=100" % PUBLIC)[0]
        issue = answer("repos/%s/issues?labels=%s&state=all&per_page=100" % (SELF, LABEL))[0]
        comment = answer("repos/%s/issues/3/comments?per_page=100" % SELF)[0]
        # (what is answered, its keys, the keys that GitHub gives, the keys that the workflow reads)
        for what, keys, given, read in (
                ("the repository", answer("repos/%s" % SELF), self.REPOSITORY, {"visibility"}),
                ("the list of artifacts", listed, self.ARTIFACTS, {"artifacts"}),
                ("an artifact", listed["artifacts"][0], self.ARTIFACT,
                 {"id", "name", "created_at", "expired", "workflow_run"}),
                ("the run of an artifact", listed["artifacts"][0]["workflow_run"], self.WORKFLOW_RUN,
                 {"id", "head_branch", "repository_id", "head_repository_id"}),
                ("a run", answer("repos/%s/actions/runs/11" % SELF), self.RUN, {"path", "event", "head_branch"}),
                ("an issue", issue, self.ISSUE, {"number", "state"}),
                ("a label of an issue", issue["labels"][0], self.ISSUE_LABEL, set()),
                ("a new issue", made_issue, self.ISSUE, {"number"}),
                ("an issue opened again", write("PATCH", "repos/%s/issues/3" % SELF, {"state": "open"}), self.ISSUE,
                 set()),
                ("a comment", comment, self.COMMENT, {"body", "user"}),
                ("the user of a comment", comment["user"], self.USER, {"login", "type"}),
                ("a new comment", write("POST", "repos/%s/issues/3/comments" % SELF, {"body": "a made-up comment"}),
                 self.COMMENT, set()),
                ("a label", answer("repos/%s/labels/%s" % (SELF, LABEL)), self.LABEL_KEYS, set()),
                ("a label that is not there", answer("repos/%s/labels/made-up-label" % SELF), self.NOT_FOUND, set()),
                ("a new label", write("POST", "repos/%s/labels" % SELF, {"name": "made-up-label"}), self.LABEL_KEYS,
                 set()),
                ("the refusal of a label that is there", refused, self.INVALID, {"errors"}),
                ("an error of that refusal", refused["errors"][0], self.INVALID_ERROR, {"code"}),
                ("an open pull request", pull, self.PULL, {"number", "head"}),
                ("the head of a pull request", pull["head"], self.BRANCH, {"sha"}),
                ("the rate limit", rate, self.RATE, {"resources"}),
                ("the resources of the rate limit", rate["resources"], self.RESOURCES, {"core"}),
                ("the core rate limit", rate["resources"]["core"], self.CORE, {"limit", "remaining"})):
            with self.subTest(answer=what):
                self.assertLessEqual(set(keys), given)
                self.assertLessEqual(read, set(keys))
        with zipfile.ZipFile(io.BytesIO(answer("repos/%s/actions/artifacts/11/zip" % SELF))) as z:
            self.assertEqual(z.namelist(), ["record.json"])


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateWorkflowShape(unittest.TestCase):
    """What must stay true of held-content-private.yml, read as YAML: its jobs and the `if:` of each, its events, its
    concurrency group, the permissions of each job, the steps that take the variable, what it checks out and runs, the
    repositories that its text names, its actions, and how long its artifacts stay."""

    JOBS = ["find", "scan", "report", "demonstrate"]
    GUARD = "github.repository != '%s' && " % PUBLIC
    EVENTS = ("(github.event_name == 'schedule' || (github.event_name == 'workflow_dispatch' "
              "&& github.ref == 'refs/heads/main'))")

    @classmethod
    def setUpClass(cls):
        cls.workflow = yamlio.load_file(PRIVATE)
        cls.jobs = cls.workflow["jobs"]
        with open(PRIVATE, encoding="utf-8") as f:
            cls.text = f.read()

    def steps(self):
        return [(name, step) for name, job in self.jobs.items() for step in job["steps"]]

    def runs(self, name, event="schedule", inputs=None, ref="refs/heads/main", repository=SELF, needs=None):
        """Whether the job `name` runs on event, by its `if:`: by default after a find that succeeded with a pull
        request to scan, and a scan that succeeded."""
        found = {"result": "success", "outputs": {"fault": "", "count": "1", "report": "true"}}
        scope = {"github": {"event_name": event, "ref": ref, "repository": repository}, "inputs": inputs or {},
                 "needs": needs or {"find": found, "scan": {"result": "success", "outputs": {}}}}
        return job_runs(self.jobs[name], scope)

    def test_every_job_is_listed_and_runs_only_outside_the_public_repository(self):
        self.assertEqual(self.workflow["name"], LABEL)
        self.assertEqual(list(self.jobs), self.JOBS)
        self.assertEqual({name: (job["runs-on"], job["timeout-minutes"]) for name, job in self.jobs.items()}, {
            "find": ("ubuntu-slim", 10), "scan": ("ubuntu-24.04", 60), "report": ("ubuntu-slim", 10),
            "demonstrate": ("ubuntu-24.04", 10)})
        by_hand = {"demonstrate_pull_request": "", "demonstrate_a_refusal": False}
        for name, job in self.jobs.items():
            text = " ".join(job["if"].split())
            self.assertTrue(text.startswith(self.GUARD), text)
            self.assertIn(self.EVENTS, text)
            for event, inputs in (("schedule", {}), ("workflow_dispatch", by_hand),
                                  ("workflow_dispatch", dict(by_hand, demonstrate_a_refusal=True))):
                with self.subTest(job=name, event=event, inputs=inputs):
                    self.assertFalse(self.runs(name, event, inputs, repository=PUBLIC))
                    self.assertEqual(self.runs(name, event, inputs),
                                     (name == "demonstrate") == bool(inputs.get("demonstrate_a_refusal")))

    def test_the_scan_job_needs_find_and_runs_its_heads_two_at_a_time_and_one_failure_cancels_no_other(self):
        """The scan job needs find, whose outputs its `if:` and its matrix read; its matrix is find's; it runs at most
        2 heads' scans at a time; and a scan that fails cancels none of the other heads' scans. Restored from #3552's
        deleted lines of WorkflowInvariants.test_one_scan_job_for_each_head_and_never_two_at_once_on_one_head."""
        scan = self.jobs["scan"]
        self.assertEqual(scan["needs"], "find")
        self.assertEqual(scan["strategy"], {"fail-fast": False, "max-parallel": 2, "matrix": {
            "include": "${{ fromJSON(needs.find.outputs.matrix) }}"}})

    def test_it_starts_on_the_ten_minute_schedule_and_by_hand_on_main_alone(self):
        on = self.workflow["on"]
        self.assertEqual(list(on), ["schedule", "workflow_dispatch"])
        self.assertEqual(on["schedule"], [{"cron": "7,17,27,37,47,57 * * * *"}])
        inputs = on["workflow_dispatch"]["inputs"]
        self.assertEqual(list(inputs), ["demonstrate_pull_request", "demonstrate_a_refusal", "request_id"])
        self.assertEqual({name: (given["type"], given["default"]) for name, given in inputs.items()},
                         {"demonstrate_pull_request": ("string", ""), "demonstrate_a_refusal": ("boolean", False),
                          "request_id": ("string", "")})
        self.assertIs(inputs["request_id"].get("required", False), False)
        # the description of each demonstrate input says that demonstrate_a_refusal wins when both are set
        for name in ("demonstrate_pull_request", "demonstrate_a_refusal"):
            self.assertIn("demonstrate_a_refusal" if name == "demonstrate_pull_request" else "demonstrate_pull_request",
                          inputs[name]["description"])
        both = {"demonstrate_pull_request": "7", "demonstrate_a_refusal": True}
        one = dict(both, demonstrate_a_refusal=False)
        self.assertEqual([name for name in self.JOBS if self.runs(name, "workflow_dispatch", both)], ["demonstrate"])
        self.assertEqual([name for name in self.JOBS if self.runs(name, "workflow_dispatch", one)],
                         ["find", "scan", "report"])
        # no job runs on a run by hand on another ref, or on another event
        for name in self.JOBS:
            for inputs in (both, one, {"demonstrate_pull_request": "", "demonstrate_a_refusal": False}):
                self.assertFalse(self.runs(name, "workflow_dispatch", inputs, ref="refs/heads/a-branch"))
            for event in ("push", "pull_request", "pull_request_target", "workflow_run", "merge_group"):
                self.assertFalse(self.runs(name, event, both), (name, event))

    def test_one_concurrency_group_holds_each_run_and_cancels_none(self):
        self.assertEqual(self.workflow["concurrency"], {"group": LABEL, "cancel-in-progress": False})
        self.assertEqual([name for name, job in self.jobs.items() if "concurrency" in job], [])
        runs = Concurrency(self.workflow)
        events = {"a scheduled run": ("schedule", "refs/heads/main"),
                  "a run by hand on main": ("workflow_dispatch", "refs/heads/main"),
                  "a run by hand on another ref": ("workflow_dispatch", "refs/heads/a-branch")}
        scopes = {name: {"github": {"event_name": event, "ref": ref, "repository": SELF}}
                  for name, (event, ref) in events.items()}
        self.assertEqual({runs.group(scope) for scope in scopes.values()}, {LABEL})
        for name, scope in scopes.items():
            runs.start(name, scope)
        # one run at a time: the second waits, and the third takes the place of the second, which waited
        self.assertEqual({name: runs.state(name) for name in scopes}, {
            "a scheduled run": "running", "a run by hand on main": "cancelled",
            "a run by hand on another ref": "pending"})
        runs.finish("a scheduled run")
        self.assertEqual(runs.state("a run by hand on another ref"), "running")
        self.assertNotIn("a scheduled run", runs.cancelled)     # no run that is in progress is cancelled

    def test_each_job_holds_its_own_permissions_and_only_the_report_job_writes(self):
        self.assertEqual(self.workflow["permissions"], {})
        self.assertEqual({name: job["permissions"] for name, job in self.jobs.items()}, {
            "find": {"contents": "read", "actions": "read"}, "scan": {"contents": "read"},
            "report": {"contents": "read", "issues": "write"}, "demonstrate": {"contents": "read"}})
        self.assertNotIn("id-token", self.text)

    def test_three_steps_alone_take_the_variable_and_no_step_takes_a_secret(self):
        # the reads of the vars and the secrets contexts, by context_reads
        reads = {}
        for where, read in context_reads(self.workflow):
            reads.setdefault(where, []).append(read)
        places = {(name, at) for name, wanted in (("find", PATTERNS), ("scan", API_SCAN), ("demonstrate", PLANT_ALL))
                  for at, step in enumerate(self.jobs[name]["steps"]) if step.get("name") == wanted}
        self.assertEqual(len(places), 3)
        self.assertEqual(reads, {"jobs.%s.steps[%d].env.HELD_CONTENT_RULES" % place: ["vars.held_content_rules"]
                                 for place in places})
        self.assertEqual({(job, at): self.jobs[job]["steps"][at]["env"]["HELD_CONTENT_RULES"] for job, at in places},
                         dict.fromkeys(places, "${{ vars.HELD_CONTENT_RULES }}"))
        # every token is the GITHUB_TOKEN of the run, and no step makes another
        tokens = {where: text for where, text in strings(self.workflow) if where[-1] == "GH_TOKEN"}
        self.assertEqual({where[1] for where in tokens}, {"find", "scan", "report"})
        self.assertEqual(set(tokens.values()), {"${{ github.token }}"})
        self.assertEqual({text for where, text in strings(self.workflow) if "github.token" in text},
                         {"${{ github.token }}"})
        for refused in ("create-github-app-token", "agent-secrets"):
            self.assertNotIn(refused, self.text)

    def test_no_step_checks_out_fetches_or_runs_a_file_of_a_pull_request(self):
        self.assertEqual([name for name, step in self.steps() if step.get("uses") == CHECKOUT], self.JOBS)
        for name, step in self.steps():
            with self.subTest(job=name, step=step.get("name") or step.get("uses")):
                if "uses" in step:
                    self.assertIn(step["uses"], (CHECKOUT, UPLOAD, DOWNLOAD))
                    if step["uses"] == CHECKOUT:
                        # main's commit, the scanner's folder alone, and no token left in the clone
                        self.assertEqual(step["with"], {"ref": "${{ github.sha }}", "fetch-depth": 1,
                                                        "persist-credentials": False,
                                                        "sparse-checkout": ".github/held",
                                                        "sparse-checkout-cone-mode": False})
                    continue
                for refused in ("refs/pull", "git fetch", "git clone", "git checkout", "git pull", "git remote",
                                "gh pr", "gh run"):
                    self.assertNotIn(refused, step["run"])
                # the one file a step runs is main's copy of the scanner
                self.assertLessEqual(set(re.findall(r"python3 (\S+)", step["run"])),
                                     {"-", ".github/held/held_content_scan.py"})

    def test_the_text_names_no_private_repository_and_builds_each_run_link_from_the_context(self):
        for refused in ("oss-verify-proofs" + "-internal", "agent-infra", "dispatch" + "://", SERVER + "/"):
            self.assertNotIn(refused, self.text)
        # The one repository of theorem-labs that it names is the public one.
        self.assertEqual(set(re.findall(r"theorem-labs/[A-Za-z0-9_.-]+", self.text)), {PUBLIC})
        run = "${{ github.server_url }}/${{ github.repository }}/actions/runs/${{ github.run_id }}"
        self.assertEqual({where[1] for where, text in strings(self.workflow) if where[-1] == "RUN_URL"}, {"report"})
        self.assertEqual({text for where, text in strings(self.workflow) if where[-1] == "RUN_URL"}, {run})
        self.assertEqual(self.text.count("actions/runs/${{"), self.text.count(run))

    def test_the_actions_are_pinned_by_commit(self):
        self.assertEqual({step["uses"] for _, step in self.steps() if "uses" in step}, {CHECKOUT, UPLOAD, DOWNLOAD})

    def test_the_verdicts_keep_one_day_and_the_record_keeps_90_days_as_the_find_job_counts_them(self):
        artifacts = {(name, step["uses"]): (step.get("if"), step.get("continue-on-error"), step["with"])
                     for name, step in self.steps() if step.get("uses") in (UPLOAD, DOWNLOAD)}
        self.assertEqual(artifacts, {
            ("scan", UPLOAD): ("always()", None, {
                "name": VERDICT_NAME % "${{ matrix.head }}", "path": "${{ runner.temp }}/verdict/verdict.json",
                "if-no-files-found": "ignore", "retention-days": 1, "overwrite": True}),
            ("report", DOWNLOAD): ("always()", True, {"pattern": VERDICT_NAME % "*",
                                                      "path": "${{ runner.temp }}/verdicts"}),
            ("report", UPLOAD): ("${{ !cancelled() }}", None, {
                "name": RECORD_NAME, "path": "${{ runner.temp }}/record/record.json", "if-no-files-found": "ignore",
                "retention-days": 90, "overwrite": True})})
        listing = next(step["run"] for name, step in self.steps() if step.get("name") == PULLS)
        self.assertIn("\nRECORD_DAYS = 90\n", listing)


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateFind(Private):
    """Which pull requests a run of held-content-private.yml scans: the job find, the record of judged pull requests
    that it reads, its run faults, and when the report job runs."""

    def setUp(self):
        super().setUp()
        self.repository()

    def find(self, pulls, event="schedule", inputs=None, gh=None, edits=None, **state):
        """The job find of a run on event, run, with the stand-in (in self.gh, or in gh) serving the open pull
        requests `pulls` ({number: head}) and state."""
        gh = install_gh(gh or self.gh, dict(state, pulls=[{"number": n, "head": h} for n, h in pulls.items()],
                                            git=self.origin.bare))
        job = self.job("find", event, gh=gh, inputs=inputs)
        job.edits.update(edits or {})
        return job.run()

    def matrix(self, job):
        return json.loads(job.outputs()["matrix"])

    def recorded(self, job):
        """(head, pull request, verdict) of each entry of the record that find gives the report job."""
        return [(e["head"], e["pull_request"], e["verdict"]) for e in json.loads(job.outputs()["record"])]

    def test_a_run_scans_each_open_pull_request_that_the_record_does_not_hold(self):
        a, b = made_up_head(1), made_up_head(2)
        job = self.find({7: a, 8: b, 9: a}, artifacts=[record_artifact(11, [entry(a, 7)])], runs={"11": RECORD_RUN})
        # one entry for each head, with the pull requests that the record does not hold, the oldest first
        self.assertEqual(self.matrix(job), [{"head": b, "numbers": "8", "demonstrate": False},
                                            {"head": a, "numbers": "9", "demonstrate": False}], job.output())
        self.assertEqual({key: v for key, v in job.outputs().items() if key not in ("matrix", "record")},
                         {"fault": "", "count": "2", "changed": "false", "report": "true"})
        self.assertEqual(self.recorded(job), [(a, 7, "pass")])
        # the open pull requests of the public repository, every page, then the record of this repository
        self.assertEqual([(c["method"], c["endpoint"]) for c in job.calls], [
            ("GET", "rate_limit"), ("GET", "repos/%s/pulls?state=open&per_page=100" % PUBLIC),
            ("GET", "repos/%s/actions/artifacts?name=%s&per_page=100" % (SELF, RECORD_NAME)),
            ("GET", "repos/%s/actions/runs/11" % SELF), ("GET", "repos/%s/actions/artifacts/11/zip" % SELF)])
        self.assertLessEqual({"--paginate", "--slurp"}, set(job.calls[1]["argv"]))

    def test_a_second_pull_request_on_a_recorded_head_is_scanned_alone(self):
        # The record is of a pull request on a head: pull request 8 on the head of pull request 7, which the record
        # holds, is new text, since the scan reads each pull request from its own merge base.
        head, place = made_up_head(1), ("path 1 line 2", row(0))
        first = self.judge({head: verdict_file(head, failure(7, place))})
        self.assertEqual(self.record(), [(head, 7, "match")], first.output())
        second = self.judge({head: verdict_file(head, failure(8, place))},
                            pulls=[{"number": 7, "head": head}, {"number": 8, "head": head}])
        self.assertEqual([job.scope["matrix"] for job in second.scans],
                         [{"head": head, "numbers": "8", "demonstrate": False}], second.output())
        self.assertEqual(self.comments(), [match_comment(run_url(first), [place_line(7, head, *place)]),
                                           match_comment(run_url(second), [place_line(8, head, *place)])])
        self.assertEqual(self.record(), [(head, 7, "match"), (head, 8, "match")])

    def test_a_pull_request_whose_newest_fault_is_too_large_waits_for_a_new_head(self):
        scanner, head, later = load_scanner(), made_up_head(1), made_up_head(2)
        first = self.judge({head: verdict_file(head, error(7, scanner.TOO_LARGE))})
        self.assertEqual(self.record(), [(head, 7, "too-large")], first.output())
        self.assertEqual(self.comments(), [fault_comment(run_url(first), [fault_line(7, head, scanner.TOO_LARGE)],
                                                         NOT_AGAIN)])
        second = self.judge({head: verdict_file(head, error(7, scanner.TOO_LARGE))})
        self.assertEqual((second.find.outputs()["count"], second.scans, second.report.steps), ("0", [], []))
        # pull request 7 has a new head: the record no longer holds it, and the run scans it
        third = self.judge({later: verdict_file(later, success(7))})
        self.assertEqual([job.scope["matrix"]["head"] for job in third.scans], [later], third.output())
        self.assertEqual(self.record(), [(later, 7, "pass")])

    def test_a_record_entry_of_90_days_gives_one_more_scan(self):
        a, b = made_up_head(1), made_up_head(2)
        job = self.find({7: a, 8: b}, runs={"11": RECORD_RUN}, artifacts=[record_artifact(11, [
            entry(a, 7, since=stamp(90.01)), entry(b, 8, since=stamp(89.9))])])
        self.assertEqual(self.matrix(job), [{"head": a, "numbers": "7", "demonstrate": False}], job.output())
        self.assertEqual((self.recorded(job), job.outputs()["changed"]), ([(b, 8, "pass")], "true"))

    def test_the_record_drops_the_pull_requests_that_are_no_longer_open(self):
        a, b, c, d = (made_up_head(n) for n in range(1, 5))
        given = {"artifacts": [record_artifact(11, [entry(a, 7), entry(b, 8, "match"), entry(c, 9, "too-large")])],
                 "runs": {"11": RECORD_RUN}}
        # 7 is still open on its head, 8 has a new head, and 9 is closed
        run = self.judge({d: verdict_file(d, success(8))}, pulls=[{"number": 7, "head": a}, {"number": 8, "head": d}],
                         **given)
        self.assertEqual(json.loads(run.find.outputs()["matrix"]), [{"head": d, "numbers": "8", "demonstrate": False}])
        self.assertEqual(run.find.outputs()["changed"], "true")
        self.assertEqual(self.record(), [(a, 7, "pass"), (d, 8, "pass")], run.output())
        # A drop alone changes the record too: the report job runs, and it writes the record without the entry.
        gh = os.path.join(self.root, "gh-drop")
        run = self.judge({}, pulls=[{"number": 7, "head": a}], gh=gh, **given)
        self.assertEqual((run.find.outputs()["count"], run.find.outputs()["report"]), ("0", "true"), run.output())
        self.assertEqual((self.record(gh), self.comments(gh)), ([(a, 7, "pass")], []), run.output())

    def test_the_record_is_the_newest_valid_artifact_of_a_run_of_this_workflow_on_main(self):
        heads = {n: made_up_head(n) for n in (7, 8, 9)}
        everything = [entry(head, n) for n, head in heads.items()]
        newest, older, later = "2026-11-20T00:00:00Z", "2026-11-19T00:00:00Z", "2026-11-21T00:00:00Z"
        valid = [record_artifact(30, [entry(heads[7], 7)], created_at=older),     # the highest id, but older
                 record_artifact(10, [entry(heads[8], 8)], created_at=newest),
                 # the same time, and a higher id: this is the record
                 record_artifact(12, [entry(heads[9], 9)], created_at=newest)]
        # newer than the record, and each of them is no record of this workflow on main
        skipped = [record_artifact(40, everything, created_at=later, expired=True),
                   record_artifact(41, everything, created_at=later, branch="a-branch"),
                   record_artifact(42, everything, created_at=later, fork=True),
                   record_artifact(43, everything, created_at=later),      # of a run of another workflow
                   record_artifact(44, everything, created_at=later),      # of a run of a pull_request event
                   record_artifact(45, everything, created_at=later, text='{"format": 1, "entries": {}}')]
        runs = {str(a["id"]): RECORD_RUN for a in valid + skipped}
        runs.update({"43": dict(RECORD_RUN, path=".github/workflows/held-content.yml"),
                     "44": dict(RECORD_RUN, event="pull_request")})
        job = self.find(heads, artifacts=valid + skipped, runs=runs)
        self.assertEqual(self.recorded(job), [(heads[9], 9, "pass")], job.output())
        self.assertEqual([entry_["numbers"] for entry_ in self.matrix(job)], ["7", "8"])
        self.assertIn("The record artifact 45 has the wrong shape. It is skipped.", job.output())
        reads = [c["endpoint"].split("/actions/")[1] for c in job.calls if "/actions/" in c["endpoint"]]
        self.assertEqual(reads, ["artifacts?name=%s&per_page=100" % RECORD_NAME, "runs/45", "artifacts/45/zip",
                                 "runs/44", "runs/43", "runs/12", "artifacts/12/zip"])
        # each wrong shape is skipped, and with no valid record the record is empty
        for at, text in enumerate((
                "not JSON", '["a list"]', '{"format": 2, "entries": []}', '{"format": true, "entries": []}',
                '{"format": 1, "entries": [], "more": 1}',
                json.dumps({"format": 1, "entries": [dict(entry(heads[7], 7), more=1)]}),
                json.dumps({"format": 1, "entries": [entry(heads[7], True)]}),
                json.dumps({"format": 1, "entries": [entry("main", 7)]}),
                json.dumps({"format": 1, "entries": [entry(heads[7], 7, "clean")]}),
                json.dumps({"format": 1, "entries": [entry(heads[7], 7, since="2026-13-01T00:00:00Z")]}),
                json.dumps({"format": 1, "entries": [entry(heads[7], 7), entry(heads[7], 7)]}))):
            with self.subTest(text=text):
                job = self.find(heads, gh=os.path.join(self.root, "gh-shape-%d" % at), runs={"11": RECORD_RUN},
                                artifacts=[record_artifact(11, [], text=text)])
                self.assertEqual((job.outputs()["fault"], self.recorded(job)), ("", []), job.output())
                self.assertIn("The record artifact 11 has the wrong shape. It is skipped.", job.output())
        lost = record_artifact(11, [])
        lost["files"] = {"other.json": lost["files"]["record.json"]}
        job = self.find(heads, gh=os.path.join(self.root, "gh-no-file"), runs={"11": RECORD_RUN}, artifacts=[lost])
        self.assertIn("The record artifact 11 has the wrong shape. It is skipped.", job.output())

    def test_a_record_that_cannot_be_read_is_a_run_fault_and_scans_nothing(self):
        head = made_up_head(1)
        for at, (why, endpoint) in enumerate((("the list", r"/actions/artifacts\?"), ("a run", r"/actions/runs/"),
                                              ("a zip", r"/zip$"))):
            with self.subTest(refused=why):
                gh = os.path.join(self.root, "gh-%d" % at)
                run = self.judge({head: verdict_file(head, success(7))}, gh=gh, artifacts=[record_artifact(11, [])],
                                 runs={"11": RECORD_RUN},
                                 refuse=[{"endpoint": endpoint, "status": 502, "message": "Server Error"}])
                self.assertEqual({key: run.find.outputs()[key] for key in ("fault", "count", "matrix", "report")},
                                 {"fault": RECORD, "count": "0", "matrix": "[]", "report": "true"}, run.output())
                self.assertFalse(run.find.failed())     # find wrote its outputs, so it is green
                self.assertEqual(run.scans, [])
                self.assertEqual(self.comments(gh), [RUN_FAULT % (run_url(run), RECORD)])
                self.assertEqual([a["id"] for a in stored(gh)["artifacts"]], [11])      # no record is written

    def test_pull_requests_that_cannot_be_listed_are_a_run_fault(self):
        head = made_up_head(1)
        run = self.judge({head: verdict_file(head, success(7))},
                         refuse=[{"endpoint": r"/pulls\?", "status": 502, "message": "Server Error"}])
        self.assertEqual((run.find.outputs()["fault"], run.find.outputs()["count"]), (LIST, "0"), run.output())
        self.assertEqual(run.scans, [])
        self.assertEqual([c["endpoint"] for c in run.find.calls if "/actions/" in c["endpoint"]], [])
        self.assertEqual(self.comments(), [RUN_FAULT % (run_url(run), LIST)])

    def test_a_missing_variable_a_variable_that_differs_from_its_pin_or_a_failed_self_test_is_a_run_fault(self):
        # and scans nothing
        scanner, head = load_scanner(), made_up_head(1)
        # a row that misses its own sample, in a table whose pin matches it
        failing = PRIVATE_TABLE + "made-up-w\tmade-up-kind\t-\t\\bqzvw[0-9]{20}\tqzvw{4:hex}\n"
        for at, (why, rules, table, fault) in enumerate((
                ("a missing variable", "", PRIVATE_TABLE, scanner.VARIABLE),
                ("a variable that differs from its pin", PRIVATE_TABLE.replace("{12}", "{13}", 1), PRIVATE_TABLE,
                 scanner.VARIABLE),
                ("a failed self-test", failing, failing, scanner.SELF_TEST))):
            with self.subTest(cause=why):
                self.repository(table=table, name="repository-%d" % at)
                gh = install_gh(os.path.join(self.root, "gh-%d" % at),
                                {"pulls": [{"number": 7, "head": head}], "git": self.origin.bare})
                run = self.run_workflow(rules=rules, gh=gh)
                self.assertEqual(run.find.outputs(), {"fault": fault, "count": "0", "matrix": "[]", "record": "",
                                                      "changed": "", "report": "true"}, run.output())
                self.assertFalse(run.find.failed())
                self.assertEqual((run.find.calls, run.scans), ([], []))         # it reads nothing more
                self.assertIn("::error::", run.find.step(PATTERNS)["stdout"])
                self.assertEqual(self.comments(gh), [RUN_FAULT % (run_url(run), fault)])

    def test_the_demonstration_scans_its_pull_request_first_also_when_recorded(self):
        a, b = made_up_head(1), made_up_head(2)
        job = self.find({7: a, 8: a, 9: b}, event="workflow_dispatch", inputs={"demonstrate_pull_request": "8"},
                        artifacts=[record_artifact(11, [entry(a, 8)])], runs={"11": RECORD_RUN})
        # 8 alone on its head, as a demonstration, and first: 7 waits for the next run
        self.assertEqual(self.matrix(job), [{"head": a, "numbers": "8", "demonstrate": True},
                                            {"head": b, "numbers": "9", "demonstrate": False}], job.output())

    def test_a_demonstration_of_a_pull_request_that_is_not_open_is_a_run_fault(self):
        head = made_up_head(1)
        for at, asked in enumerate(("12", "07", "seven", "7 8", "-7")):
            with self.subTest(demonstrate_pull_request=asked):
                gh = os.path.join(self.root, "gh-%d" % at)
                run = self.judge({head: verdict_file(head, success(7), demonstration=True)}, event="workflow_dispatch",
                                 inputs={"demonstrate_pull_request": asked}, gh=gh)
                self.assertEqual((run.find.outputs()["fault"], run.find.outputs()["count"]), (DEMONSTRATE, "0"),
                                 run.output())
                self.assertEqual(run.scans, [])
                self.assertEqual(self.comments(gh), [RUN_FAULT % (run_url(run), DEMONSTRATE)])

    def test_a_private_row_that_cannot_work_is_a_run_fault_and_named_by_its_number_alone(self):
        scanner, head = load_scanner(), made_up_head(1)
        for at, (why, bad) in enumerate((
                ("it misses its own sample", "made-up-missing\tmade-up-kind\t-\t\\bqzvw[0-9]{20}\tqzvw{4:hex}"),
                ("it does not compile", "made-up-broken\tmade-up-kind\t-\tqzvw(\tqzvw{4:hex}"),
                ("it repeats a name", "made-up-g\tmade-up-kind\t-\t\\bqzvw[0-9a-f]{8}\tqzvw{8:hex}"))):
            with self.subTest(why=why):
                table = PRIVATE_TABLE + bad + "\n"
                self.repository(table=table, name="repository-%d" % at)
                gh = install_gh(os.path.join(self.root, "gh-%d" % at),
                                {"pulls": [{"number": 7, "head": head}], "git": self.origin.bare})
                run = self.run_workflow(rules=table, gh=gh)
                out = run.output()
                self.assertIn("private row %d" % (len(ROWS) + 3), out)      # the line of the row in the variable
                for withheld in ("made-up-", "qzv"):
                    self.assertNotIn(withheld, out)
                self.assertEqual((run.find.outputs()["fault"], run.scans), (scanner.SELF_TEST, []), out)
                self.assertEqual(self.comments(gh), [RUN_FAULT % (run_url(run), scanner.SELF_TEST)])

    def test_at_most_256_heads_go_to_one_run_the_oldest_pull_request_first(self):
        heads = {n: made_up_head(n) for n in range(1, 7)}
        pulls = {**heads, 9: heads[2]}
        given = {"artifacts": [record_artifact(11, [entry(heads[5], 5)])], "runs": {"11": RECORD_RUN}}
        whole = self.find(pulls, **given)
        self.assertEqual(whole.outputs()["count"], "5", whole.output())
        self.assertEqual(self.matrix(whole), [{"head": heads[n], "numbers": "2 9" if n == 2 else str(n),
                                               "demonstrate": False} for n in (1, 2, 3, 4, 6)])
        listing = next(s["run"] for s in whole.job["steps"] if s.get("name") == PULLS)
        self.assertIn("\nMOST = 256\n", listing)
        cut = self.find(pulls, gh=os.path.join(self.root, "gh-cut"),
                        edits={PULLS: listing.replace("\nMOST = 256\n", "\nMOST = 3\n")}, **given)
        self.assertEqual(cut.outputs()["count"], "3", cut.output())
        self.assertEqual([entry_["head"] for entry_ in self.matrix(cut)], [heads[1], heads[2], heads[3]])
        self.assertIn("2 head(s) wait for the next run.", cut.output())

    def test_a_run_by_hand_on_another_ref_runs_no_job(self):
        install_gh(self.gh, {"pulls": [{"number": 7, "head": made_up_head(1)}], "git": self.origin.bare})
        found = {"result": "success", "outputs": {"fault": "", "count": "1", "report": "true"}}
        for inputs in ({}, {"demonstrate_a_refusal": True}, {"demonstrate_pull_request": "7"}):
            with self.subTest(inputs=inputs):
                run = self.run_workflow("workflow_dispatch", ref="refs/heads/a-branch", inputs=inputs)
                self.assertEqual([job.steps for job in run.jobs()], [[], [], []])
                # the condition of scan and of report says no by itself, whatever find gave
                for name in ("scan", "report"):
                    self.assertFalse(self.job(name, "workflow_dispatch", ref="refs/heads/a-branch", inputs=inputs,
                                              needs={"find": found, "scan": {"result": "success"}}).runs())
        self.assertEqual(gh_calls(self.gh), [])

    def test_the_report_job_runs_only_when_something_can_change(self):
        def runs(found, scanned="skipped"):
            return self.job("report", needs={"find": found, "scan": {"result": scanned, "outputs": {}}}).runs()

        quiet = {"result": "success", "outputs": {"fault": "", "count": "0", "report": "false"}}
        self.assertFalse(runs(quiet))
        self.assertTrue(runs(dict(quiet, outputs=dict(quiet["outputs"], report="true"))))
        for result in ("failure", "cancelled"):
            self.assertTrue(runs({"result": result, "outputs": {}}))
        for scanned in ("failure", "cancelled"):
            self.assertTrue(runs({"result": "success", "outputs": {"count": "1", "report": "true"}}, scanned))
        # a quiet run: the record holds each open pull request, and no entry left it
        head = made_up_head(1)
        run = self.judge({head: verdict_file(head, success(7))}, artifacts=[record_artifact(11, [entry(head, 7)])],
                         runs={"11": RECORD_RUN})
        self.assertEqual((run.find.outputs()["report"], run.scans, run.report.steps), ("false", [], []), run.output())

    def test_find_logs_the_requests_left(self):
        head = made_up_head(1)
        job = self.find({7: head}, rate={"limit": 15000, "remaining": 12345})
        self.assertIn("The requests left this hour: 12345 of 15000.", job.step(PULLS)["stdout"].split("\n"))
        # a read of the count that fails is logged, and find goes on
        job = self.find({7: head}, gh=os.path.join(self.root, "gh-refused"),
                        refuse=[{"endpoint": "^rate_limit$", "status": 502, "message": "Server Error"}])
        self.assertIn("The requests left this hour could not be read.", job.step(PULLS)["stdout"].split("\n"))
        self.assertEqual(self.matrix(job), [{"head": head, "numbers": "7", "demonstrate": False}])

    def test_the_run_fault_texts_of_find_and_report_are_the_same(self):
        workflow = yamlio.load_file(PRIVATE)

        def texts(job, name):
            text = next(s["run"] for s in workflow["jobs"][job]["steps"] if s.get("name") == name)
            return {key: ast.literal_eval(given) for key, given in
                    re.findall(r'^(LIST|RECORD|DEMONSTRATE|FIND|NO_VERDICT) = (".*")$', text, re.M)}

        self.assertEqual(texts("find", PULLS), {"LIST": LIST, "RECORD": RECORD, "DEMONSTRATE": DEMONSTRATE})
        self.assertEqual(texts("report", REPORT), {"LIST": LIST, "RECORD": RECORD, "DEMONSTRATE": DEMONSTRATE,
                                                   "FIND": FIND, "NO_VERDICT": NO_VERDICT})
        # The report job writes FIND in place of a fault that is not one of them.
        install_gh(self.gh, {"git": self.origin.bare})
        found = {"result": "success", "outputs": {"fault": "a made-up fault", "count": "0", "matrix": "[]",
                                                  "report": "true"}}
        report = self.job("report", needs={"find": found, "scan": {"result": "skipped"}})
        report.run()
        self.assertEqual(self.comments(), [RUN_FAULT % (run_url(report), FIND)], report.output())

    def test_a_find_job_that_did_not_finish_is_a_run_fault(self):
        head = made_up_head(1)
        install_gh(self.gh, {"pulls": [{"number": 7, "head": head}], "git": self.origin.bare})
        run = self.run_workflow(edits={PULLS: "echo 'this step ends before it writes its outputs'; exit 1"})
        self.assertTrue(run.find.failed())
        self.assertEqual(run.scans, [])
        self.assertEqual(self.comments(), [RUN_FAULT % (run_url(run), FIND)], run.output())


class PrivateScanHeads(Private):
    """What the tests of a scan of held-content-private.yml share: a head with a sample in each of five places, the scan
    job of a run, and the origin where a branch merges main."""

    def change(self, marks):
        """A scratch origin, and a head of two commits over its first commit that holds one of marks in each of five
        places: [0] in the message of its second commit, [1] in the name of a new path, [2] in the name of a path it
        deletes, [3] in a line it adds to a file, and [4] in a file that holds a zero byte.  Returns (origin, the
        first of the two commits, the head)."""
        origin = self.repository({"docs/a.txt": "the first line\n", "old/%s.txt" % marks[2]: "to delete\n"})
        first = origin.commit("a first, clean commit", {"docs/b.txt": "clean\n"})
        os.remove(os.path.join(origin.src, "old", "%s.txt" % marks[2]))
        head = origin.commit("a second commit\n\nIt quotes %s here.\n" % marks[0], {
            "notes/%s.txt" % marks[1]: "clean\n",
            "docs/a.txt": "the first line\n%s\n" % marks[3],
            "bin/blob.bin": b"\0a leading run\0\xff" + marks[4].encode() + b"\0\xfe"})
        return origin, first, head

    def scan_of(self, head, **options):
        """The one scan job of a scheduled run, which scans head, and the run."""
        run = self.run_workflow(**options)
        self.assertEqual([job.scope["matrix"]["head"] for job in run.scans], [head], run.output())
        return run.scans[0], run

    def merged(self, times, name="repository", marked=True):
        """A scratch origin where the branch topic (b1, b2) merges main (c1, c2) and then adds b3.  The six commits
        are made in the order b1, c1, b2, c2, the merge, b3, each at the committer time of `times` (seconds from one
        instant) and, with marked, with a sample of its own row in its message.  main is at c2, and the branch stable
        is left at the first commit.  Returns (origin, the head, c2, the samples by row)."""
        origin = self.repository(name=name)
        src, m = origin.src, {k: mark(k) if marked else "clean text %d" % k for k in range(6)}

        def commit(k, rel=None):
            stamp = "%d +0000" % (1700000000 + times[k])
            with mock.patch.dict(os.environ, {"GIT_AUTHOR_DATE": stamp, "GIT_COMMITTER_DATE": stamp}):
                if rel:
                    return origin.commit("a commit that holds %s" % m[k], {rel: "clean\n"})
                git(src, "merge", "-q", "--no-ff", "-m", "a merge of main that holds %s" % m[k], "main")
                return git(src, "rev-parse", "HEAD")

        git(src, "checkout", "-q", "-b", "topic")
        commit(0, "topic/1.txt")
        git(src, "checkout", "-q", "main")
        commit(1, "main/1.txt")
        git(src, "checkout", "-q", "topic")
        commit(2, "topic/2.txt")
        git(src, "checkout", "-q", "main")
        main = commit(3, "main/2.txt")
        git(src, "checkout", "-q", "topic")
        commit(4)
        head = commit(5, "topic/3.txt")
        git(src, "checkout", "-q", "main")
        origin.ref("refs/heads/main", main)
        origin.ref("refs/heads/stable", origin.base)
        return origin, head, main, m


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateScan(PrivateScanHeads):
    """What a scan of held-content-private.yml reads through the API, how it numbers it, the verdict that it writes
    and the comment that the report job writes from it: the number of each place that git gives a path or a commit,
    also of a merge of main.  PrivateScanReads has the other tests of the scan."""

    def test_each_number_is_the_place_that_git_gives_the_path(self):
        m = {k: mark(k) for k in range(12)}
        origin = self.repository({
            "src/%s-old.txt" % m[0]: "to rename\n",
            "tree/%s" % m[2]: "a file that becomes a folder\n", "tree/%s.txt" % m[2]: "its neighbour\n",
            "bin/%s.sh" % m[5]: "#!/bin/sh\n",
            "gone/%s/%s.txt" % (m[9], m[10]): "one\n", "gone/%s/sub/%s.txt" % (m[9], m[11]): "two\n"})
        src = origin.src

        def path(rel):
            return os.path.join(src, rel)

        def a_rename():
            os.rename(path("src/%s-old.txt" % m[0]), path("src/%s-new.txt" % m[1]))

        def a_file_that_becomes_a_folder():
            os.remove(path("tree/%s" % m[2]))
            origin.write("tree/%s/%s.txt" % (m[2], m[3]), "inside\n")
            origin.write("tree/%s/%s.txt" % (m[2], m[4]), "inside\n")
            origin.write("tree/%s.txt" % m[2], "its neighbour, changed\n")

        def a_change_of_mode_alone():
            os.chmod(path("bin/%s.sh" % m[5]), 0o755)
            git(src, "update-index", "--chmod=+x", "bin/%s.sh" % m[5])

        def a_symbolic_link():
            os.makedirs(path("links"))
            os.symlink("../docs/%s" % m[7], path("links/%s" % m[6]))

        def a_deleted_folder():
            shutil.rmtree(path("gone/%s" % m[9]))

        def a_folder_that_becomes_a_file():
            shutil.rmtree(path("gone/%s" % m[9]))
            origin.write("gone/%s" % m[9], "a file where a folder was\n")

        def a_submodule():
            origin.commit("a submodule", gitlinks={"vendor/%s" % m[8]: origin.base})

        kinds = (a_rename, a_file_that_becomes_a_folder, a_change_of_mode_alone, a_symbolic_link, a_deleted_folder,
                 a_submodule, a_folder_that_becomes_a_file)
        heads = {}
        for change in kinds:
            git(src, "checkout", "-q", "-B", "topic", origin.base)
            git(src, "clean", "-q", "-fd")
            change()
            heads[change.__name__] = origin.commit("a change: %s" % change.__name__)
        # and all of them in one head, one commit each, but for the last, which takes the folder of the fifth
        git(src, "checkout", "-q", "-B", "topic", origin.base)
        git(src, "clean", "-q", "-fd")
        for change in kinds[:-1]:
            change()
            heads["all of them"] = origin.commit("a change: %s" % change.__name__)
        self.serve(*({"number": n, "head": head} for n, head in enumerate(heads.values(), 1)))
        run = self.run_workflow()
        scans = {job.scope["matrix"]["head"]: job for job in run.scans}
        places = {}
        for kind, head in heads.items():
            with self.subTest(kind=kind):
                expected = self.expected(head, origin.base, m)
                self.assertTrue(expected)
                self.assertEqual(sorted(hits(scans[head].step(API_SCAN)["stdout"])), sorted(expected), run.output())
                places[kind] = (origin.places(head)[1], expected,
                                [c for c in scans[head].calls if "/git/blobs/" in c["endpoint"]])
        self.assertEqual(sorted((head, verdict_of(job)["state"]) for head, job in scans.items()),
                         sorted((head, "failure") for head in heads.values()))
        # what git's order is, and so what the numbers above are
        paths, expected, _ = places["a_rename"]
        self.assertEqual(paths, ["src/%s-old.txt" % m[0], "src/%s-new.txt" % m[1]])
        self.assertEqual(expected, {("path 1", row(0)), ("path 2", row(1))})
        paths, expected, _ = places["a_file_that_becomes_a_folder"]     # its deletion, and then the additions
        self.assertEqual(paths, ["tree/%s" % m[2], "tree/%s.txt" % m[2], "tree/%s/%s.txt" % (m[2], m[3]),
                                 "tree/%s/%s.txt" % (m[2], m[4])])
        self.assertEqual(expected, {("path 1", row(2)), ("path 2", row(2)), ("path 3", row(2)), ("path 3", row(3)),
                                    ("path 4", row(2)), ("path 4", row(4))})
        paths, expected, blobs = places["a_change_of_mode_alone"]       # one record, and no blob read
        self.assertEqual((paths, expected, blobs), (["bin/%s.sh" % m[5]], {("path 1", row(5))}, []))
        _, expected, _ = places["a_symbolic_link"]                      # its text is its target
        self.assertEqual(expected, {("path 1", row(6)), ("path 1 line 1", row(7))})
        _, expected, blobs = places["a_submodule"]                      # a path with no text
        self.assertEqual((expected, blobs), ({("path 1", row(8))}, []))
        _, expected, blobs = places["a_deleted_folder"]                 # each deleted path is a record
        self.assertEqual((expected, blobs), ({("path 1", row(9)), ("path 1", row(10)), ("path 2", row(9)),
                                              ("path 2", row(11))}, []))
        paths, _, _ = places["a_folder_that_becomes_a_file"]            # its addition, and then the deletions
        self.assertEqual(paths, ["gone/%s" % m[9], "gone/%s/%s.txt" % (m[9], m[10]),
                                 "gone/%s/sub/%s.txt" % (m[9], m[11])])

    def test_a_merge_of_main_is_numbered_as_git_log_numbers_it(self):
        for name, times in (("equal", [0] * 6), ("distinct", [100, 200, 300, 400, 500, 600]),
                            ("older-than-its-parent", [600, 500, 400, 300, 200, 100])):
            with self.subTest(committer_times=name):
                origin, head, _main, m = self.merged(times, "repository-" + name)
                # Into stable, which main left at the first commit: the two commits of main are commits of the
                # pull request, on a line of their own beside the two of the branch.
                gh = self.serve({"number": 21, "head": head, "base": "stable"}, gh=os.path.join(self.root, name))
                scan, run = self.scan_of(head, gh=gh)
                commits, _ = origin.places(head)
                expected = self.expected(head, origin.base, m)
                self.assertEqual(sorted(place for place, _ in expected), ["commit %d" % k for k in range(1, 7)])
                self.assertEqual(sorted(hits(scan.step(API_SCAN)["stdout"])), sorted(expected), run.output())
                if name == "older-than-its-parent":
                    # the answer listed them by committer date, which is not git's order here
                    dated = sorted(commits, key=lambda c: (git(origin.src, "log", "-1", "--format=%ct", c), c))
                    self.assertNotEqual(dated, commits)

    def test_a_head_that_merged_main_after_a_commit_with_a_sample_gets_failure_for_that_message(self):
        origin, head, main, m = self.merged([100, 200, 300, 400, 500, 600])
        self.serve({"number": 7, "head": head})     # into main, which is at the commit that the head merged
        scan, run = self.scan_of(head)
        # the commits of main are not the pull request's: git lists b1, b2, the merge and b3
        self.assertEqual(len(origin.places(head, main)[0]), 4)
        found = hits(scan.step(API_SCAN)["stdout"])
        self.assertEqual(sorted(found), sorted(self.expected(head, main, m)), run.output())
        self.assertIn(("commit 1", row(0)), found)
        self.assertEqual(verdict_of(scan), verdict_file(head, failure(7, *found)))
        self.assertEqual(sorted({place for place, _ in found}), ["commit %d" % k for k in range(1, 5)])

    def test_the_same_head_with_no_sample_gets_success(self):
        origin, head, main, _ = self.merged([100, 200, 300, 400, 500, 600], marked=False)
        self.serve({"number": 7, "head": head})
        scan, run = self.scan_of(head)
        commits, paths = origin.places(head, main)
        self.assertEqual((len(commits), len(paths)), (4, 3))
        self.assertEqual(hits(scan.step(API_SCAN)["stdout"]), [], run.output())
        self.assertEqual(verdict_of(scan), verdict_file(head, success(7)))

    def test_a_recursive_read_that_github_cuts_short_does_not_stop_the_scan(self):
        origin, (head,) = self.clean_heads(1)
        self.serve({"number": 7, "head": head})
        tree = git(origin.src, "rev-parse", head + "^{tree}")
        whole = subprocess.run([os.path.join(self.gh, "gh"), "api",
                                "repos/%s/git/trees/%s?recursive=1" % (PUBLIC, tree)], capture_output=True, text=True)
        self.assertIs(json.loads(whole.stdout)["truncated"], True, whole.stderr)
        scan, run = self.scan_of(head)
        trees = [c["endpoint"] for c in scan.calls if "/git/trees/" in c["endpoint"]]
        self.assertTrue(trees, run.output())
        self.assertFalse([endpoint for endpoint in trees if "?" in endpoint])   # one folder at a time
        self.assertEqual(verdict_of(scan), verdict_file(head, success(7)))


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateScanReads(PrivateScanHeads):
    """What a scan of held-content-private.yml reads through the API, and the verdict that it writes and the comment
    that the report job writes from it: a sample of each pattern, a clean change, pull requests on one head, a head
    that moved, a verdict with no cut, a head of more than 100 commits, a coloured log and a large file."""

    def test_a_sample_of_each_pattern_gets_failure_and_each_hit_is_named_by_number_alone(self):
        m = [mark(k) for k in range(5)]
        origin, first, head = self.change(m)
        self.serve({"number": 7, "head": head})
        scan, run = self.scan_of(head)
        step = scan.step(API_SCAN)
        self.assertEqual(step["status"], 0, run.output())      # it wrote its verdict, so the job is green
        self.assertFalse(scan.failed())
        _, paths = origin.places(head)
        zero = ("path %d line 2" % (paths.index("bin/blob.bin") + 1), row(4))     # its second printable run
        expected = self.expected(head, origin.base, dict(enumerate(m))) | {zero}
        self.assertEqual(sorted(expected), sorted([
            ("commit 2", row(0)),
            ("path %d" % (paths.index("notes/%s.txt" % m[1]) + 1), row(1)),
            ("path %d" % (paths.index("old/%s.txt" % m[2]) + 1), row(2)),
            ("path %d line 2" % (paths.index("docs/a.txt") + 1), row(3)), zero]))
        found = hits(step["stdout"])
        self.assertEqual(sorted(found), sorted(expected))
        # the verdict gives each place with its row, in the order of the hits, and the comment gives each of them
        verdict = verdict_of(scan)
        self.assertEqual(verdict, verdict_file(head, failure(7, *found)), run.output())
        self.assertEqual(self.comments(), [match_comment(run_url(run), [place_line(7, head, place, name)
                                                                         for place, name in found])])
        self.assertEqual(self.record(), [(head, 7, "match")])
        # the log names the pull request and the head, and no sample, no path, no row's name and no other commit
        out = run.output()
        for withheld in m + ["notes/", "old/", "docs/a.txt", "blob.bin", "made-up-", "qzv", first[:7],
                             origin.base[:7]]:
            self.assertNotIn(withheld, out)
        self.assertIn("pull request 7 at head %s" % head, out)
        # every call is `api` with no --jq, never a recursive read, and each blob is read once, raw
        self.assertFalse([c for c in scan.calls if c["argv"][0] != "api" or "--jq" in c["argv"]
                          or "recursive" in c["endpoint"]])
        blobs = [c for c in scan.calls if "/git/blobs/" in c["endpoint"]]
        self.assertEqual({tuple(c["headers"]) for c in blobs}, {("Accept: application/vnd.github.raw",)})
        self.assertEqual(len({c["endpoint"] for c in blobs}), len(blobs))
        # Each read of the scan step is a GET by HTTP with the token of the run, of the public repository or of the
        # rate limit, and asks for JSON but for a blob.  The scan step runs no gh, and the scan job makes no other call.
        reads = scan.step(API_SCAN)["calls"]
        self.assertTrue(blobs and all(c in reads for c in blobs), run.output())
        self.assertEqual(reads, scan.calls)
        self.assertEqual([c for c in reads if c["http"] != {"bearer": True} or c["method"] != "GET"], [])
        self.assertEqual([c["endpoint"] for c in reads
                          if c["endpoint"] != "rate_limit" and not c["endpoint"].startswith("repos/%s/" % PUBLIC)], [])
        self.assertEqual({tuple(c["headers"]) for c in reads if c not in blobs},
                         {("Accept: application/vnd.github+json",)})
        # each call of the report job is of this repository, through gh
        self.assertEqual([c["endpoint"] for c in run.report.calls if not c["endpoint"].startswith("repos/%s" % SELF)
                          or c["http"] is not None], [])

    def test_the_same_change_with_no_sample_gets_success_and_no_comment(self):
        _origin, _first, head = self.change(["clean-%d" % k for k in range(5)])
        self.serve({"number": 7, "head": head})
        scan, run = self.scan_of(head)
        self.assertEqual([outcome for _, outcome in scan.outcomes()], ["success"] * 3, run.output())
        self.assertEqual(hits(scan.step(API_SCAN)["stdout"]), [])
        self.assertEqual(verdict_of(scan), verdict_file(head, success(7)))
        self.assertEqual((self.comments(), stored(self.gh)["issues"], stored(self.gh)["labels"]), ([], [], []))
        self.assertEqual(self.record(), [(head, 7, "pass")])

    def test_two_pull_requests_on_one_head_get_their_own_places(self):
        m = mark(0)
        origin = self.repository()
        held = origin.commit("a change", {"docs/%s.txt" % m: "clean\n"})
        head = origin.commit("a clean change", {"docs/b.txt": "clean\n"})
        origin.ref("refs/heads/stable", held)
        # Into main, the head adds the path with the sample.  Into stable, which has that commit, it adds nothing
        # held.  One job scans the two, and each has its own verdict.
        self.serve({"number": 7, "head": head}, {"number": 8, "head": head, "base": "stable"})
        run = self.run_workflow()
        self.assertEqual([job.scope["matrix"] for job in run.scans],
                         [{"head": head, "numbers": "7 8", "demonstrate": False}])
        stdout = run.scans[0].step(API_SCAN)["stdout"]
        ((place, private),) = self.expected(head, origin.base, {0: m})
        self.assertEqual(hits(stdout), [(place, private)])
        self.assertIn("of pull request 8 at head %s matched no detector" % head, stdout)
        self.assertEqual(verdict_of(run.scans[0]), verdict_file(head, failure(7, (place, private)), success(8)))
        self.assertEqual(self.comments(), [match_comment(run_url(run), [place_line(7, head, place, private)])])
        self.assertEqual(self.record(), [(head, 7, "match"), (head, 8, "pass")])

    def test_a_pull_request_whose_head_moved_is_neither_recorded_nor_a_fault(self):
        # The head of pull request 7 moves after find listed it.  The scan reads the pull request, finds the new head,
        # and judges nothing: no comment, no record.  The next run scans the pull request on the head it lists.
        _, (head, later) = self.clean_heads(2)
        self.serve({"number": 7, "head": head}, moved={"7": {"after": 0, "head": later}})
        scan, run = self.scan_of(head)
        self.assertEqual(verdict_of(scan), verdict_file(head, {"number": 7, "state": "moved"}), run.output())
        self.assertEqual([c for c in scan.calls if "/compare/" in c["endpoint"]], [])     # it read nothing more
        self.assertEqual([outcome for _, outcome in scan.outcomes()], ["success"] * 3)
        self.assertEqual((self.comments(), self.record()), ([], None), run.output())
        self.serve({"number": 7, "head": later})
        self.assertEqual([job.scope["matrix"]["head"] for job in self.run_workflow().scans], [later])

    def test_the_verdict_gives_each_place_with_its_row_and_no_cut(self):
        # A status took 140 characters, and the verdict went to one.  The verdict goes to the report job now, and it
        # gives each place with each row that matched there, whole: here 24 pairs, and one place with 12 rows.
        m = {k: mark(k) for k in range(len(ROWS))}
        origin = self.repository()
        git(origin.src, "checkout", "-q", "-B", "topic", origin.base)
        head = origin.commit("a change that quotes %s" % " ".join(m.values()),
                             {"docs/b.txt": "".join("a sample %s here\n" % sample for sample in m.values())})
        git(origin.src, "checkout", "-q", "main")
        self.serve({"number": 7, "head": head})
        scan, run = self.scan_of(head)
        expected = self.expected(head, origin.base, m)
        self.assertEqual(len(expected), 2 * len(ROWS))
        ((number, state, places),) = [(p["number"], p["state"], p["places"]) for p in verdict_of(scan)["pull_requests"]]
        self.assertEqual((number, state, sorted(map(tuple, places))), (7, "failure", sorted(expected)), run.output())
        self.assertGreater(len(", ".join(place for place, _ in places)), 140)
        self.assertEqual([name for place, name in places if place == "commit 1"], [row(k) for k in range(len(ROWS))])
        self.assertEqual(self.comments(), [match_comment(run_url(run), [place_line(7, head, place, name)
                                                                         for place, name in places])])

    def test_a_head_of_more_than_100_commits_is_read_page_by_page(self):
        origin = self.repository()
        tree, head = git(origin.src, "rev-parse", origin.base + "^{tree}"), origin.base
        samples = {1: mark(0), 105: mark(1)}
        for n in range(1, 106):
            head = git(origin.src, "commit-tree", tree, "-p", head, "-m",
                       "commit %d: %s" % (n, samples.get(n, "clean")))
        self.serve({"number": 7, "head": head})
        scan, run = self.scan_of(head)
        self.assertEqual(sorted(hits(scan.step(API_SCAN)["stdout"])),
                         [("commit 1", row(0)), ("commit 105", row(1))], run.output())
        # the merge base and the count from the branch, and then each page between two fixed commits
        self.assertEqual([c["endpoint"] for c in scan.calls if "/compare/" in c["endpoint"]],
                         ["repos/%s/compare/main...%s?per_page=100" % (PUBLIC, head)]
                         + ["repos/%s/compare/%s...%s?per_page=100&page=%d" % (PUBLIC, origin.base, head, page)
                            for page in (1, 2)])

    def test_a_text_file_that_holds_a_terminal_escape_sequence_is_read_and_judged(self):
        # A log with colours is text that holds ESC bytes.  held-content.yml reads it with git and judges it, and the
        # scan of the private workflow must judge it the same way.
        m = mark(0)
        origin, clean, held = self.two_heads(
            "coloured-log", ("a coloured log", {"logs/run.log": "\x1b[32mok\x1b[0m the build passed\n"}),
            ("a coloured log with a sample", {"logs/run.log": "\x1b[31m %s \x1b[0m\n" % m}))
        self.verdicts(origin, clean, held, m, "gh-coloured-log")

    def test_one_changed_line_of_a_large_file_is_judged_as_git_judges_it(self):
        # No mode caps the text that it judges, and the API mode reads both blobs of a changed file, the old and the
        # new, as held-content.yml reads them with git.  So it judges a change of one line in a file of 34 MiB, whose
        # two blobs are over 64 MiB together.
        m = mark(0)
        filler = "".join("filler line %07d %s\n" % (n, "x" * 1000) for n in range(34 * 1024))
        self.assertGreater(2 * len(filler), 64 << 20)
        origin = self.repository({"data/big.txt": filler})
        git(origin.src, "checkout", "-q", "-B", "topic", origin.base)
        head = origin.commit("one line more", {"data/big.txt": filler + "a sample %s here\n" % m})
        git(origin.src, "checkout", "-q", "main")
        self.serve({"number": 7, "head": head})
        scan, run = self.scan_of(head)
        self.assertEqual(sorted(hits(scan.step(API_SCAN)["stdout"])),
                         sorted(self.expected(head, origin.base, {0: m})), run.output())
        self.assertEqual(verdict_of(scan)["state"], "failure", run.output())


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateReport(Private):
    """The report job of held-content-private.yml: one test for each row of the state table of the report job in the
    plan of Dispatch issue OSSV-925 (what the issue holds before a run, what the run gives, what the job writes), and
    the tests of the keys of the held places, the head faults and the demonstrations, and of the links.  The scan jobs
    write the verdicts that each test gives (judge), so the heads are made-up ones."""

    HEAD, OTHER = made_up_head(1), made_up_head(2)
    PLACES = (("commit 2", row(0)), ("path 3", "detector github-token (secret)"), ("path 3 line 57", row(4)))
    PLANTED = (("planted sample 1", "detector github-token (secret)"), ("planted sample 2", row(0)))
    EARLIER = SERVER + "/" + SELF + "/actions/runs/1"     # the address of an earlier run

    def setUp(self):
        super().setUp()
        self.repository()

    def lines(self, number, places, head=None):
        return [place_line(number, head or self.HEAD, place, name) for place, name in places]

    def written(self, gh=None):
        """(issue, body) of each comment that the stand-in keeps, oldest first."""
        return [(c["issue"], c["body"]) for c in stored(gh or self.gh)["comments"]]

    def test_a_pass_writes_nothing_and_makes_no_issue(self):
        run = self.judge({self.HEAD: verdict_file(self.HEAD, success(7))})
        self.assertTrue(run.report.steps, run.output())         # the report job ran: a pull request was judged
        self.assertNoWrite(run)
        kept = stored(self.gh)
        self.assertEqual((kept["labels"], kept["issues"], kept["comments"]), ([], [], []))
        self.assertEqual([c["endpoint"] for c in run.report.calls], ["repos/%s" % SELF])   # it read no issue
        self.assertEqual(self.record(), [(self.HEAD, 7, "pass")])

    def test_the_first_match_makes_the_label_and_the_issue(self):
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]))})
        kept = stored(self.gh)
        self.assertEqual(kept["labels"], [LABEL])
        (issue,) = kept["issues"]
        self.assertEqual((issue["number"], issue["state"], issue["title"], issue["labels"]),
                         (1, "open", "Held content in public pull requests (held-content-private)", [LABEL]))
        self.assertIn("label %s" % LABEL, issue["body"])        # the body says to keep the label
        self.assertEqual(self.written(), [(1, match_comment(run_url(run), self.lines(7, self.PLACES[:1])))])

    def test_a_label_that_exists_is_no_error(self):
        # The label is there, so the job makes the issue alone.  A run that reads no label and then finds it when it
        # makes it gets GitHub's 422 already_exists, which is no error either.
        for at, refused in enumerate(([], [{"endpoint": "/labels/", "method": "GET", "status": 404,
                                            "message": "Not Found"}])):
            with self.subTest(read_of_the_label_refused=bool(refused)):
                gh = os.path.join(self.root, "gh-%d" % at)
                run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]))}, gh=gh,
                                 labels=[LABEL], refuse=refused)
                self.assertFalse(run.report.failed(), run.output())
                kept = stored(gh)
                self.assertEqual((kept["labels"], [i["number"] for i in kept["issues"]]), ([LABEL], [1]))
                self.assertEqual(self.written(gh), [(1, match_comment(run_url(run), self.lines(7, self.PLACES[:1])))])
                made = [c["status"] for c in gh_calls(gh)
                        if c["method"] == "POST" and c["endpoint"].endswith("/labels")]
                self.assertEqual(made, [422] if refused else [])

    def test_a_match_comment_has_the_form(self):
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, *self.PLACES))}, issues=[given_issue(3)])
        self.assertEqual(self.written(), [(3, match_comment(run_url(run), self.lines(7, self.PLACES)))])
        lines = self.comments()[0].split("\n")
        self.assertEqual(lines[0], "Held content in a public pull request (held-content-private, run %s)"
                         % run_url(run))
        self.assertEqual(lines[1:4], ["- pull request 7 (%s), head %s: commit 2 private row 3" % (link(7), self.HEAD),
                                      "- pull request 7 (%s), head %s: path 3 detector github-token (secret)"
                                      % (link(7), self.HEAD),
                                      "- pull request 7 (%s), head %s: path 3 line 57 private row 7"
                                      % (link(7), self.HEAD)])
        self.assertEqual(tuple(lines[4:]), MATCH_END)

    def test_a_match_comment_gives_only_the_places_the_issue_does_not_hold(self):
        held = given_comment(3, match_comment(self.EARLIER, self.lines(7, self.PLACES[:2])))
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, *self.PLACES))}, issues=[given_issue(3)],
                         comments=[held])
        self.assertEqual(self.written()[1:], [(3, match_comment(run_url(run), self.lines(7, self.PLACES[2:])))])

    def test_no_comment_when_the_issue_holds_every_place(self):
        held = given_comment(3, match_comment(self.EARLIER, self.lines(7, self.PLACES)))
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, *self.PLACES))}, issues=[given_issue(3)],
                         comments=[held])
        self.assertEqual(self.comments(), [held["body"]], run.output())
        self.assertNoWrite(run)
        self.assertEqual(self.record(), [(self.HEAD, 7, "match")])

    def test_the_same_place_of_another_pull_request_is_new(self):
        # A held place is a place of a pull request on a head: pull request 8 on the same head is read from its own
        # merge base, so the same place number of 8 is another place.
        held = given_comment(3, match_comment(self.EARLIER, self.lines(7, self.PLACES[:1])))
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]), failure(8, self.PLACES[0]))},
                         issues=[given_issue(3)], comments=[held])
        self.assertEqual(self.written()[1:], [(3, match_comment(run_url(run), self.lines(8, self.PLACES[:1])))])

    def test_only_comments_of_github_actions_count(self):
        body = match_comment(self.EARLIER, self.lines(7, self.PLACES))
        given = [given_comment(3, body, login="made-up-maintainer", kind="User"),
                 given_comment(3, body, login="made-up-app[bot]"), given_comment(3, body, login=BOT, kind="User")]
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, *self.PLACES))}, issues=[given_issue(3)],
                         comments=given)
        self.assertEqual(self.written()[3:], [(3, match_comment(run_url(run), self.lines(7, self.PLACES)))])

    def test_the_oldest_open_issue_gets_the_comment(self):
        # Issue 1 is closed, 2 is a pull request with the label, and 4 has another label.
        issues = [given_issue(5), given_issue(3), dict(given_issue(2), pull_request={"url": "made-up"}),
                  given_issue(4, labels=("another-label",)), given_issue(1, state="closed")]
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]))}, issues=issues)
        self.assertEqual(self.written(), [(3, match_comment(run_url(run), self.lines(7, self.PLACES[:1])))])
        self.assertEqual({i["number"]: i["state"] for i in stored(self.gh)["issues"]},
                         {1: "closed", 2: "open", 3: "open", 4: "open", 5: "open"})

    def test_the_newest_closed_issue_is_opened_again_for_a_new_comment(self):
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]))},
                         issues=[given_issue(3, "closed"), given_issue(5, "closed")])
        self.assertEqual({i["number"]: i["state"] for i in stored(self.gh)["issues"]}, {3: "closed", 5: "open"})
        self.assertEqual(self.written(), [(5, match_comment(run_url(run), self.lines(7, self.PLACES[:1])))])

    def test_a_closed_issue_stays_closed_when_nothing_is_new(self):
        held = given_comment(5, match_comment(self.EARLIER, self.lines(7, self.PLACES[:1])))
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]))},
                         issues=[given_issue(3, "closed"), given_issue(5, "closed")], comments=[held])
        self.assertEqual({i["number"]: i["state"] for i in stored(self.gh)["issues"]}, {3: "closed", 5: "closed"})
        self.assertNoWrite(run)

    # a refusal of the list of open pull requests, which gives the run fault LIST
    NO_LIST = [{"endpoint": r"/pulls\?", "status": 502, "message": "Server Error"}]

    def test_a_run_fault_writes_one_comment(self):
        run = self.judge({}, pulls=[], issues=[given_issue(3)], refuse=self.NO_LIST)
        self.assertEqual(self.written(), [(3, RUN_FAULT % (run_url(run), LIST))])
        self.assertFalse(run.report.failed(), run.output())

    def test_the_same_run_fault_is_not_written_again(self):
        held = given_comment(3, RUN_FAULT % (self.EARLIER, LIST))
        run = self.judge({}, pulls=[], issues=[given_issue(3)], comments=[held], refuse=self.NO_LIST)
        self.assertEqual(self.comments(), [held["body"]])
        self.assertNoWrite(run)

    def test_a_run_fault_after_another_comment_is_written_again(self):
        given = [given_comment(3, RUN_FAULT % (self.EARLIER, LIST)),
                 given_comment(3, "a made-up note", login="made-up-maintainer", kind="User")]
        run = self.judge({}, pulls=[], issues=[given_issue(3)], comments=given, refuse=self.NO_LIST)
        self.assertEqual(self.written()[2:], [(3, RUN_FAULT % (run_url(run), LIST))])

    def test_another_run_fault_is_written(self):
        held = given_comment(3, RUN_FAULT % (self.EARLIER, LIST))
        run = self.judge({}, pulls=[], issues=[given_issue(3)], comments=[held],
                         refuse=[{"endpoint": r"/actions/artifacts\?", "status": 502, "message": "Server Error"}])
        self.assertEqual(self.written()[1:], [(3, RUN_FAULT % (run_url(run), RECORD))])

    def test_the_same_head_fault_is_not_written_again(self):
        read = load_scanner().READ
        held = given_comment(3, fault_comment(self.EARLIER, [fault_line(7, self.HEAD, read)]))
        run = self.judge({self.HEAD: verdict_file(self.HEAD, error(7, read))}, issues=[given_issue(3)],
                         comments=[held])
        self.assertEqual(self.comments(), [held["body"]], run.output())
        self.assertNoWrite(run)

    def test_another_fault_of_the_head_is_written(self):
        scanner = load_scanner()
        held = given_comment(3, fault_comment(self.EARLIER, [fault_line(7, self.HEAD, scanner.READ)]))
        run = self.judge({self.HEAD: verdict_file(self.HEAD, error(7, scanner.FLOOR))}, issues=[given_issue(3)],
                         comments=[held])
        self.assertEqual(self.written()[1:],
                         [(3, fault_comment(run_url(run), [fault_line(7, self.HEAD, scanner.FLOOR)]))])

    def test_the_same_head_fault_of_another_pull_request_on_the_head_is_written(self):
        # A head fault is of a pull request on a head: the fault that the issue holds for pull request 7 is new for
        # pull request 8 on the same head.
        read = load_scanner().READ
        held = given_comment(3, fault_comment(self.EARLIER, [fault_line(7, self.HEAD, read)]))
        run = self.judge({self.HEAD: verdict_file(self.HEAD, error(7, read), error(8, read))},
                         issues=[given_issue(3)], comments=[held])
        self.assertEqual(self.written()[1:], [(3, fault_comment(run_url(run), [fault_line(8, self.HEAD, read)]))])

    def test_a_run_reads_the_verdict_of_one_head_and_of_two_heads(self):
        # One head to scan is the usual run once the record holds every open pull request.  download-artifact v8.0.2
        # puts the one artifact that its pattern matches at the path of its step itself, and two or more each in a
        # folder of its name (Job.download).  The match reaches the issue and the record in both.
        for count in (1, 2):
            with self.subTest(heads=count):
                gh = os.path.join(self.root, "gh-heads-%d" % count)
                verdicts = {self.HEAD: verdict_file(self.HEAD, failure(7, *self.PLACES))}
                if count == 2:
                    verdicts[self.OTHER] = verdict_file(self.OTHER, success(8))
                run = self.judge(verdicts, gh=gh, issues=[given_issue(3)])
                self.assertEqual(self.written(gh), [(3, match_comment(run_url(run), self.lines(7, self.PLACES)))],
                                 run.output())
                recorded = [(self.HEAD, 7, "match")] + ([(self.OTHER, 8, "pass")] if count == 2 else [])
                self.assertEqual(sorted(self.record(gh) or []), sorted(recorded), run.output())

    def test_a_head_with_no_verdict_gets_the_head_fault(self):
        # The scan step of the head writes no verdict: GIVEN_VERDICT has none for it.
        run = self.judge({}, pulls=[{"number": 7, "head": self.HEAD}, {"number": 8, "head": self.HEAD}],
                         issues=[given_issue(3)])
        self.assertEqual([job.failed() for job in run.scans], [True], run.output())
        self.assertEqual(self.written(), [(3, fault_comment(run_url(run), [fault_line(7, self.HEAD, NO_VERDICT),
                                                                           fault_line(8, self.HEAD, NO_VERDICT)]))])
        self.assertIsNone(self.record())

    def test_a_run_cancelled_while_find_runs_writes_the_run_fault_find(self):
        # A person cancels the run while find runs.  GitHub stops find before it writes its outputs, so no scan job
        # runs, and the report job runs with the job status cancelled.
        install_gh(self.gh, {"git": self.origin.bare, "issues": [given_issue(3)]})
        report = self.job("report", needs={"find": {"result": "cancelled", "outputs": {}},
                                           "scan": {"result": "skipped", "outputs": {}}}, cancelled=True)
        report.run()
        self.assertEqual(self.written(), [(3, RUN_FAULT % (run_url(report), FIND))], report.output())
        # The step that keeps the record does not run after a cancel.
        self.assertEqual([o for _, o in report.outcomes()], ["success", "success", "success", "skipped"])

    def test_a_run_cancelled_while_a_scan_job_runs_writes_no_verdict_for_its_head(self):
        # A person cancels the run while the scan job of HEAD runs.  GitHub stops that job before it writes a verdict,
        # and the report job runs with the job status cancelled.  The scan job of OTHER wrote its verdict before.
        run = self.judge({self.OTHER: verdict_file(self.OTHER, success(9))},
                         pulls=[{"number": 7, "head": self.HEAD}, {"number": 8, "head": self.HEAD},
                                {"number": 9, "head": self.OTHER}],
                         issues=[given_issue(3)], stopped=(self.HEAD,), cancelled=True)
        self.assertEqual(([job.scope["matrix"]["head"] for job in run.scans], [e["head"] for e in run.stopped],
                          run.report.scope["needs"]["scan"]["result"]), ([self.OTHER], [self.HEAD], "cancelled"))
        self.assertEqual(self.written(), [(3, fault_comment(run_url(run), [fault_line(7, self.HEAD, NO_VERDICT),
                                                                           fault_line(8, self.HEAD, NO_VERDICT)]))],
                         run.output())
        # The report job wrote a record file that holds pull request 9.  The step that keeps the record does not run
        # after a cancel, so no record file is uploaded.
        self.assertTrue(os.path.isfile(os.path.join(run.report.temp, "record", "record.json")), run.output())
        self.assertEqual([o for _, o in run.report.outcomes()], ["success", "success", "success", "skipped"])
        self.assertIsNone(self.record())

    def test_a_self_test_that_fails_in_a_scan_job_is_a_head_fault(self):
        # find's self-test decides the run fault, and each scan job tests the patterns again: a fault of that test is
        # a head fault, which FAULTS names.
        self_test = load_scanner().SELF_TEST
        run = self.judge({self.HEAD: verdict_file(self.HEAD, error(7, self_test))}, issues=[given_issue(3)])
        self.assertEqual(self.written(), [(3, fault_comment(run_url(run), [fault_line(7, self.HEAD, self_test)]))])
        self.assertIsNone(self.record())

    def demonstration(self, places, number=7, others=(), **state):
        """A run by hand that demonstrates pull request `number` on self.HEAD, whose scan job gives places for it."""
        verdict = verdict_file(self.HEAD, failure(number, *places), demonstration=True)
        pulls = [{"number": n, "head": self.HEAD} for n in sorted({number, *others})]
        return self.judge({self.HEAD: verdict}, pulls=pulls, event="workflow_dispatch",
                          inputs={"demonstrate_pull_request": str(number)}, issues=[given_issue(3)], **state)

    def test_a_demonstration_writes_one_comment_of_planted_places(self):
        run = self.demonstration(self.PLANTED)
        self.assertEqual(self.written(), [(3, demonstration_comment(run_url(run), self.lines(7, self.PLANTED)))])
        self.assertTrue(self.comments()[0].startswith("Demonstration:"))

    def test_a_second_demonstration_writes_nothing(self):
        held = given_comment(3, demonstration_comment(self.EARLIER, self.lines(7, self.PLANTED)))
        run = self.demonstration(self.PLANTED, comments=[held])
        self.assertEqual(self.comments(), [held["body"]], run.output())
        self.assertNoWrite(run)

    def test_a_real_match_on_a_demonstrated_head_gets_its_own_comment(self):
        # The issue holds a Demonstration comment of the head, and its lines name the real place too.  The check for
        # the places that the issue holds reads no Demonstration comment, so the real place gets a match comment.
        held = given_comment(3, demonstration_comment(self.EARLIER, self.lines(7, self.PLANTED + self.PLACES[:1])))
        run = self.demonstration(self.PLANTED + self.PLACES[:1], comments=[held])
        self.assertEqual(self.written()[1:], [(3, match_comment(run_url(run), self.lines(7, self.PLACES[:1])))])

    def test_a_demonstration_of_another_pull_request_on_the_head_gets_its_own_comment(self):
        # The places of a demonstration are of a pull request on a head: those that the issue holds for pull request
        # 7 are new for a demonstration of pull request 8 on the same head.
        held = given_comment(3, demonstration_comment(self.EARLIER, self.lines(7, self.PLANTED)))
        run = self.demonstration(self.PLANTED, number=8, others=(7,), comments=[held])
        self.assertEqual(self.written()[1:], [(3, demonstration_comment(run_url(run), self.lines(8, self.PLANTED)))])

    def test_a_long_list_is_split_into_comments_of_60000_characters_at_most(self):
        places = [("path %d line %d" % (k, n), row(k % len(ROWS))) for k in range(1, 41) for n in range(1, 31)]
        run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, *places))}, issues=[given_issue(3)])
        bodies = self.comments()
        self.assertGreater(len(bodies), 1, run.output())
        given = []
        for body in bodies:
            lines = body.split("\n")
            self.assertLessEqual(len(body), 60000)
            self.assertEqual((lines[0], tuple(lines[-2:])), (MATCH % run_url(run), MATCH_END))
            given += lines[1:-2]
        # each place once, in order.  A failure names the first line that differs: a diff of 1,200 long lines takes
        # unittest minutes to build.
        expected = self.lines(7, places)
        self.assertEqual(len(given), len(expected))
        self.assertEqual(next(((at, line) for at, line in enumerate(given) if line != expected[at]), None), None)

    def test_on_a_repository_that_is_not_private_it_writes_nothing(self):
        for visibility in ("public", "internal"):
            with self.subTest(visibility=visibility):
                gh = os.path.join(self.root, "gh-" + visibility)
                run = self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]))}, gh=gh,
                                 issues=[given_issue(3)], visibility=visibility)
                self.assertEqual(run.report.step(REPORT)["status"], 2, run.output())
                self.assertTrue(run.report.failed())
                self.assertEqual([(c["method"], c["endpoint"]) for c in run.report.calls], [("GET", "repos/%s" % SELF)])
                self.assertEqual((stored(gh)["labels"], self.comments(gh), self.record(gh)), ([], [], None))

    def test_each_link_to_a_public_pull_request_goes_through_redirect_github_com(self):
        read = load_scanner().READ
        runs = [self.judge({self.HEAD: verdict_file(self.HEAD, failure(7, self.PLACES[0]), error(8, read)),
                            self.OTHER: verdict_file(self.OTHER, failure(9, self.PLACES[1]))}),
                self.demonstration(self.PLANTED, number=10)]
        text = "\n".join(self.comments())
        self.assertEqual(len(self.comments()), 4)
        self.assertNotIn(SERVER + "/" + PUBLIC, text)
        found = re.findall(r"https?://[^\s)]+", text)
        runs_named = {address for address in found if "/actions/runs/" in address}
        self.assertEqual(sorted(set(found) - runs_named), sorted(link(n) for n in (7, 8, 9, 10)))
        self.assertEqual(runs_named, {run_url(run) for run in runs})


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateRecord(Private):
    """The record of held-content-private.yml: the pull requests that a run judged, which the next run does not scan
    again, and the artifact that keeps it."""

    PLACE = ("path 1 line 2", row(0))

    def setUp(self):
        super().setUp()
        self.repository()

    def test_a_second_run_scans_none_of_the_pull_requests_the_first_judged(self):
        scanner, (a, b, c) = load_scanner(), (made_up_head(n) for n in range(1, 4))
        verdicts = {a: verdict_file(a, success(7)), b: verdict_file(b, failure(8, self.PLACE)),
                    c: verdict_file(c, error(9, scanner.TOO_LARGE))}
        first = self.judge(verdicts)
        self.assertEqual(self.record(), [(a, 7, "pass"), (b, 8, "match"), (c, 9, "too-large")], first.output())
        second = self.judge(verdicts)
        self.assertEqual((second.find.outputs()["count"], second.scans, second.report.steps), ("0", [], []))
        (record,) = [x["id"] for x in stored(self.gh)["artifacts"] if x["name"] == RECORD_NAME]
        self.assertEqual([c["endpoint"] for c in second.find.calls if c["endpoint"].endswith("/zip")],
                         ["repos/%s/actions/artifacts/%d/zip" % (SELF, record)])

    def test_a_pull_request_with_a_fault_is_scanned_again_at_the_next_run(self):
        read, head = load_scanner().READ, made_up_head(1)
        first = self.judge({head: verdict_file(head, error(7, read))})
        self.assertIsNone(self.record(), first.output())
        second = self.judge({head: verdict_file(head, success(7))})
        self.assertEqual([job.scope["matrix"] for job in second.scans],
                         [{"head": head, "numbers": "7", "demonstrate": False}])
        self.assertEqual(self.record(), [(head, 7, "pass")])
        self.assertEqual(self.comments(), [fault_comment(run_url(first), [fault_line(7, head, read)])])

    def test_a_pull_request_enters_the_record_only_after_its_comment_was_written(self):
        # The comment of the second head is refused: the first head is written and in the record, the second is not,
        # and the job ends red.  The next run scans the second head again and writes its comment.
        a, b = made_up_head(1), made_up_head(2)
        verdicts = {a: verdict_file(a, failure(7, self.PLACE)), b: verdict_file(b, failure(8, self.PLACE))}
        refused = {"endpoint": "/comments$", "method": "POST", "body": "head %s" % b, "status": 502,
                   "message": "Server Error"}
        first = self.judge(verdicts, issues=[given_issue(3)], refuse=[refused])
        self.assertTrue(first.report.failed(), first.output())
        self.assertEqual(self.comments(), [match_comment(run_url(first), [place_line(7, a, *self.PLACE)])])
        self.assertEqual(self.record(), [(a, 7, "match")])
        second = self.judge(verdicts)
        self.assertEqual([job.scope["matrix"]["head"] for job in second.scans], [b])
        self.assertEqual(self.comments()[1:], [match_comment(run_url(second), [place_line(8, b, *self.PLACE)])])
        self.assertEqual(self.record(), [(a, 7, "match"), (b, 8, "match")])

    def test_a_demonstration_never_enters_the_record(self):
        # the scanner itself, with --demonstrate, on a clean head
        git(self.origin.src, "checkout", "-q", "-B", "topic", self.origin.base)
        head = self.origin.commit("a clean change", {"docs/b.txt": "clean\n"})
        git(self.origin.src, "checkout", "-q", "main")
        self.serve({"number": 7, "head": head})
        run = self.run_workflow("workflow_dispatch", inputs={"demonstrate_pull_request": "7"})
        (scan,) = run.scans
        verdict = verdict_of(scan)
        self.assertEqual((verdict["demonstration"], verdict["state"]), (True, "failure"), run.output())
        (planted,) = [p["places"] for p in verdict["pull_requests"]]
        self.assertEqual({place.rsplit(" ", 1)[0] for place, _ in planted}, {"planted sample"})
        self.assertEqual(self.comments(), [demonstration_comment(run_url(run), [place_line(7, head, *p)
                                                                                 for p in planted])])
        self.assertIsNone(self.record())
        self.assertNotIn("qzv", run.output())       # no sample is in the log
        # the next scheduled run scans the pull request, and its pass goes into the record
        later = self.run_workflow()
        self.assertEqual([job.scope["matrix"]["head"] for job in later.scans], [head], later.output())
        self.assertEqual(self.record(), [(head, 7, "pass")])
        self.assertEqual(len(self.comments()), 1)

    def test_the_record_artifact_has_its_shape(self):
        scanner, (a, b, c, d) = load_scanner(), (made_up_head(n) for n in range(1, 5))
        started = stamp()
        self.judge({b: verdict_file(b, failure(8, self.PLACE)), a: verdict_file(a, success(7)),
                    c: verdict_file(c, error(9, scanner.TOO_LARGE)), d: verdict_file(d, error(10, scanner.READ))})
        (artifact,) = [x for x in stored(self.gh)["artifacts"] if x["name"] == RECORD_NAME]
        self.assertEqual((artifact["retention_days"], list(artifact["files"])), (90, ["record.json"]))
        record = json.loads(artifact["files"]["record.json"])
        self.assertEqual((list(record), record["format"]), (["format", "entries"], 1))
        # sorted by head and then by pull request, and the pull request with a fault of a read is not there
        self.assertEqual([(e["head"], e["pull_request"], e["verdict"]) for e in record["entries"]],
                         [(a, 7, "pass"), (b, 8, "match"), (c, 9, "too-large")])
        for e in record["entries"]:
            self.assertEqual(list(e), ["head", "pull_request", "verdict", "since"])
            self.assertRegex(e["since"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
            self.assertLessEqual(started, e["since"])
        # a later run keeps the time of each entry that an earlier run wrote
        since = {e["head"]: e["since"] for e in record["entries"]}
        later = made_up_head(5)
        run = self.judge({later: verdict_file(later, success(11))},
                         pulls=[{"number": n, "head": head} for n, head in ((7, a), (8, b), (9, c), (11, later))])
        record = json.loads(max((x for x in stored(self.gh)["artifacts"] if x["name"] == RECORD_NAME),
                                key=lambda x: x["id"])["files"]["record.json"])
        self.assertEqual({e["head"]: e["since"] for e in record["entries"] if e["head"] != later}, since,
                         run.output())
        # the verdict of each head keeps one day
        self.assertEqual({x["retention_days"] for x in stored(self.gh)["artifacts"]
                          if x["name"].startswith(VERDICT_NAME % "")}, {1})


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateNoPublicWrite(Private):
    """No call of a run of held-content-private.yml writes to the public repository."""

    def test_no_call_of_a_run_writes_to_the_public_repository(self):
        m = mark(0)
        origin = self.repository({"docs/a.txt": "the first line\n"})
        heads = {}
        for number, files in ((7, {"docs/b.txt": "a sample %s here\n" % m}), (8, {"docs/c.txt": "clean\n"}),
                              (9, {"docs/d.txt": "clean too\n"})):
            git(origin.src, "checkout", "-q", "-B", "topic-%d" % number, origin.base)
            heads[number] = origin.commit("a change %d" % number, files)
        git(origin.src, "checkout", "-q", "main")
        pulls = [{"number": n, "head": heads[n]} for n in (7, 8)]
        self.serve(*pulls)
        runs = [self.run_workflow(),                # a match and a pass
                self.run_workflow("workflow_dispatch", inputs={"demonstrate_pull_request": "8"})]
        self.serve(*pulls, {"number": 9, "head": heads[9]},
                   refuse=[{"endpoint": "/git/blobs/", "status": 502, "message": "Server Error"}])
        runs.append(self.run_workflow())            # a head fault
        self.serve(*pulls, refuse=[{"endpoint": r"/pulls\?", "status": 502, "message": "Server Error"}])
        runs.append(self.run_workflow())            # a run fault
        firsts = [body.split(" (")[0] for body in self.comments()]
        self.assertEqual(firsts, ["Held content in a public pull request", "Demonstration: planted samples, not held "
                                  "content", "Fault in a scan of a public pull request", "Fault of a run"])
        calls = [c for run in runs for c in run.calls()]
        public = [c for c in calls if (c["endpoint"] + "/").startswith("repos/%s/" % PUBLIC)]
        self.assertTrue(public)
        self.assertEqual([(c["method"], c["endpoint"]) for c in public if c["method"] != "GET"], [])
        self.assertEqual([c["endpoint"] for c in public
                          if re.search(r"/(statuses|check-runs|comments|labels|issues)\b", c["endpoint"])], [])
        writes = [c for c in calls if c["method"] != "GET"]
        self.assertTrue(writes)
        self.assertEqual([c["endpoint"] for c in writes
                          if not re.match(r"repos/%s/(labels|issues)\b" % re.escape(SELF), c["endpoint"])], [])


# A scan step that runs the scanner with --demonstrate, and with the sample of the first detector of each planted
# draw changed to text that the detector does not find: the fault PLANTED.  find's self-test draws the samples as the
# scan does, so only the scan job can be given such a draw.
PLANTED_SCAN = '''mkdir -p "$RUNNER_TEMP/verdict"
read -r -a numbers <<< "$NUMBERS"
python3 - "$PUBLIC" "$HEAD" "${numbers[@]}" <<'PY'
import importlib.util, os, sys
spec = importlib.util.spec_from_file_location("scanner", ".github/held/held_content_scan.py")
scanner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scanner)
drawn, draws = scanner.fresh_canaries, []


def canaries(detectors):
    # The first draw is the self-test's.  In each later draw, the first sample is text that its detector does not find.
    draws.append(drawn(detectors))
    return draws[-1] if len(draws) == 1 else [(draws[-1][0][0], b"nothing held")] + draws[-1][1:]


scanner.fresh_canaries = canaries
verdict = os.path.join(os.environ["RUNNER_TEMP"], "verdict", "verdict.json")
sys.exit(scanner.main(["--pull-request"] + sys.argv[1:] + ["--demonstrate", "--verdict", verdict]))
PY
'''


class PrivateErrorHeads(Private):
    """What the tests of the head faults of a scan share: a scratch origin whose first commit holds docs/a.txt, a head
    of one clean change over it, which pull request 7 is on, and the causes of a scan job that gets a fixed fault."""

    def setUp(self):
        super().setUp()
        origin = self.repository({"docs/a.txt": "the first line\n"})
        self.head = origin.commit("a clean change", {"docs/a.txt": "the first line\na second line\n",
                                                     "docs/b.txt": "clean\n"})
        self.pull = {"number": 7, "head": self.head}

    def causes(self, scanner):
        """Each cause of a scan job that gets a head fault of fixed text, its fault as scanner (load_scanner) names it,
        as (the cause, its fault, the state of the stand-in gh, the options of the first run and of the second run,
        whether the scan stopped before it read a blob).  A run after TOO_LARGE scans the pull request only as a
        demonstration, and PLANTED comes only in a demonstration."""
        new = git(self.origin.src, "rev-parse", self.head + ":docs/b.txt")
        limit = {"endpoint": "/git/trees/", "status": 403, "message": "API rate limit exceeded for installation."}
        second = dict(limit, status=429, message="You have exceeded a secondary rate limit.")
        scan_step = next(s["run"] for s in load_workflow(PRIVATE)["jobs"]["scan"]["steps"]
                         if s.get("name") == API_SCAN)
        no_variable = {"edits": {API_SCAN: "unset HELD_CONTENT_RULES\n" + scan_step}}
        by_hand = {"event": "workflow_dispatch", "inputs": {"demonstrate_pull_request": "7"}}
        return (
            ("a variable that the scan job does not get", scanner.VARIABLE, {}, no_variable, no_variable, True),
            ("a folder listing cut short", scanner.LISTING, {"cut_listings": True}, {}, {}, True),
            ("a rate-limit answer", scanner.FLOOR, {"refuse": [limit]}, {}, {}, True),
            ("a secondary rate-limit answer", scanner.FLOOR, {"refuse": [second]}, {}, {}, True),
            ("a remaining count under the floor", scanner.FLOOR, {"rate": {"limit": 15000, "remaining": 2999}}, {},
             {}, True),
            # three blob reads: the old and the new text of one path, and the text of a new path
            ("a remaining count that cannot pay for the blob reads", scanner.FLOOR,
             {"rate": {"limit": 15000, "remaining": 3002}}, {}, {}, True),
            ("a file over 100 MB", scanner.TOO_LARGE, {"sizes": {new: 100 * 1024 * 1024 + 1}}, {}, by_hand, True),
            ("a comparison with another count than its commits", scanner.INCOMPLETE, {"miscount": 1}, {}, {}, True),
            ("a read that fails", scanner.READ,
             {"refuse": [{"endpoint": "/git/blobs/", "status": 502, "message": "Server Error"}]}, {}, {}, False),
            ("a scan past its time", scanner.TIME, {}, {"variables": {"HELD_CONTENT_TIME_LIMIT": "0"}},
             {"variables": {"HELD_CONTENT_TIME_LIMIT": "0"}}, True),
            ("a planted sample that its detector does not find", scanner.PLANTED, {},
             dict(by_hand, edits={API_SCAN: PLANTED_SCAN}), dict(by_hand, edits={API_SCAN: PLANTED_SCAN}), False))

    def each_cause(self, scanner, causes, which):
        """Run the causes at the positions `which` of causes (self.causes(scanner)), each in two runs, and check that
        the scan job wrote the verdict of its fault, that the stand-in holds the one comment of that fault after the
        first run and after the second, and whether the scan read a blob."""
        for at in which:
            cause, fault, state, first, then, no_blob = causes[at]
            with self.subTest(cause=cause):
                gh = self.serve(self.pull, gh=os.path.join(self.root, "gh-%d" % at), **state)
                comment, demonstration = None, first.get("event") == "workflow_dispatch"
                for options in (first, then):
                    run = self.run_workflow(gh=gh, **options)
                    (scan,) = run.scans
                    self.assertFalse(scan.failed(), run.output())       # it wrote its verdict, so it is green
                    self.assertEqual(verdict_of(scan), verdict_file(self.head, error(7, fault),
                                                                    demonstration=demonstration), run.output())
                    self.assertEqual(not [c for c in scan.calls if "/git/blobs/" in c["endpoint"]], no_blob)
                    comment = comment or fault_comment(run_url(run), [fault_line(7, self.head, fault)],
                                                       NOT_AGAIN if fault == scanner.TOO_LARGE else AGAIN)
                    self.assertEqual(self.comments(gh), [comment], run.output())
                    demonstration = then.get("event") == "workflow_dispatch"


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateErrors(PrivateErrorHeads):
    """Each way a scan of held-content-private.yml does not finish gets one head-fault comment with the fixed text of
    its cause, for each pull request on the head, and a later run with the same cause on that pull request and head
    writes nothing more: the first causes, a scan job that left no verdict, a scan job that GitHub stopped, and a
    redirect.  The other causes are in PrivateErrorCauses and PrivateErrorReads, the read that hangs is in
    PrivateErrorReads, and the verdicts that fail the grammar are in PrivateErrorVerdicts."""

    def test_each_cause_gets_one_head_fault_comment_once(self):
        # each fixed cause of a scan job, so a new cause fails this test until it is here
        scanner = load_scanner()
        causes = self.causes(scanner)
        self.assertEqual({fault for _, fault, *_ in causes}, set(scanner.FAULTS) - {scanner.SELF_TEST})
        self.each_cause(scanner, causes, range(4))

    def test_a_scan_job_that_left_no_verdict_gets_the_head_fault(self):
        self.origin.ref("refs/heads/stable", self.origin.base)
        self.serve(self.pull, {"number": 8, "head": self.head, "base": "stable"})
        edits = {API_SCAN: "echo 'this step ends before it writes a verdict'; exit 1"}
        first = self.run_workflow(edits=edits)
        (scan,) = first.scans
        self.assertTrue(scan.failed())          # it wrote no verdict, so it is red
        self.assertFalse(first.report.failed(), first.output())
        comment = fault_comment(run_url(first), [fault_line(7, self.head, NO_VERDICT),
                                                 fault_line(8, self.head, NO_VERDICT)])
        self.assertEqual(self.comments(), [comment])
        self.assertIsNone(self.record())
        # the next run scans the head again, and writes the same fault no second time
        second = self.run_workflow(edits=edits)
        self.assertEqual([job.scope["matrix"]["head"] for job in second.scans], [self.head])
        self.assertEqual(self.comments(), [comment])

    def test_a_scan_job_that_github_stopped_gets_the_head_fault(self):
        self.serve(self.pull)
        run = self.run_workflow(stopped=(self.head,))
        self.assertEqual((run.scans, [entry_["head"] for entry_ in run.stopped]), ([], [self.head]))
        self.assertEqual(run.report.scope["needs"]["scan"]["result"], "cancelled")
        self.assertEqual(self.comments(), [fault_comment(run_url(run), [fault_line(7, self.head, NO_VERDICT)])],
                         run.output())
        self.assertIsNone(self.record())

    def test_a_redirect_gets_error_and_the_token_goes_to_no_other_host(self):
        # urllib's own redirect handler follows a 302 to any host, with the headers of the request.  The scan follows
        # no redirect: the read of the pull request gets `error`, and the other host gets no request.
        elsewhere, read = [], load_scanner().READ
        other = http_server(self, Recorder, got=elsewhere)
        endpoint = "repos/%s/pulls/7" % PUBLIC
        self.serve(self.pull, redirect=[{"endpoint": "^%s$" % re.escape(endpoint),
                                         "location": "%s/%s" % (other, endpoint)}])
        run = self.run_workflow()
        (scan,) = run.scans
        self.assertEqual(verdict_of(scan), verdict_file(self.head, error(7, read)), run.output())
        step = scan.step(API_SCAN)
        self.assertEqual(step["status"], 0, run.output())                   # it wrote its verdict
        self.assertIn("a read of pull request 7 failed (HTTP 302)", step["stderr"])
        self.assertEqual([c["endpoint"] for c in step["calls"]], ["rate_limit"], run.output())
        self.assertEqual(elsewhere, [])
        self.assertEqual(self.comments(), [fault_comment(run_url(run), [fault_line(7, self.head, read)])])


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateErrorCauses(PrivateErrorHeads):
    """The next causes of a scan job that gets a head fault of fixed text, as PrivateErrors tests the first ones, and
    a change of more than 64 MiB of text, which gets no fault: the scan reads it whole and judges it."""

    def test_each_cause_gets_one_head_fault_comment_once_part_2(self):
        # the causes that follow those of PrivateErrors: each cause of self.causes() is run in one of the four parts
        scanner = load_scanner()
        self.each_cause(scanner, self.causes(scanner), range(4, 7))

    def test_more_than_64_mib_of_text_gets_a_verdict(self):
        # No cap stops the scan on the text that a change introduces, as none stops held-content.yml: the scan reads
        # its records one at a time and keeps none.  So it reads the blob of a new file of a little more than 64 MiB,
        # and a fresh sample on the last line of that file gets `failure`.
        scanner, token = load_scanner(), sample("github-token")
        filler = "".join("filler line %07d %s\n" % (n, "x" * 1000) for n in range(66 * 1024))
        text = filler + "a sample %s here\n" % token
        self.assertGreater(len(filler) - filler.count("\n"), 64 << 20)     # the text of its lines alone
        self.assertLess(len(text), scanner.MAX_BLOB)
        git(self.origin.src, "checkout", "-q", "-B", "large", self.origin.base)
        head = self.origin.commit("a large new file", {"data/big.txt": text})
        git(self.origin.src, "checkout", "-q", "main")
        blob = git(self.origin.src, "rev-parse", head + ":data/big.txt")
        self.serve({"number": 7, "head": head})
        run = self.run_workflow()
        (scan,) = run.scans
        place = ("path 1 line %d" % (filler.count("\n") + 1), "detector github-token (secret)")
        self.assertEqual(verdict_of(scan), verdict_file(head, failure(7, place)), run.output())
        self.assertEqual([c["endpoint"] for c in scan.calls if "/git/blobs/" in c["endpoint"]],
                         ["repos/%s/git/blobs/%s" % (PUBLIC, blob)])
        self.assertEqual(scan.step(API_SCAN)["status"], 0, run.output())
        self.assertEqual(self.comments(), [match_comment(run_url(run), [place_line(7, head, *place)])])
        self.assertEqual(self.record(), [(head, 7, "match")])


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateErrorReads(PrivateErrorHeads):
    """The last causes of a scan job that gets a head fault of fixed text, as PrivateErrors tests the first ones, and a
    read that hangs, which the scan stops when the time of the scan is out."""

    def test_each_cause_gets_one_head_fault_comment_once_part_3(self):
        scanner = load_scanner()
        self.each_cause(scanner, self.causes(scanner), range(7, 9))

    def test_each_cause_gets_one_head_fault_comment_once_part_4(self):
        # up to the last cause of self.causes(), so that a cause that is added is run
        scanner = load_scanner()
        causes = self.causes(scanner)
        self.each_cause(scanner, causes, range(9, len(causes)))

    def test_a_read_that_hangs_gets_error_when_the_time_of_the_scan_is_out(self):
        # The scan stops a read when the time of the scan is out.  A read that hangs would otherwise hold the job to its
        # 60 minutes, and the job would then write no verdict.
        scanner, hang = load_scanner(), 300
        self.serve(self.pull, hang=[{"endpoint": "/git/blobs/", "seconds": hang}])
        started = time.monotonic()
        run = self.run_workflow(variables={"HELD_CONTENT_TIME_LIMIT": "10"})
        took = time.monotonic() - started
        (scan,) = run.scans
        self.assertEqual(verdict_of(scan), verdict_file(self.head, error(7, scanner.TIME)), run.output())
        self.assertEqual(scan.step(API_SCAN)["status"], 0, run.output())     # it wrote its verdict
        self.assertEqual(self.comments(), [fault_comment(run_url(run), [fault_line(7, self.head, scanner.TIME)])])
        # the scan stopped in its first blob read, which hung, and long before the hang would have ended
        self.assertEqual([c.get("hung") for c in scan.calls if "/git/blobs/" in c["endpoint"]], [hang], run.output())
        self.assertLess(took, hang / 2, run.output())


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateErrorVerdicts(PrivateErrorHeads):
    """A verdict of the wrong shape is the head fault NO_VERDICT, and none of its text reaches the issue."""

    HEAD, TEXT = made_up_head(1), "qzvg0123456789ab"

    def wrong_shapes(self):
        """(why, verdict) of each verdict that the scan job of HEAD might give and the report job must refuse.  Some of
        them hold TEXT, which must reach no comment, no call and no log."""
        head, text = self.HEAD, self.TEXT
        good = ("path 1 line 2", row(0))
        return (
            ("a place that holds other text", verdict_file(head, failure(7, ("path 1 line 2 " + text, row(0))))),
            ("a place that names a path", verdict_file(head, failure(7, ("docs/%s.txt" % text, row(0))))),
            ("a row that holds other text", verdict_file(head, failure(7, ("path 1", row(0) + " " + text)))),
            ("a detector whose name holds a space",
             verdict_file(head, failure(7, ("path 1", "detector %s x (y)" % text)))),
            ("a fault that is not a fixed text", verdict_file(head, error(7, "a read of %s failed" % text))),
            ("a planted sample outside a demonstration", verdict_file(head, failure(7, ("planted sample 1",
                                                                                        row(0))))),
            ("a demonstration that the run did not ask for", verdict_file(head, failure(7, good),
                                                                          demonstration=True)),
            ("another pull request", verdict_file(head, failure(8, good))),
            ("another head", dict(verdict_file(head, failure(7, good)), head=made_up_head(2))),
            ("a key more", dict(verdict_file(head, failure(7, good)), note=text)),
            ("a key more in a pull request", verdict_file(head, dict(failure(7, good), note=text))),
            ("a state that is not the state of its pull requests",
             dict(verdict_file(head, failure(7, good)), state="success")),
            ("a failure with no place", verdict_file(head, failure(7))),
            ("a number that is text", verdict_file(head, dict(failure(7, good), number="7"))),
            ("a verdict that is no object", text))

    def each_wrong_shape(self, which):
        """Give the scan job a verdict of self.wrong_shapes() at each of the positions `which`, each in a run of its
        own, and check that the report job writes the head fault NO_VERDICT alone and none of TEXT reaches the issue."""
        head, text = self.HEAD, self.TEXT
        cases = self.wrong_shapes()
        for at in which:
            why, bad = cases[at]
            with self.subTest(why=why):
                gh = os.path.join(self.root, "gh-%d" % at)
                run = self.judge({head: bad}, pulls=[{"number": 7, "head": head}], gh=gh)
                self.assertEqual(self.comments(gh), [fault_comment(run_url(run), [fault_line(7, head, NO_VERDICT)])],
                                 run.output())
                self.assertNotIn(text, json.dumps(gh_calls(gh)))
                self.assertNotIn(text, run.report.output())
                self.assertIsNone(self.record(gh))

    def test_a_verdict_of_the_wrong_shape_is_a_head_fault_and_none_of_its_text_reaches_the_issue(self):
        self.each_wrong_shape(range(8))
        self.assertNotIn(load_scanner().READ, NO_VERDICT)

    def test_a_verdict_of_the_wrong_shape_is_a_head_fault_and_none_of_its_text_reaches_the_issue_part_2(self):
        # the other cases of the test above: each case of self.wrong_shapes() is in one of the two
        self.each_wrong_shape(range(8, len(self.wrong_shapes())))


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateControlCharacters(Private):
    """Names and commit messages with a control character, and with a caret pair as plain text.  gh changes each C0
    and C1 control character of a JSON answer but tab, newline, vertical tab and carriage return to its caret pair.
    The scan step reads the GitHub API by HTTP, and the stand-in GitHub API writes JSON as GitHub does.  So the scan
    judges each name and each message as git reads it: a verdict `failure` at git's place of a sample, and `success`
    for a clean change."""

    def test_two_sibling_names_that_gh_gives_as_one_are_two_paths_with_git_s_numbers(self):
        # git keeps n<ESC> and n^[ apart, and gh gives both as n^[.  The scan reads them as two names, numbers the two
        # paths as git does, and finds the sample in n<ESC>, which git lists first.
        for kind, (held, other) in (("files", ("docs/n\x1b", "docs/n^[")),
                                    ("folders", ("docs/n\x1b/a.txt", "docs/n^[/a.txt"))):
            with self.subTest(names=kind):
                m = mark(0)
                origin, clean, head = self.two_heads(
                    "siblings-" + kind, ("two sibling names", {held: "clean\n", other: "clean\n"}),
                    ("two sibling names", {held: "a sample %s here\n" % m, other: "clean\n"}))
                self.verdicts(origin, clean, head, m, "gh-siblings-" + kind)
                # git holds the two names apart
                docs = git(origin.src, "rev-parse", head + ":docs")
                listed = git(origin.src, "ls-tree", "-z", "--name-only", docs)
                self.assertEqual([n for n in listed.split("\0") if n], ["a.txt", "n\x1b", "n^["])

    def test_a_name_and_a_message_that_hold_a_control_character_are_judged_as_git_judges_them(self):
        # gh gives each of these characters as a caret pair: ESC and CSI (a C1 character) as ^[, the file separator
        # as ^\ and SOH as ^A.  The scan reads the name and the message as git reads them.
        for at, (why, c) in enumerate((("ESC", "\x1b"), ("a C0 separator", "\x1c"), ("a C1 character", "\x9b"),
                                       ("SOH", "\x01"))):
            with self.subTest(character=why):
                m = mark(0)
                message = "a %s[1mbold%s[0m word" % (c, c)
                origin, clean, held = self.two_heads(
                    "control-%d" % at, (message, {"docs/odd%sname.txt" % c: "clean\n"}),
                    ("%s and %s" % (message, m), {"docs/%s-odd%sname.txt" % (m, c): "clean\n"}))
                self.verdicts(origin, clean, held, m, "gh-control-%d" % at)

    def test_a_caret_and_a_tab_in_a_name_and_a_message_are_plain_text(self):
        # `^` alone, or before a small letter, a digit or a space, and a tab, which gh does not change
        m = mark(0)
        files = {"docs/x^2.txt": "clean\n", "docs/a\ttab.txt": "clean\n"}
        message = "raise x^2 to y^a\n\na ^ alone\tand a tab"
        held = ("%s and %s" % (message, m), dict(files, **{"docs/%s\ttab.txt" % m: "clean\n"}))
        origin, clean, held = self.two_heads("plain", (message, files), held)
        self.verdicts(origin, clean, held, m, "gh-plain")

    def test_a_caret_pair_that_is_plain_text_in_a_message_or_a_name_is_judged_as_git_judges_it(self):
        # git reads `^C`, `^VOID: ` and `^[A-Za-z]` as plain characters: the three messages are texts of commits on
        # internal main (10 of its 2,091 commit messages hold a caret pair as plain text, measured 2026-11-18), and
        # `^A` is plain text in the path name.  held-content.yml judges them, and R6 allows `error` only where the scan
        # cannot read what a pull request adds.  Only gh's printing of JSON makes them look like control characters.
        for at, (message, path) in enumerate((("so a ^C stops a loop", "docs/b.txt"),
                                              ("a lane greps `^VOID: ` lines", "docs/b.txt"),
                                              ("keeps only ^[A-Za-z][A-Za-z0-9]* names", "docs/b.txt"),
                                              ("a clean change", "docs/caret^Apair.txt"))):
            with self.subTest(message=message, path=path):
                m = mark(0)
                origin, clean, held = self.two_heads("plain-%d" % at, (message, {path: "clean\n"}),
                                                     ("%s\n\nand a sample %s" % (message, m), {path: "clean\n"}))
                self.verdicts(origin, clean, held, m, "gh-plain-%d" % at)

    def test_a_change_beside_a_control_character_that_main_already_holds_is_judged_as_git_judges_it(self):
        # main already holds docs/odd<SOH>name.txt, and the pull request leaves it as it is.  git's records of the pull
        # request hold no control character: its message, its one path docs/b.txt and that path's line.  So the scan
        # gives their verdict, and not `error`.
        m = mark(0)
        origin, clean, held = self.two_heads(
            "beside", ("a clean change", {"docs/b.txt": "clean\n"}),
            ("a change", {"docs/b.txt": "a sample %s here\n" % m}),
            first={"docs/a.txt": "the first line\n", "docs/odd\x01name.txt": "already published\n"})
        self.verdicts(origin, clean, held, m, "gh-beside")


@unittest.skipIf(PRIVATE_ABSENT, PRIVATE_ABSENT)
class PrivateDemonstration(Private):
    """A run of held-content-private.yml by hand with demonstrate_a_refusal, on main."""

    def demonstrate(self, inputs=None, **options):
        self.repository()
        self.serve()
        run = self.run_workflow("workflow_dispatch", inputs=dict({"demonstrate_a_refusal": True}, **(inputs or {})),
                                **options)
        self.assertEqual([job.steps for job in (run.find, run.report)] + run.scans, [[], []])
        return run, run.demonstrate.step(PLANT_ALL)

    def test_it_plants_a_sample_of_every_pattern_in_a_commit_on_main_ends_red_and_posts_nothing(self):
        run, step = self.demonstrate()
        self.assertEqual((step["outcome"], step["status"]), ("failure", 1), run.output())
        lines = step["stdout"].split("\n")
        self.assertIn("The scan of the planted commit exited 3 (3 is a refusal).", lines, run.output())
        self.assertIn("::error::demonstration: the check refused the planted samples, as it must. This run is red "
                      "on purpose.", lines)
        with open(DETECTORS, encoding="utf-8") as f:
            public = load_scanner().parse_table(f.read(), "detectors.tsv")
        every = {"detector %s (%s)" % (d.name, d.category) for d in public} | {row(k) for k in range(len(ROWS))}
        found = hits(step["stdout"])
        self.assertEqual(every - {label for _place, label in found}, set(), "a pattern it did not plant")
        self.assertEqual({place.split(" line ")[0] for place, _ in found}, {"path 1"})
        # the commit it scanned is one it made in the runner, on top of the commit of main it checked out
        work = run.demonstrate.work
        self.assertEqual(git(work, "rev-parse", "HEAD^"), git(self.origin.bare, "rev-parse", "refs/heads/main"))
        self.assertIn("the commits up to head %s" % git(work, "rev-parse", "HEAD"), step["stdout"])
        # it calls no API, writes nothing, and prints no sample
        self.assertEqual((gh_calls(self.gh), self.comments()), ([], []))
        self.assertNotIn("qzv", run.output())

    def test_without_the_variable_it_ends_red_before_it_plants(self):
        run, step = self.demonstrate(rules="")
        self.assertEqual(step["outcome"], "failure", run.output())
        self.assertIn("HELD_CONTENT_RULES is not set", step["stderr"])
        self.assertNotIn("The scan of the planted commit", step["stdout"])
        self.assertEqual(gh_calls(self.gh), [])

    def test_the_refusal_demonstration_runs_alone_when_both_inputs_are_set(self):
        run, step = self.demonstrate(inputs={"demonstrate_pull_request": "7"})
        self.assertIn("The scan of the planted commit exited 3 (3 is a refusal).", step["stdout"].split("\n"),
                      run.output())
        self.assertEqual((gh_calls(self.gh), self.comments()), ([], []))


class Clock:
    """A clock for the scanner's requests that only a sleep and the test move."""

    def __init__(self):
        self.now, self.slept = 1000.0, []

    def time(self):
        return self.now

    def sleep(self, seconds):
        self.slept.append(round(seconds, 6))
        self.now += seconds


@unittest.skipIf(HELD_ABSENT, HELD_ABSENT)
class ApiReads(Private):
    """The requests of the scanner's API mode, in this process against the stand-in GitHub API: their spacing, the
    clock of the scan, a read that gets no byte, the request floor, the token, the order of the commits, the blob reads
    of records_of, a folder listing that names one entry twice, and a planted sample that is not found."""

    def setUp(self):
        super().setUp()
        self.repository()
        self.scanner = load_scanner()
        environment = mock.patch.dict(os.environ, {"GITHUB_API_URL": api_server(self, self.gh, TOKEN),
                                                   "GH_TOKEN": TOKEN})
        environment.start()
        self.addCleanup(environment.stop)
        for name in ("HELD_CONTENT_REQUEST_GAP", "HELD_CONTENT_TIME_LIMIT"):
            os.environ.pop(name, None)      # the scanner's own values, as in a workflow
        self.clock = Clock()

    def api(self):
        return self.scanner.GitHub(PUBLIC, clock=self.clock.time, sleep=self.clock.sleep)

    def test_the_requests_are_a_fifth_of_a_second_apart_at_least(self):
        self.serve()
        self.assertEqual(self.scanner.REQUEST_GAP, 0.2)
        api = self.api()
        api.call("the rate limit", "rate_limit")        # the first: no wait
        api.call("the rate limit", "rate_limit")        # at the same instant: the whole gap
        self.clock.now += 0.05
        api.call("the rate limit", "rate_limit")        # 0.05 s later: the rest of the gap
        self.clock.now += 0.25
        api.call("the rate limit", "rate_limit")        # more than a gap later: no wait
        self.assertEqual(self.clock.slept, [0.2, 0.15])
        # each by HTTP, with the token
        self.assertEqual([c["http"] for c in gh_calls(self.gh)], [{"bearer": True}] * 4)

    def test_the_scan_stops_at_50_minutes_of_its_own_clock(self):
        self.serve()
        self.assertEqual(self.scanner.TIME_LIMIT, 50 * 60)
        api = self.api()
        self.clock.now += 50 * 60 - 0.5
        api.call("the rate limit", "rate_limit")
        self.clock.now += 0.5
        with self.assertRaises(self.scanner.Stop) as stopped:
            api.call("the rate limit", "rate_limit")
        self.assertEqual(stopped.exception.cause, self.scanner.TIME)
        self.assertEqual(len(gh_calls(self.gh)), 1)     # no request after the time

    def test_a_wait_for_the_gap_that_ends_past_the_time_stops_the_scan_before_its_request(self):
        # The time is not out when the second call starts.  Its wait for the gap ends past the time, and the scan then
        # sends no request.
        self.serve()
        api = self.api()
        self.clock.now += 50 * 60 - 0.1
        api.call("the rate limit", "rate_limit")
        with self.assertRaises(self.scanner.Stop) as stopped:
            api.call("the rate limit", "rate_limit")        # at the same instant: a wait of the whole gap, 0.2 s
        self.assertEqual((stopped.exception.cause, stopped.exception.message),
                         (self.scanner.TIME, "the scan ran past its time before a read of the rate limit"))
        self.assertEqual(self.clock.slept, [0.2])
        self.assertEqual(len(gh_calls(self.gh)), 1)     # no request after the time

    def test_a_call_that_starts_when_the_time_is_out_sends_no_request_and_waits_for_no_gap(self):
        # The time is out when the second call starts, 0.1 s after the first and so inside the gap of 0.2 s.  The scan
        # then stops before it waits for the rest of the gap.
        self.serve()
        api = self.api()
        self.clock.now += 50 * 60 - 0.1
        api.call("the rate limit", "rate_limit")
        self.clock.now = api.end        # 0.1 s later: the end of the time
        with self.assertRaises(self.scanner.Stop) as stopped:
            api.call("the rate limit", "rate_limit")
        self.assertEqual((stopped.exception.cause, stopped.exception.message),
                         (self.scanner.TIME, "the scan ran past its time before a read of the rate limit"))
        self.assertEqual(self.clock.slept, [])
        self.assertEqual(len(gh_calls(self.gh)), 1)     # no request after the time

    def test_an_answer_that_still_comes_when_the_time_is_out_stops_the_scan(self):
        # Each read of the socket waits CALL_MOST seconds at most.  The scan stops too when the time is out between two
        # parts of an answer, so an answer that comes slowly cannot hold the job either.  This answer ends after ten
        # parts, and the time of the scan is out after five.
        api, clock = self.api(), self.clock

        class Slow:
            headers = {}
            parts = 10

            def read1(self, most):
                if not self.parts:
                    return b""
                self.parts -= 1
                clock.now += 600        # each part comes ten minutes after the part before
                return b"x"

        with self.assertRaises(self.scanner.Stop) as stopped:
            api.body("the rate limit", Slow())
        self.assertEqual((stopped.exception.cause, clock.now), (self.scanner.TIME, 1000.0 + 50 * 60))

    def test_a_read_that_still_waits_when_the_time_is_out_stops_the_scan_call_most_seconds_later_at_most(self):
        # The answer comes one byte at a time until shortly before the time of the scan is out, and then no byte more
        # comes.  The read that waits then stops the scan after CALL_MOST seconds, and not after the whole time that
        # was left at the start of the request.  CALL_LEAST is under CALL_MOST, as in the scan.
        limit, most = 3, 0.5
        address = http_server(self, SlowAnswer, seconds=limit - 0.3)
        with mock.patch.dict(os.environ, {"GITHUB_API_URL": address, "HELD_CONTENT_TIME_LIMIT": str(limit)}):
            api = self.scanner.GitHub(PUBLIC)
        started = time.monotonic()
        with mock.patch.object(self.scanner, "CALL_LEAST", 0.1), mock.patch.object(self.scanner, "CALL_MOST", most):
            with self.assertRaises(self.scanner.Stop) as stopped:
                api.call("the rate limit", "rate_limit")
        took = time.monotonic() - started
        self.assertEqual(stopped.exception.cause, self.scanner.TIME)
        # a read that waits for the whole time that was left at the start of the request takes about 2 * limit
        self.assertLess(took, limit + most + 1)

    def test_a_read_that_gets_no_byte_while_the_time_still_runs_is_a_read_that_failed(self):
        # The time of the scan is TIME_LIMIT, 50 minutes, and a read of the socket waits CALL_MOST seconds at most.  A
        # read that gets no byte in that time stops the scan with READ, and not with TIME: the time is not out, so a
        # later read can still succeed.  The read gets no byte before the status line, or in the body of the answer.
        most = 0.5
        self.serve(hang=[{"endpoint": "^rate_limit$", "seconds": 60}])
        slow = http_server(self, SlowAnswer, seconds=0.3)
        for where, address in (("before the status line", os.environ["GITHUB_API_URL"]), ("in the body", slow)):
            with self.subTest(no_byte=where):
                with mock.patch.dict(os.environ, {"GITHUB_API_URL": address}):
                    api = self.scanner.GitHub(PUBLIC)
                with mock.patch.object(self.scanner, "CALL_LEAST", 0.1), \
                        mock.patch.object(self.scanner, "CALL_MOST", most):
                    with self.assertRaises(self.scanner.Stop) as stopped:
                        api.call("the rate limit", "rate_limit")
                self.assertEqual((stopped.exception.cause, stopped.exception.message),
                                 (self.scanner.READ, "a read of the rate limit got no byte for 0.5 seconds"))

    def test_a_refusal_whose_body_gets_no_byte_is_late_when_the_time_is_out_and_else_a_read_that_failed(self):
        # A 403 answer with no header of a rate limit can name one in its body, so the scan reads the body.  A read of
        # that body that gets no byte stops the scan with TIME when the time is out.  Else the body names no rate
        # limit, and the refusal is a read that failed.  The body sends a byte every 0.1 seconds, and then no byte:
        # shortly before a time of `limit` seconds is out, or after 0.3 seconds of the 50 minutes of TIME_LIMIT.
        limit, most = 3, 0.5
        late = (self.scanner.TIME, self.scanner.LATE % "the rate limit")
        failed = (self.scanner.READ, "a read of the rate limit failed (HTTP 403). The answer is not printed, because "
                                     "it can name a path or a commit.")
        for out, variables, seconds, expected in ((True, {"HELD_CONTENT_TIME_LIMIT": str(limit)}, limit - 0.3, late),
                                                  (False, {}, 0.3, failed)):
            with self.subTest(time_out=out):
                address = http_server(self, SlowRefusal, seconds=seconds)
                with mock.patch.dict(os.environ, dict(variables, GITHUB_API_URL=address)):
                    api = self.scanner.GitHub(PUBLIC)
                with mock.patch.object(self.scanner, "CALL_LEAST", 0.1), \
                        mock.patch.object(self.scanner, "CALL_MOST", most):
                    with self.assertRaises(self.scanner.Stop) as stopped:
                        api.call("the rate limit", "rate_limit")
                self.assertEqual((stopped.exception.cause, stopped.exception.message), expected)

    def test_a_url_error_for_a_timeout_is_late_when_the_time_is_out_and_else_a_read_that_failed(self):
        # urllib gives a timeout of the connect or of the send as a URLError, with a TimeoutError as its reason.  Such
        # a read stops the scan with TIME when the time is out.  Else the cause is READ, as for a read that gets no
        # byte.  The message then names the timeout that the call gave to the read.
        scanner, clock = self.scanner, self.clock

        class TimesOut:
            """An opener that sends no request.  Each request times out, and when `late` is true, the clock is then
            past the end of the time of `api`."""

            def __init__(self, api, late):
                self.api, self.late, self.timeouts = api, late, []

            def open(self, request, timeout=None):
                self.timeouts.append(timeout)
                if self.late:
                    clock.now = self.api.end + 1
                raise scanner.urllib.error.URLError(TimeoutError())

        for late in (True, False):
            with self.subTest(time_out=late):
                api = self.api()
                api.opener = opener = TimesOut(api, late)
                with self.assertRaises(scanner.Stop) as stopped:
                    api.call("the rate limit", "rate_limit")
                (timeout,) = opener.timeouts
                expected = ((scanner.TIME, scanner.LATE % "the rate limit") if late else
                            (scanner.READ, scanner.STALLED % ("the rate limit", timeout)))
                self.assertEqual((stopped.exception.cause, stopped.exception.message), expected)

    def test_the_timeout_of_a_read_is_the_time_that_is_left_but_call_least_at_least_and_call_most_at_most(self):
        # A read of the socket waits for the time of the scan that is left when its request starts.  But it waits
        # CALL_MOST seconds at most and CALL_LEAST seconds at least.  The opener records the timeout that it gets, and
        # then it does not connect.  So each call stops the scan with READ.
        scanner, clock = self.scanner, self.clock
        self.assertEqual((scanner.CALL_LEAST, scanner.CALL_MOST), (5, 60))

        class Refuses:
            """An opener that sends no request.  It records the timeout of each request, and then it cannot connect."""

            def __init__(self):
                self.timeouts = []

            def open(self, request, timeout=None):
                self.timeouts.append(timeout)
                raise scanner.urllib.error.URLError(ConnectionRefusedError())

        api = self.api()
        api.opener = opener = Refuses()
        # The three calls start when 50 minutes, 20 seconds and 2 seconds of the scan are left.  They are far apart, so
        # no call waits for the gap.
        starts = [clock.now, api.end - 20, api.end - 2]
        for start in starts:
            clock.now = start
            with self.assertRaises(scanner.Stop) as stopped:
                api.call("the rate limit", "rate_limit")
            self.assertEqual(stopped.exception.cause, scanner.READ)
        self.assertEqual(opener.timeouts, [scanner.CALL_MOST, api.end - starts[1], scanner.CALL_LEAST])

    def test_a_read_that_gets_no_byte_leaves_the_other_pull_requests_of_the_head_to_scan(self):
        # Pull requests 7 and 8 have one head, which adds a sample.  The read of pull request 7 gets no byte, early in
        # the scan.  That read failed, but the time of the scan is not out.  So the scan reads pull request 8, and the
        # verdict on the head is its `failure`.
        head = self.origin.commit("a change", {"docs/b.txt": sample("github-token") + "\n"})
        self.serve({"number": 7, "head": head}, {"number": 8, "head": head},
                   hang=[{"endpoint": "/pulls/7$", "seconds": 60}])
        verdict, out = os.path.join(self.root, "verdict.json"), io.StringIO()
        # CALL_MOST is small, and far over the time of one read of the stand-in
        with mock.patch.object(self.scanner, "CALL_LEAST", 0.1), mock.patch.object(self.scanner, "CALL_MOST", 5), \
                mock.patch.dict(os.environ, {"HELD_CONTENT_REQUEST_GAP": "0"}), contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(out):
            status = self.scanner.scan_pull_requests(PUBLIC, head, [7, 8], verdict, True, False)
        self.assertEqual(status, 0, out.getvalue())
        with open(verdict) as f:
            self.assertEqual(json.load(f), {"head": head, "state": "failure", "demonstration": False, "pull_requests": [
                {"number": 7, "state": "error", "fault": self.scanner.READ},
                {"number": 8, "state": "failure", "places": [["path 1 line 1", "detector github-token (secret)"]]}]},
                out.getvalue())
        self.assertIn("pull request 7 could not be judged: a read of pull request 7 got no byte for 5 seconds",
                      out.getvalue())
        self.assertEqual([c.get("hung") for c in gh_calls(self.gh) if "/pulls/" in c["endpoint"]], [60, None])

    def test_an_answer_with_fewer_bytes_than_its_length_stops_the_scan(self):
        parts = [b"", b"abc"]

        class Short:
            headers = {"Content-Length": "5"}

            def read1(self, most):
                return parts.pop()

        with self.assertRaises(self.scanner.Stop) as stopped:
            self.api().body("the rate limit", Short())
        self.assertEqual(stopped.exception.cause, self.scanner.READ)

    def test_no_gh_token_stops_the_scan_before_its_first_request(self):
        self.serve()
        with mock.patch.dict(os.environ):
            del os.environ["GH_TOKEN"]
            api = self.api()
        with self.assertRaises(self.scanner.Stop) as stopped:
            api.call("the rate limit", "rate_limit")
        self.assertEqual(stopped.exception.cause, self.scanner.READ)
        self.assertEqual(gh_calls(self.gh), [])

    def test_the_floor_is_a_fifth_of_the_limit_and_3000_at_most(self):
        for limit, remaining, cost, stops in ((15000, 3000, 0, False), (15000, 2999, 0, True),
                                              (15000, 3002, 2, False), (15000, 3002, 3, True),
                                              (5000, 1000, 0, False), (5000, 999, 0, True)):
            with self.subTest(limit=limit, remaining=remaining, cost=cost):
                self.serve(rate={"limit": limit, "remaining": remaining})
                if not stops:
                    self.api().floor(cost)
                    continue
                with self.assertRaises(self.scanner.Stop) as stopped:
                    self.api().floor(cost)
                self.assertEqual(stopped.exception.cause, self.scanner.FLOOR)

    def test_the_count_is_read_before_the_first_read_and_after_every_100(self):
        api, asked = self.api(), []

        def call(what, endpoint, raw=False):
            asked.append(endpoint)
            return b'{"resources": {"core": {"limit": 15000, "remaining": 15000}}}'

        api.call = call
        for n in range(201):
            api.read("a file", "read-%d" % n)
        self.assertEqual([at for at, endpoint in enumerate(asked) if endpoint == "rate_limit"], [0, 101, 202])
        self.assertEqual(len(asked), 204)

    def test_the_commits_come_out_in_git_s_order_on_histories_with_merges(self):
        rng, src = random.Random(553), self.origin.src
        tree = git(src, "rev-parse", self.origin.base + "^{tree}")
        install_gh(self.gh, {"git": src})
        api, checked = self.api(), 0
        for history, times in enumerate(("equal", "few", "any")):
            made = [self.origin.base]
            for n in range(1, 21):
                when = 1700000000 + {"equal": 0, "few": rng.randrange(3), "any": rng.randrange(40)}[times]
                parents = rng.sample(made, min(len(made), rng.choice((1, 1, 1, 2, 2, 3))))
                stamp = "%d +0000" % when
                with mock.patch.dict(os.environ, {"GIT_AUTHOR_DATE": stamp, "GIT_COMMITTER_DATE": stamp}):
                    made.append(git(src, "commit-tree", tree, "-m", "commit %d of history %d" % (n, history),
                                    *[word for parent in parents for word in ("-p", parent)]))
            for _ in range(4):
                head, base = rng.choice(made[1:]), rng.choice(made)
                with self.subTest(committer_times=times, head=made.index(head), base=made.index(base)):
                    merge_base = git(src, "merge-base", base, head)
                    log = git(src, "log", "--reverse", "--format=%s", "%s..%s" % (merge_base, head))
                    _old, _new, messages = self.scanner.commits_of(api, base, head)
                    self.assertEqual([message.decode() for message in messages], log.split("\n") if log else [])
                    checked += len(messages)
        self.assertGreater(checked, 30)     # the histories gave the walk something to order

    def test_a_blob_stays_in_memory_only_until_the_last_path_that_reads_it(self):
        # The API mode reads each blob once.  It keeps a blob only while a later path reads the same id, so it holds
        # about the blobs of one path and not every blob of the change.  Paths 2 and 5 hold one text.
        base, shared = self.origin.base, "the same text at two paths\n"
        head = self.origin.commit("five changed paths", {
            "README.md": "A changed first line.\n", "docs/1.txt": shared, "docs/2.txt": "two\n",
            "docs/3.txt": "three\n", "docs/4.txt": shared})
        self.serve({"number": 7, "head": head})
        api, reads, freed = self.api(), [], []
        plain = api.read

        class Blob(bytes):
            """The bytes of a blob, which note when they leave memory."""

            def __del__(self):
                freed.append(self.oid)

        def read(what, endpoint, raw=False):
            answer = plain(what, endpoint, raw)
            if not raw:
                return answer
            # each blob read, with the blobs that are in memory when it is read
            reads.append((endpoint.rsplit("/", 1)[1], [oid for oid, _ in reads if oid not in freed]))
            answer = Blob(answer)
            answer.oid = reads[-1][0]
            return answer

        api.read = read
        records, _commits, paths = self.scanner.pull_request_records(api, "main", head)
        collections.deque(records, maxlen=0)        # the scan reads the blobs as it reads the records, and keeps none
        old, new, one, two, three = (git(self.origin.src, "rev-parse", at) for at in (
            base + ":README.md", head + ":README.md", head + ":docs/1.txt", head + ":docs/2.txt", head + ":docs/3.txt"))
        self.assertEqual(paths, 5)
        self.assertEqual(reads, [(old, []), (new, []), (one, []), (two, [one]), (three, [one])])
        self.assertEqual(sorted(freed), sorted([old, new, one, two, three]))    # none is in memory after the scan

    def test_the_search_of_the_paths_of_one_blob_stops_the_scan_when_the_time_is_out(self):
        # Twelve paths hold one text, so the scan reads its blob once and keeps it for the later paths: no request comes
        # between their records.  Each search of a detector takes a millisecond of the clock of the scan, as a search
        # takes time, and the 10 seconds of the scan are out long before the last path.  The scan of pull request 7
        # then stops with TIME before its next record, and pull request 8, on the same head, gets TIME too.
        scanner, clock, checked, counts = self.scanner, self.clock, self.scanner.checked_detectors, []
        text = "".join("line %d of the text that twelve paths hold\n" % n for n in range(100))
        head = self.origin.commit("twelve paths of one text", {"docs/%02d.txt" % n: text for n in range(12)})
        self.serve({"number": 7, "head": head}, {"number": 8, "head": head})

        class Timed:
            """The pattern of a detector, each of whose searches takes a millisecond of the clock of the scan."""

            def __init__(self, rx):
                self.rx = rx

            def search(self, line):
                clock.now += 0.001
                return self.rx.search(line)

        def checked_detectors(public_only):
            detectors = checked(public_only)        # their self-test, which reads no clock
            for detector in detectors:
                detector.rx = Timed(detector.rx)
            counts.append(len(detectors))
            return detectors

        with mock.patch.dict(os.environ, {"HELD_CONTENT_TIME_LIMIT": "10"}):
            api = self.api()
        verdict, out = os.path.join(self.root, "verdict.json"), io.StringIO()
        with mock.patch.object(scanner, "GitHub", lambda repo: api), \
                mock.patch.object(scanner, "checked_detectors", checked_detectors), contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(out):
            status = scanner.scan_pull_requests(PUBLIC, head, [7, 8], verdict, True, False)
        self.assertEqual(status, 0, out.getvalue())
        with open(verdict) as f:
            self.assertEqual(json.load(f), {"head": head, "state": "error", "demonstration": False, "pull_requests": [
                {"number": 7, "state": "error", "fault": scanner.TIME},
                {"number": 8, "state": "error", "fault": scanner.TIME}]}, out.getvalue())
        self.assertIn("pull request 7 could not be judged: the scan ran past its time before it searched every "
                      "record", out.getvalue())
        # one read of the blob, and the search of one record at most after the end of the time
        blob = git(self.origin.src, "rev-parse", head + ":docs/00.txt")
        self.assertEqual([c["endpoint"] for c in gh_calls(self.gh) if "/git/blobs/" in c["endpoint"]],
                         ["repos/%s/git/blobs/%s" % (PUBLIC, blob)])
        (count,) = counts
        self.assertLess(clock.now - api.end, count * 0.001)

    def test_records_of_reads_the_blobs_of_blob_reads_in_their_order(self):
        # fetch_blobs fetches the ids of blob_reads, and the API mode reads each of them once and keeps it until its
        # last read.  So records_of, as its records are read, reads those ids, in that order, and no other.  A None
        # holds the place of a path of another leg of --commits --leg, and nothing of it is read.
        changes = [(b"added", None, b"blob-1"), None, (b"changed", b"blob-2", b"blob-3"), (b"deleted", b"blob-4", None),
                   (b"a submodule, or a change of mode alone", None, None), (b"changed too", b"blob-3", b"blob-5")]
        reads = []

        def read(oid, place):
            if oid is None:
                return b""
            reads.append(oid)
            return b"a line of %s\n" % oid

        collections.deque(self.scanner.records_of([b"a message"], changes, read), maxlen=0)
        self.assertEqual(reads, self.scanner.blob_reads(changes))
        self.assertEqual(reads, [b"blob-1", b"blob-2", b"blob-3", b"blob-3", b"blob-5"])

    def test_a_folder_listing_that_names_one_entry_twice_stops_the_scan(self):
        # A git tree holds each name once, so such a listing is a broken answer.  It would leave one of the two entries
        # unread.
        entry = {"path": "twice.txt", "mode": "100644", "type": "blob", "sha": "1" * 40, "size": 6}
        api = self.api()
        api.json = lambda what, endpoint: {"truncated": False, "tree": [entry, dict(entry, sha="2" * 40)]}
        with self.assertRaises(self.scanner.Stop) as stopped:
            self.scanner.tree_changes(api, "a" * 40, "b" * 40)
        self.assertEqual(stopped.exception.cause, self.scanner.READ)

    def test_a_planted_sample_that_its_detector_does_not_find_is_an_error(self):
        head = self.origin.commit("a clean change", {"docs/b.txt": "clean\n"})
        self.serve({"number": 7, "head": head})
        drawn, verdict, out = self.scanner.fresh_canaries, os.path.join(self.root, "verdict.json"), io.StringIO()
        draws = []

        def canaries(detectors):
            # The first draw is the self-test's.  The second is the demonstration's: its first sample becomes text that
            # its detector does not find.
            draws.append(drawn(detectors))
            return draws[-1] if len(draws) == 1 else [(draws[-1][0][0], b"nothing held")] + draws[-1][1:]

        with mock.patch.object(self.scanner, "fresh_canaries", canaries), contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(out), mock.patch.dict(os.environ, {"HELD_CONTENT_REQUEST_GAP": "0"}):
            status = self.scanner.main(["--public-only", "--pull-request", PUBLIC, head, "7", "--demonstrate",
                                        "--verdict", verdict])
        self.assertEqual((status, len(draws)), (0, 2), out.getvalue())
        with open(verdict) as f:
            self.assertEqual(json.load(f), {"head": head, "state": "error", "demonstration": True, "pull_requests": [
                {"number": 7, "state": "error", "fault": self.scanner.PLANTED}]})

    def test_a_wrong_argument_of_the_api_mode_ends_with_exit_2_and_no_verdict(self):
        verdict, head = os.path.join(self.root, "verdict.json"), "0" * 40
        for args in ([PUBLIC, head, "7"], [PUBLIC, head, "7", "--verdict"], [PUBLIC, head, "--verdict", verdict],
                     [PUBLIC, "main", "7", "--verdict", verdict], [PUBLIC, head, "seven", "--verdict", verdict],
                     ["no-owner", head, "7", "--verdict", verdict]):
            with self.subTest(args=args[:-1]):
                r = subprocess.run([sys.executable, SCANNER, "--public-only", "--pull-request", *args],
                                   env=child_environment(NO_HOME), capture_output=True, text=True)
                self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
                self.assertFalse(os.path.exists(verdict))


@unittest.skipIf(HELD_ABSENT, HELD_ABSENT)
class ScannerArguments(Private):
    """The arguments of the scanner's API mode and the verdict file that it writes, in this process against the
    stand-in GitHub API: --demonstrate, the label that makes no demonstration, the shape of the verdict, and FAULTS.
    The scanner is the copy in the scratch origin, whose pin names PRIVATE_TABLE, and HELD_CONTENT_RULES holds that
    table.  So a scan reads both tables, as the scan of the private workflow does."""

    def setUp(self):
        super().setUp()
        self.repository()
        self.path = os.path.join(self.origin.src, ".github", "held", "held_content_scan.py")
        # No bytecode beside the scratch origin's copy: commit() adds each new file of src, and a .pyc there would be a
        # path of the change, which shifts the number K of each `path K` of the scan.
        with mock.patch.object(sys, "dont_write_bytecode", True):
            self.scanner = load_scanner(self.path)
        environment = mock.patch.dict(os.environ, {"GITHUB_API_URL": api_server(self, self.gh, TOKEN),
                                                   "GH_TOKEN": TOKEN, "HELD_CONTENT_RULES": PRIVATE_TABLE,
                                                   "HELD_CONTENT_REQUEST_GAP": "0"})
        environment.start()
        self.addCleanup(environment.stop)
        os.environ.pop("HELD_CONTENT_TIME_LIMIT", None)     # the scanner's own clock, as in a workflow
        self.verdict = os.path.join(self.root, "verdict.json")

    def scan(self, *args):
        """Run the scanner's main in this process with args, which give self.verdict after --verdict; (its exit, the
        verdict that it wrote, what it printed).  self.draws then holds each draw of fresh canaries, in order."""
        if os.path.exists(self.verdict):
            os.remove(self.verdict)
        drawn, out, self.draws = self.scanner.fresh_canaries, io.StringIO(), []

        def canaries(detectors):
            self.draws.append(drawn(detectors))
            return self.draws[-1]

        with mock.patch.object(self.scanner, "fresh_canaries", canaries), contextlib.redirect_stdout(out), \
                contextlib.redirect_stderr(out):
            status = self.scanner.main(list(args))
        with open(self.verdict) as f:
            return status, json.load(f), out.getvalue()

    def every(self):
        """How a hit names each detector of a scan, in the order of the scan: the rows of detectors.tsv, and then the
        rows of PRIVATE_TABLE."""
        with open(DETECTORS, encoding="utf-8") as f:
            public = self.scanner.parse_table(f.read(), "detectors.tsv")
        return ["detector %s (%s)" % (d.name, d.category) for d in public] + [row(k) for k in range(len(ROWS))]

    def test_demonstrate_plants_a_sample_of_every_pattern_and_never_passes(self):
        # Pull requests 7, 8 and 9 have one clean head, and the read of pull request 9 fails.  With --demonstrate, 7 and
        # 8 each get a fresh sample of every pattern after their reads, and so `failure`.  9 gets no sample.
        head = self.origin.commit("a clean change", {"docs/b.txt": "clean\n"})
        self.serve(*({"number": n, "head": head} for n in (7, 8, 9)),
                   refuse=[{"endpoint": "/pulls/9$", "status": 502, "message": "Server Error"}])
        status, verdict, out = self.scan("--pull-request", PUBLIC, head, "7", "8", "9", "--demonstrate",
                                         "--verdict", self.verdict)
        self.assertEqual((status, verdict["head"], verdict["state"], verdict["demonstration"]),
                         (0, head, "failure", True), out)
        # sample K is of the K-th pattern, and each place is a planted sample
        planted = [["planted sample %d" % k, name] for k, name in enumerate(self.every(), 1)]
        seven, eight, nine = verdict["pull_requests"]
        for number, entry in ((7, seven), (8, eight)):
            with self.subTest(pull_request=number):
                self.assertEqual((entry["number"], entry["state"]), (number, "failure"))
                self.assertEqual([place for place in planted if place not in entry["places"]], [], out)
                self.assertEqual({place.rsplit(" ", 1)[0] for place, _row in entry["places"]}, {"planted sample"})
        self.assertEqual(nine, {"number": 9, "state": "error", "fault": self.scanner.READ}, out)
        # the draw of the self-test, and then one fresh draw for each pull request whose reads succeeded
        self.assertEqual(len(self.draws), 3, out)
        self.assertNotEqual(*([text for _detector, text in draw] for draw in self.draws[1:]))
        # no sample is in the log
        self.assertEqual([k for draw in self.draws for k, (_detector, text) in enumerate(draw, 1)
                          if text.decode("latin-1") in out], [])

    def test_demonstrate_is_for_the_api_mode_alone(self):
        head = self.origin.commit("a clean change", {"docs/b.txt": "clean\n"})
        self.serve({"number": 7, "head": head})
        # With --pull-request, the flag can stand before the mode, among its arguments and after them.
        args = ["--pull-request", PUBLIC, head, "7", "--verdict", self.verdict]
        for at in (0, 4, len(args)):
            with self.subTest(at=at):
                status, verdict, out = self.scan(*args[:at], "--demonstrate", *args[at:])
                self.assertEqual((status, verdict["state"], verdict["demonstration"]), (0, "failure", True), out)
        # Each other mode passes on this scratch repository without the flag.  With the flag before the mode or after
        # its arguments, it stops with exit 2 before it reads a detector.
        env = child_environment(NO_HOME, HELD_CONTENT_RULES=PRIVATE_TABLE)

        def run(*words):
            return subprocess.run([sys.executable, self.path, *words], cwd=self.origin.src, env=env,
                                  capture_output=True, text=True)

        for mode in (["--self-test"], ["--commits", self.origin.base, head], ["--files", "README.md"]):
            with self.subTest(mode=mode[0]):
                r = run(*mode)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                for words in (["--demonstrate"] + mode, mode + ["--demonstrate"]):
                    r = run(*words)
                    self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
                    self.assertIn("only --pull-request takes --demonstrate", r.stderr)
                    self.assertNotIn("self-test:", r.stdout)

    def test_the_label_prove_it_can_fail_makes_no_demonstration(self):
        # A person must write to the public repository to add a label, so a label makes no demonstration now.  The
        # stand-in serves the label with the pull request, as GitHub does, and the scan plants nothing for it.
        head = self.origin.commit("a clean change", {"docs/b.txt": "clean\n"})
        self.serve({"number": 7, "head": head, "labels": ["prove-it-can-fail"]})
        status, verdict, out = self.scan("--pull-request", PUBLIC, head, "7", "--verdict", self.verdict)
        self.assertEqual(len(self.draws), 1, out)      # the draw of the self-test alone
        self.assertEqual((status, verdict), (0, {"head": head, "state": "success", "demonstration": False,
                                                 "pull_requests": [{"number": 7, "state": "success"}]}), out)
        self.assertNotIn("planted", out)

    def test_the_verdict_file_has_its_shape(self):
        scanner, m, token = self.scanner, (mark(0), mark(1)), sample("github-token")
        # One head of two commits.  Into main, it adds a sample of row 0 on two lines of the message of its first
        # commit, samples of rows 0 and 1 on one line of a file, and a sample of github-token on the next line.  Into
        # stable, which holds its first commit, it adds nothing held.
        held = self.origin.commit("a change\n\nIt quotes %s.\nIt quotes %s again.\n" % (m[0], m[0]),
                                  {"docs/b.txt": "%s %s\n%s\n" % (m[0], m[1], token)})
        head = self.origin.commit("a clean change", {"docs/c.txt": "clean\n"})
        self.origin.ref("refs/heads/stable", held)
        # Each (place, row) once, in the order of the hits.  One place has two rows.
        github_token = "detector github-token (secret)"
        places = [["commit 1", row(0)], ["path 1 line 1", row(0)], ["path 1 line 1", row(1)],
                  ["path 1 line 2", github_token]]
        self.assertEqual({tuple(place) for place in places},
                         self.expected(head, self.origin.base, dict(enumerate(m))) | {("path 1 line 2", github_token)})
        pulls = {7: {"number": 7, "head": head}, 8: {"number": 8, "head": head},
                 9: {"number": 9, "head": head, "base": "stable"}, 10: {"number": 10, "head": head}}
        failure, success, moved = ({"number": 7, "state": "failure", "places": places},
                                   {"number": 9, "state": "success"}, {"number": 10, "state": "moved"})

        def error(number, fault):
            return {"number": number, "state": "error", "fault": fault}

        def refused(status, message):
            return [{"endpoint": "/pulls/8$", "status": status, "message": message}]

        # (the state of the head, the numbers in the order of the arguments, the refusal of the read of pull request 8,
        # the entries of the verdict, the pull requests that the scan reads)
        cases = (("failure", [7, 8, 9, 10], refused(502, "Server Error"),
                  [failure, error(8, scanner.READ), success, moved], [7, 8, 9, 10]),
                 # after the request floor, each pull request that is left gets its error, and none of them is read
                 ("error", [9, 8, 7, 10], refused(403, "API rate limit exceeded for installation."),
                  [success, error(8, scanner.FLOOR), error(7, scanner.FLOOR), error(10, scanner.FLOOR)], [9, 8]),
                 ("success", [9, 10], [], [success, moved], [9, 10]),
                 ("moved", [10], [], [moved], [10]))
        for state, numbers, refuse, entries, read in cases:
            with self.subTest(state=state):
                # the head of pull request 10 is no longer `head` when the scan reads it
                self.serve(*(pulls[n] for n in numbers), refuse=refuse, moved={"10": {"after": 0, "head": held}})
                seen = len(gh_calls(self.gh))
                status, verdict, out = self.scan("--pull-request", PUBLIC, head, *map(str, numbers),
                                                 "--verdict", self.verdict)
                self.assertEqual((status, verdict), (0, {"head": head, "state": state, "demonstration": False,
                                                         "pull_requests": entries}), out)
                self.assertEqual([int(c["endpoint"].rsplit("/", 1)[1]) for c in gh_calls(self.gh)[seen:]
                                  if "/pulls/" in c["endpoint"]], read, out)
                # The log line of the verdict names the head, its state, and the state and the count of places of each
                # pull request.  It names no place.
                line = "HELD CONTENT: the verdict on head %s is %s." % (head, state) + "".join(
                    " Pull request %d: %s, %d place(s)." % (e["number"], e["state"], len(e.get("places", [])))
                    for e in entries)
                self.assertIn(line, out.split("\n"))
        # Without the variable, the self-test stops the scan before its first read, and each number gets that fault.
        with mock.patch.dict(os.environ):
            del os.environ["HELD_CONTENT_RULES"]
            seen = len(gh_calls(self.gh))
            status, verdict, out = self.scan("--pull-request", PUBLIC, head, "7", "8", "--verdict", self.verdict)
        missing = [error(7, scanner.VARIABLE), error(8, scanner.VARIABLE)]
        self.assertEqual((status, verdict), (0, {"head": head, "state": "error", "demonstration": False,
                                                 "pull_requests": missing}), out)
        self.assertEqual(gh_calls(self.gh)[seen:], [])

    def test_faults_lists_each_fixed_cause(self):
        scanner = self.scanner
        self.assertEqual(scanner.FAULTS, (scanner.VARIABLE, scanner.SELF_TEST, scanner.LISTING, scanner.FLOOR,
                                          scanner.TOO_LARGE, scanner.INCOMPLETE, scanner.READ, scanner.TIME,
                                          scanner.PLANTED))
        self.assertEqual(len(set(scanner.FAULTS)), 9)
        self.assertEqual(scanner.TOO_LARGE, "a file is over 100 MB")
        for fault in scanner.FAULTS:
            with self.subTest(fault=fault):
                # a fixed text: no count, no time and no run in it but the one limit that TOO_LARGE names
                self.assertIsInstance(fault, str)
                self.assertNotRegex(fault.replace("100 MB", ""), r"\d")
        # Each cause that the scanner gives a stop, and each that it gives a stop with no cause, is a fault of FAULTS.
        # So a new cause fails this test until FAULTS names it.
        with open(self.path, encoding="utf-8") as f:
            source = f.read()
        named = (set(re.findall(r"\bcause=([A-Z_]+)\b", source))
                 | set(re.findall(r"\bstop\.cause or ([A-Z_]+)\b", source)))
        self.assertEqual({getattr(scanner, name) for name in named}, set(scanner.FAULTS))


@unittest.skipIf(HELD_CONTENT_ABSENT, HELD_CONTENT_ABSENT)
class ReleasedTexts(unittest.TestCase):
    """What the texts of the public checks that a release carries say."""

    def test_the_verdict_section_of_the_docstring_gives_each_place_with_its_row_and_no_limit(self):
        # The verdict went to a commit status, whose text GitHub cuts at 140 characters.  It goes to no status now, and
        # it gives each place with its row, whole.  The section runs from its heading to the next heading.
        doc = load_scanner().__doc__
        start = doc.index("\nTHE VERDICT ") + 1
        heading = re.compile(r"^(?:[A-Z]+ )+[A-Z]{2,}\b", re.M).search(doc, start + len("THE VERDICT"))
        section = doc[start:heading.start() if heading else len(doc)]
        for named in ("`places`", "[place, row]", "several rows", "private row N", "detector NAME (CATEGORY)",
                      "no limit"):
            self.assertIn(named, section)
        for refused in ("140", "description"):
            self.assertNotIn(refused, section)

    # What a released text may not hold (R8 of Dispatch issue OSSV-925): the words of the scan with the private rows
    # before Dispatch issue OSSV-925, which ran in the public repository, the name of the private repository, and the
    # Dispatch link scheme.  A release carries this file, so it builds the last two from parts.
    REFUSED = ("gh workflow enable held-content-private", "secret right after the release",
               "new secret on theorem-labs/oss-verify-proofs", "The hourly run",
               "held-content-private.yml names this workflow", "oss-verify-proofs" + "-internal", "dispatch" + "://")
    # a paragraph that names the private table
    PRIVATE_NAMED = re.compile(r"\bprivate (?:table|rows)\b", re.I)

    @staticmethod
    def paragraphs(lines):
        """The paragraphs of lines, each with each run of whitespace made one space.  An empty line ends a paragraph."""
        out, now = [], []
        for line in list(lines) + [""]:
            if line.strip():
                now.append(line)
            elif now:
                out.append(" ".join(" ".join(now).split()))
                now = []
        return out

    @staticmethod
    def comments(lines):
        """The text after the `#` of each comment line of lines.  A line that is `#` alone gives an empty line."""
        return [line.strip()[1:] for line in lines if line.strip().startswith("#")]

    def released_texts(self):
        """(name, paragraphs) of each of the six texts of R8 of Dispatch issue OSSV-925, and of the message for a missing
        variable."""
        with open(HELD_CONTENT, encoding="utf-8") as f:
            workflow = f.read().split("\n")
        # the comment lines before `on:`, and the comment above the `name:` of the job
        job_name = workflow.index("    name: held-content")
        above = job_name
        while workflow[above - 1].strip().startswith("#"):
            above -= 1
        texts = [("held-content.yml", self.paragraphs(self.comments(workflow[:workflow.index("on:")]) + [""]
                                                      + self.comments(workflow[above:job_name])))]
        scanner = load_scanner()
        texts.append(("the docstring of held_content_scan.py", self.paragraphs(scanner.__doc__.split("\n"))))
        # The message for a variable that differs from its pin: a scratch copy of .github/held whose pin names a
        # made-up table, and another made-up table in the variable.
        held = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, held)
        for path in HELD_FILES:
            shutil.copyfile(path, os.path.join(held, os.path.basename(path)))
        with open(os.path.join(held, "private-detectors.sha256"), "w") as f:
            f.write(pin_of(MADE_UP_TABLE))
        copy = load_scanner(os.path.join(held, "held_content_scan.py"))
        with mock.patch.dict(os.environ, {"HELD_CONTENT_RULES": PRIVATE_TABLE}), \
                self.assertRaises(copy.Stop) as differs:
            copy.load_detectors()
        texts.append(("the message for a variable that differs from its pin",
                      self.paragraphs([differs.exception.message])))
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(scanner.main(["--self-test", "--public-only"]), 0)
        texts.append(("the first line of --self-test --public-only", self.paragraphs([out.getvalue().split("\n")[0]])))
        without = {name: value for name, value in os.environ.items() if name != "HELD_CONTENT_RULES"}
        with mock.patch.dict(os.environ, without, clear=True), self.assertRaises(scanner.Stop) as missing:
            scanner.load_detectors()
        texts.append(("the message for a missing variable", self.paragraphs([missing.exception.message])))
        for path in (DETECTORS, os.path.join(HELD, "private-detectors.sha256")):
            with open(path, encoding="utf-8") as f:
                texts.append((os.path.basename(path), self.paragraphs(self.comments(f.read().split("\n")))))
        return texts

    def test_each_released_text_says_the_private_rows_run_in_a_workflow_no_release_carries(self):
        # R8 of Dispatch issue OSSV-925: a paragraph of each text that names the private table says that the private
        # rows run in a workflow that no release carries and that its output is not public.
        for name, paragraphs in self.released_texts():
            with self.subTest(text=name):
                named = [p for p in paragraphs if self.PRIVATE_NAMED.search(p)]
                self.assertTrue([p for p in named if "no release carries" in p and "not public" in p], named)
                whole = " ".join(paragraphs).lower()
                for refused in self.REFUSED:
                    self.assertNotIn(refused.lower(), whole, refused)


class ContextReads(unittest.TestCase):
    """context_reads itself, on made-up workflows: what reads nothing, and what each read form gives.  The cases are the
    mutants of #5774 and of the reviews of it (Dispatch issue OSSV-591), each as the smallest workflow that holds it."""

    @staticmethod
    def step(**step):
        return {"jobs": {"j": {"runs-on": "ubuntu-24.04", "steps": [dict(step, run=step.get("run", "true"))]}}}

    def reads(self, workflow):
        return [read for _, read in context_reads(workflow)]

    def test_a_plain_word_or_a_string_reads_nothing(self):
        step = self.step
        for label, workflow in (
                ("a word in a run script", step(run="echo the job exports two env vars  # and secrets")),
                ("a step named for secrets", step(name="Redact secrets")),
                ("Python's vars() in a script", step(run="python3 -c 'print(vars())'")),
                ("a shell variable and an index in a script", step(run="echo \"$vars secrets vars['x']\"")),
                ("the words in a string", {"run-name": "${{ format('{0} vars and secrets', github.ref) }}"}),
                ("a string that ends in vars[", {"run-name": "${{ 'vars[' }}"}),
                ("a word in an if's string", step(**{"if": "github.ref == 'refs/heads/vars'"})),
                ("a read outside any ${{ }}", step(env={"A": "vars.X and secrets.Y"})),
                ("the key If, which is no condition", step(**{"If": "vars.X"})),
                ("${{ }} and vars inside a string", {"run-name": "${{ format('${{ x }} vars', 'y') }}"}),
                ("'' next to }} and secrets in a string",
                 {"run-name": "${{ format('{0}''}} secrets', github.ref) }}"})):
            with self.subTest(label):
                self.assertEqual(self.reads(workflow), [])

    def test_each_read_form_gives_its_read(self):
        step = self.step
        for label, workflow, want in (
                ("vars.NAME", {"run-name": "${{ vars.X }}"}, ["vars.x"]),
                ("in upper case", {"run-name": "${{ VARS.X }}"}, ["vars.x"]),
                ("Secrets", {"run-name": "${{ Secrets.X }}"}, ["secrets.x"]),
                ("the whole context", {"run-name": "${{ toJSON(vars) }}"}, ["vars"]),
                ("the object filter", {"run-name": "${{ vars.* }}"}, ["vars"]),
                ("a property of the whole context", {"run-name": "${{ fromJSON(toJSON(vars)).X }}"}, ["vars"]),
                ("an index", {"run-name": "${{ vars['HELD_CONTENT_RULES'] }}"}, ["vars.held_content_rules"]),
                ("an index with spaces and a quote", {"run-name": "${{ secrets [ 'it''s' ] }}"}, ["secrets.it's"]),
                ("an if with no ${{ }}", step(**{"if": "vars.X == 'a'"}), ["vars.x"]),
                ("an if in ${{ }}", step(**{"if": "${{ vars.X }}"}), ["vars.x"]),
                ("a key", step(env={"${{ vars.X }}": "v"}), ["vars.x"]),
                ("a }} in a string first", {"run-name": "${{ format('}}', vars.X) }}"}, ["vars.x"]),
                ("a quote '' and a }} in a string first", {"run-name": "${{ format('it''s }}', secrets.X) }}"},
                 ["secrets.x"]),
                ("a YAML escape", yamlio.load('run-name: "${{ \\x76ars.X }}"\n'), ["vars.x"]),
                ("a string that ends in vars[ before a read",
                 {"run-name": "${{ 'vars[' && vars.HELD_CONTENT_RULES || ']' }}"}, ["vars.held_content_rules"]),
                ("a string that ends in secrets[ before a read",
                 {"run-name": "${{ 'secrets[' && secrets.DEPLOY_KEY || ']' }}"}, ["secrets.deploy_key"]),
                ("a whole read between strings", {"run-name": "${{ format('{0}{1}vars[', toJSON(vars), ']') }}"},
                 ["vars"]),
                ("an if of one string literal, which is the condition",
                 step(**{"if": "${{ 'vars.HELD_CONTENT_RULES != ''''' }}"}), ["vars.held_content_rules"]),
                ("a job's secrets: inherit",
                 {"jobs": {"j": {"uses": "./.github/workflows/x.yml", "secrets": "inherit"}}}, ["secrets"]),
                ("a text the grammar does not know", {"run-name": "${{ vars.X @ 1 }}"}, ["vars.x", "unparsed: @ 1"]),
                ("a quote left open to the end, which GitHub refuses", {"run-name": "${{ format('abc, vars.X }}"},
                 ["unparsed: 'abc, vars.X }}"]),
                ("'' next to }}", {"run-name": "${{ format('{0}''}}', vars.HELD_CONTENT_RULES) }}"},
                 ["vars.held_content_rules"]),
                ("a string of quotes and }}", {"run-name": "${{ format('''}}''', vars.HELD_CONTENT_RULES) }}"},
                 ["vars.held_content_rules"]),
                ("${{ inside a string", {"run-name": "${{ format('${{', vars.X) }}"}, ["vars.x"]),
                ("two on one line", {"run-name": "${{ format('}}', github.ref) }} ${{ vars.HELD_CONTENT_RULES }}"},
                 ["vars.held_content_rules"]),
                ("two with no space", {"run-name": "${{ 'a' }}${{ toJSON(vars) }}"}, ["vars"]),
                ("quotes outside the ${{ }}", {"run-name": "'${{ vars.X }}'"}, ["vars.x"]),
                ("an if with a }} in a string", step(**{"if": "format('}}', vars.HELD_CONTENT_RULES) != ''"}),
                 ["vars.held_content_rules"])):
            with self.subTest(label):
                self.assertEqual(self.reads(workflow), want)

    def test_a_read_has_the_path_of_its_value_its_key_or_its_if(self):
        workflow = self.step(env={"${{ vars.A }}": "${{ vars.B }}"}, **{"if": "vars.C"})
        self.assertEqual(sorted(context_reads(workflow)), [("jobs.j.steps[0].env.${{ vars.A }}", "vars.a"),
                                                           ("jobs.j.steps[0].env.${{ vars.A }}", "vars.b"),
                                                           ("jobs.j.steps[0].if", "vars.c")])


@unittest.skipIf(PUBLIC_WORKFLOWS_ABSENT, PUBLIC_WORKFLOWS_ABSENT)
class PublicWorkflowInvariants(unittest.TestCase):
    """What must stay true of the three workflows of the public checks that a release carries, read as YAML
    (OSSV-553): a job that starts on pull_request may only read, no workflow but the private one names the variable, and
    no workflow sets the variables of the scanner's clock.  These tests run when the private workflow is absent, as in a
    release."""

    def test_a_job_that_starts_on_pull_request_has_read_permissions_alone_and_no_secret(self):
        for path in (HELD_CONTENT, FREEZE_WORKFLOW, PINS_WORKFLOW):
            with self.subTest(workflow=os.path.basename(path)):
                workflow = yamlio.load_file(path)
                self.assertIn("pull_request", workflow["on"])
                self.assertNotIn("pull_request_target", workflow["on"])
                self.assertEqual(workflow["permissions"], {})
                for job in workflow["jobs"].values():
                    # each job names its permissions, and each is read; a job with none, such as held-content's
                    # check, names {}
                    self.assertIsInstance(job["permissions"], dict)
                    self.assertLessEqual(set(job["permissions"].values()), {"read"})
                with open(path, encoding="utf-8") as f:
                    self.assertNotIn("id-token", f.read())
                # no read of the vars or the secrets context, by context_reads
                self.assertEqual(list(context_reads(workflow)), [])

    def test_no_workflow_but_the_private_one_names_the_variable_or_reads_the_whole_vars_context(self):
        """No workflow of .github/workflows but the private one reads HELD_CONTENT_RULES from the vars or the secrets
        context, or reads the whole vars context, which holds the variable, by context_reads; nor holds an expression
        that the grammar does not know.  The one exception is the `if:` of gh-aw's step 'Log runtime features' in
        review.lock.yml, exactly as below: that condition gives the step one boolean, whether the context's text holds
        the name GH_AW_RUNTIME_FEATURES, and puts no value of the context into the step."""
        runtime = "${{ contains(toJSON(vars), '\"GH_AW_RUNTIME_FEATURES\":') }}"
        for name in sorted(os.listdir(WORKFLOWS)):
            path = os.path.join(WORKFLOWS, name)
            if path == PRIVATE or not name.endswith((".yml", ".yaml")):
                continue
            workflow = yamlio.load_file(path)
            allowed = set()
            if name == "review.lock.yml":
                steps = [("jobs.%s.steps[%d].if" % (job, at), step.get("if")) for job, body in workflow["jobs"].items()
                         for at, step in enumerate(body.get("steps") or [])
                         if step.get("name") == "Log runtime features"]
                self.assertEqual([condition for _, condition in steps], [runtime])
                allowed = {where for where, _ in steps}
            refused = [(where, read) for where, read in context_reads(workflow) if where not in allowed
                       and (read in ("vars", "vars.held_content_rules", "secrets.held_content_rules")
                            or read.startswith("unparsed: "))]
            self.assertEqual(refused, [], name)

    def test_no_workflow_sets_the_variables_that_change_the_scanner_s_clock(self):
        # the variables with which the tests change the scanner's spacing and its clock
        for name in sorted(os.listdir(WORKFLOWS)):
            with open(os.path.join(WORKFLOWS, name), encoding="utf-8") as f:
                text = inline_scripts(f.read())
            for variable in ("HELD_CONTENT_REQUEST_GAP", "HELD_CONTENT_TIME_LIMIT"):
                self.assertNotIn(variable, text, name)


if __name__ == "__main__":
    unittest.main()
