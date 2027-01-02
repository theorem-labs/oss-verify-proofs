"""The decision whether a change may merge, from the results of the other jobs of its run: exit 0 is a pass, and exit 1
prints one ::error:: line for each reason against it.

    python3 -I main_gate.py --repo OWNER/NAME --event pull_request|merge_group|push [--pull N] [--needed JOB,JOB]
                            [--head DIR --base DIR --base-ref REF]

The environment variable NEEDS holds the job's toJSON(needs).  The jobs that EVENTS names for the event must be there
and pass, with the outputs that it names.  Each other job of NEEDS must pass too, and only those that the event does
not run may be skipped, since GitHub counts a skipped check as a pass.  Two jobs may be skipped too by what the job
plan says: a pull request's job second, where its tree is not due, and the job drafts, where plan passed and gave it no
leg.  A build takes an archive from wherever its hash is found, so drafts alone shows that the release which a pin names
holds the file.  Each change of a merge group has shown that in its own run, so a group passes whatever plan and drafts
say (_IN_OWN_RUN): a lost read of either puts no change out of the queue.  --needed names the jobs that must be there
in place of EVENTS, for a workflow whose jobs give no such output.  Then no job of this run attempt (GITHUB_RUN_ID,
GITHUB_RUN_ATTEMPT), as the API gives them, may have ended but as a success or skipped.

A change is judged by the EVENTS of its base over the jobs of its own workflow file, so the two change in this order:
- A job that runs in each event joins in one merge, which adds it to both.
- A job that an event skips joins in two: first its name among the jobs that the event does not run, then the job, and
  its name among those that must pass in each other event.
- A job leaves in two: first its name moves, in each event, to the jobs that the event does not run, then the job goes
  out of the workflow file and its name out of EVENTS.
- A leg of a matrix leaves in one, where the job goes on to give the leg's output, as the fixed text `true`, until the
  next change of the workflow file.

A pull request, which --pull numbers, does not pass with the label do-not-merge, as GitHub's API gives its labels now
(GITHUB_API_URL, with the token GH_TOKEN): a run that is made again keeps the labels of its first event.

--head, a checkout of the merge commit that the run judged, and --base, one of the base that it judged by, are for a
repository with no merge queue: there the base's tools/oft/tests/stale_base.py says whether the branch --base-ref has
moved since in a path that the checks read.  A pull request with --needed must give them, so that a workflow that
forgets them does not pass over a base that moved.  Standard library only."""

import argparse
import http.client
import json
import os
import subprocess
import sys
import time
import urllib.request

# The jobs that must pass in each event, each with its outputs that count and the texts of each that pass, and the jobs
# that the event does not run.  A job with a matrix has one output for each leg, which the leg itself writes: GitHub can
# give such a job the result success although one of its legs never ran.  The legs of drafts, which plan names, give
# none.
_TREES = {"head": ("true",), "second": ("true", "not-due")}
# The text of plan's output t, the trees that are due, which names the second one.
_BOTH_DUE = '["head","second"]'
_EACH = {"container-cases": {"side": ("true",), "alone": ("true",)}, "build-files": {}}
# The gate needs neither yet. The change that makes it need one is judged by this copy, and a run may skip them.
_RATCHET = ("ratchet", "ratchet-group")
EVENTS = {
    "merge_group": ({"merge-group": {"tested": ("true",), "passed": ("true",)}, **_EACH},
                    ("build", "build-main", "second", "reads", *_RATCHET)),
    "pull_request": ({"plan": {"t": (_BOTH_DUE, '["head"]')}, "build": {"head": ("true",)},
                      "second": {"second": ("true",)}, "drafts": {}, "reads": {}, **_EACH},
                     ("merge-group", "build-main", *_RATCHET)),
    "push": ({"build-main": _TREES, "drafts": {}, "reads": {}, **_EACH},
             ("merge-group", "build", "second", "ratchet-group")),
}
# A push run whose builds build made, in place of build-main.
_PUSH_BUILT = ({"build": _TREES, "drafts": {}, "reads": {}, **_EACH},
               ("merge-group", "build-main", "second", "ratchet-group"))
# plan's output legs in a run that fetches no draft archive.
_NO_LEGS = "[]"
# The jobs that a merge group's gate does not judge.
_IN_OWN_RUN = ("plan", "drafts")
LABEL = "do-not-merge"
# The pauses before each further try to read from the API.
WAITS_S = (5, 15, 40)
STALE_BASE = "tools/oft/tests/stale_base.py"
ERROR = "::error::"


def _row(needs, event):
    """(the jobs that must pass, each with its outputs, the jobs that may be skipped) of a run of EVENT with NEEDS."""
    ran = [job for job in ("build-main", "build")
           if isinstance(needs.get(job), dict) and needs[job].get("result") not in (None, "skipped")]
    jobs, idle = _PUSH_BUILT if event == "push" and ran == ["build"] else EVENTS[event]
    plan = needs.get("plan")
    outputs = plan.get("outputs") if isinstance(plan, dict) else None
    outputs = outputs if isinstance(outputs, dict) else {}
    if outputs.get("t") != _BOTH_DUE:
        idle = (*idle, "second")
    if outputs.get("legs") == _NO_LEGS and plan.get("result") == "success":
        idle = (*idle, "drafts")
    return jobs, idle


def results(text, event, needed, page):
    """The reasons against a pass that TEXT, the value of NEEDS, holds.  A reason of a job that did not pass names PAGE,
    the address of the run, where the job's summary and log are."""
    try:
        needs = json.loads(text)
    except ValueError as e:
        return ["NEEDS holds no JSON: %s" % e]
    if not isinstance(needs, dict):
        return ["NEEDS holds no object of jobs"]
    jobs, idle = _row(needs, event) if needed is None else ({job: {} for job in needed}, ())
    reasons = ["the job %r is not in NEEDS" % job for job in jobs if job not in needs]
    unjudged = _IN_OWN_RUN if event == "merge_group" else ()
    for job, ended in needs.items():
        if job in unjudged:
            continue
        if not isinstance(ended, dict) or not isinstance(ended.get("outputs"), dict):
            reasons.append("NEEDS holds no outputs of the job %r" % job)
            continue
        result = ended.get("result")
        if result == "skipped" and job in idle:
            continue
        if result != "success":
            reasons.append("the job %r ended as %r, not as success: see %s" % (job, result, page))
            continue
        for output, passing in jobs.get(job, {}).items():
            value = ended["outputs"].get(output)
            if value not in passing:
                reasons.append("the output %s of %s is %r, not %s: see %s"
                               % (output, job, value, " or ".join(passing), page))
    return reasons


def read(address, take):
    """(what TAKE makes of the API's answer to ADDRESS, None), or (None, why no try gave it)."""
    url = "%s/%s" % (os.environ.get("GITHUB_API_URL") or "https://api.github.com", address)
    for wait in (*WAITS_S, None):
        # A new one for each try: urllib changes a Request that it opens through a proxy, and one opened again can leave
        # TLS.  Unredirected: urllib sends each other header on to the address of a redirect.
        request = urllib.request.Request(url, headers={"Accept": "application/vnd.github+json",
                                                        "X-GitHub-Api-Version": "2022-11-28"})
        request.add_unredirected_header("Authorization", "Bearer " + os.environ.get("GH_TOKEN", ""))
        try:
            with urllib.request.urlopen(request, timeout=60) as answer:
                return take(json.load(answer)), None
        except (OSError, http.client.HTTPException, ValueError, KeyError, TypeError, AttributeError) as e:
            if wait is None:
                return None, "%s: %r" % (url, e)
            print("%s: %r; read again in %d s" % (url, e, wait), flush=True)
            time.sleep(wait)


def label(repo, pull):
    """The reason that the label of the pull request PULL is against a pass, or that no try read its labels."""
    names, error = read("repos/%s/pulls/%d" % (repo, pull),
                        lambda answer: [held["name"].lower() for held in answer["labels"]])
    if error:
        return ["the labels of the pull request could not be read, so it may have %s: %s" % (LABEL, error)]
    if LABEL in names:
        return ["the pull request has the label %s: remove it, then run the failed jobs again" % LABEL]
    return []


def ends(answer):
    """(name, conclusion) of each job that ended, in the API's answer with the jobs of a run attempt."""
    jobs = [(job["name"], job["conclusion"]) for job in answer["jobs"]]
    running = [name for name, end in jobs if end is None]
    if len(jobs) != answer["total_count"]:
        raise ValueError("it holds %d of %r jobs" % (len(jobs), answer["total_count"]))
    if len(running) > 1:   # one is the job that runs this program
        raise ValueError("these jobs have no end yet: %s" % ", ".join(running))
    return [(name, end) for name, end in jobs if end is not None]


def legs(repo, page):
    """The reasons that the jobs of this run attempt, whose run has the address PAGE, hold against a pass.  GitHub can
    give a job with a matrix the result success in NEEDS although one of its legs was cancelled before it had a
    runner."""
    ended, error = read("repos/%s/actions/runs/%s/attempts/%s/jobs?per_page=100"
                        % (repo, os.environ.get("GITHUB_RUN_ID"), os.environ.get("GITHUB_RUN_ATTEMPT")), ends)
    if error:
        return ["the jobs of this run could not be read, so a leg of one may not have run: %s" % error]
    return ["the job %r of this run ended as %r, not as success: see %s" % (name, end, page) for name, end in ended
            if end not in ("success", "skipped")]


def stale(repo, head, base, base_ref):
    """The reasons of BASE's stale_base.py against the verdict on HEAD."""
    if not os.path.isfile(os.path.join(base, STALE_BASE)):
        return ["the base has no %s, which says whether it moved under this run" % os.path.join(base, STALE_BASE)]
    # In the base's tools/, since -m puts the working folder first on the path of modules: in a checkout of the change,
    # the change's own files would answer.  -E and -s keep out the caller's PYTHONPATH and the user's site folder.
    done = subprocess.run([sys.executable, "-E", "-s", "-B", "-m", "oft.tests.stale_base", "--whole-tree", "--no-rerun",
                           "--repo", repo, "--base-ref", base_ref, "--root", os.path.abspath(head)],
                          cwd=os.path.join(base, "tools"), stdout=subprocess.PIPE, text=True)
    lines = done.stdout.splitlines()
    print("\n".join(line for line in lines if not line.startswith(ERROR)), flush=True)
    if done.returncode == 0:
        return []
    return ([line[len(ERROR):] for line in lines if line.startswith(ERROR)]
            or ["the base's stale_base.py ended with %d and gave no reason" % done.returncode])


def main(argv=None):
    parser = argparse.ArgumentParser(prog="main_gate.py", description=__doc__.split("\n\n")[0])
    parser.add_argument("--repo", required=True, metavar="OWNER/NAME")
    parser.add_argument("--event", required=True, choices=EVENTS)
    parser.add_argument("--pull", type=int, metavar="N", help="the pull request's number")
    parser.add_argument("--needed", type=lambda names: names.split(","), metavar="JOB,JOB",
                        help="the jobs that must be there, in place of the event's own")
    parser.add_argument("--head", metavar="DIR", help="a checkout of the merge commit that this run judged")
    parser.add_argument("--base", metavar="DIR", help="a checkout of the base that this run judged it by")
    parser.add_argument("--base-ref", metavar="REF", help="the branch that the pull request is into")
    args = parser.parse_args(argv)
    if args.event == "pull_request" and args.pull is None:
        parser.error("--event pull_request needs --pull")
    checkouts = (args.head, args.base, args.base_ref)
    if checkouts != (None, None, None) and not all(checkouts):
        parser.error("--head, --base and --base-ref come together, and none of them is empty")
    if args.event == "pull_request" and args.needed is not None and args.base is None:
        parser.error("--event pull_request with --needed needs --head, --base and --base-ref")

    page = "%s/%s/actions/runs/%s" % (os.environ.get("GITHUB_SERVER_URL") or "https://github.com", args.repo,
                                      os.environ.get("GITHUB_RUN_ID", ""))
    reasons = results(os.environ.get("NEEDS", ""), args.event, args.needed, page)
    if args.needed is not None:
        reasons += legs(args.repo, page)
    if args.event == "pull_request":
        reasons += label(args.repo, args.pull)
    if args.base is not None:
        reasons += stale(args.repo, *checkouts)
    for reason in reasons:
        print(ERROR + reason)
    if not reasons:
        print("each job that this %s needs passed" % args.event)
    return 1 if reasons else 0


if __name__ == "__main__":
    sys.exit(main())
