"""The commit that public CI judges a change against, and whether that commit's migration pin may be read.

A release's pull request P holds one or two commits below its release commit: the migration pin and, where they changed,
the tools.  Its merge is judged against the commit directly below P, whose tools and pin are the release's own; any
other merge is judged against main before it, and reads no pin.  The pin defers the proof checks, so four points must
hold for a release: (1) its pull request is the publisher App's, from a branch release/v* of this repository into main;
(2) that App alone moved the branch, last to P; (3) a rule limits who creates, updates and deletes the branch; and (4)
the commits below P start at main before the merge.  A change that is no release (point 1) prints its own base and
pin=false.  A release that fails another point, or for which GitHub gives no answer, prints an error for each such point
and exits 1, so that no run of a release goes on with another base in silence.

pr.yml, public-ci.yml and release-check.yml run it (RELEASE_BASE in each), from main before the change where that commit
holds it, so that a pull request cannot change the rule that judges it.  Standard library only: it runs before any install."""

import argparse
import http.client
import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "theorem-labs/oss-verify-proofs"
# the account id of theorem-publisher[bot]: an id is never given to another account, as a login can be
PUBLISHER = 352244880
# the seconds between the 6 tries of one question, the seconds that all of them may take together, and those of one
# call: GitHub's lists of a commit's pull requests and of a branch's moves can lag behind the event that started the run
PAUSES = (5, 10, 15, 30, 60)
WINDOW = 180
CALL = 10
# a git fetch can take longer than an answer of GitHub's API, so its tries are fewer: their pauses, and the seconds of
# one, of which the last GRACE are between the SIGTERM that asks git to end and the SIGKILL that ends it
FETCH_PAUSES = PAUSES[:-1]
FETCH = 22
GRACE = 2


class Failed(Exception):
    """An answer that fails the point it was asked for."""


class NoAnswer(Exception):
    """A read that gave no answer, which a later try can give."""


def ask(question, read, pauses=PAUSES):
    """What READ(deadline) answers, tried again after each NoAnswer (pauses, WINDOW); Failed, which names QUESTION, when
    no try answers."""
    deadline = time.monotonic() + WINDOW
    for pause in (*pauses, None):
        try:
            return read(deadline)
        except NoAnswer as e:
            why = e
        if pause is None or time.monotonic() + pause >= deadline:
            break
        time.sleep(pause)
    raise Failed("GitHub gave no answer to %s: %s" % (question, why))


class GitHub:
    def __init__(self, repo):
        self.repo = repo
        self.api = os.environ["GITHUB_API_URL"]
        self.token = os.environ["GH_TOKEN"]

    def call(self, url, deadline):
        """(the JSON of the answer, the URL of the next page or None).  A 404, or a 403 that names no rate limit, is an
        answer, so it fails the point; each other error is none."""
        request = urllib.request.Request(url, headers={
            "Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
            "X-GitHub-Api-Version": "2022-11-28"})
        try:
            try:
                answer = urllib.request.urlopen(request, timeout=max(1, min(CALL, deadline - time.monotonic())))
            except urllib.error.HTTPError as e:
                answer = e
            with answer:
                status, headers, body = answer.getcode(), answer.headers, answer.read()
        except (OSError, http.client.HTTPException) as e:
            raise NoAnswer(e) from e
        limited = ("Retry-After" in headers or headers.get("X-RateLimit-Remaining") == "0"
                   or b"rate limit" in body.lower())
        if status == 404 or (status == 403 and not limited):
            raise Failed("GitHub answered HTTP %d to %s" % (status, url))
        if status != 200:
            raise NoAnswer("HTTP %d" % status)
        try:
            parsed = json.loads(body)
        except ValueError as e:
            raise NoAnswer("the answer is no JSON") from e
        following = re.search(r'<([^>]+)>; rel="next"', headers.get("Link", ""))
        return parsed, following and following.group(1)

    def rows(self, path, deadline):
        """Every row of the list at repos/<repo>/PATH, all its pages."""
        url, rows = "%s/repos/%s/%s" % (self.api, self.repo, path), []
        while url:
            page, url = self.call(url, deadline)
            rows += page
        return rows


def git(root, *args):
    r = subprocess.run(["git", "-C", root, *args], capture_output=True, text=True)
    if r.returncode:
        raise Failed("git %s failed: %s" % (" ".join(args), r.stderr))
    return r.stdout


def parents(root, commit):
    """COMMIT's parents, from the commit itself, which names them even where a shallow clone does not hold them."""
    header = git(root, "cat-file", "commit", commit).split("\n\n", 1)[0]
    return [line[len("parent "):] for line in header.splitlines() if line.startswith("parent ")]


def is_release(pull, p):
    """Point 1 for PULL, a pull request as GitHub's event or list gives it, and the commit P."""
    head = pull["head"]
    return (pull["base"]["ref"] == "main" and head["sha"] == p and head["ref"].startswith("release/v")
            # GitHub gives no repository for the head of a deleted fork
            and (head["repo"] or {}).get("full_name") == REPOSITORY and pull["user"]["id"] == PUBLISHER)


def release_of(api, p):
    """The release's pull request whose head is P, or None, asked by P: the branch may be gone after the merge."""
    def read(deadline):
        pulls = api.rows("commits/%s/pulls?per_page=100" % p, deadline)
        # each merge into public main has a pull request, so an empty list is one that GitHub has yet to fill
        if not pulls:
            raise NoAnswer("the list is empty")
        return pulls
    pulls = [pull for pull in ask("the pull requests of %s" % p, read) if is_release(pull, p)]
    # of a pull request that was closed and its successor for the same commit, the later one merged
    return max(pulls, key=lambda pull: pull["number"], default=None)


def branch_moves(api, branch, p):
    """Point 2."""
    def read(deadline):
        moves = [m for m in api.rows("activity?" + urllib.parse.urlencode({"ref": "refs/heads/" + branch,
                                                                           "per_page": 100}), deadline)
                 if m["activity_type"] != "branch_deletion"]
        others = sorted({str((m["actor"] or {}).get("id")) for m in moves} - {str(PUBLISHER)})
        if others:
            raise Failed("the account(s) %s moved %s, which only the publisher %d may" % (", ".join(others), branch,
                                                                                       PUBLISHER))
        # newest first
        if not moves or moves[0]["after"] != p:
            raise NoAnswer("the newest of the %d move(s) does not end at %s" % (len(moves), p))
    ask("the moves of %s (activity)" % branch, read)


def branch_rules(api, branch):
    """Point 3."""
    rules = ask("the rules of %s (rules/branches)" % branch,
                lambda deadline: api.rows("rules/branches/%s?per_page=100" % urllib.parse.quote(branch), deadline))
    missing = {"creation", "update", "deletion"} - {rule["type"] for rule in rules}
    if missing:
        raise Failed("no rule limits the %s of %s" % (", ".join(sorted(missing)), branch))


def fetch(root, p, deadline):
    """P and the three commits before it, from GitHub."""
    # `timeout` sends SIGTERM first, so that git can remove its locks and temporary files
    limit = max(1, min(FETCH, deadline - time.monotonic()) - GRACE)
    r = subprocess.run(["timeout", "-k", str(GRACE), "%.1f" % limit, "git", "-C", root, "fetch", "--quiet", "--no-tags",
                        "--depth=4", "origin", p], capture_output=True, text=True)
    if r.returncode:
        raise NoAnswer("git fetch exited %d: %s" % (r.returncode, r.stderr))


def commit_below(root, p, main, first):
    """Point 4: the commit directly below P.  MAIN is HEAD's first parent, FIRST the base the caller named."""
    if main != first:
        raise Failed("HEAD's first parent %s is not %s, the base before it" % (main, first))
    # the checkout holds HEAD alone, and the release has at most two commits between P and main
    ask("the fetch of %s" % p, lambda deadline: fetch(root, p, deadline), FETCH_PAUSES)
    below, commit = [], p
    while len(below) < 3:
        up = parents(root, commit)
        if len(up) != 1:
            raise Failed("%s, a commit of the release, has %d parents, not one" % (commit, len(up)))
        below.append(up[0])
        if up[0] == main:
            if len(below) == 1:
                raise Failed("%s is directly on %s: no commit below it holds the release's pin" % (p, main))
            return below[0]
        commit = up[0]
    raise Failed("%s and the two commits below it do not start at %s" % (p, main))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", required=True, choices=(REPOSITORY,))
    parser.add_argument("--git", required=True, metavar="DIR", help="a checkout of the merge commit")
    parser.add_argument("--first", required=True, metavar="COMMIT",
                        help="the base of a change that is no release: the merge's first parent, or main before a push")
    parser.add_argument("--event", required=True, choices=("pull_request", "push"))
    parser.add_argument("--payload", required=True, metavar="FILE", help="the event ($GITHUB_EVENT_PATH)")
    args = parser.parse_args(argv)
    failed, base, pull = [], args.first, None

    def point(n, check, *given):
        try:
            return check(*given)
        except Failed as e:
            # one line a point: a workflow command ends at its line's end
            failed.append("::error::point %d: %s" % (n, " ".join(str(e).split())))
            return None

    merged = point(1, parents, args.git, "HEAD") or []
    if len(merged) == 2:
        first_parent, p = merged
        api = GitHub(args.repo)
        if args.event == "push":
            pull = point(1, release_of, api, p)
        else:
            # an open pull request of a fork is in no list of P's pull requests; the event always holds it
            with open(args.payload, encoding="utf-8") as f:
                event = json.load(f)["pull_request"]
            pull = event if is_release(event, p) else None
    if pull:
        branch = pull["head"]["ref"]
        point(2, branch_moves, api, branch, p)
        point(3, branch_rules, api, branch)
        base = point(4, commit_below, args.git, p, first_parent, args.first)
    if failed:
        print("\n".join(failed), file=sys.stderr)
        return 1
    print("base=%s\npin=%s" % (base, "true" if pull else "false"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
