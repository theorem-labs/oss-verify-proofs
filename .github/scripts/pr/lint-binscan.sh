started=$EPOCHREALTIME
set -euo pipefail
# A pull request's run and the merge queue group: a pull request's own run finds a name that would stop a release a
# queue round before its merge group does, and the merge group, which runs before every merge, still keeps the name out
# of main.  A push ends here, as it did before this step ran in pull requests: what reached main through the queue was
# read in its merge group.  First of all, so that any other run ends at once; only the clock comes before it, so that
# the 1-second path's line counts the whole step.
case "${GITHUB_EVENT_NAME:-}" in
  merge_group | pull_request) ;;
  *) echo "a pull request's run and the merge queue group read the files of the release tree"\
          "(${GITHUB_EVENT_NAME:-no event} runs no scan here)"
     exit 0 ;;
esac
bin="$GITHUB_WORKSPACE/base/dev/stream/bin"
if [ "${GITHUB_REPOSITORY:-}" = theorem-labs/oss-verify-proofs ] && [ ! -e "$bin/ossv-binscan" ]; then
  echo "the public repository: its base has no release gate scanner, and nothing publishes from here"
  exit 0
fi
# The 1-second path, in a pull request's run alone.  A cut costs about 31 s of the base's tooling (the scan of 44 files,
# under 2 s), so a change of files that the release cut's plan neither carries nor reads (a tool under dev/stream/,
# say) is judged by its paths alone and ends here.  The merge group still makes both cuts, so a path this test accepts
# in error only puts its warning off to the merge group.  Its own timeout, as the cap below starts after it:
# BINSCAN_PATHS_SECONDS replaces the 10 s, as BINSCAN_SECONDS replaces the cap.  Any end but "every path is quiet", an
# error or the timeout too, goes on to the cut.
if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
  paths=0
  timeout "${BINSCAN_PATHS_SECONDS:-10}" python - "$BASE" "$GITHUB_WORKSPACE/base/tools/oft/release_tree.py" \
    "$started" <<'EOF' || paths=$?
import ast
import os
import subprocess
import sys
import time

base, source, started = sys.argv[1:]
# The paths under an entry of INTERNAL that the step's plan of the cut reads (facts.load, facts.hold, release_tree.plan
# with whole=False, lint._cut_texts): approvals.yaml (facts.load), corpus-checks.tsv (cut_pack_data), each file under
# .github/ (github_marker_lines) and public-before-hold.tsv (disclosure.needles, which release_tree.plan calls when a
# fuzz target loses its whole proofs folder and a project is held whole).  An entry that ends in / covers each path
# below it.  NameScanCutInputsTest holds the list to what those calls open.
CUT_INPUTS = ("approvals.yaml", "dev/stream/data/corpus-checks.tsv", ".github/", "tools/publish/public-before-hold.tsv")
env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_LITERAL_PATHSPECS="1")


def git(*args):
    return subprocess.run(["git", "-C", "head", *args], stdout=subprocess.PIPE, check=True, env=env).stdout


def tops(path, entries):
    """The entries of ENTRIES that PATH is under, as release_tree._under reads `under`, each without its /."""
    return {e for e in (e.rstrip("/") for e in entries) if path == e or path.startswith(e + "/")}


# INTERNAL as the literal of its one assignment in the base's source: an import of release_tree alone costs most of a
# second.  A base whose source gives no such literal leaves the choice to the cut.
try:
    with open(source, "rb") as f:
        module = ast.parse(f.read(), source)
    internal, = (ast.literal_eval(n.value) for n in module.body
                 if isinstance(n, ast.Assign) and [getattr(t, "id", None) for t in n.targets] == ["INTERNAL"])
except (OSError, SyntaxError, ValueError):
    sys.exit(1)
if not isinstance(internal, tuple) or not all(isinstance(e, str) for e in internal):
    sys.exit(1)
raw = git("diff", "-z", "--raw", "--no-abbrev", "--no-renames", base, "HEAD").split(b"\0")
entries = set()
for meta, path in zip(raw[::2], raw[1::2]):
    old, new, _, _, status = meta[1:].split(b" ")
    f = os.fsdecode(path)
    under = tops(f, internal)
    # (a) an added, changed or deleted regular file: a link or a gitlink is not a plain file that the cut deletes;
    # (b) under an entry of INTERNAL, which the cut deletes, so that no release carries it;
    # (c) under no entry of CUT_INPUTS, which the cut reads.
    if (status not in (b"A", b"M", b"D") or not {old, new} <= {b"000000", b"100644", b"100755"} or not under
            or tops(f, CUT_INPUTS)):
        sys.exit(1)
    entries |= under
# (d) each such entry is in both trees: the cut asks whether each entry of INTERNAL exists, and the answer feeds its
# rewrite of tools/oft/lint-exceptions.yaml, so a change that makes an entry appear or go is the cut's to judge.
if entries:
    for rev in (base, "HEAD"):
        if not {os.fsencode(e) for e in entries} <= set(
                git("ls-tree", "-z", "--name-only", rev, "--", *sorted(entries)).split(b"\0")):
            sys.exit(1)
print("the 1-second path: none of the %d path(s) this change adds, changes or deletes is carried or read by the "
      "release cut's plan, so no cut is made and no file is scanned (%.3f s since the step started)"
      % (len(raw) // 2, time.time() - float(started.replace(",", "."))))
EOF
  if [ "$paths" = 0 ]; then exit 0; fi
fi
repo="$RUNNER_TEMP/binscan.git"
was="$RUNNER_TEMP/binscan-base"
rm -rf "$repo" "$repo.commit" "$repo.base" "$was"
trap 'rm -rf "$was"; git -C head worktree prune' EXIT
# The step's own cap, under the step's 15 minutes: this work may not grow quietly, so it fails itself at 180 s.
# BINSCAN_SECONDS replaces the cap wherever it is set: the tests give it a second or two, and a writer who runs this
# step by hand on a slower machine gives it more.  A run of the workflow gives it nothing.  Keep the variable.
cap=${BINSCAN_SECONDS:-180}
start=$SECONDS
# What is left of the cap, for the next thing to run under; nothing is left means nothing is passed.  `timeout 0`
# would run with no limit at all, so 0 never reaches it.
left=0
budget() {
  left=$((cap - (SECONDS - start)))
  [ "$left" -gt 0 ] || {
    echo "::error::UNKNOWN: this step's cap of $cap s is spent, so $1 did not run and no scan read this change."\
         "Nothing is passed."
    exit 3
  }
}
# A branch that cannot look says UNKNOWN and exits 3; exit 1 means a scan read a file and found a name in it.
chose=0
budget "the choice of the files to scan"
timeout "$left" env PYTHONPATH="$GITHUB_WORKSPACE/base/tools" python - "$BASE" "$repo" "$was" <<'EOF' || chose=$?
import hashlib
import multiprocessing
import os
import pickle
import subprocess
import sys
import tempfile
import time

from oft import disclosure, facts, lint, release_tree, yamlio

base, repo, was = sys.argv[1:]
env = dict(os.environ, GIT_LITERAL_PATHSPECS="1")


def git(*args, data=None, where="head", env=env, check=True):
    return subprocess.run(["git", "-C", where, *args], input=data, stdout=subprocess.PIPE, check=check,
                          env=env).stdout


def entries(*args):
    return {os.fsdecode(f): tuple(m.split(b" ")[::2]) for m, f in
            (r.split(b"\t", 1) for r in git("ls-tree", "-r", "-z", *args).split(b"\0")[:-1])}


def project(path):
    parts = path.split("/")
    return parts[1] if len(parts) > 2 and parts[0] == "projects" else None


def private(p):
    path = os.path.join("head", "projects", p, "project.yaml")
    try:
        return not os.path.islink(path) and yamlio.load_file(path).get("release") == "private"
    except Exception:
        return False


# the lint checkout without the proof libraries (pr.yml's lint job), the patterns the base's tree is read under
SPARSE = ("/*", "!/proofs/*/*/lib/*", "/proofs/*/*/lib/dune", "/proofs/*/*/lib/Instances/",
          "/proofs/*/*/lib/top-lemmas.txt", "/proofs/*/*/lib/dependencies.yaml",
          "!/projects/*/*/proofs/lib/*", "/projects/*/*/proofs/lib/dune", "/projects/*/*/proofs/lib/Instances/",
          "/projects/*/*/proofs/lib/top-lemmas.txt", "/projects/*/*/proofs/lib/dependencies.yaml")


FORMAT = git("rev-parse", "--show-object-format").strip().decode()
# {blob id: bytes}: each text the cut writes or renders that oid() named, which is in no tree; store() writes those the
# scan reads into the scan's own repository
texts = {}


def oid(data):
    """The id of the blob of DATA, computed here as `git hash-object --stdin` computes it.  The cut writes or renders
    a text for each generated file of each tree, and a git process for each spent most of this step's cap; store()
    writes only the blobs the scan reads, in one."""
    h = hashlib.new(FORMAT, b"blob %d\0" % len(data))
    h.update(data)
    texts[h.hexdigest().encode()] = data
    return h.hexdigest().encode()


def store(oids):
    """Write the blobs of OIDS, texts of the cut (oid() named each), into the scan's repository with one git process,
    and stop unless git gives each the id oid() gave it: a scan of other bytes than the release's is no scan."""
    if not oids:
        return
    with tempfile.TemporaryDirectory() as d:
        names = []
        for i, o in enumerate(oids):
            names.append(os.path.join(d, str(i)))
            with open(names[-1], "wb") as fh:
                fh.write(texts[o])
        got = git("hash-object", "-w", "--no-filters", "--stdin-paths", where=repo,
                  data=b"".join(os.fsencode(n) + b"\n" for n in names)).split()
    if got != list(oids):
        sys.exit("git gave the texts of the cut other blob ids than this step computed for them (object format %s)"
                 % FORMAT)


class Cut:
    """The release cut of a tree, by the base's tools (release_tree.plan, as lint's rule `held` reads it): the tree's
    entries ({path: (mode, blob id)}), the paths the cut skips, the blob id of each text it writes or renders, and the
    projects it holds whole."""

    def __init__(self, entries, skip, writes, held):
        self.entries, self.skip, self.writes, self.held = entries, skip, writes, held

    def carries(self, f):
        """(mode, the id of the blob a release carries at F), or None where it carries nothing.  A file the cut writes
        or renders is its text, so two trees whose release has the same bytes at a path have the same id there,
        whatever each tree holds at it."""
        e = self.entries.get(f)
        kept = e is not None and disclosure.reads_blob(f, self.skip)
        if f in self.writes:
            return (e[0] if kept else b"100644"), self.writes[f]
        return e if kept else None


def cut(root, rev):
    """(the paths the release cut of the tree at ROOT skips, the blob id of each text it writes or renders, and the
    projects it holds whole), the parts of the tree's Cut but its entries; or (None, why) when the base's tools make
    no plan of it.  REV, git's name of the tree, is for the messages."""
    tree = facts.load(root)
    if tree.errors:
        return None, "the facts of %s have an error: %s" % (rev[:12], tree.errors[0])
    if not os.path.isfile(os.path.join(root, "release.yaml")):
        return None, "%s has no release.yaml" % rev[:12]
    hold = facts.hold(tree)
    plan = release_tree.plan(tree, hold, whole=False)
    if plan.stop:
        return None, "oft release-tree stops on %s: %s" % (rev[:12], plan.stop[0][0])
    skip = {s.rstrip("/") for s in plan.skip} | {f.rstrip("/") for f in release_tree.INTERNAL}
    writes = {f: oid(t.encode("utf-8", "surrogateescape")) for f, t in lint._cut_texts(plan).items()}
    return (skip, writes, set(hold.whole)), None


def base_cut(sent):
    """In a process of its own, beside this one, which cuts the head: the base's tree, read under the lint checkout's
    own patterns, and cut() of it, written to the file SENT as ("cut", its parts) or ("none", why), and a failure as
    ("error", what failed).  A file, not a pipe: a pipe holds less than the parts, and its writer would wait on a
    reader that waits on it."""
    try:
        git("worktree", "add", "-f", "-q", "--no-checkout", "--detach", was, base)
        try:
            git("sparse-checkout", "set", "--no-cone", *SPARSE, where=was)
            git("checkout", "-q", "--detach", base, where=was)
            parts, why = cut(was, base)
        finally:
            git("worktree", "remove", "--force", was, check=False)
        out = ("cut", parts) if parts else ("none", why)
    except BaseException as e:
        out = ("error", "%s: %s" % (type(e).__name__, e))
    with open(sent, "wb") as fh:
        pickle.dump(out, fh)


def missing(oids):
    """Those of OIDS the scan's repository does not have: it borrows head/'s objects and holds the blobs of the texts
    the cut writes that the scan reads (store), which are in no tree, so only a blob of a tree can be missing here."""
    out = git("cat-file", "--batch-check", data=b"".join(o + b"\n" for o in oids), where=repo,
              env=dict(env, GIT_NO_LAZY_FETCH="1"))
    return {o.split(b" ")[0] for o in out.splitlines() if o.endswith(b" missing")}


changed, yamls = {}, set()
raw = git("diff", "-z", "--raw", "--no-abbrev", "--no-renames", base, "HEAD").split(b"\0")
for meta, path in zip(raw[::2], raw[1::2]):
    f, (_, mode, _, blob, status) = os.fsdecode(path), meta.split(b" ")
    if status != b"D":
        changed[f] = mode, blob
    if f == "projects/%s/project.yaml" % project(f):
        yamls.add(project(f))
git("init", "-q", "--bare", repo, where=".")
with open(os.path.join(repo, "objects", "info", "alternates"), "wb") as fh:
    fh.write(git("rev-parse", "--path-format=absolute", "--git-path", "objects"))
# Any row of the diff, a deletion too: a change that only deletes a finding, or a project.yaml that said
# `release: private`, publishes files it does not touch, and only the two plans see them.
now = old = None
why = "this change touches no file"
if raw[0]:
    # The base's cut (base_cut) runs in a process of its own while this one cuts the head, so this choice takes the
    # longer of the two cuts, not their sum.  It is made inside this program, so that a failure to make it is UNKNOWN
    # and no plan of the base reads as "nothing changed"; it is read only where the head has a plan to compare it with.
    # This process has no thread and has printed nothing yet, so the fork copies neither.
    sent = repo + ".base"
    child = multiprocessing.get_context("fork").Process(target=base_cut, args=(sent,))
    child.start()
    try:
        parts, why = cut("head", "HEAD")
    finally:
        child.join()
    if parts:
        now = Cut(entries("HEAD"), *parts)
        try:
            with open(sent, "rb") as fh:
                kind, got = pickle.load(fh)
        except OSError:
            kind, got = "error", "its process ended with exit %s and wrote no cut" % child.exitcode
        if kind == "error":
            sys.exit("the cut of the base %s failed: %s" % (base[:12], got))
        if kind == "cut":
            old = Cut(entries(base), *got)
        else:
            why = got
if now and old:
    # What the release would carry with this change and would not carry, byte for byte, without it.  Only these paths
    # can differ: one the change touches, one either cut writes, and one under a path the base's cut skips and the
    # head's does not (a project the change makes public).  So reads_blob runs on those paths, not twice on each entry
    # of the tree.
    held, opened = now.held, old.skip - now.skip
    paths = set(changed) | set(now.writes) | set(old.writes)
    if opened:
        paths.update(f for f in now.entries if any("/".join(f.split("/")[:i]) in opened
                                                   for i in range(1, f.count("/") + 2)))
    wanted = {}
    for f in paths:
        v = now.carries(f)
        if v is not None and v[1] != (old.carries(f) or (0, 0))[1]:
            wanted[f] = v
    more = sum(f not in changed for f in wanted)
    if more:
        print("%d file(s) this change does not touch, whose bytes in the release it changes, are read" % more)
elif raw[0]:
    # No plan of one of the trees: the base's tools cannot read these facts (a change that brings tools and facts
    # together).  Then the files are chosen by their paths, as they were before this plan was read.
    print("::notice::no release plan of the base or the head, so the files are chosen by path: %s" % why)
    held = {p for p in set(map(project, changed)) - {None} if private(p)}
    gone = list(release_tree.INTERNAL) + release_tree._findings(facts.Tree("head"))
    for p in yamls - held:
        changed.update(entries("HEAD", "--", "projects/%s/" % p))
    wanted = {f: v for f, v in changed.items() if project(f) not in held and not release_tree._under(f, gone)}
else:
    held, wanted = set(), {}
out = [f for f in changed if f not in wanted]
if sum(project(f) not in held for f in out):
    print("left out: %d file(s) this change adds or changes that the release does not carry, or carries as it did"
          % sum(project(f) not in held for f in out))
lines = []
for p in sorted(held & set(map(project, out))):
    n = sum(project(f) == p for f in out)
    print("left out: projects/%s/, held whole at the head (`release: private`, or a finding): the %d file(s) of it "
          "this change adds or changes, which no release carries" % (p, n))
    lines.append("- `projects/%s/`: %d file(s) this change adds or changes, not scanned\n" % (p, n))
if lines:
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
        summary.write("### the name scan left out each project the release holds whole\n\n")
        summary.writelines(lines)
# The texts of the cut this scan reads go into the scan's repository first, so that only a blob of a tree can be
# missing.  pr.yml runs this step in its lint_records job (Dispatch issue OSSV-1029), whose head/ is a `blob:none`
# clone without the proof libraries, in a pull request's run and in a merge queue group alike, after the job's left-out
# step, lint's lint-left-out.sh, which checks out each file of them that differs from the base.  So a missing blob here
# is that of a file of the proof libraries that does not differ from the base, one this change does not touch.  This
# step reads such a file only when the change makes the release carry it (a file of a project the change makes public,
# say).  This step fetches such a blob itself, as its verdict must not rest on which files another step fetched.  The
# missing blobs are fetched from origin in one request, with no retry, as a retry's waits would spend the cap.  A blob
# that is missing all the same is a file no scan would read, so it is UNKNOWN here rather than a file passed unread.
store(list(dict.fromkeys(o for m, o in wanted.values() if o in texts)))
absent = missing({o for m, o in wanted.values() if m != b"160000"})
if absent:
    sys.stdout.flush()
    began = time.monotonic()
    rc = subprocess.run(["git", "-C", "head", "-c", "fetch.negotiationAlgorithm=noop", "fetch", "--no-tags",
                         "--no-write-fetch-head", "--recurse-submodules=no", "--filter=blob:none", "--stdin", "origin"],
                        input=b"".join(o + b"\n" for o in sorted(absent)), env=env).returncode
    took, still = time.monotonic() - began, missing(absent)
    if rc:
        print("::warning::the fetch of %d blob(s) from origin failed (exit %d); the step does not try again"
              % (len(absent), rc))
    else:
        print("fetched %d blob(s) of the file(s) to scan that this checkout does not hold, from origin in 1 request "
              "(%.1f s)" % (len(absent - still), took))
    absent = still
if absent:
    print("::error::UNKNOWN: this checkout does not hold the blobs of these file(s), so no scan read them:" + "".join(
        "%0A" + f.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        for f, v in sorted(wanted.items()) if v[1] in absent))
    sys.exit(1)
if wanted:
    index = dict(env, GIT_INDEX_FILE=os.path.join(repo, "index"))
    git("update-index", "-z", "--index-info", where=repo, env=index, data=b"".join(
        b"%s %s\t%s\0" % (m, o, os.fsencode(f)) for f, (m, o) in sorted(wanted.items())))
    tree = git("write-tree", where=repo, env=index).strip().decode()
    commit = git("-c", "user.name=scan", "-c", "user.email=", "commit-tree", tree, "-m", "scan", where=repo)
    with open(repo + ".commit", "wb") as f:
        f.write(commit.strip() + b" %d\n" % len(wanted))
EOF
if [ "$chose" = 124 ]; then
  echo "::error::UNKNOWN: the files of the release tree to scan were not chosen within this step's cap of $cap s, so"\
       "no scan read this change. Nothing is passed."
  exit 3
fi
if [ "$chose" != 0 ]; then
  echo "::error::UNKNOWN: the files of the release tree to scan could not be chosen (exit $chose above), so no scan"\
       "read this change. Nothing is passed."
  exit 3
fi
if [ ! -s "$repo.commit" ]; then
  echo "no file of the release tree added or changed outside a release-private project: nothing to scan"; exit 0
fi
read -r commit n < "$repo.commit"
# This change has files to scan, so the scan must be here: fail closed, and name the file that is not.
for f in ossv-binscan ossv-binscan-exceptions.tsv; do
  [ -f "$bin/$f" ] || {
    echo "::error::UNKNOWN: the base has no dev/stream/bin/$f, so the release gate's name scan cannot run and no"\
         "scan read this change. Nothing is passed. Put the file back at the base (a pull request that touches no"\
         "file of the release tree passes this step)."
    exit 3
  }
done
echo "scanning $n file(s) of the release tree that this change adds, changes or makes public"
rc=0
budget "the scan"
timeout "$left" python "$bin/ossv-binscan" "$RUNNER_TEMP/binscan" --git-tree "$repo" "$commit" || rc=$?
if [ "$rc" = 124 ]; then
  echo "::error::UNKNOWN: the scan did not finish within this step's cap of $cap s, so it read no file to the end."\
       "Nothing is passed."
  exit 3
fi
# Exit 1 is a finding only with a FLAGGED file to show for it: an older base's scanner exits 1 from a refusal too (a
# table row it cannot read, a revision it cannot resolve), where this tree's exits 2, and a refusal read nothing.
if [ "$rc" = 1 ] && ! grep -q '^  FLAGGED ' "$RUNNER_TEMP/binscan/summary.txt" 2>/dev/null; then rc=2; fi
case "$rc" in
  0) ;;
  1) echo "::error::ossv-binscan exited 1: each FLAGGED line above is a file of the release tree this change adds,"\
          "changes or makes public that names something internal (take the name out, or have the hit reviewed into"\
          "the base's exceptions list in dev/stream/bin/)" ;;
  *) echo "::error::UNKNOWN: ossv-binscan did not finish and read no file to the end (its message above says why)."\
          "Nothing is passed."
     rc=3 ;;
esac
exit "$rc"
