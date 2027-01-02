"""new_workflow_size: R53's count of the new workflow's files, and the closed rule set that holds each file that only
ci.yml calls in ci.yml's own folders. The rule set's case table (P1 to P25, F1 to F22, T1, T2 and T8, and the rows added
beside them) is table(), one table of cases: a line of ci.yml, a line of a counted file in the region the row names, or
a tree, each with the whole outcome of its count, ("pass", {path: counted bytes}) or ("fail", its exact list of
CountError entries (file, line, token, rule)), so that a row that also fails by another rule shows. Each case's tree is
a commit of a real git repository, which the module reads as it reads the job's head checkout: its git tree and blobs,
never a working tree. T3 to T5 clone theirs as the job's checkout does. GITHUB_REPOSITORY is acme/proofs in every case
but T6."""
import functools
import importlib.util
import multiprocessing
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

TEST_DATA = ("../new_workflow_size.py", "/.github/workflows/workflow-size.yml")
TEST_OUTSIDE = {"jj": "/outside/jj"}
TEST_NAMED = (".", "/.github", "/.github/actions", "/.github/scripts", "/.github/workflows",
              "/.github/workflows/fetch-drafts.yml", "/dev")
CUT_SKIP_REASONS = ("needs jj and the internal checkout reader",)

HERE = os.path.dirname(os.path.abspath(__file__))
MODULE = os.path.join(os.path.dirname(HERE), "new_workflow_size.py")
# the workflow whose head checkout the tree cases copy, read from this repository's own file
SIZE_YML = os.path.join(os.path.dirname(os.path.dirname(HERE)), ".github", "workflows", "workflow-size.yml")
REPOSITORY = "acme/proofs"
ENV = {"GITHUB_REPOSITORY": REPOSITORY}
CAP = 64000
SHA = "0123456789abcdef0123456789abcdef01234567"
CI, SIZE = ".github/workflows/ci.yml", ".github/workflows/workflow-size.yml"
NATIVE, FETCH = ".github/workflows/native-merge-group.yml", ".github/workflows/fetch-drafts.yml"
NATIVE_CALL = "acme/proofs/" + NATIVE + "@main"
RUN, PY, ACTION = ".github/scripts/ci/run.sh", ".github/scripts/ci/run.py", ".github/actions/ci-x/action.yml"
# a stall guard's value as the workflows write it, with its read of the guard's file by the API, whose ?ref= is no file
GUARD_VALUE = (b"    r=$GITHUB_SHA; g=$RUNNER_TEMP/git-guard; why=;\n"
               b"    s=$(api -o \"$g.py\" \"$GITHUB_API_URL/repos/$GITHUB_REPOSITORY/contents/.github/workflows/"
               b"stall-guard.py?ref=$r\") || s=;\n"
               b"    [ -z \"$why\" ] || echo \"::warning::git-guard: not started: $why\"\n")
GUARD_TOKEN = "$GITHUB_API_URL/repos/$GITHUB_REPOSITORY/contents/.github/workflows/stall-guard.py?ref=$r"
GUARDED = b"name: workflow-size\nenv:\n  STALL_GUARD: >-\n" + GUARD_VALUE + b"\njobs: {}\n"
BIG = b"#" * 100000


@functools.cache
def module():
    """The module, loaded from its file once: `unittest discover -s workflow_steps/tests` puts only this folder on
    sys.path."""
    spec = importlib.util.spec_from_file_location("new_workflow_size", MODULE)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def steps(*lines):
    """A ci.yml whose one job's steps are LINES, each a line below its `steps:`, the first at line 5."""
    return b"name: ci\njobs:\n  a:\n    steps:\n" + b"".join(b"      " + line + b"\n" for line in lines)


def job(*lines):
    """A ci.yml whose one job's lines are LINES, the first at line 4."""
    return b"name: ci\njobs:\n  a:\n" + b"".join(b"    " + line + b"\n" for line in lines)


def script(*lines):
    """A shell script of LINES, the first at line 2."""
    return b"#!/bin/bash\n" + b"".join(line + b"\n" for line in lines)


def action(*lines):
    """A composite action whose one step runs LINES, the first at line 6."""
    return (b"runs:\n  using: composite\n  steps:\n    - shell: bash\n      run: |\n"
            + b"".join(b"        " + line + b"\n" for line in lines))


def padded(text, size):
    """TEXT with a comment line of # after it, SIZE bytes in all."""
    assert len(text) < size, (len(text), size)
    return text + b"#" * (size - len(text) - 1) + b"\n"


class Link(bytes):
    """A symbolic link (mode 120000) to the target it holds."""


class Gitlink(str):
    """A submodule (mode 160000) at the commit it names."""


def quoted(path):
    """PATH as git fast-import reads it: C-quoted where it holds a quote, a backslash, a CR or an LF; a character that
    stands for a byte that is not UTF-8 (surrogateescape) as that byte."""
    raw = path.encode("utf-8", "surrogateescape")
    if not re.search(rb'["\\\r\n]', raw):
        return raw
    return b'"' + raw.replace(b"\\", b"\\\\").replace(b'"', b'\\"').replace(b"\r", b"\\r").replace(b"\n", b"\\n") + b'"'


def fast_import(gitdir, trees):
    """Each of TREES ({path: bytes, Link or Gitlink}) as a commit of its own branch, t1, t2 and on, of the repository at
    GITDIR, by one git fast-import: the commits, in order."""
    stream = []
    for n, files in enumerate(trees, 1):
        stream.append(b"commit refs/heads/t%d\nmark :%d\ncommitter t <t@invalid> 0 +0000\ndata 0\n" % (n, n))
        for path, body in sorted(files.items()):
            if isinstance(body, Gitlink):
                stream.append(b"M 160000 %s %s\n" % (body.encode(), quoted(path)))
            else:
                mode = b"120000" if isinstance(body, Link) else b"100644"
                stream.append(b"M %s inline %s\ndata %d\n%s\n" % (mode, quoted(path), len(body), body))
        stream.append(b"\n")
    marks = os.path.join(gitdir, "test-marks")
    git(gitdir, "fast-import", "--quiet", "--export-marks=" + marks, data=b"".join(stream))
    with open(marks) as f:
        made = dict(line.split() for line in f)
    return [made[":%d" % n] for n in range(1, len(trees) + 1)]


def git(repo, *args, data=None, env=None):
    done = subprocess.run(["git", "-C", repo, *args], input=data, capture_output=True,
                          env=dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, **(env or {})))
    if done.returncode:
        raise AssertionError("git %s: %s" % (" ".join(args), done.stderr.decode(errors="replace")))
    return done.stdout.decode().strip()


def tree(files):
    """FILES, with GUARDED as workflow-size.yml where FILES gives none; one of None is no workflow-size.yml."""
    planted = dict({SIZE: GUARDED}, **files)
    return {path: body for path, body in planted.items() if body is not None}


class Store:
    """TREES as commits of one object store under a temporary folder, and each as a repository whose HEAD is its commit
    and whose objects are the store's: the module reads HEAD's git tree, as in the job's checkout."""

    def __init__(self, test, trees):
        temp = tempfile.TemporaryDirectory()
        test.addCleanup(temp.cleanup)
        store = os.path.join(temp.name, "store.git")
        os.mkdir(store)
        git(store, "init", "-q", "--bare")
        self.repos = []
        for n, commit in enumerate(fast_import(store, trees)):
            gitdir = os.path.join(temp.name, "r%d" % n, ".git")
            os.makedirs(os.path.join(gitdir, "objects", "info"))
            os.makedirs(os.path.join(gitdir, "refs", "heads"))
            with open(os.path.join(gitdir, "HEAD"), "w") as f:
                f.write(commit + "\n")
            with open(os.path.join(gitdir, "objects", "info", "alternates"), "w") as f:
                f.write(os.path.join(store, "objects") + "\n")
            self.repos.append(os.path.dirname(gitdir))


def outcome(repo, environ=ENV):
    """The module's count of REPO: ("pass", {path: counted bytes} or None) or ("fail", [entries])."""
    try:
        return "pass", module().counted(repo, environ)
    except module().CountError as e:
        return "fail", [tuple(entry) for entry in e.entries]


def run(repo, timeout=None, **env):
    """The module's step over REPO, as workflow-size.yml runs it, `python3 -I <module> head`: (exit status, output)."""
    done = subprocess.run([sys.executable, "-I", MODULE, repo], capture_output=True, text=True, timeout=timeout,
                          env=dict({"PATH": os.environ["PATH"], "HOME": repo, "GIT_CONFIG_NOSYSTEM": "1",
                                    "GITHUB_REPOSITORY": REPOSITORY}, **env))
    return done.returncode, done.stdout + done.stderr


def errors(out):
    return [line for line in out.splitlines() if line.startswith("::error")]


def passes(name, files, *counted):
    """A row whose count passes, each of COUNTED counting its whole size."""
    return name, files, ("pass", {path: len(files[path]) for path in counted})


def fails(name, files, *entries):
    """A row whose count fails with ENTRIES, in order."""
    return name, files, ("fail", list(entries))


def python_rows():
    """F17: each form in each Python region, among them each launcher form of a -c body and a heredoc, a body joined to
    -c, one in a single-quoted run: and a step whose dash has more than one space after it.  Each row's tree, the file
    and the line of its form."""
    forms = ((b"Path(__file__).parent", ".parent"), (b"Path(os.getcwd()).parent", ".parent"),
             (b"p.parents[1]", ".parents"), (b"os.pardir", "os.pardir"), (b"sys.argv[0]", "sys.argv[0]"))
    rows = []
    for text, token in forms:
        call = b"print(" + text + b")"
        regions = (
            ("a .py file", {PY: b"import os, sys\nfrom pathlib import Path\n" + call + b"\n"}, PY, 3),
            ("a python shebang", {".github/scripts/ci/run": b"#!/usr/bin/env python3\n" + call + b"\n"},
             ".github/scripts/ci/run", 2),
            ("a python3 heredoc", {CI: steps(b"- run: |", b"    python3 - <<'PY'", b"    " + call, b"    PY")}, CI, 7),
            ("a heredoc with an unquoted delimiter",
             {CI: steps(b"- run: |", b"    python3 - <<PY", b"    " + call, b"    PY")}, CI, 7),
            ("a python heredoc", {CI: steps(b"- run: |", b"    python - <<'PY'", b"    " + call, b"    PY")}, CI, 7),
            ("a python -c body", {CI: steps(b"- run: python -c 'import os, sys; " + call + b"'")}, CI, 5),
            ("a python3 -c body", {CI: steps(b"- run: python3 -c 'import os, sys; " + call + b"'")}, CI, 5),
            ("a python3 -I -c body", {CI: steps(b"- run: python3 -I -c 'import os, sys; " + call + b"'")}, CI, 5),
            ("an unquoted -c body", {CI: steps(b"- run: python3 -c " + call)}, CI, 5),
            ("a body joined to -c", {CI: steps(b"- run: python3 -c'import os, sys; " + call + b"'")}, CI, 5),
            ("a single-quoted run", {CI: steps(b"- run: 'python3 -c ''import os, sys; " + call + b"'''")}, CI, 5),
            ("a joined -Ic body", {CI: steps(b"- run: python3 -Ic 'import os, sys; " + call + b"'")}, CI, 5),
            ("a -c body after -X dev", {CI: steps(b"- run: python3 -X dev -c 'import os, sys; " + call + b"'")},
             CI, 5),
            ("a python3.12 -c body", {CI: steps(b"- run: python3.12 -c 'import os, sys; " + call + b"'")}, CI, 5),
            ("a shell: python step", {CI: steps(b"- shell: python", b"  run: |", b"    import os, sys",
                                                b"    " + call)}, CI, 8),
            ("a shell: python step with three spaces after its dash",
             {CI: steps(b"-   run: |", b"      import os, sys", b"      " + call, b"    shell: python")}, CI, 7),
            ("a shell: python step on its dash's line, with three spaces after the dash",
             {CI: steps(b"-   shell: python", b"    run: |", b"      import os, sys", b"      " + call)}, CI, 8))
        rows += [fails("F17 %s in %s" % (text.decode(), region), files, (path, line, token, "python"))
                 for region, files, path, line in regions]
    return rows


def native_rows():
    """The native merge-group workflow: the one uses: value that calls it, and its bytes, which count with ci.yml's
    whether or not ci.yml calls it."""
    small = b"name: native\non: {workflow_call: {}}\n"
    guarded = small + b"env:\n  STALL_GUARD: >-\n" + GUARD_VALUE + b"jobs: {}\n"
    call = NATIVE_CALL.encode()

    def refused(name, value, token, *rules, line=b"uses: %s"):
        return fails("the native workflow, " + name, {CI: job(line % value), NATIVE: small},
                     *[(CI, 4, token, rule) for rule in rules])

    def refused_whole(name, value, *rules):
        return refused(name, value.encode(), value, *rules)

    return [
        *[passes("the native workflow called at main, " + name, {CI: job(line), NATIVE: small}, CI, NATIVE)
          for name, line in (("plain", b"uses: " + call), ("before a comment", b"uses: " + call + b"  # why"),
                             ("quoted", b"uses: \"" + call + b"\""), ("single-quoted", b"uses: '" + call + b"'"),
                             ("last in a flow mapping", b"x: {if: \"${{ a }}\", uses: " + call + b"}"),
                             ("inside a flow mapping", b"x: {uses: " + call + b", with: {a: b}}"))],
        refused_whole("by ./", "./" + NATIVE, "outside"),
        refused_whole("by $/", "$/" + NATIVE, "outside"),
        *[refused_whole("at " + ref, NATIVE_CALL[:-len("main")] + ref, "repository", "outside")
          for ref in ("Main", "mainline", "main/x", "refs/heads/main", "v1", SHA)],
        refused_whole("at no ref", NATIVE_CALL[:-len("@main")], "repository", "outside"),
        refused_whole("its repository in other letter case", "Acme/proofs/" + NATIVE + "@main",
                      "repository", "outside"),
        refused_whole("its file in other letter case", NATIVE_CALL.replace("native", "Native"),
                      "repository", "outside"),
        refused_whole("another workflow at main", NATIVE_CALL.replace("native-merge-group", "only"),
                      "repository", "outside"),
        refused_whole("another repository's file of its name", "acme/tools/" + NATIVE + "@main", "outside"),
        refused_whole("no repository's name before it", "/" + NATIVE + "@main", "outside"),
        *[refused("at the ref main%sx, whose name goes on" % end, call + end.encode() + b"x", NATIVE_CALL,
                  "repository", "outside") for end in ",}'"],
        refused("at the ref main'x in single quotes", b"'" + call + b"''x'", NATIVE_CALL, "repository", "outside"),
        refused("named by a key other than uses:", call, NATIVE_CALL, "repository", "outside", line=b"name: %s"),
        ("ci.yml and a native workflow, each of the cap",
         {CI: padded(job(b"name: a"), CAP), NATIVE: padded(small, CAP)}, ("pass", {CI: CAP, NATIVE: CAP})),
        fails("a native workflow one byte over the cap, not called",
              {CI: job(b"name: a"), NATIVE: padded(small, CAP + 1)}, (NATIVE, None, str(CAP + 1), "cap")),
        fails("a native workflow in a tree with no ci.yml", {NATIVE: BIG}, (NATIVE, None, "100000", "cap")),
        passes("a native workflow's STALL_GUARD equal to workflow-size.yml's", {CI: job(b"name: a"), NATIVE: guarded},
               CI, NATIVE),
        fails("a native workflow's STALL_GUARD one byte different from workflow-size.yml's",
              {CI: job(b"name: a"), NATIVE: guarded.replace(b"why=;", b"why=:")}, (NATIVE, 6, GUARD_TOKEN, "outside")),
        fails("a native workflow's own line that names another path",
              {CI: job(b"name: a"), NATIVE: small + b"jobs: {a: {uses: ./.github/workflows/only.yml}}\n"},
              (NATIVE, 3, "./.github/workflows/only.yml", "outside")),
        fails("a submodule at the native workflow's path", {CI: job(b"name: a"), NATIVE: Gitlink(SHA)},
              (NATIVE, None, "160000", "submodule")),
    ]


def table():
    """The case table: each row's name, the tree it plants (beside GUARDED unless it gives workflow-size.yml), and
    the whole outcome of its count."""
    digest = b"sha256:" + b"0" * 64
    only = "./.github/workflows/only.yml"
    repo = "acme/proofs/.github/workflows/only.yml@" + SHA
    same = b"name: ci\nenv:\n  STALL_GUARD: >-\n" + GUARD_VALUE + b"jobs:\n  a:\n    uses: ./.github/actions/ci-x\n"
    top = b"name: ci\nenv:\n  STALL_GUARD: >-\n" + GUARD_VALUE
    nested = (b"name: ci\nenv:\n  NOTE: |\n    STALL_GUARD: >-\n      x\n  STALL_GUARD: >-\n" + GUARD_VALUE
              + b"jobs:\n  a:\n    uses: ./.github/actions/ci-x\n")
    named = b"bash head/.github/scripts/pr/x.sh\n"
    return [
        passes("P1", {CI: steps(b"- run: python3 -I base/buck2/internal/ci/run.py plan")}, CI),
        passes("P2", {CI: steps(b"- uses: actions/checkout@" + SHA.encode() + b"  # v4.2.2")}, CI),
        passes("P3", {CI: job(b"uses: ./.github/workflows/fetch-drafts.yml")}, CI),
        passes("P4", {CI: steps(b"- if: hashFiles('base/.github/workflows/ci.yml') == ''", b"  run: true")}, CI),
        passes("P5", {CI: steps(b"- with: {sparse-checkout: \"buck2/internal\\ntools/oft\\n.github/workflows\"}")}, CI),
        passes("P6, a STALL_GUARD equal to workflow-size.yml's", {CI: same}, CI),
        passes("P7", {CI: steps(b"- run: curl -H accept:application/vnd.github.raw -o f.py \"$U\"")}, CI),
        passes("P8",
               {CI: steps(b"- run: gh api \"repos/$GITHUB_REPOSITORY/commits/$GITHUB_SHA\" --jq .parents[0].sha")}, CI),
        passes("P9", {CI: steps(b"- run: gh api \"repos/$GITHUB_REPOSITORY/commits/$S\" --jq '.commit.parents'")}, CI),
        passes("P10", {CI: steps(b"- run: echo \"${VERSION//./_}\"")}, CI),
        passes("P11", {CI: steps(b"- run: echo \"$V\" | sed 's/\\./_/g'")}, CI),
        passes("P12 a range of two commits", {CI: steps(b"- run: git log --oneline \"$BASE..$HEAD\"")}, CI),
        passes("P12 a range from HEAD~1", {CI: steps(b"- run: git diff HEAD~1..HEAD")}, CI),
        passes("P12 a brace range", {CI: steps(b"- run: for i in {1..3}; do echo $i; done")}, CI),
        passes("P13 an input named github", {CI: steps(b"- run: echo ${{ inputs.github }}")}, CI),
        passes("P13 the API's host", {CI: steps(b"- run: curl -sS api.github.com")}, CI),
        passes("P13 the raw host", {CI: steps(b"- run: curl -sS raw.githubusercontent.com")}, CI),
        passes("P14", {CI: steps(b"- run: date +%Y/%m/%d; printf '%s\\n' x")}, CI),
        passes("P15 and P16, the folders' files by their path, a variable within a name, an action of its own",
               {CI: steps(b"- run: bash head/.github/scripts/ci/build.sh",
                          b"- run: bash head/.github/scripts/ci/build$V.sh",
                          b"- uses: ./.github/actions/ci-setup", b"- uses: ./.github/actions/ci-setup/"),
                ".github/scripts/ci/build.sh": b"#!/bin/bash\necho a\n", ".github/scripts/ci/build_x.sh": b"x" * 300,
                ".github/actions/ci-setup/action.yml": b"runs: {using: node20, main: index.js}\n",
                ".github/actions/ci-setup/index.js": b"y" * 200, ".github/actions/ci-setup/lib/util.js": b"z" * 100},
               CI, ".github/scripts/ci/build.sh", ".github/scripts/ci/build_x.sh",
               ".github/actions/ci-setup/action.yml",
               ".github/actions/ci-setup/index.js", ".github/actions/ci-setup/lib/util.js"),
        passes("P17", {ACTION: action(b"bash \"$GITHUB_ACTION_PATH/run.sh\"",
                                      b"bash \"${{ github.action_path }}/run.sh\"")}, ACTION),
        passes("P18", {CI: steps(b"- uses: docker:" + b"//" + b"ghcr.io/x@" + digest)}, CI),
        passes("P19", {RUN: script(b"out=\"${dir%/}\"")}, RUN),
        passes("P20", {RUN: script(b"mkdir -p \"$(dirname \"$out\")\"")}, RUN),
        passes("P21", {CI: steps(b"- run: gh api repos/$GITHUB_REPOSITORY/commits/$GITHUB_SHA")}, CI),
        passes("P22", {RUN: script(b"mkdir -p \"${out%/*}\"")}, RUN),
        passes("P23", {CI: b"name: ci\njobs:\n  d:\n    uses: ./.github/workflows/fetch-drafts.yml\n  a:\n    steps:\n"
                           b"      - uses: ./.github/actions/ci-x\n",
                       ACTION: b"runs: {using: node20, main: i.js}\n"}, CI, ACTION),
        passes("P24", {RUN: script(b"echo \"usage: $0\"")}, RUN),
        passes("P25", {ACTION: action(b"cd \"$GITHUB_ACTION_PATH\"")}, ACTION),
        passes("an ALLOWED_OUTSIDE entry alone in a sparse-checkout list",
               {CI: steps(b"- with:", b"    sparse-checkout: |", b"      .github/workflows/stall-guard.py")}, CI),
        passes("a - before .github starts no judged text", {CI: steps(b"- run: echo a-.github/scripts/pr/x.sh")}, CI),
        passes("a . before .github starts no judged text", {CI: steps(b"- run: echo a..github/scripts/pr/x.sh")}, CI),
        passes("a working-directory of the scripts' folder",
               {CI: steps(b"- working-directory: head/.github/scripts/ci", b"  run: bash build.sh")}, CI),
        passes("jq's .parents in a heredoc of cat, not python",
               {CI: steps(b"- run: |", b"    cat <<'EOF'", b"    p.parents[1]", b"    EOF")}, CI),
        passes("jq's .parents after a python heredoc ends",
               {CI: steps(b"- run: |", b"    python3 - <<'PY'", b"    print(1)", b"    PY",
                          b"    jq -r '.commit.parents' f")}, CI),
        passes("a folder of actions/ whose name starts ci- counts whatever its name", {
            CI: job(b"name: a"), ".github/actions/ci-x+y/a.txt": b"x" * 100}, CI, ".github/actions/ci-x+y/a.txt"),
        passes("an action folder whose name holds a comma counts, and its uses: names its literal part",
               {CI: steps(b"- uses: ./.github/actions/ci-x,y"), ".github/actions/ci-x,y/action.yml": b"runs: {}\n"},
               CI, ".github/actions/ci-x,y/action.yml"),
        passes("a folder CI-x, in other letter case, is no dedicated folder",
               {CI: job(b"name: a"), ".github/actions/CI-x/big": BIG}, CI),
        passes("a -X value ends with its path token", {CI: steps(b"- run: python3 -Xdev|jq -c .parents f")}, CI),
        fails("two names that differ only in bytes that are not UTF-8",
              {".github/scripts/ci/a\udcfe": BIG, ".github/scripts/ci/a\udcff": BIG},
              *[(".github/scripts/ci/a" + byte, None, "100000", "cap") for byte in ("\udcfe", "\udcff")]),
        *[fails("a scripts folder %s, which a token names up to its %s, counts" % (name, name[2]),
                {CI: steps(b"- run: bash head/.github/scripts/" + name.encode() + b"/big.sh"),
                 ".github/scripts/%s/big.sh" % name: BIG}, (".github/scripts/%s/big.sh" % name, None, "100000", "cap"))
          for name in ("ci,x", "ci}x", "ci)x")],
        *[fails("a blob %s in scripts/ is no tree" % name, {CI: job(b"name: a"), ".github/scripts/" + name: b"x\n"},
                (".github/scripts/" + name, None, "100644", "no-tree"))
          for name in ("ci,x", "ci}x", "ci)x")],
        passes("scripts/pr counts nothing", {CI: job(b"name: a"), ".github/scripts/pr/x.sh": BIG}, CI),
        fails("a -W value in single quotes",
              {CI: steps(b"- run: python3 -W 'ignore::DeprecationWarning' -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("a -X value in double quotes", {CI: steps(b"- run: python3 -X \"dev\" -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("a -W value joined to its flag", {CI: steps(b"- run: python3 -Wignore -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("a -X value of a plain and a quoted part",
              {CI: steps(b"- run: python3 -X pycache_prefix=\"$RUNNER_TEMP/p\" -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("a -W value of a quoted and a plain part",
              {CI: steps(b"- run: python3 -W 'ignore'::Warning -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("a -W value of a plain and a quoted part",
              {CI: steps(b"- run: python3 -W ignore::'Warning' -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("a -X value of a quoted and a plain part, joined to its flag",
              {CI: steps(b"- run: python3 -X\"dev\"x -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("joined flags that end in -X, its value the next word",
              {CI: steps(b"- run: python3 -IX dev -c 'import os; print(os.pardir)'")}, (CI, 5, "os.pardir", "python")),
        fails("joined flags that end in -W, its value the next word",
              {CI: steps(b"- run: python3 -IW ignore -c 'import os; print(os.pardir)'")},
              (CI, 5, "os.pardir", "python")),
        fails("joined flags that end in -X, its value joined to it",
              {CI: steps(b"- run: python3 -IXdev -c 'import os; print(os.pardir)'")}, (CI, 5, "os.pardir", "python")),
        passes("-IX -c takes -c as the value of X", {CI: steps(b"- run: python3 -IX -c 'import os; print(os.pardir)'")},
               CI),
        passes("-IW -c takes -c as the value of W", {CI: steps(b"- run: python3 -IW -c 'import os; print(os.pardir)'")},
               CI),
        passes("-I -c with no climb", {CI: steps(b"- run: python3 -I -c 'print(1)'")}, CI),
        passes("-mfoo takes the rest of its word as a module", {CI: steps(b"- run: python3 -mfoo -c 'x.parents'")}, CI),
        passes("-m foo -c x is no -c body", {CI: steps(b"- run: python3 -m foo -c 'print(os.pardir)'")}, CI),
        *[passes(why % flag, {CI: steps(b"- run: python3 " + flag.encode() + b" 'import os; print(os.pardir)'")}, CI)
          for why, flags in (
              ("%s takes c as the value of its last flag, and a script name follows", ("-Xc", "-Wc")),
              ("%s names the module c", ("-mc", "-Imc")),
              ("%s is the option with a joined value that ends in -c, and a script name follows",
               ("-X-c", "-W-c", "-Xdev-c")),
              ("%s takes dev-W as the value of X, and a script name follows", ("-Xdev-W ignore -c",)),
              ("%s takes the rest of its word as the code, and the quoted text is an argument", ("-cc", "-cI -c")),
              ("%s: the value is read whole and a script name follows, whose argument the -c is",
               ("-X ${{ runner.temp }} x.py -c", "-X p=$(a b) x.py -c")))
          for flag in flags],
        *[fails(why % flag, {CI: steps(b"- run: python3 " + flag.encode() + b" -c 'import os; print(os.pardir)'")},
                (CI, 5, "os.pardir", "python"))
          for why, flags in (
              ("in %s -c, the value is the next word whole, though it starts with -, and the -c body runs",
               ("-X -c", "-IX -c", "-W -c", "-W -I", "-X -", "-X --")),
              ("in %s -c, the joined value starts with -, and the -c body runs", ("-X-c", "-W-I")),
              ("in %s -c, the value is read whole, and the -c body runs",
               ("-X pycache_prefix=${{ runner.temp }}/p", "-X pycache_prefix=${RUNNER_TEMP}/p",
                "-X pycache_prefix=$(mktemp -d)", "-X pycache_prefix=a,b", "-X pycache_prefix=$RUNNER_TEMP/p",
                "-X pycache_prefix=$(echo $HOME)", "-X pycache_prefix=${X:-$(pwd)}",
                "-X pycache_prefix=$(dirname $(pwd))",
                "-X pycache_prefix=$(mktemp -d -p \"$RUNNER_TEMP\")", "-X pycache_prefix=${X:-$RUNNER_TEMP}",
                "-X pycache_prefix=${{ format('{0}', runner.temp) }}",
                "-X pycache_prefix=$(dirname $(mktemp -d -p \"$RUNNER_TEMP\"))", "-X int_max_str_digits=$((4300*2))",
                "-X pycache_prefix=`mktemp -d`", "-X pycache_prefix=`mktemp -d -p \"$RUNNER_TEMP\"`",
                "-X int_max_str_digits=`echo '4300*2' | bc`", "-X pycache_prefix=`dirname $(mktemp -d)`",
                "-X pycache_prefix=${RUNNER_TEMP// /_}/p", "-X pycache_prefix=${{ format('{0}/$p', runner.temp) }}",
                "-X pycache_prefix=$(dirname $(echo $HOME))")))
          for flag in flags],
        *[passes("%s is no python3 -c body" % line, {CI: steps(b"- run: " + line.encode())}, CI)
          for line in ("python3 -X p=$(jq -c .parents f) x.py", "python3 -Xdev;jq -c .parents f",
                       "python3 -Xdev&&jq -c .parents f", "echo $(python3 -Xdev) -c .parents",
                       "echo `python3 -Xdev` -c .parents")],
        passes("a backtick span ends at its line's end, so a span on the next line is no -c body of python3",
               {CI: steps(b"- run: |", b"    a=`python3 -Xdev`", b"    b=`jq -c .parents f`")}, CI),
        fails("a double-quoted -c body with an escaped quote",
              {CI: steps(b"- run: python3 -c \"print(\\\"x\\\"); print(os.pardir)\"")}, (CI, 5, "os.pardir", "python")),
        fails("a single-quoted run on its step's own key line, after the dash's line",
              {CI: steps(b"- name: x", b"  run: 'python3 -c ''import os; os.pardir'''")},
              (CI, 6, "os.pardir", "python")),
        fails("a single-quoted run on its step's own key line in a counted action",
              {ACTION: b"runs:\n  using: composite\n  steps:\n    - shell: bash\n"
                       b"      run: 'python3 -c ''import os; os.pardir'''\n"}, (ACTION, 5, "os.pardir", "python")),
        passes("run: ' in a heredoc of a block scalar is no single-quoted run",
               {CI: steps(b"- run: |", b"    cat > x.yml <<'EOF'", b"    run: 'it''s", b"    EOF",
                          b"    python3 -c '' ; jq .parents f")}, CI),
        passes("run: ' in a folded block scalar of the top-level env is no single-quoted run",
               {CI: b"name: ci\nenv:\n  NOTE: >-\n    run: 'python3 -c ''import os; os.pardir'''\n"
                    b"jobs:\n  a:\n    steps:\n      - run: echo\n"}, CI),
        fails("a single-quoted run: whose value ends like a block key",
              {CI: steps(b"- run: 'python3 -c ''import os; print(os.pardir)'' ; sort -t: | # x'")},
              (CI, 5, "os.pardir", "python")),
        passes("run: ' in a run: | block with a comment is no single-quoted run",
               {CI: steps(b"- run: | # c", b"    run: 'it''s", b"    python3 -c '' ; jq .parents f")}, CI),
        fails("a single-quoted run: at its step's key column, after a sibling key's block scalar",
              {CI: steps(b"- if: >-", b"    github.event_name == 'push'",
                         b"  run: 'python3 -c ''import os; os.pardir'''")}, (CI, 7, "os.pardir", "python")),
        fails("a single-quoted run: in the next item, after a run: block",
              {CI: steps(b"- run: |", b"    echo", b"- run: 'python3 -c ''import os; os.pardir'''")},
              (CI, 7, "os.pardir", "python")),
        fails("a single-quoted run: after a sibling key's block scalar, three spaces after the dash",
              {CI: steps(b"-   if: >-", b"      github.event_name == 'push'",
                         b"    run: 'python3 -c ''import os; os.pardir'''")},
              (CI, 7, "os.pardir", "python")),
        fails("a single-quoted run: after a dashless key's block scalar, at that key's column",
              {CI: steps(b"- name: x", b"  if: >-", b"    github.event_name == 'push'",
                         b"  run: 'python3 -c ''import os; os.pardir'''")}, (CI, 8, "os.pardir", "python")),
        passes("run: ' in a block scalar past a blank line is no single-quoted run",
               {CI: steps(b"- if: >-", b"    a", b"", b"    run: 'python3 -c ''import os; os.pardir'''",
                          b"  run: echo x")}, CI),
        passes("run: ' in a block scalar one column past its key is no single-quoted run",
               {CI: steps(b"- if: >-", b"   run: 'python3 -c ''import os; os.pardir'''", b"  run: echo x")}, CI),
        fails("a shell: python step's run: block past a blank line",
              {CI: steps(b"- shell: python", b"  run: |", b"    import os", b"", b"    print(os.pardir)")},
              (CI, 9, "os.pardir", "python")),
        fails("a shell: python step whose run: key follows a blank line",
              {CI: steps(b"- shell: python", b"", b"  run: |", b"    import os; print(os.pardir)")},
              (CI, 8, "os.pardir", "python")),
        fails("a shell: python step's run: block one column past its key",
              {CI: steps(b"- shell: python", b"  run: |", b"   import os; print(os.pardir)")},
              (CI, 7, "os.pardir", "python")),
        passes("run: ' in a counted Markdown file is no single-quoted run",
               {".github/actions/ci-x/README.md": b"Example:\n\nrun: 'python3 -c ''import os; os.pardir'''\n"},
               ".github/actions/ci-x/README.md"),
        passes("an unclosed double-quoted body that ends at a backslash, in a single-quoted run",
               {CI: steps(b"- run: 'python3 -c \"print(1) \\'")}, CI),
        passes("run: ' in a YAML comment is no single-quoted run",
               {CI: steps(b"- run: echo", b"# run: 'python3 -c ''import os; os.pardir'''")}, CI),
        fails("a single-quoted run whose -c body ends at its climb",
              {CI: steps(b"- run: 'python3 -c ''import os; os.pardir'''")}, (CI, 5, "os.pardir", "python")),
        fails("a single-quoted run after two spaces", {CI: steps(b"- run:  'python3 -c ''import os; os.pardir'''")},
              (CI, 5, "os.pardir", "python")),
        fails("a single-quoted run over two lines",
              {CI: steps(b"- run: 'python3 -c ''import os;", b"    os.pardir'''")}, (CI, 6, "os.pardir", "python")),
        fails("F1", {CI: job(b"uses: ./.github/workflows/only.yml")}, (CI, 4, only, "outside")),
        fails("F2 a quoted key", {CI: job(b"\"uses\": ./.github/workflows/only.yml")}, (CI, 4, only, "outside")),
        fails("F2 a quoted path", {CI: job(b"uses: \"./.github/workflows/only.yml\"")}, (CI, 4, only, "outside")),
        fails("F3 a folded scalar", {CI: job(b"uses: >-", b"  ./.github/workflows/only.yml")},
              (CI, 5, only, "outside")),
        fails("F3 the next line", {CI: job(b"uses:", b"  ./.github/workflows/only.yml")}, (CI, 5, only, "outside")),
        fails("F4", {CI: b"name: ci\nenv:\n  CALL: &c ./.github/workflows/only.yml\njobs:\n  a:\n    uses: *c\n"},
              (CI, 3, only, "outside")),
        fails("F5", {CI: b"name: ci\njobs:\n  a: {uses: ./.github/workflows/only.yml}\n"}, (CI, 3, only, "outside")),
        fails("F6 a checkout's action", {CI: steps(b"- uses: ./head/buck2/act")}, (CI, 5, "./head/buck2/act", "local")),
        fails("F6 workflow_steps/", {CI: steps(b"- uses: ./workflow_steps/x")}, (CI, 5, "./workflow_steps/x", "local")),
        fails("F6 tools/", {CI: steps(b"- uses: ./tools/y")}, (CI, 5, "./tools/y", "local")),
        fails("F6 a quoted key", {CI: steps(b"- \"uses\": ./tools/y")}, (CI, 5, "./tools/y", "local")),
        fails("F6 an anchor", {CI: b"name: ci\nenv:\n  A: &a ./tools/y\njobs:\n  a:\n    steps:\n      - uses: *a\n"},
              (CI, 3, "./tools/y", "local")),
        fails("F7", {CI: job(b"uses: " + repo.encode())}, (CI, 4, repo, "repository"), (CI, 4, repo, "outside")),
        fails("F7 in other letter case", {CI: job(b"uses: Acme/PROOFS/.github/workflows/only.yml@" + SHA.encode())},
              (CI, 4, "Acme/PROOFS/.github/workflows/only.yml@" + SHA, "repository"),
              (CI, 4, "Acme/PROOFS/.github/workflows/only.yml@" + SHA, "outside")),
        fails("F8 a path", {CI: steps(b"- uses: acme/proofs/dev/x/build@" + SHA.encode())},
              (CI, 5, "acme/proofs/dev/x/build@" + SHA, "repository")),
        fails("F8 the root", {CI: steps(b"- uses: acme/proofs@" + SHA.encode())},
              (CI, 5, "acme/proofs@" + SHA, "repository")),
        fails("F8 in other letter case", {CI: steps(b"- uses: ACME/Proofs/dev/x@" + SHA.encode())},
              (CI, 5, "ACME/Proofs/dev/x@" + SHA, "repository")),
        fails("F8 an anchor", {CI: b"name: ci\nenv:\n  R: &r acme/proofs/dev/x@" + SHA.encode()
                                   + b"\njobs:\n  a:\n    steps:\n      - uses: *r\n"},
              (CI, 3, "acme/proofs/dev/x@" + SHA, "repository")),
        fails("F8 the next line", {CI: steps(b"- uses: >-", b"    acme/proofs/dev/x@" + SHA.encode())},
              (CI, 6, "acme/proofs/dev/x@" + SHA, "repository")),
        fails("F9", {CI: job(b"uses: acme/tools/.github/workflows/x.yml@" + SHA.encode())},
              (CI, 4, "acme/tools/.github/workflows/x.yml@" + SHA, "outside")),
        fails("F10 a workflow's helper", {CI: steps(b"- run: python3 head/.github/workflows/helper.py")},
              (CI, 5, "head/.github/workflows/helper.py", "outside")),
        fails("F10 a file of .github", {CI: steps(b"- run: cat head/.github/rekey-window")},
              (CI, 5, "head/.github/rekey-window", "outside")),
        fails("F10 a script of .github", {CI: steps(b"- run: python3 head/.github/proof-index.py")},
              (CI, 5, "head/.github/proof-index.py", "outside")),
        fails("F11 a working-directory",
              {CI: steps(b"- working-directory: head/.github", b"  run: bash scripts/ci/big.sh")},
              (CI, 5, "head/.github", "outside")),
        fails("F11 a cd", {CI: steps(b"- run: cd head/.github && bash scripts/x.sh")},
              (CI, 5, "head/.github", "outside")),
        fails("F11 a variable", {CI: steps(b"- env: {G: head/.github}", b"  run: bash \"$G/scripts/x.sh\"")},
              (CI, 5, "head/.github", "outside")),
        fails("F12 workflows-old", {CI: steps(b"- run: bash head/.github/workflows-old/x.sh")},
              (CI, 5, "head/.github/workflows-old/x.sh", "outside")),
        fails("F12 workflows.d", {CI: steps(b"- run: bash head/.github/workflows.d/x.sh")},
              (CI, 5, "head/.github/workflows.d/x.sh", "outside")),
        fails("F12 ci-old", {CI: steps(b"- run: bash head/.github/scripts/ci-old/x.sh")},
              (CI, 5, "head/.github/scripts/ci-old/x.sh", "outside")),
        fails("F12 ci$V", {CI: steps(b"- run: bash head/.github/scripts/ci$V/x.sh")},
              (CI, 5, "head/.github/scripts/ci$V/x.sh", "outside")),
        fails("F13", {CI: steps(b"- run: printf '%s' \"a\\n.github/scripts/pr/big.sh\"")},
              (CI, 5, "a\\n.github/scripts/pr/big.sh", "outside")),
        fails("F14", {CI: steps(b"- run: true", b"# see .github/scripts/pr/x.sh")},
              (CI, 6, ".github/scripts/pr/x.sh", "outside")),
        fails("F15 in a run", {CI: steps(b"- run: bash head/.github/scripts/ci/../big.sh")},
              (CI, 5, "head/.github/scripts/ci/../big.sh", "dotdot")),
        fails("F15 from the action path", {ACTION: action(b"bash \"$GITHUB_ACTION_PATH/../../scripts/big.sh\"")},
              (ACTION, 6, "$GITHUB_ACTION_PATH/../../scripts/big.sh", "dotdot")),
        fails("F16 dirname of $0", {RUN: script(b"source \"$(dirname \"$0\")/lib.sh\"")}, (RUN, 2, "dirname", "climb")),
        fails("F16 a strip of BASH_SOURCE", {RUN: script(b". \"${BASH_SOURCE%/*}/lib.sh\"")}, (RUN, 2, "%/*", "climb")),
        fails("F16 a strip of the action path", {RUN: script(b"bash \"${GITHUB_ACTION_PATH%/*}/x.sh\"")},
              (RUN, 2, "%/*", "climb")),
        fails("F16 dirname of the action path", {RUN: script(b"bash \"$(dirname \"$GITHUB_ACTION_PATH\")/x.sh\"")},
              (RUN, 2, "dirname", "climb")),
        fails("F16 dirname of the action path's expression",
              {ACTION: action(b"bash \"$(dirname \"${{ github.action_path }}\")/x.sh\"")},
              (ACTION, 6, "dirname", "climb")),
        fails("F16 dirname of the action path's expression in other letter case",
              {ACTION: action(b"bash \"$(dirname \"${{ GitHub.Action_Path }}\")/x.sh\"")},
              (ACTION, 6, "dirname", "climb")),
        fails("F16 a strip on a line with $0", {RUN: script(b"bash \"${d%/*}/x.sh\" \"$0\"")},
              (RUN, 2, "%/*", "climb")),
        fails("F16 a longest strip on a line with $0", {RUN: script(b"bash \"${d%%/*}/x.sh\" \"$0\"")},
              (RUN, 2, "%%/*", "climb")),
        fails("F16 a strip on a line with a .github token",
              {RUN: script(b"bash \"${d%/*}/x.sh\" head/.github/scripts/ci/y.sh")}, (RUN, 2, "%/*", "climb")),
        fails("F16 dirname of a .github path", {RUN: script(b"cd \"$(dirname head/.github/scripts/ci/x.sh)\"")},
              (RUN, 2, "dirname", "climb")),
        fails("F16 a strip of ${0", {RUN: script(b". \"${0%/*}/lib.sh\"")}, (RUN, 2, "%/*", "climb")),
        *python_rows(),
        fails("F18, a STALL_GUARD one byte different from workflow-size.yml's", {CI: same.replace(b"why=;", b"why=:")},
              (CI, 5, GUARD_TOKEN, "outside")),
        fails("F19 a near miss of a workflow", {CI: job(b"uses: ./.github/workflows/fetch-drafts.yml.bak")},
              (CI, 4, "./.github/workflows/fetch-drafts.yml.bak", "outside")),
        fails("F19 a near miss in a run", {CI: steps(b"- run: cat head/.github/workflows/fetch-drafts.ymlx")},
              (CI, 5, "head/.github/workflows/fetch-drafts.ymlx", "outside")),
        fails("F20", {CI: steps(b"- run: d=head/.github/scripts/ci; bash \"${d%/*}/pr/x.sh\"")},
              (CI, 5, "%/*", "climb")),
        fails("F20 a strip of a named segment",
              {CI: steps(b"- run: d=head/.github/scripts/ci; bash \"${d%/ci}/pr/x.sh\"")}, (CI, 5, "%/ci", "climb")),
        fails("F21", {CI: steps(b"- run: ls \"$(dirname head/.github/scripts/ci)\"")}, (CI, 5, "dirname", "climb")),
        fails("F22", {ACTION: action(b"bash \"$(dirname \"$(dirname \"$GITHUB_ACTION_PATH/run.sh\")\")/x.sh\"")},
              (ACTION, 6, "dirname", "climb")),
        fails("a \\t escape starts a judged text", {CI: steps(b"- run: printf 'a\\t.github/scripts/pr/x.sh'")},
              (CI, 5, "a\\t.github/scripts/pr/x.sh", "outside")),
        fails("the scripts' folder in other letter case", {CI: steps(b"- run: bash head/.GitHub/scripts/ci/x.sh")},
              (CI, 5, "head/.GitHub/scripts/ci/x.sh", "outside")),
        fails("an action folder in other letter case", {CI: steps(b"- uses: ./.github/actions/CI-x")},
              (CI, 5, "./.github/actions/CI-x", "outside")),
        fails("an action folder by a variable", {CI: steps(b"- run: bash head/.github/actions/ci-$X/a.sh")},
              (CI, 5, "head/.github/actions/ci-$X/a.sh", "outside")),
        fails("an action folder whose name the judged folder part does not take, by its uses:",
              {CI: steps(b"- uses: ./.github/actions/ci-x+y"), ".github/actions/ci-x+y/action.yml": b"runs: {}\n"},
              (CI, 5, "./.github/actions/ci-x+y", "outside")),
        fails("dirname of __file__ in Python", {PY: b"import os\nhere = os.path.dirname(__file__)\n"},
              (PY, 2, "dirname", "climb")),
        *[passes("a Python climb in %s, which is no Python text" % where, files, path)
          for text in (b"echo p.parents[1]", b"echo os.pardir", b"echo sys.argv[0]")
          for where, files, path in (("a shell script: " + text.decode(), {RUN: script(text)}, RUN),
                                     ("a run: " + text.decode(), {CI: steps(b"- run: " + text)}, CI))],
        passes("a shell: python step's key after its run: block, at the step's key column, is no Python text",
               {CI: steps(b"- shell: python", b"  run: |", b"    print(1)", b"  name: jq .parents f")}, CI),
        fails("a second copy of the guard under a job's env",
              {CI: top + b"jobs:\n  a:\n    env:\n      STALL_GUARD: >-\n    "
                   + GUARD_VALUE.replace(b"\n    ", b"\n        ")}, (CI, 12, GUARD_TOKEN, "outside")),
        fails("a guard where workflow-size.yml holds none", {CI: top, SIZE: b"name: workflow-size\njobs: {}\n"},
              (CI, 5, GUARD_TOKEN, "outside")),
        passes("a STALL_GUARD line in another env key's block scalar, before the guard", {CI: nested}, CI),
        ("a ci.yml of the cap with the guard's text in it", {CI: padded(same, CAP)}, ("pass", {CI: CAP})),
        fails("a ci.yml one byte over the cap with the guard's text in it", {CI: padded(same, CAP + 1)},
              (CI, None, str(CAP + 1), "cap")),
        ("T8, a ci.yml of the cap", {CI: padded(job(b"uses: ./.github/actions/ci-x"), CAP)}, ("pass", {CI: CAP})),
        fails("T8, a ci.yml one byte over the cap", {CI: padded(job(b"uses: ./.github/actions/ci-x"), CAP + 1)},
              (CI, None, str(CAP + 1), "cap")),
        fails("T1 in the scripts' folder", {CI: job(b"name: a"), ".github/scripts/ci/blob": BIG},
              (".github/scripts/ci/blob", None, "100000", "cap")),
        fails("T2, no ci.yml", {".github/scripts/ci/x.sh": BIG}, (".github/scripts/ci/x.sh", None, "100000", "cap")),
        fails("a file of the folders one byte over the cap",
              {CI: job(b"name: a"), ".github/actions/ci-x/a.txt": b"x" * (CAP + 1)},
              (".github/actions/ci-x/a.txt", None, str(CAP + 1), "cap")),
        fails("a ci.yml over the cap beside another file over the cap",
              {CI: padded(job(b"name: a"), CAP + 1), ".github/scripts/ci/big": BIG},
              (CI, None, str(CAP + 1), "cap"), (".github/scripts/ci/big", None, "100000", "cap")),
        fails("a file over the cap fails on its size before its text is read",
              {".github/scripts/ci/x.sh": padded(named, CAP + 1)},
              (".github/scripts/ci/x.sh", None, str(CAP + 1), "cap")),
        fails("a file of the cap is read", {".github/scripts/ci/x.sh": padded(named, CAP)},
              (".github/scripts/ci/x.sh", 1, "head/.github/scripts/pr/x.sh", "outside")),
        passes("a workflow that ci.yml calls, of the cap, whose own paths are not judged",
               {CI: job(b"uses: ./" + FETCH.encode()), FETCH: padded(named, CAP)}, CI, FETCH),
        fails("a workflow that ci.yml calls, one byte over the cap",
              {CI: job(b"uses: ./" + FETCH.encode()), FETCH: padded(named, CAP + 1)},
              (FETCH, None, str(CAP + 1), "cap")),
        fails("a git tree with no .github is no head checkout, so the count of nothing fails",
              {SIZE: None, "README.md": b"x\n"}, (None, None, ".github/workflows", "no-workflows")),
        fails("a git tree whose .github holds no workflows folder is no head checkout",
              {SIZE: None, RUN: b"echo x\n"}, (None, None, ".github/workflows", "no-workflows")),
        ("a .github/workflows with no ci.yml counts nothing", {".github/workflows/other.yml": b"name: x\n"},
         ("pass", {})),
        *native_rows(),
    ]


class Table(unittest.TestCase):
    def test_each_row_of_the_case_table(self):
        rows = table()
        names = [name for name, _, _ in rows]
        self.assertEqual(len(names), len(set(names)), names)
        store = Store(self, [tree(files) for _, files, _ in rows])
        for (name, _, want), repo in zip(rows, store.repos):
            with self.subTest(row=name):
                self.assertEqual(outcome(repo), want)


def head_patterns():
    """The head checkout's sparse-checkout lines in workflow-size.yml, read from its text: the block scalar of the
    checkout step whose path is head."""
    with open(SIZE_YML, encoding="utf-8") as f:
        text = f.read()
    found = re.search(r"\n( +)path: head\n(?:\1\S.*\n)*?\1sparse-checkout: \|\n((?:\1 +\S.*\n)+)", text)
    return found.group(2).split()


class Checkout(unittest.TestCase):
    """The tree rows, in clones made as actions/checkout v4.2.2 makes the job's head checkout: from a file source that
    allows a filter, --filter=blob:none --depth 1 --no-checkout, then sparse-checkout set --no-cone with the patterns of
    workflow-size.yml's head checkout, then a checkout."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.dir = temp.name
        self.source = os.path.join(self.dir, "source.git")
        os.mkdir(self.source)
        git(self.source, "init", "-q", "--bare")
        git(self.source, "config", "uploadpack.allowFilter", "true")

    def clones(self, cases):
        """A clone of each tree of CASES ((tree, patterns)), checked out sparse by its patterns."""
        fast_import(self.source, [files for files, _ in cases])
        made = []
        for n, (_, patterns) in enumerate(cases, 1):
            clone = os.path.join(self.dir, "c%d" % n)
            git(self.dir, "clone", "-q", "--filter=blob:none", "--depth", "1", "--no-checkout", "--branch", "t%d" % n,
                "file:" + "//" + self.source, clone)
            git(clone, "sparse-checkout", "set", "--no-cone", *patterns)
            git(clone, "checkout", "-q", "--force", "-B", "t%d" % n, "origin/t%d" % n)
            made.append(clone)
        return made

    def test_t3_a_link_fails_wherever_it_hides_what_the_count_reads(self):
        """T3: a link at .github, .github/scripts, .github/actions, .github/workflows, ci.yml, a workflow that it may
        call, a dedicated folder or below one, each read from the git tree whatever the checkout's patterns.  A link
        outside those places, as in .github/scripts/pr/, is no file the count reads."""
        base = {CI: job(b"uses: ./.github/actions/ci-x"), ACTION: b"runs: {using: node20}\n"}
        places = (".github", ".github/scripts", ".github/actions", ".github/workflows", CI, NATIVE, FETCH,
                  ".github/scripts/ci", ".github/actions/ci-x", ".github/scripts/ci/lib.sh")
        trees = []
        for place in places:
            files = {path: body for path, body in tree(base).items()
                     if not (path == place or path.startswith(place + "/"))}
            files[place] = Link(b"elsewhere")
            trees.append(files)
        trees.append(tree(dict(base, **{".github/scripts/pr/l": Link(b"elsewhere")})))
        clones = self.clones([(files, head_patterns()) for files in trees])
        for place, clone in zip(places, clones):
            with self.subTest(link=place):
                self.assertEqual(outcome(clone), ("fail", [(place, None, "120000", "link")]))
        self.assertEqual(outcome(clones[-1]), ("pass", {CI: len(base[CI]), ACTION: len(base[ACTION])}))

    def test_t4_a_dedicated_folder_is_a_tree_of_blobs(self):
        """T4: a file at a dedicated folder's path, in either kind, and a submodule at or in one."""
        base = tree({CI: job(b"name: a")})
        cases = ((".github/scripts/ci", b"x\n", "100644", "no-tree"),
                 (".github/actions/ci-x", b"x\n", "100644", "no-tree"),
                 (".github/scripts/ci/sub", Gitlink(SHA), "160000", "submodule"),
                 (".github/actions/ci-sub", Gitlink(SHA), "160000", "submodule"))
        clones = self.clones([(dict(base, **{path: body}), head_patterns()) for path, body, _, _ in cases])
        for (path, _, mode, rule), clone in zip(cases, clones):
            with self.subTest(path=path):
                self.assertEqual(outcome(clone), ("fail", [(path, None, mode, rule)]))

    def test_t5_a_blob_the_clone_lacks_fails_naming_it_and_is_never_fetched(self):
        """T5: a narrower pattern than the job's leaves the folders' blobs out of the clone, so the count fails, naming
        each, and fetches none (a lazy fetch from the file source would succeed).  The job's own patterns fetch them,
        and the same tree passes."""
        files = tree({CI: job(b"uses: ./.github/actions/ci-x"), ACTION: b"runs: {}\n",
                      ".github/scripts/ci/x.sh": b"echo x\n"})
        narrow, whole = self.clones([(files, ["/.github/workflows/"]), (files, head_patterns())])
        oid = git(narrow, "rev-parse", "HEAD:.github/scripts/ci/x.sh")
        action_oid = git(narrow, "rev-parse", "HEAD:" + ACTION)
        self.assertEqual(outcome(narrow), ("fail", [(ACTION, None, action_oid, "missing"),
                                                    (".github/scripts/ci/x.sh", None, oid, "missing")]))
        no_fetch = dict(os.environ, GIT_NO_LAZY_FETCH="1")
        self.assertNotEqual(subprocess.run(["git", "-C", narrow, "cat-file", "-e", oid], env=no_fetch).returncode, 0,
                            "the count fetched the blob")
        self.assertEqual(subprocess.run(["git", "-C", narrow, "cat-file", "-e", oid], capture_output=True).returncode,
                         0, "a lazy fetch from the source fails, so this case shows nothing")
        self.assertEqual(outcome(whole), ("pass", {CI: len(files[CI]), ACTION: 9, ".github/scripts/ci/x.sh": 7}))

    def test_a_workflow_size_yml_blob_the_clone_lacks_fails_naming_it(self):
        """A pattern that leaves .github/workflows/ out: the blobs of workflow-size.yml and ci.yml fail as
        missing, in this order."""
        files = tree({CI: job(b"name: a"), ".github/scripts/ci/x.sh": b"echo x\n"})
        clone, = self.clones([(files, ["/.github/scripts/"])])
        self.assertEqual(outcome(clone), ("fail", [(SIZE, None, git(clone, "rev-parse", "HEAD:" + SIZE), "missing"),
                                                   (CI, None, git(clone, "rev-parse", "HEAD:" + CI), "missing")]))

    def test_the_job_s_head_checkout_holds_each_blob_that_the_count_reads(self):
        """A blob in each place where the count reads one: workflow-size.yml, ci.yml, the scripts' folder, a scripts
        folder whose name only starts with ci, an action's folder and a folder below it.  The clone that the job's
        patterns make holds each, so the count, with lazy fetch off, reads every one and passes."""
        version = tuple(int(n) for n in re.search(r"(\d+)\.(\d+)", git(self.dir, "--version")).groups())
        if version < (2, 44):
            self.skipTest("git %d.%d ignores GIT_NO_LAZY_FETCH, which git 2.44 and later honour, so the count fetches "
                          "each blob that the clone lacks, and a pattern that leaves one out passes" % version)
        files = tree({CI: job(b"uses: ./.github/actions/ci-x"), ACTION: b"runs: {}\n", RUN: b"echo x\n",
                      ".github/scripts/ci-lint/a.sh": b"echo a\n", ".github/actions/ci-x/lib/b.sh": b"echo b\n"})
        clone, = self.clones([(files, head_patterns())])
        self.assertEqual(outcome(clone), ("pass", {path: len(body) for path, body in files.items() if path != SIZE}))


class Repository(unittest.TestCase):
    def test_t6_no_github_repository_fails_with_one_message(self):
        store = Store(self, [tree({CI: job(b"uses: acme/proofs/dev/x@" + SHA.encode())})])
        self.assertEqual(outcome(store.repos[0], {}), ("fail", [(None, None, "GITHUB_REPOSITORY", "no-repository")]))
        rc, out = run(store.repos[0], GITHUB_REPOSITORY="")
        self.assertEqual((rc, len(errors(out))), (1, 1), out)

    def test_the_native_workflow_s_call_never_passes_without_a_repository(self):
        """Unset or empty, GITHUB_REPOSITORY makes no value the native workflow's, neither the call that names this
        repository nor the one that an empty name leaves."""
        store = Store(self, [tree({CI: job(b"uses: " + call.encode()), NATIVE: b"name: native\n"})
                             for call in (NATIVE_CALL, "/" + NATIVE + "@main")])
        for repo in store.repos:
            for environ in ({}, {"GITHUB_REPOSITORY": ""}):
                with self.subTest(repo=os.path.basename(repo), environ=environ):
                    self.assertEqual(outcome(repo, environ),
                                     ("fail", [(None, None, "GITHUB_REPOSITORY", "no-repository")]))


class Step(unittest.TestCase):
    """The module as workflow-size.yml's step runs it."""

    @unittest.skipUnless(shutil.which("jj") and os.path.isfile(os.path.join(
        os.path.dirname(os.path.dirname(HERE)), "dev", "stream", "src", "ossv", "vcs.py")),
        "needs jj and the internal checkout reader")
    def test_a_jj_workspace_counts_the_head_and_refuses_an_oversized_workflow(self):
        store = Store(self, [tree({CI: padded(job(b"name: a"), size)}) for size in (1000, CAP + 1)])
        with tempfile.TemporaryDirectory() as temp:
            for repo, size, expected in zip(store.repos, (1000, CAP + 1), (0, 1)):
                with self.subTest(size=size):
                    git(repo, "branch", "workflow-probe", "HEAD")
                    jj = os.path.join(temp, "jj-%d" % size)
                    subprocess.run(["jj", "git", "clone", "--no-colocate", "--branch", "workflow-probe", repo, jj],
                                   capture_output=True, check=True)
                    self.assertFalse(os.path.lexists(os.path.join(jj, ".git")))
                    checkout = run(repo)
                    self.assertEqual(checkout[0], expected, checkout[1])
                    witness = "%s: %d bytes counted" % (CI, size) if not expected else "%d bytes, over the cap of %d" % (size, CAP)
                    self.assertIn(witness, checkout[1])
                    self.assertEqual(run(jj), checkout)

    def test_an_ambient_git_dir_cannot_replace_the_requested_checkout(self):
        store = Store(self, [tree({CI: padded(job(b"name: a"), size)}) for size in (1000, CAP + 1)])
        small, large = store.repos
        checkout = run(large)
        self.assertEqual(checkout[0], 1, checkout[1])
        self.assertIn("%d bytes, over the cap of %d" % (CAP + 1, CAP), checkout[1])
        self.assertEqual(run(large, GIT_DIR=os.path.join(small, ".git")), checkout)

    def test_a_pass_names_the_git_version_and_each_file_counted(self):
        store = Store(self, [tree({CI: job(b"uses: ./.github/actions/ci-x"), ACTION: b"runs: {}\n"})])
        rc, out = run(store.repos[0])
        self.assertEqual(rc, 0, out)
        version = subprocess.run(["git", "--version"], capture_output=True, text=True).stdout.strip()
        self.assertEqual(out.splitlines(), [
            "the head's git tree and blobs, read by %s with lazy fetch off" % version,
            ".github/workflows/ci.yml: 53 bytes counted",
            ".github/actions/ci-x/action.yml: 9 bytes counted",
            "each of these files is at most 64000 counted bytes"])

    def test_a_pass_prints_each_path_escaped(self):
        """A name that holds an LF and a workflow command prints as one escaped line, starting no command, and a name
        that is not UTF-8 prints as its escapes."""
        store = Store(self, [tree({CI: job(b"name: a"), ".github/scripts/ci/a\n::warning::x": b"x\n",
                                   ".github/scripts/ci/b\udcfe": b"y\n"})])
        rc, out = run(store.repos[0])
        self.assertEqual(rc, 0, out)
        self.assertEqual(out.splitlines()[1:4], [".github/workflows/ci.yml: 32 bytes counted",
                                                 ".github/scripts/ci/a%0A::warning::x: 2 bytes counted",
                                                 ".github/scripts/ci/b\\udcfe: 2 bytes counted"])

    def test_a_long_run_of_flags_is_read_in_bounded_time(self):
        """A ci.yml under the cap whose one run holds about 12,000 bytes of -W or -X flags before a script: values
        plain, quoted or of both parts, with a comma, or with ${{ x }}, ${x} or $(x) and a bare $y (a plain part that
        could also start a $ part reads each $y two ways), alone or joined after another flag, one value of dashes
        alone, or a launcher word as each value.  A launcher word starts a read of its own, so its runs take time
        quadratic in their length (about half a second at 12,000 bytes in the pod).  So a longer run, which the cap
        allows, can end at the job's own time limit.  The step spends less than 10 s of CPU on each run here, which a
        busy machine does not stretch as it stretches the wall time; its wall time is bounded only to stop a hang."""
        runs = [flag * (12_000 // len(flag)) for flag in (
            b" -Xa", b" -W'x'", b" -X \"a\"", b" -X \"a\"b'c'", b" -X p=${{ runner.temp }}/$GITHUB_RUN_ID",
            b" -X p=${RUNNER_TEMP}/$GITHUB_RUN_ID", b" -X p=$(mktemp -d)/$GITHUB_RUN_ID", b" -X a,b", b" -IX v",
            b" -IXv", b" -IX python3", b" -X python3", b" -W python3", b" -X -python3")] + [b" -X" + b"-" * 12_000]
        store = Store(self, [tree({CI: steps(b"- run: python3" + flags + b" x.py")}) for flags in runs])
        for flags, repo in zip(runs, store.repos):
            with self.subTest(flags=flags[:12]):
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
                rc, out = run(repo, timeout=120)
                after = resource.getrusage(resource.RUSAGE_CHILDREN)
                self.assertEqual((rc, errors(out)), (0, []), out)
                self.assertLess(after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime, 10)

    def test_a_value_s_parts_are_read_in_linear_time(self):
        """Unclosed and repeated value parts at four times the cap, each line starting with one python3: each opener
        repeated in one value after python3 -X, where a part that read on past its own opener, with a bare $ before
        it, would be read again at each $; and -X ${{python3 and -X $(python3 repeated, where such a part, or a bare $
        before { or (, would let each launcher word start a read that crosses every later value.  Each line is read in
        a forked child with a 2 s CPU limit. The wall timeout only stops a hang; scheduling delays cannot
        make a linear read exhaust the CPU limit."""
        size = 4 * CAP
        lines = ["python3 -X " + opener * (size // len(opener)) + " x.py"
                 for opener in ("${{", "${{format('{0}'", "${", "$(", "$((", "$(echo$(", "`")]
        lines += ["python3" + unit * (size // len(unit)) + " x.py" for unit in (" -X ${{python3", " -X $(python3")]
        fork = multiprocessing.get_context("fork")

        def read(line):
            resource.setrlimit(resource.RLIMIT_CPU, (2, 2))
            module()._dash_c(line)

        for line in lines:
            with self.subTest(line=line[:24]):
                child = fork.Process(target=read, args=(line,))
                child.start()
                child.join(120)
                late = child.is_alive()
                if late:
                    child.kill()
                    child.join()
                self.assertEqual((late, child.exitcode), (False, 0))

    def test_each_entry_is_an_error_on_its_file_and_line(self):
        store = Store(self, [tree({CI: job(b"uses: ./.github/workflows/only.yml"),
                                   ".github/scripts/ci/l": Link(b"elsewhere")})])
        rc, out = run(store.repos[0])
        self.assertEqual(rc, 1, out)
        self.assertEqual([e.split("::")[1] for e in errors(out)],
                         ["error file=.github/scripts/ci/l", "error file=.github/workflows/ci.yml,line=4"])
        self.assertIn("./.github/workflows/only.yml", errors(out)[1])

    def test_an_error_escapes_its_file_and_message_as_a_workflow_command(self):
        """A path that holds an LF, a CR, a comma, a colon and a percent sign: file= escapes each, the message escapes
        the LF, the CR and the percent sign, so the annotation stays one line and names the file whole."""
        path = ".github/scripts/ci/a\nb\rc,d:e%f.sh"
        store = Store(self, [tree({path: b"bash head/.github/scripts/pr/x.sh\n"})])
        rc, out = run(store.repos[0])
        self.assertEqual((rc, len(errors(out))), (1, 1), out)
        self.assertTrue(errors(out)[0].startswith(
            "::error file=.github/scripts/ci/a%0Ab%0Dc%2Cd%3Ae%25f.sh,line=1::.github/scripts/ci/a%0Ab%0Dc,d:e%25f.sh "
            "line 1: head/.github/scripts/pr/x.sh names "), out)

    def test_a_file_over_the_cap_is_one_error_that_names_both_sizes(self):
        store = Store(self, [tree({CI: padded(job(b"name: a"), CAP + 1)})])
        rc, out = run(store.repos[0])
        self.assertEqual((rc, len(errors(out))), (1, 1), out)
        self.assertIn("64001 bytes, over the cap of 64000", errors(out)[0])

    def test_a_folder_that_is_no_git_checkout_fails_with_one_git_entry(self):
        with tempfile.TemporaryDirectory() as folder:
            os.makedirs(os.path.join(folder, ".github", "workflows"))
            ceiling = os.path.dirname(folder)
            with unittest.mock.patch.dict(os.environ, GIT_CEILING_DIRECTORIES=ceiling):
                verdict, entries = outcome(folder)
            rc, out = run(folder, GIT_CEILING_DIRECTORIES=ceiling)
        self.assertEqual((verdict, [entry[3] for entry in entries]), ("fail", ["git"]))
        self.assertEqual((rc, len(errors(out))), (1, 1), out)


if __name__ == "__main__":
    unittest.main()
