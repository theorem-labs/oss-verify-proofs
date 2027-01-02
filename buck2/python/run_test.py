#!/usr/bin/env python3
"""The command of a tool test action, run by its environment's interpreter, `<env>/bin/python3 -B run_test.py ...`.

usage: run_test.py --cwd CWD --path P... --out OUT [--env NAME=VALUE...] [--bin DIR]... [--tree DIR LAYS]
                   [--outside PATH...] [--pack ARCHIVE...] [--objects SHA256|- ARCHIVE DEST]...
                   [--refs FILE] [--anchor ARCHIVE RECORD MODULE] [--work-tree DIR] [--run-input KIND FILE DEST]...
                   [--part LO HI] [--only ID... | --without ID...] [--skip-reasons FILE] [--order FILE] [--whole-tree]
                   [--timeout S | --running FILE] -- OPTIONS... TEST

The paths of its own options are relative to the folder where it starts; OPTIONS and TEST are pytest's, run from CWD.
The test and each process that it starts see only these variables, the same in an agent's action and in CI's: HOME
and TMPDIR, new folders; TZ=UTC, LANG=C.UTF-8, PYTHONHASHSEED=0, OSSV_TEST_ACTION=1, COLUMNS=80 and LINES=24;
PYTHONPYCACHEPREFIX, the new folder pycache in that TMPDIR, so that each Python that the test starts writes its
bytecode there, where the action's later processes read it, and none beside a source, while pytest's own process,
under -B, writes there only the test files that it rewrites for pytest-xdist's workers; with --whole-tree
OSSV_WHOLE_TREE=1, so that a test can tell an internal tree in its action,
which holds no local configuration file of the CI command; PYTHONPATH, the --path folders, which lead its own sys.path
too; PATH, a new folder whose python3 and python are shims that exec the environment's interpreter, the environment's
bin/, each --bin DIR as an absolute path in the order given, and then the system's folders, or then the value of
--env PATH, so that a child's python3 and python are the environment's and a program that an outside row lays, which
no image holds, is found by name; and each other --env value. A process started through a shim gets the environment
that its caller gave and no variable more: the shim is a Python program, since /bin/sh sets PWD, and it execs the
interpreter with the environment that /proc/self/environ gives, since the Python that runs the shim sets LC_CTYPE where
it starts in the C locale (PEP 538). sys.executable is that python3 shim, in pytest's process and in each pytest-xdist
worker (--ossv-python of this module as a plugin): the interpreter finds the environment by the pyvenv.cfg beside it,
which a link to it from another folder lacks, so a test's link to sys.executable in a folder of its own, a `#!` line of
it and multiprocessing's spawn run the environment's interpreter through the shim.

With pytest-xdist's -n above 1, pytest's own process rewrites each Python file that pytest's arguments name before
xdist starts the workers (pytest_sessionstart): pytest's rewrite of the file's asserts, with the run's configuration,
written to the file under PYTHONPYCACHEPREFIX where pytest's import hook of each worker reads it. The workers start
together, and each would otherwise rewrite the file itself, which costs each of them seconds on a file of thousands
of lines. A file that does not parse is left to the workers, which report it as pytest does.

With --tree DIR LAYS, DIR the tree's root, each regular file under DIR without its owner's write bit, as the build
service lays an action's inputs, is replaced before anything is laid by a copy with its bytes and its mode and that bit
(checkout_like), so that a test copies and writes the tree's files as it does a checkout's. A folder buck-out right
under DIR, which holds the action's environment and blobs where DIR is the action's own folder, is left as it is, and so
is each --outside PATH, an outside row's file or folder under DIR: no checkout holds one and no test writes one, and a
copy of an unpacked release, thousands of files, costs an action tens of seconds.

Each --pack ARCHIVE, a set of the tree's files that pack.py wrote, is unpacked into DIR by the image's tar after that
copy and before anything else is laid, in the order given: each file with the mode that the archive gives it and the
time of its unpack, as the copies have theirs, and with no copy of its own, since it is written new. A file that DIR
already holds, laid by the action itself or by an earlier --pack, is kept as it is: a pack of the facts holds an empty
stand-in where the target's own entry lays the real file. An archive that tar cannot unpack exits 1, naming it.

Each --objects archive is checked and laid by git_objects.lay, every commit of it, before pytest runs: a set's
archive at DEST/<SHA256>, after which DEST/commits.tsv holds a line `<commit>\t<sha256>` for each commit laid in DEST,
and the run's own archive (`-`) at DEST, with the refs of --refs FILE, whose lines are `<ref> <commit>`. An archive
of another tree exits 1, naming the object. With --anchor, the run's own archive and the anchor's ARCHIVE are laid
as one set of objects, an object that both hold with other bytes refused, and then MODULE, history_inputs.py, stops
the run where RECORD does not cover the history that the tree's rows read (its stop_if_uncovered over its tree_rows
of the work tree, else of CWD). With --work-tree DIR, DIR/.git names the run's own repository, which is then no bare
repository, so that git finds DIR as its work tree; with --anchor too, its index is read from HEAD.

Each --run-input is laid at DEST before pytest runs: a base, head or tree archive (run_inputs.py) unpacked into the
folder DEST, a member that would leave it refused, and a file of any FILES kind copied to DEST.

With --order FILE, whose lines are work units as gen.py's order_of writes them, the plugin sorts the collected cases by
the line of their unit, each unit's cases in the order of collection and the cases of a unit of no line last, and
pytest-xdist deals the units in that order (--no-loadscope-reorder) rather than by their number of cases. A case's unit
is, under --dist loadgroup, `@` and the names of its xdist_group marks sorted and joined by `_`, as pytest-xdist writes
its group, or else its case_key; under --dist loadscope, its case_key less its last `::` part.

The plugin listed_folders.py holds each listing of a folder of the tree by the test to what its declarations lay, the
lines of the file LAYS of --tree. A listing that does not stand fails its case, and is a line `listed_folders: ...` on
stderr after pytest has ended.

The case set, the skip reasons and the order go to pytest as options of the plugins, so that each pytest-xdist worker,
which builds its configuration from the arguments alone, applies them. On pytest's exit 0, OUT gets `pass` and a
sorted line for each test, `NODEID\tpassed` or `NODEID\tskipped\tREASON`, and `NODEID [SUBTEST]\tskipped\tREASON` for
each declared subtest skip; otherwise run_test.py writes nothing and exits with pytest's status. With --timeout S,
run_test.py starts itself again with --running FILE in a process group of its own, which it ends S seconds after its own
start. It then exits 1 and says on stderr which cases still ran and for how long: the process that runs pytest adds to
FILE a line `<seconds of the monotonic clock> CASE`, by the case's key (case_key.py), at the start of each case and
`- CASE` at its end. That process ends with run_test.py too, should the service kill run_test.py alone.
"""

import argparse
import ctypes
import importlib.util
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import time


def still_running(path):
    """{case key: when it started} of the cases that the file of --running at path starts and does not end."""
    found = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            mark, _, case = line.rstrip("\n").partition(" ")
            if mark == "-":
                found.pop(case, None)
            else:
                found[case] = float(mark)
    return found


PR_SET_PDEATHSIG = 1   # <linux/prctl.h>

TIMED_OUT = """\
run_test.py: %s timed out after %g s; its process group was ended.
%s
A case that ran for most of that time hangs. If the file only grew, add a row `<case><TAB><seconds>` for each new case to
its package's test-times.tsv, an estimate is enough, and run buck2/python/gen.py, which then splits it."""


def ends_with(parent):
    """For Popen's preexec_fn: the kernel kills the new process once parent, which starts it, has ended. A service that
    ends run_test.py alone, as it may for a cancelled action, would leave pytest running on its worker."""
    prctl = ctypes.CDLL(None).prctl

    def tie():
        prctl(PR_SET_PDEATHSIG, signal.SIGKILL)
        if os.getppid() != parent:
            os._exit(1)

    return tie


def supervised(argv, started):
    """run_test.py again with --running in place of argv's --timeout, ended that many seconds after started."""
    at = argv.index("--timeout")
    seconds, rest = float(argv[at + 1]), argv[:at] + argv[at + 2:]
    with tempfile.NamedTemporaryFile() as running:
        child = subprocess.Popen([sys.executable, "-B", os.path.abspath(__file__), "--running", running.name, *rest],
                                 process_group=0, preexec_fn=ends_with(os.getpid()))
        try:
            return child.wait(timeout=started + seconds - time.monotonic())
        except subprocess.TimeoutExpired:
            ended = time.monotonic()
            os.killpg(child.pid, signal.SIGKILL)
            child.wait()
            out = rest[rest.index("--out") + 1]
            if os.path.exists(out):
                os.remove(out)
            cases = ["  %s had run for %.0f s" % (case, ended - at) for case, at in still_running(running.name).items()]
            print(TIMED_OUT % (argv[-1], seconds, "\n".join(cases) or "  No case was running."), file=sys.stderr)
            return 1


# Before pytest's import, which takes a slow worker seconds that the limit has to cover
if __name__ == "__main__" and "--timeout" in sys.argv[:sys.argv.index("--") if "--" in sys.argv else None]:
    sys.exit(supervised(sys.argv[1:], time.monotonic()))

import pytest  # noqa: E402
from _pytest.assertion.rewrite import PYC_TAIL, _rewrite_test, _write_pyc, assertstate_key  # noqa: E402
from _pytest.pathlib import absolutepath  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
SYSTEM_PATH = "/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
SHA256 = re.compile(r"[0-9a-f]{64}")
ARCHIVES = ("base", "tree")
FILES = ("modes", "file", "urls", "commits", "changed_lines")
OBJECT_INPUTS = ("history", "refs")
CHECK_INPUTS = ("paths", "commit", "diff", "base_changed", "reads", "old", "public", "run_id", "path_names",
                "changed_names", "moves")


def load(name, path=None):
    spec = importlib.util.spec_from_file_location(name, path or os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


git_objects = load("git_objects")
case_key = load("case_key").case_key


class Refused(Exception):
    """An input that run_test.py does not lay, and why."""


def parse(argv):
    p = argparse.ArgumentParser(prog="run_test.py", allow_abbrev=False)
    p.add_argument("--cwd", required=True)
    p.add_argument("--path", nargs="+", action="extend", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--env", nargs="+", action="extend", default=[], metavar="NAME=VALUE")
    p.add_argument("--bin", action="append", default=[], metavar="DIR")
    p.add_argument("--objects", nargs=3, action="append", default=[], metavar=("SHA256", "ARCHIVE", "DEST"))
    p.add_argument("--refs", metavar="FILE")
    p.add_argument("--anchor", nargs=3, metavar=("ARCHIVE", "RECORD", "MODULE"))
    p.add_argument("--work-tree", metavar="DIR")
    p.add_argument("--tree", nargs=2, metavar=("DIR", "LAYS"), default=(None, None))
    p.add_argument("--outside", nargs="+", action="extend", default=[], metavar="PATH")
    p.add_argument("--pack", nargs="+", action="extend", default=[], metavar="ARCHIVE")
    p.add_argument("--run-input", nargs=3, action="append", default=[], metavar=("KIND", "FILE", "DEST"))
    p.add_argument("--part", nargs=2, metavar=("LO", "HI"))
    cases = p.add_mutually_exclusive_group()
    cases.add_argument("--only", nargs="+", action="extend", default=[], metavar="ID")
    cases.add_argument("--without", nargs="+", action="extend", default=[], metavar="ID")
    p.add_argument("--skip-reasons", metavar="FILE")
    p.add_argument("--order", metavar="FILE")
    p.add_argument("--whole-tree", action="store_true")
    p.add_argument("--running", metavar="FILE")
    if "--" not in argv:
        p.error("no `-- OPTIONS... TEST`")
    at = argv.index("--")
    args = p.parse_args(argv[:at])
    args.tree, args.lays = args.tree
    args.pytest = argv[at + 1:]
    if not args.pytest:
        p.error("no TEST after --")
    for sha256, _, _ in args.objects:
        if sha256 != "-" and not SHA256.fullmatch(sha256):
            p.error("--objects %s: neither a SHA-256 nor -" % sha256)
    for pair in args.env:
        if not re.match(r"[^=]+=", pair):
            p.error("--env %s: not NAME=VALUE" % pair)
    for kind, _, _ in args.run_input:
        if kind in OBJECT_INPUTS:
            p.error("--run-input %s: an object input uses --objects - and --refs" % kind)
        if kind in CHECK_INPUTS:
            p.error("--run-input %s: a check input is read by its Buck2 check, not a test target" % kind)
        if kind not in ARCHIVES + FILES:
            p.error("--run-input %s: no kind that run_test.py lays, %s" % (kind, ", ".join(ARCHIVES + FILES)))
    if (args.anchor or args.work_tree) and not any(sha256 == "-" for sha256, _, _ in args.objects):
        p.error("--anchor and --work-tree go with the run's own archive, --objects -")
    if args.pack and not args.tree:
        p.error("--pack goes with --tree, the folder that its files are unpacked into")
    return args


SHIM = """#!%s -IS
import os, sys
with open("/proc/self/environ", "rb") as f:
    env = dict(e.split(b"=", 1) for e in f.read().split(b"\\0") if b"=" in e)
os.execve(%r, [%r, *sys.argv[1:]], env)
"""


def shims():
    """A new folder whose python3 and python exec this interpreter by its own path, where it finds its environment, with
    their caller's environment and arguments. The Python that runs a shim is the environment's base interpreter, whose
    path is short, started isolated and without site, so that the caller's PYTHON* variables act on this one alone."""
    folder = tempfile.mkdtemp(prefix="bin-")
    # gVisor reads only the first 127 bytes of a `#!` line: an environment's path under an action's root takes about
    # that many, and a new folder under a TMPDIR that pytest-xdist nests in an outer test's can take more
    for name in ("python3", "python"):
        path = os.path.join(folder, name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(SHIM % (sys._base_executable, sys.executable, sys.executable))
        os.chmod(path, 0o755)
    return folder


def environment(paths, pairs, whole_tree, bin_folder, bins):
    home, tmp = tempfile.mkdtemp(prefix="home-"), tempfile.mkdtemp(prefix="tmp-")
    cache = os.path.join(tmp, "pycache")
    os.mkdir(cache)
    # GNU readline's rl_initialize sets COLUMNS and LINES at the C level when pytest imports readline, and libedit
    # does not: set here, a child sees the same variables whichever the environment's Python has
    env = {"HOME": home, "TMPDIR": tmp, "TZ": "UTC", "LANG": "C.UTF-8", "PYTHONHASHSEED": "0",
           "PYTHONPYCACHEPREFIX": cache, "OSSV_TEST_ACTION": "1", "PYTHONPATH": os.pathsep.join(paths),
           "COLUMNS": "80", "LINES": "24"}
    if whole_tree:
        env["OSSV_WHOLE_TREE"] = "1"
    path = SYSTEM_PATH
    for pair in pairs:
        name, _, value = pair.partition("=")
        if name == "PATH":
            path = value
        else:
            env[name] = value
    env["PATH"] = os.pathsep.join([bin_folder, os.path.dirname(sys.executable), *bins, path])
    return env


def checkout_like(tree, outside=()):
    """Each regular file under tree without its owner's write bit replaced by a copy written beside it with its bytes,
    its mode and that bit, then renamed over it: the laid file may be a hardlink of the build worker's cache, owned by
    another user, so its inode is never written or chmodded. A folder buck-out right under tree, and each path of
    outside, absolute, are left out."""
    left = {os.path.join(tree, "buck-out"), *outside}
    for folder, folders, files in os.walk(tree):
        folders[:] = [f for f in folders if os.path.join(folder, f) not in left]
        for name in files:
            path = os.path.join(folder, name)
            mode = os.lstat(path).st_mode
            if path in left or not stat.S_ISREG(mode) or mode & stat.S_IWUSR:
                continue
            fd, part = tempfile.mkstemp(prefix="." + name + ".", dir=folder)
            os.close(fd)
            shutil.copyfile(path, part)
            os.chmod(part, stat.S_IMODE(mode) | stat.S_IWUSR)
            os.replace(part, path)


def unpack(packs, tree):
    """Unpack each archive of packs into tree with the image's tar, in order. -p keeps each member's mode whatever the
    umask; --skip-old-files keeps each file that tree already holds."""
    for pack in packs:
        done = subprocess.run(["tar", "-x", "-p", "-m", "--no-same-owner", "--skip-old-files", "-f", pack, "-C", tree],
                              capture_output=True, text=True, env={"PATH": SYSTEM_PATH})
        if done.returncode:
            raise Refused("--pack %s: tar exits %d: %s" % (pack, done.returncode, done.stderr.strip()))


def read_refs(path):
    refs = {}
    with open(path, encoding="utf-8") as f:
        for line in f.read().splitlines():
            name, commit = line.split(" ")
            refs[name] = commit
    return refs


def lay(objects, refs, anchor=None):
    """Lay each archive, the run's own with the anchor's where given, then write commits.tsv in each folder of a set's
    archives."""
    laid = {}
    for sha256, archive, dest in objects:
        with open(archive, "rb") as f:
            data = f.read()
        if sha256 == "-":
            beside = None
            if anchor:
                with open(anchor, "rb") as f:
                    beside = f.read()
            git_objects.lay(data, dest, None, refs, beside)
            continue
        repo = os.path.join(dest, sha256)
        git_objects.lay(data, repo, None)
        laid.setdefault(dest, []).extend((name[len("c-"):], sha256)
                                         for name in os.listdir(os.path.join(repo, "refs", "tags"))
                                         if name.startswith("c-"))
    for dest, rows in laid.items():
        with open(os.path.join(dest, "commits.tsv"), "w", encoding="utf-8") as f:
            f.write("".join("%s\t%s\n" % row for row in sorted(rows)))


def lay_inputs(inputs):
    """Lay each run input at its DEST: an archive unpacked into the folder, a file copied."""
    for kind, given, dest in inputs:
        if kind in ARCHIVES:
            os.makedirs(dest, exist_ok=True)
            with tarfile.open(given) as t:
                try:
                    t.extractall(dest, filter="data")
                except tarfile.FilterError as e:
                    raise Refused("the %s run input %s: %s" % (kind, given, e)) from None
        else:
            os.makedirs(os.path.dirname(dest), exist_ok=True)
            shutil.copyfile(given, dest)


def work_tree(folder, repo, indexed):
    """folder as the work tree of the bare repository repo: a .git file naming it, core.bare false and, where
    indexed, its index read from HEAD."""
    with open(os.path.join(folder, ".git"), "w", encoding="utf-8") as f:
        f.write("gitdir: %s\n" % repo)
    for argv in (["--git-dir", repo, "config", "core.bare", "false"], ["-C", folder, "read-tree", "HEAD"]):
        if argv[-1] == "HEAD" and not indexed:
            continue
        done = subprocess.run(["git", *argv], capture_output=True, text=True)
        if done.returncode:
            raise Refused("git %s: %s" % (" ".join(argv), done.stderr.strip()))


def subtest(context):
    """A subtest's name as pytest writes it."""
    parts = []
    if context.msg is not None:
        parts.append("[%s]" % context.msg)
    if context.kwargs:
        parts.append("(%s)" % ", ".join("%s=%s" % item for item in context.kwargs.items()))
    return " ".join(parts) or "(<subtest>)"


class Results:
    """The outcome of each test, and each skipped subtest, as the run reports them in the process that writes OUT."""

    def __init__(self):
        self.outcomes = {}
        self.subtests = set()
        self.listed = None
        self.ended = None
        self.failed = []
        # The status that pytest gives the run, before a plugin's or a conftest.py's hook sets another
        self.given = int(pytest.ExitCode.OK)

    def pytest_configure(self, config):
        # The plugin as pytest loaded it: an import of it before pytest.main would leave it out of pytest's assertion
        # rewriting, with a warning in every run.
        self.reason = config.pluginmanager.get_plugin("declared_skips").reason

    def pytest_sessionstart(self, session):
        self.listed = session.config.pluginmanager.get_plugin("listed_folders_state")

    def record(self, report):
        if report.failed:
            self.failed.append(report.nodeid)
        if report.skipped:
            self.outcomes[report.nodeid] = "skipped\t" + self.reason(report)
        else:
            self.outcomes.setdefault(report.nodeid, "passed")

    def pytest_runtest_logreport(self, report):
        if not isinstance(report, pytest.SubtestReport):
            self.record(report)
        elif report.failed:
            self.failed.append(report.nodeid)
        elif report.skipped:
            self.subtests.add("%s %s\tskipped\t%s" % (report.nodeid, subtest(report.context), self.reason(report)))

    def pytest_collectreport(self, report):
        if report.failed:
            self.failed.append(report.nodeid)
        if report.skipped:
            self.record(report)

    @pytest.hookimpl(tryfirst=True)
    def pytest_sessionfinish(self, exitstatus):
        self.given = int(exitstatus)

    def pytest_keyboard_interrupt(self, excinfo):
        self.ended = excinfo.exconly()

    def text(self):
        lines = sorted(["%s\t%s" % item for item in self.outcomes.items()] + list(self.subtests))
        return "".join(line + "\n" for line in ["pass", *lines])


class Running:
    """The writer of the file of --running, in the process that hears of each worker's cases, each by its key: the first
    column of a row of test-times.tsv, which TIMED_OUT asks for."""

    def __init__(self, path):
        self.file = open(path, "a", encoding="utf-8", buffering=1)

    def pytest_runtest_logstart(self, nodeid):
        self.file.write("%r %s\n" % (time.monotonic(), case_key(nodeid)))

    def pytest_runtest_logfinish(self, nodeid):
        self.file.write("- %s\n" % case_key(nodeid))


def pytest_addoption(parser):
    group = parser.getgroup("ossv", "OSS Verify's tool test actions")
    group.addoption("--ossv-python", metavar="PATH", help="the python3 shim that sys.executable names")
    group.addoption("--ossv-order", metavar="FILE", help="sort the collected cases by the lines of their work units")


def pytest_configure(config):
    if config.getoption("ossv_python"):
        sys.executable = config.getoption("ossv_python")


def unit(item, loadgroup):
    """The key of item's work unit under --dist loadgroup where loadgroup holds, else loadscope, as gen.py's order_of
    writes it."""
    if loadgroup:
        names = {str(m.args[0] if m.args else m.kwargs.get("name", "default"))
                 for m in item.iter_markers("xdist_group")}
        return "@" + "_".join(sorted(names)) if names else case_key(item.nodeid)
    return case_key(item.nodeid).rsplit("::", 1)[0]


# Last, so that no other plugin reorders the cases after it; pytest-xdist's own hook only adds `@<group>` to an id,
# which case_key drops.
@pytest.hookimpl(trylast=True)
def pytest_collection_modifyitems(config, items):
    path = config.getoption("ossv_order")
    if not path:
        return
    with open(path, encoding="utf-8") as f:
        rank = {line.rstrip("\n"): k for k, line in enumerate(f)}
    # a pytest-xdist worker, which collects, holds --dist as "no" and the loadgroup mode apart (xdist/remote.py:392)
    loadgroup = config.getoption("loadgroup", False) or config.getoption("dist", None) == "loadgroup"
    items.sort(key=lambda item: rank.get(unit(item, loadgroup), len(rank)))


def pytest_sessionstart(session):
    """With more than one pytest-xdist worker, which xdist starts after this hook, each Python file that pytest's
    arguments name rewritten once by pytest's rewrite with this run's configuration and written to the file where
    pytest's import hook of each worker reads it."""
    config = session.config
    if (hasattr(config, "workerinput") or (config.getoption("numprocesses") or 0) < 2
            or config.getoption("assertmode") != "rewrite"):
        return
    for arg in config.args:
        path = absolutepath(config.invocation_params.dir / arg.partition("[")[0].split("::")[0])
        if path.suffix != ".py" or not path.is_file():
            continue
        try:
            source_stat, code = _rewrite_test(path, config)
        except SyntaxError:
            # the worker that imports the file reports it as pytest reports it without workers
            continue
        # pytest's get_cache_dir with the workers' sys.pycache_prefix, which this process, started before
        # PYTHONPYCACHEPREFIX was set, lacks
        folder = os.path.join(os.environ["PYTHONPYCACHEPREFIX"], *path.parts[1:-1])
        os.makedirs(folder, exist_ok=True)
        _write_pyc(config.stash[assertstate_key], code, source_stat, os.path.join(folder, path.stem + PYC_TAIL))


def run(args):
    out, cwd = os.path.abspath(args.out), os.path.abspath(args.cwd)
    paths = [os.path.abspath(p) for p in args.path]
    objects = [(sha256, os.path.abspath(archive), os.path.abspath(dest)) for sha256, archive, dest in args.objects]
    inputs = [(kind, os.path.abspath(given), os.path.abspath(dest)) for kind, given, dest in args.run_input]
    refs = read_refs(args.refs) if args.refs else None
    reasons = os.path.abspath(args.skip_reasons) if args.skip_reasons else None
    order = os.path.abspath(args.order) if args.order else None
    lays = os.path.abspath(args.lays) if args.lays else None
    running = [Running(args.running)] if args.running else []
    anchor = [os.path.abspath(p) for p in args.anchor] if args.anchor else None
    tree = os.path.abspath(args.work_tree) if args.work_tree else None
    root = os.path.abspath(args.tree) if args.tree else None
    bin_folder = shims()
    bins = [os.path.abspath(p) for p in args.bin]
    env = environment(paths, args.env, args.whole_tree, bin_folder, bins)
    os.environ.clear()
    os.environ.update(env)
    tempfile.tempdir = None
    sys.path[:0] = paths
    own = next(dest for sha256, _, dest in objects if sha256 == "-") if anchor or tree else None
    try:
        if root:
            if not os.path.isdir(root):
                raise Refused("--tree %s: no folder" % args.tree)
            checkout_like(root, [os.path.abspath(p) for p in args.outside])
            unpack([os.path.abspath(p) for p in args.pack], root)
        lay(objects, refs, anchor and anchor[0])
        if anchor:
            module = load("history_inputs", anchor[2])
            try:
                module.stop_if_uncovered(own, anchor[1], module.tree_rows(tree or cwd))
            except module.RemakeTheAnchor as e:
                raise Refused(str(e)) from None
        if tree:
            work_tree(tree, own, bool(anchor))
        lay_inputs(inputs)
    except (git_objects.ObjectMismatch, Refused) as e:
        print("run_test.py: %s" % e, file=sys.stderr)
        return 1
    os.chdir(cwd)
    shim = os.path.join(bin_folder, "python3")
    options = ["-p", "no:cacheprovider", "-p", "declared_skips", "-p", "listed_folders", "-p", "select_cases",
               "-p", "run_test", "--ossv-python", shim, "--rootdir", cwd, "-o", "testpaths=", "-q", "-rA",
               "--durations=0"]
    options += ["--ossv-only=" + i for i in args.only] + ["--ossv-without=" + i for i in args.without]
    if args.part:
        options += ["--ossv-part", *args.part]
    if args.whole_tree:
        options.append("--ossv-whole-tree")
    if reasons:
        options += ["--ossv-skip-reasons", reasons]
    if order:
        options += ["--ossv-order", order, "--no-loadscope-reorder"]
    if lays:
        options += ["--ossv-tree", root, "--ossv-lays", lays]
    results = Results()
    status = pytest.main(options + args.pytest, plugins=[results, *running])
    for line in results.listed.report() if results.listed else ():
        print("listed_folders: " + line, file=sys.stderr)
    if status == 0 and results.failed:
        print("run_test.py: the run ended with status 0, and %s failed" % results.failed[0], file=sys.stderr)
        return 1
    if status == 0 and results.ended:
        print("run_test.py: a case ended the run with status 0, so the cases after it did not run: %s" % results.ended,
              file=sys.stderr)
        return 1
    # declared_skips.py makes a pass of the status of a run whose every case a declared skip took, each an outcome here
    if status == 0 and results.given not in (pytest.ExitCode.OK, pytest.ExitCode.NO_TESTS_COLLECTED):
        print("run_test.py: the run ended with status 0, where pytest gave it %d" % results.given, file=sys.stderr)
        return 1
    # make_times.py asks for the names of the cases alone, by its command. A conftest.py that does so passes nothing
    if status == 0 and not results.outcomes and "--collect-only" not in args.pytest:
        print("run_test.py: the run ended with status 0, and no case ran or skipped", file=sys.stderr)
        return 1
    if status == 0:
        with open(out, "w", encoding="utf-8") as f:
            f.write(results.text())
    return int(status)


if __name__ == "__main__":
    sys.exit(run(parse(sys.argv[1:])))
