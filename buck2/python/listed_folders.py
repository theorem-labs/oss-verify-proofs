"""The pytest plugin of every tool test action that finds a test which lists a folder of the tree that its
declarations do not lay whole: a file that a later change adds there would not reach the test, which would pass with
less than it reads over a checkout.

It hears the audit events of os.listdir and os.scandir in the process of the test, by which os.walk, glob, pathlib and
shutil.copytree list a folder too. An event comes before the folder is opened, so it hears one that the action does not
hold as well, but for Path.glob and Path.rglob, which list nothing where their folder is absent: it hears the events of
their calls. A listing stands where the target's declarations lay whatever comes into the folder, by the lines of
--ossv-lays FILE, which defs.bzl writes:

  scan ROOT        ROOT and each folder under it, and none above it: a root of TEST_SCANS
  kinds ROOT       but not for shutil.copytree, which takes every file: the scan of ROOT leaves out files by the form of
                   their names
  left ROOT<TAB>PATH
                   but not PATH, which the scan of ROOT leaves out, nor a folder under it
  folder FOLDER    FOLDER and each folder under it, an entry of TEST_FOLDERS
  given PATH       PATH and each folder under it: a download or a run input, which holds no file of the tree
  pattern PATTERN  each folder that a `*` of PATTERN lists, an entry of TEST_PATTERNS or a form of the files that
                   TEST_FACTS lays (defs.bzl's FACTS_PATTERNS), but for no walk (os.walk,
                   os.fwalk, Path.walk, Path.rglob, shutil.copytree or a glob with `**`), which asks for the folders
                   below too
  part FOLDER      FOLDER holds a test file that a declared folder or pattern takes and does not lay: it is laid in
                   part, so its listing does not stand
  list FOLDER      FOLDER and none under it, an entry of TEST_LISTS: a test lists it on purpose, though the action does
                   not lay it whole

Python 3.12's Path.glob also lists a folder to look for one name, for each part of its pattern without a wildcard. That
stands where the name is there, and where a declaration would lay it: so PATTERN covers each folder on the way to its
files.

A path of TEST_NAMED or TEST_EXISTS has no line, since the action lays nothing of its content. A listing by which
Python finds a module (importlib, pkgutil and importlib.metadata) or pytest collects tests is none of the test's.

Each other listing fails the case that made it, or the file whose import made it, or the session where a conftest.py
made it at its import. Each is one line, which run_test.py writes to stderr. It names the line that reads the listing,
since a walk or a glob of pathlib lists nothing before its result is read: one made in a fixture and read in a case is
told in the case.

An entry of TEST_LISTS that no listing used is told as a listing is, but only by an action that ran every case of its
file, over all the workers of pytest-xdist: an action of a part or of a list of cases, or one that skipped a case, does
not see each listing.

What it does not tell, which the review of a change holds: a listing by another process or through Python's own search
for modules, one that the test leaves out after it looks for the folder, a walk written by hand from plain listings, and
one under the root of a scan by kind that reads files of another kind, which that scan leaves out.
"""

import collections
import errno
import glob
import importlib.metadata
import os
import pathlib
import pkgutil
import re
import shutil
import sys

import _pytest
import pluggy
import pytest

LISTINGS = ("os.listdir", "os.scandir")
GLOBS = ("pathlib.Path.glob", "pathlib.Path.rglob")
WALKS = {f.__code__: "walk" for f in (os.walk, os.fwalk, pathlib.Path.walk, pathlib.Path.rglob, glob._rlistdir)}
WALKS[shutil.copytree.__code__] = "copy"
GLOB = pathlib.Path.glob.__code__
SELECT = pathlib._WildcardSelector._select_from.__code__
# The files whose frames say that Python looks for a module, and the folders of pytest's own.
SEARCHES = ("<frozen importlib._bootstrap>", "<frozen importlib._bootstrap_external>", pkgutil.__file__)
METADATA = os.path.dirname(importlib.metadata.__file__) + os.sep
PYTEST = tuple(os.path.dirname(module.__file__) + os.sep for module in (_pytest, pluggy))
NAME_IT = "name it in TEST_LISTS with the reason"
FAULTS = {
    "undeclared": "%s lists %s, which the declarations of the test do not lay whole: declare it in TEST_SCANS, or " +
                  NAME_IT,
    "left": "%s lists %s, which TEST_SCANS leaves out: take it out of the scan's except, or " + NAME_IT,
    "part": "laid in part: %s lists %s, of which TEST_FOLDERS and TEST_PATTERNS lay no test file: declare it in "
            "TEST_SCANS, or " + NAME_IT,
}

# What a process heard: {line: the first case that made it}; the lines that no case made; and the folders of TEST_LISTS
# that a listing used.
Told = collections.namedtuple("Told", "lines late used")


def under(path, folder):
    return not folder or path == folder or path.startswith(folder + "/")


def path_of(fd):
    """(the path of an open folder, None), or, where it has more than 4095 bytes, for which Linux gives an error, (the
    path of its nearest parent that has one, that error)."""
    at, error = os.dup(fd), None
    try:
        while True:
            try:
                return os.readlink("/proc/self/fd/%d" % at), error
            except OSError as e:
                if e.errno != errno.ENAMETOOLONG:
                    raise
                error = error or e
            parent = os.open("..", os.O_PATH, dir_fd=at)
            os.close(at)
            at = parent
    finally:
        os.close(at)


def lists(names, parts):
    """Whether a `*` of the pattern whose parts are names lists the folder whose parts are parts: `*` is any part of one
    name, and `**` any folders, none among them."""
    if not names or names[0] == "**":
        return bool(names)
    if not parts:
        return "*" in names[0]
    return takes(names[0], parts[0]) and lists(names[1:], parts[1:])


def leads(names, parts):
    """Whether the path whose parts are parts is one that the pattern whose parts are names lays, or a folder above."""
    return not parts or bool(names) and (
        names[0] == "**" or takes(names[0], parts[0]) and leads(names[1:], parts[1:]))


def takes(name, part):
    return re.fullmatch(".*".join(map(re.escape, name.split("*"))), part, re.DOTALL) is not None


def looks_for(frame):
    """(the one name that Path.glob looks for in the folder that frame lists, for a part of its pattern without a
    wildcard, whether it is a folder's), or None where frame is no such look."""
    if frame is None or frame.f_code is not SELECT:
        return None
    selector = frame.f_locals["self"]
    # fnmatch.translate writes `(?s:` name `)\Z`, and escapes each character of a name that a regular expression reads
    name = selector.match.__self__.pattern[4:-3]
    if re.search(r"[.\[]", re.sub(r"\\.", "", name)):
        return None
    return re.sub(r"\\(.)", r"\1", name), selector.dironly


class Lays:
    """The declarations of a target, from the lines of --ossv-lays."""

    def __init__(self, lines):
        self.of = collections.defaultdict(list)
        for line in lines:
            kind, _, path = line.partition(" ")
            self.of[kind].append(path)
        self.left = [line.split("\t") for line in self.of["left"]]

    def scanned(self, folder, walk):
        """Whether a scan takes what comes into folder and what a walk of the form walk reads there."""
        return any(under(folder, root) and not (walk == "copy" and root in self.of["kinds"])
                   and not any(root == scan and under(folder, path) for scan, path in self.left)
                   for root in self.of["scan"])

    def fault(self, folder, walk, name=None):
        """What is wrong with a listing of folder, a path from the root, by a walk of WALKS or by none, or with a look
        for name there; None where it stands."""
        if self.scanned(folder, walk) or any(under(folder, path) for path in self.of["given"]):
            return None
        parts = folder.split("/") if folder else []
        if name and any(leads(pattern.split("/"), [*parts, name]) for pattern in self.of["pattern"]):
            return None
        if folder in self.of["part"]:
            return "part"
        if not walk and any(lists(pattern.split("/"), parts) for pattern in self.of["pattern"]):
            return None
        if any(under(folder, path) for path in self.of["folder"]):
            return None
        return "left" if any(under(folder, path) for _, path in self.left) else "undeclared"


class Listed:
    """The plugin in one pytest process."""

    def __init__(self, options):
        with open(options.ossv_lays, encoding="utf-8") as f:
            self.lays = Lays(f.read().splitlines())
        # as the action names it, which a frame's file has, and resolved, as a link into it is
        tree = options.ossv_tree
        self.roots = os.path.abspath(tree), os.path.realpath(tree)
        self.rows = set(self.lays.of["list"])
        # whether this process ran each case of its files
        self.whole = True
        # what the phase that runs now listed: [(the place in the test's code, the folder, the fault)]
        self.heard = []
        self.told = Told({}, set(), set())

    # The listings.

    def of_tree(self, path):
        """path from the root of the tree; None outside it and in a buck-out right in it, which holds the action's
        environment and blobs where the tree is the action's own folder."""
        for root in self.roots:
            if under(path, root):
                rel = path[len(root) + 1:]
                return None if under(rel, "buck-out") else rel
        return None

    def folder(self, path):
        """The folder of the tree that path names, from the root; None for one outside it, and for a file, which lists
        nothing. A path outside the tree is resolved, since a test can link one of the tree's folders into a tree of its
        own."""
        if isinstance(path, int):
            # an open folder, as os.fwalk lists each
            path, error = path_of(path)
            if error and (len(path) < len(self.roots[1]) or self.of_tree(path) is not None):
                # the folder is in the tree or can be, and nothing says whether a declaration lays one of unknown names
                raise error
        try:
            path = os.path.abspath(os.fsdecode(path if path is not None else "."))
        except FileNotFoundError:
            # the working folder is gone, and the listing itself says so
            return None
        found = self.of_tree(path)
        found = self.of_tree(os.path.realpath(path)) if found is None else found
        return None if found is None or os.path.isfile(path) else found

    def place(self, frame):
        """(FILE:LINE of the innermost frame of the tree's own code, the walk of WALKS that made the listing or None),
        or None where Python's search for modules or pytest made it."""
        walk = None
        while frame is not None:
            code = frame.f_code
            if code.co_filename in SEARCHES or code.co_filename.startswith((METADATA, *PYTEST)):
                return None
            walk = walk or WALKS.get(code)
            if code is GLOB and "**" in frame.f_locals["pattern"].split("/"):
                walk = walk or "walk"
            rel = self.of_tree(code.co_filename)
            if rel is not None:
                return "%s:%d" % (rel, frame.f_lineno), walk
            frame = frame.f_back
        return "a thread of the test", walk

    def judged(self, path, frame, name=None):
        """(the place, the walk that made it, the folder, what is wrong) of the listing of path by frame, or of the
        look for name there; None where the plugin has nothing to say of it."""
        folder = self.folder(path)
        found = None if folder is None else self.place(frame)
        if found is None:
            return None
        look = looks_for(frame.f_back)
        if look:
            name = look[0]
            if os.path.lexists(os.path.join(os.fsdecode(path), name)):
                return None
        fault = self.lays.fault(folder, found[1], name)
        if look and look[1]:
            folder = folder + "/" + name if folder else name
        return None if fault is None else (*found, folder, fault)

    def hear(self, path, frame, name=None):
        found = self.judged(path, frame, name)
        if found is None:
            return
        place, _, folder, fault = found
        if folder in self.rows:
            self.told.used.add(folder)
        # a walk is told by the folder where it starts to miss files, and not again for each below
        elif not any(place == p and fault == w and under(folder, f) for p, f, w in self.heard):
            self.heard.append((place, folder, fault))

    def hear_glob(self, folder, pattern, frame):
        """A call of Path.glob or Path.rglob, which lists nothing where folder is absent."""
        if not os.path.isdir(folder):
            first = pathlib.PurePath(pattern).parts[:1]
            self.hear(folder, frame, first[0] if first and not glob.has_magic(first[0]) else None)

    # The reports.

    def lines(self):
        """A line for each listing since the last call."""
        out = [FAULTS[fault] % (place, folder or "the root of the tree") for place, folder, fault in self.heard]
        self.heard = []
        return out

    def judge(self, report):
        lines = self.lines()
        for line in lines:
            self.told.lines.setdefault(line, report.nodeid)
        if lines and report.outcome != "failed":
            report.outcome = "failed"
            if hasattr(report, "wasxfail"):
                # pytest counts no failure of a report that has it
                del report.wasxfail
            report.longrepr = "\n".join("%s: %s" % (report.nodeid, line) for line in lines)

    def pytest_sessionstart(self):
        # what a conftest.py listed at its import, which is of no file
        self.told.late.update(self.lines())

    @pytest.hookimpl(wrapper=True, tryfirst=True)
    def pytest_runtest_makereport(self, item, call):
        report = yield
        self.judge(report)
        self.whole = self.whole and (not report.skipped or hasattr(report, "wasxfail"))
        return report

    @pytest.hookimpl(wrapper=True, tryfirst=True)
    def pytest_make_collect_report(self, collector):
        report = yield
        self.judge(report)
        self.whole = self.whole and not report.skipped
        return report

    def pytest_deselected(self, items):
        self.whole = self.whole and not items

    @pytest.hookimpl(optionalhook=True)
    def pytest_testnodedown(self, node):
        """The controller of pytest-xdist takes what each worker heard."""
        given = getattr(node, "workeroutput", {}).get("ossv_listed")
        if given is None:
            self.whole = False
            return
        lines, late, used, whole = given
        for line, case in lines.items():
            self.told.lines.setdefault(line, case)
        self.told.late.update(late)
        self.told.used.update(used)
        self.whole = self.whole and whole

    def pytest_sessionfinish(self, session, exitstatus):
        self.told.late.update(self.lines())
        if hasattr(session.config, "workeroutput"):
            session.config.workeroutput["ossv_listed"] = (
                self.told.lines, sorted(self.told.late), sorted(self.told.used), self.whole)
            return
        passed = exitstatus == pytest.ExitCode.OK
        unused = ["TEST_LISTS names /%s, which no case listed: take the entry out" % folder
                  for folder in sorted(self.rows - self.told.used)] if self.whole and passed else []
        caseless = [*sorted(self.told.late), *unused]
        self.told.lines.update({line: "" for line in caseless if line not in self.told.lines})
        if caseless and passed:
            print("\n" + "\n".join("listed_folders: " + line for line in caseless), flush=True)
            session.exitstatus = pytest.ExitCode.TESTS_FAILED

    def report(self):
        """The lines of the whole session, each with the first case that made it."""
        return ["%s (%s)" % (line, case) if case else line for line, case in sorted(self.told.lines.items())]


def pytest_addoption(parser):
    group = parser.getgroup("ossv", "OSS Verify's tool test actions")
    group.addoption("--ossv-tree", metavar="DIR", help="the root of the tree that the action lays")
    group.addoption("--ossv-lays", metavar="FILE", help="what the target's declarations lay, a line each")


def listen(plugins, options):
    if not options.ossv_lays or plugins.has_plugin("listed_folders_state"):
        return
    state = Listed(options)
    plugins.register(state, "listed_folders_state")

    def hook(event, args):
        if event in LISTINGS:
            state.hear(args[0] if args else None, sys._getframe(1))
        elif event in GLOBS:
            state.hear_glob(*args, sys._getframe(1))

    sys.addaudithook(hook)


@pytest.hookimpl(tryfirst=True)
def pytest_load_initial_conftests(early_config):
    listen(early_config.pluginmanager, early_config.known_args_namespace)


def pytest_configure(config):
    # a worker of pytest-xdist loads this plugin after its conftest.py, whose listings its controller hears
    listen(config.pluginmanager, config.option)
