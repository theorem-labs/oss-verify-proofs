#!/usr/bin/env python3
"""The wheel lists of the tool tests' lock, buck2/python/uv.lock, and its check against the files that pin each group's
set today.

    python3 -I buck2/python/wheels.py [--check [--cut]]

writes wheels.bzl and groups.bzl beside the lock, the render of its text. With --check it writes nothing, prints
`<path>: differs` or `missing` for each of the two files that is not its render, each wheel URL of the lock on another
host than files.pythonhosted.org, and each finding of versions over the tree that holds this file, and exits 1 where
it prints one. A lock that render refuses stops it, naming the fault.

render(lock_text) is the texts {"wheels.bzl": text, "groups.bzl": text}. wheels.bzl's WHEELS holds, in the form of
buck2/toolchains/rocq/wheels.bzl, the file name, SHA-256 and size of one wheel for each package version that a
group reaches: the first that CPython 3.12 on noble's x86_64 Linux takes by this order: a cp312 tag, then abi3 (of
the newest CPython first), then py3 with no ABI; among the manylinux tags the newest that glibc 2.39 runs, before any.
groups.bzl's GROUPS holds the file names of each group's closure, walked from the group's own entries through each
dependency whose marker holds there for that group. A marker that uv writes for a declared conflict, `extra ==
'group-<n>-<project>-<group>'`, holds for the group walked alone; any other marker that this file cannot evaluate is
refused. So is a package with no such wheel, a package at two versions in one group's closure or at two versions in
groups that no declared conflict separates, and a chosen wheel whose URL other_hosts names.

other_hosts(lock_text) is each wheel URL of the lock that is not on https://files.pythonhosted.org/: the one reader of
the lock's URLs, since the store step fetches each wheel from that host alone.

versions(lock_text, tree, cut) is each finding of the lock against the files of PINS in tree: each package of a group
whose version differs from its pinning file's, or whose chosen wheel's SHA-256 is not one that the file pins where it
pins hashes; each package that the file pins and the group lacks, or that the group holds and the file does not pin, but
for the runner (RUNNER and what it needs) and a package of UNPINNED at its version there; and each package or
dependency named pytest-testmon or testmon. A group whose file the tree lacks is a finding too, since a check that is
not given the file would compare nothing. With cut, the command's --cut, it is skipped: a release's tree lacks
dev/stream/.
"""

import argparse
import itertools
import os
import re
import sys
import tomllib
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
LOCK = os.path.join(HERE, "uv.lock")

HOST = "files.pythonhosted.org"
# noble's glibc, the newest manylinux that its python3 runs.
GLIBC = (2, 39)
PYTHON = (3, 12)
# The values of the markers on the test image, but python_full_version, which holds 3.12 with any patch.
MARKER_STRINGS = {
    "implementation_name": "cpython",
    "os_name": "posix",
    "platform_machine": "x86_64",
    "platform_python_implementation": "CPython",
    "platform_system": "Linux",
    "sys_platform": "linux",
}
RUNNER = ("pytest", "pytest-xdist")
TESTMON = ("pytest-testmon", "testmon")

# For each group, the file that pins its set today and how to read it: (path from the root, reader, what of it).
# "requirements": a pip requirements file of `name==version` lines with their `--hash=sha256:` options.
# "lock group": the closure of a group of a uv lock's project, each package with the hashes of its files.
PINS = {
    "tools": ("tools/oft/requirements.txt", "requirements", None),
    "stream": ("dev/stream/uv.lock", "lock group", "ci"),
}
# The packages that a group holds beyond the file that pins its set, each at one version: pip, which the job's own
# python carries and which the tests run as `python -m pip` (tools/publish/release_held.py, dev/stream's
# bin/ossv-n6-cluster), while neither tools/oft/requirements.txt nor dev/stream/uv.lock pins it.
UNPINNED = {"tools": {"pip": "26.3.1"}, "stream": {"pip": "26.3.1"}}

WHEELS_DOC = '''\
"""The wheels of buck2/python/uv.lock that the test image's CPython 3.12 takes, as data: each by its file name,
SHA-256 and size, one for each package version that a group of the lock reaches. buck2/python/wheels.py writes this
file from the lock, and the CI command's fetch reads it as data (run.py's WHEEL_PIN_FILES), so it holds literals
alone."""
'''
GROUPS_DOC = '''\
"""The wheels of each group of buck2/python/uv.lock, by file name, each an entry of wheels.bzl: those of the packages
that the group reaches on CPython 3.12 on x86_64 Linux. buck2/python/wheels.py writes this file from the lock."""
'''


class LockError(Exception):
    pass


def _norm(name):
    return re.sub(r"[-_.]+", "-", name).lower()


_TOKEN = re.compile(r"""\s*(?:(?P<paren>[()])|(?P<string>'[^']*'|"[^"]*")|(?P<op>===|==|!=|<=|>=|~=|<|>)"""
                    r"""|(?P<word>not\s+in\b|in\b|and\b|or\b|[A-Za-z_][A-Za-z0-9_.]*))""")
_FLIP = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}
_VERSION = re.compile(r"\d+(\.\d+)*(\.\*)?")


def _ordered(op, a, b):
    n = max(len(a), len(b))
    a, b = a + (0,) * (n - len(a)), b + (0,) * (n - len(b))
    return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "==": a == b, "!=": a != b}[op]


def _python(var, op, value):
    """The truth of `var op value` for python_version or python_full_version on CPython 3.12, None where it depends on
    what the image does not fix."""
    if op not in _FLIP or not _VERSION.fullmatch(value) or (value.endswith(".*") and op not in ("==", "!=")):
        return None
    if value.endswith(".*"):
        prefix = tuple(int(p) for p in value[:-2].split("."))
        if len(prefix) > len(PYTHON):
            return None
        return (PYTHON[:len(prefix)] == prefix) == (op == "==")
    release = tuple(int(p) for p in value.split("."))
    if var == "python_version":
        return _ordered(op, PYTHON, release)
    if op in ("==", "!="):
        return None if release[:2] == PYTHON else op == "!="
    low, high = _ordered(op, PYTHON + (0,), release), _ordered(op, PYTHON + (1 << 30,), release)
    return low if low == high else None


class _Marker:
    """A reader of one PEP 508 marker for the image, in the context of the group walked of a lock's project."""

    def __init__(self, text, project, group):
        self.text, self.project, self.group = text, project, group
        self.tokens, pos = [], 0
        while pos < len(text):
            m = _TOKEN.match(text, pos)
            if not m or m.end() == pos:
                if text[pos:].strip():
                    raise self.refused()
                break
            kind, token = m.lastgroup, m.group(m.lastgroup)
            self.tokens.append((kind, " ".join(token.split()) if kind == "word" else token))
            pos = m.end()

    def refused(self):
        return LockError("the marker %r, which this file cannot evaluate on CPython 3.12 on x86_64 Linux" % self.text)

    def value(self):
        self.pos = 0
        result = self.disjunction()
        if self.pos != len(self.tokens):
            raise self.refused()
        return result

    def take(self, *kinds_or_words):
        if self.pos < len(self.tokens) and (self.tokens[self.pos][0] in kinds_or_words
                                            or self.tokens[self.pos][1] in kinds_or_words):
            self.pos += 1
            return self.tokens[self.pos - 1]
        return None

    def disjunction(self):
        values = [self.conjunction()]
        while self.take("or"):
            values.append(self.conjunction())
        return any(values)

    def conjunction(self):
        values = [self.atom()]
        while self.take("and"):
            values.append(self.atom())
        return all(values)

    def atom(self):
        if self.take("("):
            value = self.disjunction()
            if not self.take(")"):
                raise self.refused()
            return value
        left, op, right = self.take("string", "word"), self.take("op", "in", "not in"), self.take("string", "word")
        if not (left and op and right) or {left[0], right[0]} != {"string", "word"}:
            raise self.refused()
        if left[0] == "string":
            var, value, op, reverse = right[1], left[1][1:-1], op[1], True
        else:
            var, value, op, reverse = left[1], right[1][1:-1], op[1], False
        result = self.compare(var, op, value, reverse)
        if result is None:
            raise self.refused()
        return result

    def compare(self, var, op, value, reverse):
        if var in ("python_version", "python_full_version"):
            return None if op in ("in", "not in") else _python(var, _FLIP.get(op, op) if reverse else op, value)
        if var == "extra":
            m = re.fullmatch(r"group-(\d+)-(.*)", value)
            if op not in ("==", "!=") or not m or int(m.group(1)) >= len(m.group(2)):
                return None
            n, rest = int(m.group(1)), m.group(2)
            if rest[:n] != self.project or rest[n] != "-":
                return None
            return (rest[n + 1:] == self.group) == (op == "==")
        if var not in MARKER_STRINGS:
            return None
        actual = MARKER_STRINGS[var]
        if op in ("==", "!="):
            return (actual == value) == (op == "==")
        if op in ("in", "not in"):
            held = actual in value if not reverse else value in actual
            return held == (op == "in")
        return None


def _project(lock):
    """The lock's own project: its one package of the source `.`."""
    found = [p for p in lock.get("package", [])
             if p.get("source", {}).get("virtual", p.get("source", {}).get("editable")) == "."]
    if len(found) != 1:
        raise LockError("the lock holds %d packages of the source '.', not its one project" % len(found))
    return found[0]


def _find(lock, dependency):
    found = [p for p in lock.get("package", []) if p["name"] == dependency["name"]
             and dependency.get("version", p["version"]) == p["version"]]
    if len(found) != 1:
        raise LockError("the dependency %r names %d packages of the lock, not one" % (dependency, len(found)))
    return found[0]


def _closure(lock, group):
    """{name: package} of each package that the group of the lock's project reaches on CPython 3.12 on x86_64 Linux."""
    project = _project(lock)
    roots = project.get("dev-dependencies", {}).get(group)
    if roots is None:
        raise LockError("the lock's project %s has no group %s" % (project["name"], group))
    reached, seen, todo = {}, set(), [(project, d) for d in roots]
    while todo:
        parent, dependency = todo.pop()
        marker = dependency.get("marker")
        try:
            if marker is not None and not _Marker(marker, project["name"], group).value():
                continue
        except LockError as e:
            whose = "the group %s" % group if parent is project else "%s %s" % (parent["name"], parent["version"])
            raise LockError("%s, its dependency %s: %s" % (whose, dependency["name"], e)) from None
        package = _find(lock, dependency)
        name, version = package["name"], package["version"]
        if reached.setdefault(name, package)["version"] != version:
            raise LockError("the group %s reaches %s at %s and at %s"
                            % (group, name, reached[name]["version"], version))
        for extra in [None] + list(dependency.get("extra", [])):
            if (name, extra) in seen:
                continue
            seen.add((name, extra))
            if extra is None:
                todo += [(package, d) for d in package.get("dependencies", [])]
            elif extra in package.get("optional-dependencies", {}):
                todo += [(package, d) for d in package["optional-dependencies"][extra]]
            else:
                raise LockError("%s %s has no extra %s" % (name, version, extra))
    return reached


def _platform(tag):
    """The rank of a platform tag on noble's x86_64 Linux, lower first, or None where it does not run there."""
    if tag == "any":
        return (1,)
    legacy = {"manylinux1_x86_64": (2, 5), "manylinux2010_x86_64": (2, 12), "manylinux2014_x86_64": (2, 17)}
    m = re.fullmatch(r"manylinux_(\d+)_(\d+)_x86_64", tag)
    glibc = legacy.get(tag) or (m and (int(m.group(1)), int(m.group(2))))
    if not glibc or glibc > GLIBC:
        return None
    return (0, -glibc[0], -glibc[1])


def _interpreter(python, abi):
    """The rank of a python tag and an ABI tag for CPython 3.12, lower first, or None where it does not take them."""
    if python == "cp312" and abi == "cp312":
        return (0, 0)
    m = re.fullmatch(r"cp3(\d+)", python)
    if abi == "abi3" and m and 2 <= int(m.group(1)) <= PYTHON[1]:
        return (1, -int(m.group(1)))
    if abi == "none" and python in ("py312", "py3"):
        return (2, 0 if python == "py312" else 1)
    return None


def _rank(file):
    """The rank of a wheel file for CPython 3.12 on noble's x86_64 Linux, lower first, or None where none of its tags
    fits."""
    parts = file[:-len(".whl")].split("-") if file.endswith(".whl") else []
    if len(parts) not in (5, 6):
        return None
    ranks = [(i, p) for python, abi, platform in itertools.product(*(part.split(".") for part in parts[-3:]))
             for i, p in [(_interpreter(python, abi), _platform(platform))] if i is not None and p is not None]
    return min(ranks, default=None)


def _file(url):
    return urllib.parse.unquote(urllib.parse.urlsplit(url).path.rsplit("/", 1)[-1])


def _choose(package):
    """The wheel of the package that the image takes, as an entry of WHEELS, with its URL."""
    ranked = [(r, _file(w["url"]), w) for w in package.get("wheels", []) if "url" in w
              for r in [_rank(_file(w["url"]))] if r is not None]
    if not ranked:
        raise LockError("%s %s has no wheel for CPython 3.12 on x86_64 Linux" % (package["name"], package["version"]))
    _, file, wheel = min(ranked, key=lambda candidate: candidate[:2])
    digest = wheel.get("hash", "")
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest) or type(wheel.get("size")) is not int:
        raise LockError("%s %s: the wheel %s has no SHA-256 and size" % (package["name"], package["version"], file))
    return {"file": file, "sha256": digest[len("sha256:"):], "size": wheel["size"]}, wheel["url"]


def _resolve(lock_text):
    """The parsed lock and {group: {name: (package, entry)}} of its groups, each package with its chosen wheel."""
    lock = tomllib.loads(lock_text)
    project = _project(lock)
    groups = {g: _closure(lock, g) for g in sorted(project.get("dev-dependencies", {}))}
    separated = set()
    for conflict in lock.get("conflicts", []):
        names = []
        for item in conflict:
            if item.get("package") != project["name"] or set(item) != {"package", "group"}:
                raise LockError("the declared conflict %r names no group of %s alone" % (conflict, project["name"]))
            names.append(item["group"])
        separated |= {frozenset(pair) for pair in itertools.combinations(names, 2)}
    reach = {}
    for group, closure in groups.items():
        for name, package in closure.items():
            reach.setdefault(name, {}).setdefault(package["version"], []).append(group)
    for name, by_version in sorted(reach.items()):
        for (v1, g1), (v2, g2) in itertools.combinations(sorted(by_version.items()), 2):
            joined = [(a, b) for a in g1 for b in g2 if frozenset((a, b)) not in separated]
            if joined:
                raise LockError("%s is at %s in the group %s and at %s in the group %s, which no declared conflict "
                                "separates" % (name, v1, joined[0][0], v2, joined[0][1]))
    foreign = set(other_hosts(lock_text))
    chosen, resolved = {}, {}
    for group, closure in groups.items():
        resolved[group] = {}
        for name, package in closure.items():
            key = (name, package["version"])
            if key not in chosen:
                chosen[key] = _choose(package)
                if chosen[key][1] in foreign:
                    raise LockError("%s %s: its wheel %s is not on https://%s/" % (name, key[1], chosen[key][1], HOST))
            resolved[group][name] = (package, chosen[key][0])
    return lock, resolved


def other_hosts(lock_text):
    """Each wheel URL of the lock that is not on https://files.pythonhosted.org/."""
    found = []
    for package in tomllib.loads(lock_text).get("package", []):
        for wheel in package.get("wheels", []):
            url = wheel.get("url", "")
            parts = urllib.parse.urlsplit(url)
            if parts.scheme != "https" or parts.netloc != HOST:
                found.append(url or str(wheel.get("path")))
    return found


def render(lock_text):
    """The texts of wheels.bzl and groups.bzl from the lock's text."""
    _, resolved = _resolve(lock_text)
    entries = {e["file"]: e for closure in resolved.values() for _, e in closure.values()}
    wheels = "".join('    {"file": "%s", "sha256": "%s", "size": %d},\n' % (e["file"], e["sha256"], e["size"])
                     for _, e in sorted(entries.items()))
    groups = "".join('    "%s": [\n%s    ],\n' % (g, "".join('        "%s",\n' % f
                                                            for f in sorted(e["file"] for _, e in closure.values())))
                     for g, closure in resolved.items())
    return {"wheels.bzl": "%s\nWHEELS = [\n%s]\n" % (WHEELS_DOC, wheels),
            "groups.bzl": "%s\nGROUPS = {\n%s}\n" % (GROUPS_DOC, groups)}


def _requirements(text, _):
    pins = {}
    for line in re.sub(r"\\\n", " ", text).splitlines():
        words = re.sub(r"(^|\s)#.*", "", line).split()
        if not words:
            continue
        m = re.fullmatch(r"([A-Za-z0-9][A-Za-z0-9._-]*)(\[[^\]]*\])?==(\S+)", words[0])
        hashes = [w[len("--hash=sha256:"):] for w in words[1:] if w.startswith("--hash=sha256:")]
        if not m or len(hashes) != len(words) - 1:
            raise LockError("the requirement %r pins no one version by its hashes" % line.strip())
        pins[_norm(m.group(1))] = (m.group(3), frozenset(hashes))
    return pins


def _lock_group(text, group):
    lock = tomllib.loads(text)
    pins = {}
    for name, package in _closure(lock, group).items():
        files = [package.get("sdist", {})] + package.get("wheels", [])
        pins[_norm(name)] = (package["version"], frozenset(f["hash"][len("sha256:"):] for f in files if "hash" in f))
    return pins


READERS = {"requirements": _requirements, "lock group": _lock_group}


def _names(value):
    """Each value of a `name` key in the parsed lock, at any depth."""
    if isinstance(value, dict):
        if isinstance(value.get("name"), str):
            yield value["name"]
        for v in value.values():
            yield from _names(v)
    elif isinstance(value, list):
        for v in value:
            yield from _names(v)


def versions(lock_text, tree, cut=False):
    """Each finding of the lock against the files of PINS in tree, a release's where cut."""
    lock, resolved = _resolve(lock_text)
    found = ["the lock names %s, which no group may hold" % name
             for name in sorted({n for n in _names(lock) if _norm(n) in TESTMON})]
    for group, (path, how, what) in sorted(PINS.items()):
        full = os.path.join(tree, path)
        if not os.path.isfile(full):
            if not cut:
                found.append("%s, which pins the group %s: the tree holds no such file" % (path, group))
            continue
        with open(full, encoding="utf-8") as f:
            pins = READERS[how](f.read(), what)
        if group not in resolved:
            found.append("the lock has no group %s, whose set %s pins" % (group, path))
            continue
        closure = {_norm(name): held for name, held in resolved[group].items()}
        runner = _runner(lock, group)
        for name in sorted(set(pins) | set(closure)):
            pinned, held = pins.get(name), closure.get(name)
            if held is None:
                found.append("%s: %s %s, which %s pins, is not in the group" % (group, name, pinned[0], path))
            elif pinned is None:
                if name not in runner and UNPINNED.get(group, {}).get(name) != held[0]["version"]:
                    found.append("%s: %s %s is in the group, and %s pins no %s" % (group, name, held[0]["version"],
                                                                                  path, name))
            elif held[0]["version"] != pinned[0]:
                found.append("%s: %s is %s in the lock, and %s pins %s" % (group, name, held[0]["version"], path,
                                                                           pinned[0]))
            elif pinned[1] and held[1]["sha256"] not in pinned[1]:
                found.append("%s: %s %s's wheel %s has the SHA-256 %s, which %s does not pin"
                             % (group, name, pinned[0], held[1]["file"], held[1]["sha256"], path))
    return found


def _runner(lock, group):
    """The normalized names of RUNNER and what it needs in the group."""
    project = _project(lock)
    roots = [d for d in project["dev-dependencies"][group] if _norm(d["name"]) in RUNNER]
    if not roots:
        return set()
    sub = {"package": [dict(p, **{"dev-dependencies": {group: roots}}) if p is project else p
                       for p in lock["package"]]}
    return {_norm(name) for name in _closure(sub, group)}


def main(argv=None):
    a = argparse.ArgumentParser(description="Write wheels.bzl and groups.bzl from buck2/python/uv.lock.")
    a.add_argument("--check", action="store_true",
                   help="write nothing; name each file that is not its render and each finding of the lock against "
                        "the files that pin each group's set, and exit 1 where there is one")
    a.add_argument("--cut", action="store_true",
                   help="the tree is a release's: skip each group whose pinning file it lacks")
    args = a.parse_args(argv)
    with open(LOCK, encoding="utf-8") as f:
        lock_text = f.read()
    try:
        texts = render(lock_text)
        found = versions(lock_text, ROOT, args.cut) if args.check else []
    except (LockError, tomllib.TOMLDecodeError) as e:
        sys.exit("wheels.py: %s" % e)
    bad = []
    for name, text in sorted(texts.items()):
        path = os.path.join(HERE, name)
        old = None
        if os.path.isfile(path):
            with open(path, encoding="utf-8", newline="") as f:
                old = f.read()
        if old == text:
            continue
        if args.check:
            bad.append("%s: %s" % (os.path.relpath(path, ROOT), "missing" if old is None else "differs"))
        else:
            with open(path, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
    if args.check:
        bad += ["%s: a wheel URL on another host than https://%s/" % (url, HOST) for url in other_hosts(lock_text)]
        bad += found
        for line in bad:
            print(line)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
