#!/usr/bin/env python3
"""What each file of one Rocq theory imports directly, from `rocq dep` over the theory's files in parts.

usage: rocq_dep.py OUT --list FILE --toolchain DIR --theory NAME TREE [--dep NAME TREE]... -- ROCQ-DEP-COMMAND...

TREE holds the theory's files, each at its path in the theory, and NAME is its logical name. FILE lists the theory's
.v files, one path in TREE a line. Each --dep is a theory that it may import: its logical name and its tree. The
command after `--` is `rocq dep` with its load path, which names TREE with -R, each dependency's tree with -Q and the
toolchain's libraries, which are under DIR. The files reach `rocq dep` in a project file (`-f`), as coq_makefile
passes them, since a large theory's paths pass Linux's limit on a command's arguments.

OUT is JSON: for each .v file of TREE, by its path in TREE without `.v`,

  "imports": each library that it requires directly, as [theory, path without .vo];
  "extra":   each file that one of its Extra Dependency commands reads, as [theory, path].

A library or file of the toolchain is left out. A dependency under no tree and not the toolchain's fails the run,
naming it, and so does a library that `rocq dep` finds in no load path. The compiles' inputs are the closures of
these imports, which the rule builds.

The list is read in parts, each by a `rocq dep` of its own, PROCESSES at a time. `rocq dep` spends most of its time
before its first file: it enters each file of its load path once for each way to split the file's logical name into a
`From` and a `Require`, which grows with the square of the name's length. So the command names, in the place of each
theory's tree, a folder with only the files that the part's `Require` sentences can find. They are empty there, as
`rocq dep` reads only their names. A file that is no .v file is there too. Each file that can answer to a `Require` of
the part must be there: without it `rocq dep` finds no library, which fails the run, or names another file that answers
too, with no error. So where a file of the part holds a sentence that this script does not read as `rocq dep` does, one
with a `Load` or with a `.` before a blank in an import filter, TREE's folder holds all of it, and each --dep keeps its
tree.

`rocq dep` reads the part's own files in a folder beside these. Each is there up to its last sentence that `rocq dep`
reads something from, or whole where it holds such a `Load` or filter, with each `(*`, `*)` and `.` before a blank in a
string masked, so each line and column stays. What is left out is read by the compile alone, which refuses a syntax
error there. `rocq dep` starts in a folder in memory that holds the folders of the parts and links each entry of the
working folder, so a relative path of the command or of the environment is read from there and leads to the same file;
none may start with `..`. A part's folders are removed once its `rocq dep` ends. A message of `rocq dep` names a file of
TREE by its path in TREE.
"""

import concurrent.futures
import functools
import json
import multiprocessing
import os
import re
import shutil
import subprocess
import sys
import tempfile

USAGE = "usage: rocq_dep.py OUT --list FILE --toolchain DIR --theory NAME TREE [--dep NAME TREE]... -- COMMAND..."
# Where the folder that rocq dep starts in is made: in memory. rocq dep changes into a file's folder and back for each
# name that it enters and for each library that a file requires, and the file system of an action's inputs on the build
# service answers each such change with a call. An action has 1 GB there.
MEMORY = "/dev/shm"
# How many parts are read at the same time, more than an action's 4 CPUs, as each also waits for its files, and how
# many files a part has.
PROCESSES = 6
PART = 2000
# How many files of a part are read at the same time: the file system of an action's inputs is slow to answer.
READERS = 16
NOT_FOUND = "has not been found in the loadpath"
# Rocq 9.2's rocq dep reads no string literal (tools/coqdep/lib/lexer.mll at V9.2.0: comment, skip_to_dot;
# rocq-prover/rocq#22442).
INSIDE = re.compile(rb"(?<=\()\*|\*(?=\))|\.(?=[ \t\n\r])")
# Each run of bytes without a quote is one repeat, which re matches far faster than a choice at each byte.
STRING = re.compile(rb'"[^"]*(?:""[^"]*)*"')


def masked(data):
    """data with each `*` of a `(*` or `*)` and each `.` before a blank inside a string made `_`: the same length and
    lines."""
    return STRING.sub(lambda m: INSIDE.sub(b"_", m.group()), data)


# The words that a sentence holds where rocq dep reads something from it, each whole and with a blank after it, or
# where rocq dep refuses it for a comment there.
WORDS = (b"Require", b"Load", b"Declare", b"Dependency")
WORD_THERE = re.compile(rb"(?<![\w.'])(?:%s)[ \t\n\r(]" % b"|".join(WORDS))
# A comment. It and those in it nest up to six deep.
COMMENT = b"(?!)"
for _ in range(6):
    COMMENT = rb'\(\*(?:[^"(*]++|%s|"|\((?!\*)|\*(?!\))|%s)*+\*\)' % (STRING.pattern, COMMENT)
# A sentence: it ends at a `.` before a blank, outside its strings and comments.
SENTENCE = re.compile(rb'(?:[^"(.]++|%s|"|\((?!\*)|%s|\.(?![ \t\n\r]|\Z))*+\.' % (STRING.pattern, COMMENT))
STRING_OR_COMMENT = re.compile(rb"%s|%s" % (STRING.pattern, COMMENT))
# An identifier, or more: rocq dep refuses what is none.
WORD = rb"[A-Za-z0-9_'\x80-\xff]+"
NAME = re.compile(rb"%s(?:\.%s)*" % (WORD, WORD))
REQUIRE = re.compile(rb"(?:\bFrom[ \t\n\r]+(%s)[ \t\n\r]+)?Require[ \t\n\r]" % NAME.pattern)
# What a sentence without its comments holds where it loads a file, so as its first word, which can follow attributes,
# `Time` and `Timeout n`.
LOAD = re.compile(rb"(?:\A|\]|\bTime|\bTimeout[ \t\n\r]+[0-9]+)[ \t\n\r]*Load[ \t\n\r]")
REQUIRED = re.compile(rb"(?<![\w.'])Require[ \t\n\r]")


def last_word(data):
    """Where the last of WORDS is in data, or -1."""
    last = -1
    for word in WORDS:
        at = data.rfind(word)
        while at > last and not WORD_THERE.match(data, at):
            at = data.rfind(word, 0, at)
        last = max(last, at)
    return last


def sentences(data):
    """data's sentences as rocq dep ends them, up to the last one that holds one of WORDS. What SENTENCE does not match
    is one sentence to data's end."""
    start, last = 0, last_word(data)
    while start <= last:
        sentence = SENTENCE.match(data, start)
        end = sentence.end() if sentence else len(data)
        yield data[start:end]
        start = end


class Library:
    """A theory of the load path: name, its logical name, given, its tree as the command names it, tree, that folder's
    whole path, files, its .v files by their paths in tree, and others, each other file there."""

    def __init__(self, name, given, files=None):
        self.name, self.given, self.tree = name, given, os.path.abspath(given)

        def fail(error):
            raise error

        # Without onerror, os.walk passes over a folder that it cannot list.
        there = [(folder + os.sep + file)[len(self.tree) + 1:]
                 for folder, _, names in os.walk(self.tree, onerror=fail, followlinks=True) for file in names]
        self.files = [rel for rel in there if rel.endswith(".v")] if files is None else files
        self.others = sorted(set(there).difference(self.files))
        self.by_last = {}
        for rel in self.files:
            whole = b".%s.%s" % (os.fsencode(name), os.fsencode(rel[:-len(".v")].replace(os.sep, ".")))
            self.by_last.setdefault(whole.rpartition(b".")[2], []).append((rel, whole))

    @functools.lru_cache(None)
    def found(self, root, name):
        """The files that `From root Require name` can find, or `Require name` where root is None. rocq dep reads the
        root Coq as Stdlib."""
        if root is not None and (root + b".").startswith(b"Coq."):
            root = None
        end = b"." + name.removeprefix(b"Coq.")
        return [rel for rel, whole in self.by_last.get(name.rpartition(b".")[2], ())
                if whole.endswith(end) and (root is None or whole.startswith(b"." + root + b"."))]


class Theory:
    """The theory that is read, own, and the libraries deps that it may import. numbered holds each with its folder in a
    part's load path, a number: own's is the first."""

    def __init__(self, own, deps):
        self.own = own
        self.numbered = [(str(number), library) for number, library in enumerate([own, *deps])]

    @functools.lru_cache(10000)
    def named(self, sentence):
        """The files that sentence's Requires can find, each as the folder that holds it and its path there, and
        whether rocq dep may read more from it than these Requires."""
        places = {(folder, rel) for require in REQUIRE.finditer(sentence)
                  for name in NAME.findall(sentence, require.end())
                  for folder, library in self.numbered for rel in library.found(require.group(1), name)}
        bare = STRING_OR_COMMENT.sub(lambda m: b'""' if m.group().startswith(b'"') else b" ", sentence)
        # rocq dep skips all of an import filter, each `.` before a blank too, as in `Require Import M(x(.. )) N.`. So
        # where a bracket is open at the end of sentence, rocq dep reads on. An attribute before the Require can hold
        # that word too, and closes its own brackets.
        required = bare if REQUIRED.search(bare) else b""
        return places, bool(LOAD.search(bare) or required.count(b"(") > required.count(b")")
                            or bare.strip() and not SENTENCE.match(sentence))

    def lay(self, files, folder):
        """Puts files, own's, into folder, masked: each up to the last sentence that rocq dep reads something from, or
        whole where named does not know all that it reads. Returns what named says of their sentences."""
        def read(rel):
            with open(os.path.join(self.own.tree, rel), "rb") as f:
                return f.read()

        places, unread = set(), False
        with concurrent.futures.ThreadPoolExecutor(READERS) as pool:
            for at in range(0, len(files), READERS):
                some = files[at:at + READERS]
                for rel, data in zip(some, pool.map(read, some)):
                    kept = list(sentences(data))
                    named = [self.named(s) for s in kept if b"Require" in s or b"Load" in s]
                    places.update(*(found for found, _ in named))
                    whole = any(more for _, more in named)
                    unread = unread or whole
                    with open(in_folder(folder, rel), "wb") as f:
                        f.write(masked(data if whole else b"".join(kept)))
        return places, unread

    def lay_part(self, files, part):
        """Puts files, a part's own, into the folder own of part, and the files that they may name into its folders of
        the load path. Returns each folder of part with the library that it stands for: no dep's where rocq dep may read
        more than the Requires that lay knows."""
        for folder in ("own", *(number for number, _ in self.numbered)):
            os.mkdir(os.path.join(part, folder))
        places, unread = self.lay(files, os.path.join(part, "own"))
        given = self.numbered
        if unread:
            places, given = set(), self.numbered[:1]
            self.lay(self.own.files, os.path.join(part, given[0][0]))
        for folder, library in given:
            places.update((folder, rel) for rel in library.others)
        empty = os.path.join(part, "empty")
        with open(empty, "wb"):
            pass
        for folder, rel in sorted(places):
            os.link(empty, in_folder(os.path.join(part, folder), rel))
        return [("own", self.own), *given]


@functools.lru_cache(None)
def make_folder(path):
    os.makedirs(path, exist_ok=True)


def in_folder(folder, rel):
    """The path of the file rel of folder, whose own folder is made."""
    path = os.path.join(folder, rel)
    make_folder(os.path.dirname(path))
    return path


def parse_args(argv):
    if "--" not in argv:
        sys.exit(USAGE)
    split = argv.index("--")
    head, command = argv[:split], argv[split + 1:]
    if not head or not command:
        sys.exit(USAGE)
    out, rest = head[0], head[1:]
    listed = toolchain = theory = None
    deps = []
    while rest:
        flag = rest[0]
        if flag in ("--list", "--toolchain") and len(rest) >= 2:
            if flag == "--list":
                listed = rest[1]
            else:
                toolchain = rest[1]
            rest = rest[2:]
        elif flag in ("--theory", "--dep") and len(rest) >= 3:
            if flag == "--theory":
                theory = (rest[1], rest[2])
            else:
                deps.append((rest[1], rest[2]))
            rest = rest[3:]
        else:
            sys.exit(USAGE)
    if listed is None or toolchain is None or theory is None:
        sys.exit(USAGE)
    return out, listed, toolchain, theory, deps, command


def rules(text):
    """Each `targets: dependencies` rule of rocq dep's output, as two lists of paths."""
    for line in text.replace("\\\n", " ").splitlines():
        if ":" not in line:
            continue
        targets, deps = line.split(":", 1)
        yield targets.split(), deps.split()


def absolute(path, folders):
    """os.path.abspath(path), with one abspath for each folder, kept in folders: rocq dep names many files of each
    folder, and abspath reads the working folder for each relative path. A path whose name abspath changes (none, `.`
    or `..`), or whose folder is none or has the root as its abspath, takes its own abspath."""
    folder, _, base = path.rpartition(os.sep)
    if base in ("", os.curdir, os.pardir):
        return os.path.abspath(path)
    prefix = folders.get(folder)
    if prefix is None:
        whole = os.path.abspath(folder)
        prefix = folders[folder] = whole + os.sep if folder and not whole.endswith(os.sep) else ""
    return prefix + base if prefix else os.path.abspath(path)


def entry(name, fields):
    """`"name": fields` as json.dumps(..., indent=1, sort_keys=True) writes it in an object, for fields' one shape,
    {key: pairs} with each pair two strings: json encodes with an indent in Python, an item at a time, so this writes
    each pair whole and leaves json only each string, in the function that it uses for one."""
    quote = json.encoder.encode_basestring_ascii

    def pairs(items):
        if not items:
            return "[]"
        return "[\n%s\n  ]" % ",\n".join(["   [\n    %s,\n    %s\n   ]" % (quote(a), quote(b)) for a, b in items])

    shown = ["  %s: %s" % (quote(key), pairs(fields[key])) for key in sorted(fields)]
    return " %s: {\n%s\n }" % (quote(name), ",\n".join(shown))


class Refused(Exception):
    """Why a run of rocq dep gives no deps.json."""


def entries_of(text, locate, name):
    """The entry of each .vo file that rocq dep's output text has a rule for, by its path in the theory name without
    .vo. locate gives the [theory, path] of a path, or None for the toolchain's."""
    entries = {}
    for targets, needs in rules(text):
        if not targets or not targets[0].endswith(".vo"):
            continue
        where = locate(targets[0])
        if where is None or where[0] != name:
            raise Refused("rocq dep made a rule for %s, outside the theory" % targets[0])
        rel, imports, extra = where[1][:-len(".vo")], set(), set()
        for need in needs:
            found = locate(need)
            if found is None:
                continue
            if need.endswith(".vo"):
                imports.add((found[0], found[1][:-len(".vo")]))
            elif found != [name, rel + ".v"]:
                extra.add(tuple(found))
        entries[rel] = entry(rel, {"imports": sorted(imports), "extra": sorted(extra)})
    return entries


def read_part(theory, toolchain, command, start, number, files):
    """What a rocq dep of its own, started in the folder start, says of files: its messages, the entry of each file by
    its path without .v, and why it gives none, or None."""
    # A path from start, as rocq dep prints each path as it is given, some of them a hundred times.
    part, own = "rocq_dep.%d" % number, theory.own
    os.mkdir(os.path.join(start, part))
    laid = theory.lay_part(files, os.path.join(start, part))
    folders = [(os.path.join(part, folder), library) for folder, library in laid]
    # A name of the project file is read from the file's own folder.
    with open(os.path.join(start, part, "files"), "w") as f:
        f.writelines(os.path.join("own", rel) + "\n" for rel in files)
    instead = {library.given: folder for folder, library in folders[1:]}
    run = subprocess.run([instead.get(arg, arg) for arg in command] + ["-f", os.path.join(part, "files")],
                         capture_output=True, text=True, cwd=start)
    shutil.rmtree(os.path.join(start, part))
    messages = run.stderr
    for folder, library in folders:
        messages = re.sub(re.escape(folder) + r"\b", lambda _, tree=library.tree: tree, messages)
    roots = [(library.name, os.path.abspath(folder) + os.sep)
             for folder, library in [*folders, *((library.tree, library) for _, library in theory.numbered)]]
    known = {}

    def locate(path):
        """[theory, path in its tree] of path, or None for the toolchain's."""
        path = absolute(path, known)
        if path == toolchain or path.startswith(toolchain + os.sep):
            return None
        for name, root in roots:
            if path.startswith(root):
                return [name, path[len(root):]]
        raise Refused("%s is under no theory's tree given and not the toolchain's" % path)

    try:
        if run.returncode != 0:
            raise Refused("rocq dep exited %d over the files from %s to %s" % (run.returncode, files[0], files[-1]))
        missing = [line for line in messages.splitlines() if NOT_FOUND in line]
        if missing:
            raise Refused("rocq dep found no file of what a file requires:\n" + "\n".join(missing))
        entries = entries_of(run.stdout, locate, own.name)
        lacking = [rel[:-len(".v")] for rel in files if rel[:-len(".v")] not in entries]
        if lacking:
            raise Refused("rocq dep made no rule for %s" % ", ".join(lacking))
        return messages, entries, None
    except Refused as e:
        return messages, {}, str(e)


def begin(read):
    """Gives a process of main's pool its read_part, which a fork takes as it is, with the theory and its caches."""
    global READ
    READ = read


def read_next(number, files):
    return READ(number, files)


def main():
    out, listed, toolchain, theory, deps, command = parse_args(sys.argv[1:])
    with open(listed) as f:
        files = [line for line in f.read().splitlines() if line]
    lists = [files[at:at + PART] for at in range(0, len(files), PART)]
    start = tempfile.mkdtemp(prefix="rocq_dep.", dir=MEMORY)
    try:
        for name in os.listdir():
            os.symlink(os.path.abspath(name), os.path.join(start, name))
        theory = Theory(Library(*theory, files), [Library(*dep) for dep in deps])
        read = functools.partial(read_part, theory, os.path.abspath(toolchain), command, start)
        with concurrent.futures.ProcessPoolExecutor(max(1, min(PROCESSES, len(lists))),
                                                    multiprocessing.get_context("fork"), begin, (read,)) as pool:
            parts = list(pool.map(read_next, range(len(lists)), lists))
    finally:
        shutil.rmtree(start)
    sys.stderr.writelines(messages for messages, _, _ in parts)
    problems = ["rocq_dep.py: " + problem for _, _, problem in parts if problem]
    if problems:
        sys.exit("\n".join(problems))
    entries = {rel: text for _, part, _ in parts for rel, text in part.items()}
    with open(out, "w") as f:
        f.write("{\n%s\n}\n" % ",\n".join([entries[rel] for rel in sorted(entries)]) if entries else "{}\n")


if __name__ == "__main__":
    main()
