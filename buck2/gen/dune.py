"""OSS Verify's reader of dune texts, by an allowlist: a dune or a dune-project file may hold the shapes that the tree
uses, field by field, and any other text raises DuneError, naming the file, the stanza or field and why. A list of the
forms to refuse would pass each new form that dune adds, so the reader fails closed instead.

The generator (projects.py) reads with theory, images and project the texts that oft generate renders from its
templates (tools/oft/templates/harness-dune.tmpl, proof-dune.tmpl, images-dune.tmpl and dune-project.tmpl), so that a
template that renders a refused shape stops it. `python3 -I buck2/gen/dune.py [--root DIR] [PATH ...]` reads each file
named dune or dune-project at each PATH from DIR, a file or a folder at any depth (by default the whole of DIR, less
.git, .jj and _build), and refuses each file named dune-file or dune-workspace: it prints a line for each refused file
and exits 1 where one is, or where it read none. //buck2/gen:dune_check runs it over the tree's files. It imports
Python's own library alone.

A dune-project, at any depth, since dune reads a nested one as a sub-project's, holds only (lang dune V), (using rocq
V), (name N) and package stanzas with the fields name, synopsis, license, depends and allow_empty. So
accept_alternative_dune_file_name, which has dune read a file named dune-file in place of dune, is refused, and so is
every other stanza.

A dune file holds only:

  rocq.theory      the fields name, package and theories, and the fields that give Rocq flags (flags, modules_flags,
                   each *_flags), each holding one or more atoms of FLAG_ATOMS, none yet, so that no such field passes:
                   an empty one drops dune's :standard; plugins, which loads OCaml into Rocq, modules and every other
                   field are refused
  include_subdirs  qualified or no
  data_only_dirs   folder names
  rule             one of the tree's two shapes, matched field by field: elf-snapshot writing one module's .v and .hex
                   files in an images/ folder, and tests/toy's ELF builder, which writes one toy binary and no .v file

env, include, copy_files, subdir and every other stanza are refused, and so are a rule of any other shape and a rule
with no targets field, whose targets dune infers from its action. theory's facts are in the shape of
linux-process-semantics' DUNE_THEORIES, from its rules/rocq/dune_facts.py at 0c296a02.

It reads the text as dune 3.23's lexer does: a comment runs from `;` to the end of its line, and `#| |#` and `#;` are
no comments to dune, which gives their words to the stanza as atoms, so each of them stops the reader, as a block
string does. Of dune's escapes in a string, `\\'` and a backslash before CR LF stop it too: no file of the tree uses
them.
"""

import argparse
import os
import re
import sys

# dune's `:standard` for the flags of rocq compile.
STANDARD_FLAGS = ["-q"]
# The atoms that a field giving Rocq flags may hold, each admitted by its exact text: dune evaluates such a field
# (`:standard`, which an env stanza sets, and the ordered-set operator `\`), so no form is read for what it gives.
FLAG_ATOMS = frozenset()
THEORY_FIELDS = ("name", "package", "theories")
PACKAGE_FIELDS = ("name", "synopsis", "license", "depends", "allow_empty")
DUNE_STANZAS = ("rocq.theory", "include_subdirs", "data_only_dirs", "rule")
PROJECT_STANZAS = ("lang", "using rocq", "name", "package")
# What dune does with a refused stanza that the tester's plants used, for its message.
DOES = {
    "env": "it gives the rocq stanzas below it flags through :standard",
    "include": "it reads stanzas from another file",
    "dynamic_include": "it reads stanzas from a file that a rule writes",
    "copy_files": "it copies files, .v files among them, into the folder",
    "copy_files#": "it copies files, .v files among them, into the folder",
    "subdir": "it gives the stanzas of another folder",
    "accept_alternative_dune_file_name": "it has dune read a file named dune-file in place of dune",
}
# dune's escapes in a quoted string: a backslash before one of these characters, before three decimal digits (\ddd),
# before x and two hex digits (\xhh), or before a line break, which drops the break and the blanks after it.
ESCAPES = {"n": "\n", "t": "\t", "b": "\b", "r": "\r", "\\": "\\", '"': '"', " ": " "}
PROJECT_ROOT = "%{project_root}/"
# The names of the files that the scan reads, and the folders that it does not enter.
FILES = ("dune", "dune-project", "dune-file", "dune-workspace")
REFUSED_FILES = {
    "dune-file": "dune reads in place of dune under (accept_alternative_dune_file_name)",
    "dune-workspace": "gives every project below it stanzas, flags among them (env)",
}
SKIP = (".git", ".jj", "_build")


class DuneError(ValueError):
    """A dune text that this reader refuses, naming its file."""

    def __init__(self, path, why):
        super().__init__("%s: %s" % (path, why))


class Str(str):
    """A quoted string of a dune file, as opposed to an atom."""


class Shape:
    """The atoms of one place of a shape: those that regex matches whole, shown in a message as <name>."""

    def __init__(self, name, regex):
        self.name, self.regex = name, re.compile(regex)


LOGICAL = Shape("logical-name", r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
PACKAGE = Shape("package", r"[A-Za-z0-9][A-Za-z0-9_+\-]*")
FOLDER = Shape("folder", r"[A-Za-z0-9][A-Za-z0-9_.\-]*")
VERSION = Shape("version", r"[0-9]+\.[0-9]+")
SUBDIRS = Shape("qualified|no", r"qualified|no")
MODULE = Shape("Module", r"[A-Za-z_][A-Za-z0-9_]*")
MODULE_V = Shape("Module.v", MODULE.regex.pattern + r"\.v")
ELF = Shape("elf", r"(?:%\{project_root\}/)?[A-Za-z0-9_.+\-][A-Za-z0-9_.+\-/]*")
TOY_BINARY = Shape("binary.plain|binary.padded", r"[A-Za-z0-9_]+\.(?:plain|padded)")
TOY_NAME = Shape("name", r"[A-Za-z0-9_]+")
TOY_DUNE = re.compile(r"tests/toy/[^/]+/dune")


def parse(text, path):
    """The s-expressions of a dune text: lists of atoms, strings and lists, comments dropped."""
    stack = [[]]
    i = 0
    while i < len(text):
        c = text[i]
        if c == ";":
            while i < len(text) and text[i] != "\n":
                i += 1
        elif c == "(":
            stack.append([])
            i += 1
        elif c == ")":
            if len(stack) == 1:
                raise DuneError(path, "unbalanced )")
            done = stack.pop()
            stack[-1].append(done)
            i += 1
        elif c.isspace():
            i += 1
        elif c == '"':
            if text.startswith(('"\\|', '"\\>'), i):
                raise DuneError(path, "a block string, which this reader does not read")
            i += 1
            s = []
            while i < len(text) and text[i] != '"':
                if text[i] != "\\":
                    s.append(text[i])
                    i += 1
                    continue
                nxt = text[i + 1:i + 2]
                digits = text[i + 1:i + 4]
                if nxt in ESCAPES:
                    s.append(ESCAPES[nxt])
                    i += 2
                elif len(digits) == 3 and digits.isdigit() and int(digits) < 256:
                    s.append(chr(int(digits)))
                    i += 4
                elif nxt == "x" and len(text[i + 2:i + 4]) == 2 and all(
                        h in "0123456789abcdefABCDEF" for h in text[i + 2:i + 4]):
                    s.append(chr(int(text[i + 2:i + 4], 16)))
                    i += 4
                elif nxt == "\n":
                    i += 2
                    while i < len(text) and text[i] in " \t":
                        i += 1
                elif nxt == "'" or text.startswith("\r\n", i + 1):
                    raise DuneError(path, "the escape %s in a string, which dune reads and this reader refuses: no "
                                    "file of the tree uses it" % ("\\'" if nxt == "'" else "\\ before CR LF"))
                else:
                    raise DuneError(path, "the escape \\%s, which dune does not read" % nxt)
            if i >= len(text):
                raise DuneError(path, "a string with no closing quote")
            stack[-1].append(Str("".join(s)))
            i += 1
        else:
            j = i
            while j < len(text) and not text[j].isspace() and text[j] not in '();"':
                j += 1
            atom = text[i:j]
            if "#|" in atom or "|#" in atom:
                raise DuneError(path, "%s: dune reads no block comment, and gives its words as atoms" % atom)
            if atom.endswith("#") and text[j:j + 1] == ";":
                raise DuneError(path, "%s;: dune reads no datum comment, and gives the # as an atom" % atom)
            stack[-1].append(atom)
            i = j
    if len(stack) != 1:
        raise DuneError(path, "unbalanced (")
    return stack[0]


def _show(value):
    """value as dune text, a Shape as <its name>."""
    if isinstance(value, list):
        return "(%s)" % " ".join(map(_show, value))
    if isinstance(value, Shape):
        return "<%s>" % value.name
    if isinstance(value, Str):
        return '"%s"' % value.encode("unicode_escape").decode("ascii").replace('"', '\\"')
    return str(value)


def _matches(value, shape):
    """Whether value has shape: a list of shapes, a Shape, or an atom's text; a quoted string matches no shape."""
    if isinstance(shape, list):
        return isinstance(value, list) and len(value) == len(shape) and all(map(_matches, value, shape))
    if isinstance(value, (list, Str)):
        return False
    if isinstance(shape, Shape):
        return shape.regex.fullmatch(value) is not None
    return value == shape


def _stanzas(text, path):
    forms = parse(text, path)
    for form in forms:
        if not isinstance(form, list) or not form or isinstance(form[0], (list, Str)):
            raise DuneError(path, "%s, a top-level form that is not (stanza ...)" % _show(form))
    return forms


def _fields(form, path):
    out = {}
    for f in form[1:]:
        if not isinstance(f, list) or not f or isinstance(f[0], (list, Str)):
            raise DuneError(path, "%s: %s, which is not a field (name ...)" % (form[0], _show(f)))
        if f[0] in out:
            raise DuneError(path, "%s: the field %s twice" % (form[0], f[0]))
        out[f[0]] = f[1:]
    return out


def _plain(values, shape, path, what):
    """values as texts, each an atom of shape."""
    for v in values:
        if not _matches(v, shape):
            raise DuneError(path, "%s holds %s, which is not %s" % (what, _show(v), _show(shape)))
    return [str(v) for v in values]


def _expect(f, field, shape, path, what):
    """Refuse the field of fields f unless its values have shape, a list of shapes."""
    if not _matches(f[field], shape):
        raise DuneError(path, "%s: %s, where its shape is %s"
                        % (what, _show([field] + f[field]), _show([field] + shape)))


def _refused(kind, where, allowed):
    does = " (%s)" % DOES[kind] if kind in DOES else ""
    return "the stanza (%s ...), which %s may not hold%s: it holds only %s" % (kind, where, does, ", ".join(allowed))


def _theory(form, path):
    f = _fields(form, path)
    for field, values in f.items():
        if field == "flags" or field.endswith("_flags"):
            if not values:
                raise DuneError(path, "rocq.theory: the field (%s) with nothing in it, which drops dune's :standard "
                                "flags, -q among them" % field)
            for v in values:
                if isinstance(v, list) or v not in FLAG_ATOMS:
                    raise DuneError(path, "rocq.theory: the field (%s ...) holds %s, and a field that gives Rocq flags "
                                    "holds only allowlisted atoms (FLAG_ATOMS), of which there is none"
                                    % (field, _show(v)))
        elif field not in THEORY_FIELDS:
            raise DuneError(path, "rocq.theory: the field (%s ...), which is none of %s and gives no flags%s" % (
                field, ", ".join(THEORY_FIELDS), ": it loads OCaml into Rocq" if field == "plugins" else ""))
    name = _plain(f.get("name", []), LOGICAL, path, "rocq.theory: (name ...)")
    if len(name) != 1:
        raise DuneError(path, "rocq.theory with no one name")
    package = _plain(f.get("package", []), PACKAGE, path, "rocq.theory: (package ...)")
    if "package" in f and len(package) != 1:
        raise DuneError(path, "rocq.theory: (package ...) that names no one package")
    return {
        "name": name[0],
        "package": package[0] if package else None,
        "theories": _plain(f.get("theories", []), LOGICAL, path, "rocq.theory: (theories ...)"),
        "flags": [str(v) for v in f["flags"]] if "flags" in f else list(STANDARD_FLAGS),
        "exclude": [],
    }


def _rule_fields(f, path, what):
    if sorted(f) != ["action", "deps", "targets"]:
        raise DuneError(path, "%s with the fields %s, not targets, deps and action" % (what, " ".join(sorted(f))))


def _snapshot_run(file, module):
    return ["run", "elf-snapshot", "%{elf}", file, "--prefix", module, "--module-name", "M", "--namespace", LOGICAL]


def _elf_snapshot(f, path):
    """(module, its ELF as deps names it, elf-snapshot's arguments after the module's file, the targets)."""
    what = "an elf-snapshot rule"
    _rule_fields(f, path, what)
    if path.split("/")[-2:-1] != ["images"]:
        raise DuneError(path, "%s outside an images/ folder" % what)
    _expect(f, "action", [_snapshot_run(MODULE_V, MODULE)], path, what)
    run = f["action"][0]
    module = run[3][:-len(".v")]
    _expect(f, "action", [_snapshot_run(module + ".v", module)], path, what)
    _expect(f, "deps", [[":elf", ELF]], path, what)
    hexes = Shape(module + "_seg_NNN[_chunk_NNN].hex", re.escape(module) + r"_seg_[0-9]{3}(?:_chunk_[0-9]{3})?\.hex")
    _expect(f, "targets", [module + ".v"] + [hexes] * (len(f["targets"]) - 1), path, what)
    return module, str(f["deps"][0][1]), [str(a) for a in run[4:]], [str(t) for t in f["targets"]]


def _toy_elf(f, path):
    """The toy binary that tests/toy's ELF builder writes."""
    what = "tests/toy's ELF builder rule"
    _rule_fields(f, path, what)
    if not TOY_DUNE.fullmatch(path):
        raise DuneError(path, "%s outside a folder tests/toy/<binary>/" % what)
    _expect(f, "targets", [TOY_BINARY], path, what)
    binary = str(f["targets"][0])
    _expect(f, "deps", [[":gen", "../make_elf.py"], binary + ".sha256"], path, what)
    _expect(f, "action", [["progn", ["run", "python3", "%{gen}", TOY_NAME, binary],
                           ["run", "sha256sum", "--check", "--strict", "--quiet", binary + ".sha256"]]], path, what)
    return binary


def _rule(form, path):
    f = _fields(form, path)
    if "targets" not in f:
        raise DuneError(path, "a rule with no (targets ...), whose targets dune infers from its action")
    action = f.get("action", [])
    head = action[0][:2] if len(action) == 1 and isinstance(action[0], list) else []
    if head == ["run", "elf-snapshot"]:
        return "elf-snapshot", _elf_snapshot(f, path)
    if head[:1] == ["progn"]:
        return "toy ELF builder", _toy_elf(f, path)
    raise DuneError(path, "a rule whose action is %s, which is neither elf-snapshot's nor tests/toy's ELF builder's"
                    % _show(action))


def dune_file(text, path):
    """[(stanza, what it reads as)] of the dune file at path, from the root of the tree: a rocq.theory's facts, an
    include_subdirs' whether qualified, a data_only_dirs' folders, and a rule's (shape, what the shape reads)."""
    out = []
    for form in _stanzas(text, path):
        kind = form[0]
        if kind == "rocq.theory":
            out.append((kind, _theory(form, path)))
        elif kind == "include_subdirs":
            if not _matches(form, [kind, SUBDIRS]):
                raise DuneError(path, "%s, where its shape is %s" % (_show(form), _show([kind, SUBDIRS])))
            out.append((kind, form[1] == "qualified"))
        elif kind == "data_only_dirs":
            out.append((kind, _plain(form[1:], FOLDER, path, "(data_only_dirs ...)")))
        elif kind == "rule":
            out.append((kind, _rule(form, path)))
        else:
            raise DuneError(path, _refused(kind, "a dune file", DUNE_STANZAS))
    return out


def _package(form, path):
    f = _fields(form, path)
    for field in f:
        if field not in PACKAGE_FIELDS:
            raise DuneError(path, "package: the field (%s ...), which is none of %s"
                            % (field, ", ".join(PACKAGE_FIELDS)))
    if "name" not in f:
        raise DuneError(path, "a package with no name")
    _expect(f, "name", [PACKAGE], path, "package")
    if "synopsis" in f and not (len(f["synopsis"]) == 1 and isinstance(f["synopsis"][0], Str)):
        raise DuneError(path, "package: %s, which is not one quoted string" % _show(["synopsis"] + f["synopsis"]))
    if "license" in f and (not f["license"] or any(isinstance(v, list) for v in f["license"])):
        raise DuneError(path, "package: %s, which is not one or more licenses" % _show(["license"] + f["license"]))
    if "allow_empty" in f:
        _expect(f, "allow_empty", [], path, "package")


def project(text, path):
    """Refuse the dune-project text at path unless it holds only the allowlist's stanzas."""
    shapes = {"lang": ["lang", "dune", VERSION], "using": ["using", "rocq", VERSION], "name": ["name", PACKAGE]}
    for form in _stanzas(text, path):
        kind = form[0]
        if kind == "package":
            _package(form, path)
        elif kind not in shapes:
            raise DuneError(path, _refused(kind, "a dune-project", PROJECT_STANZAS))
        elif not _matches(form, shapes[kind]):
            raise DuneError(path, "%s, where its shape is %s" % (_show(form), _show(shapes[kind])))


def theory(text, path):
    """The facts of the dune text of a theory's folder at path, in the shape of linux-process-semantics'
    DUNE_THEORIES: {name, package, theories, flags, subdirs, exclude}; None for a folder that holds no theory, a
    barrier (include_subdirs no) that shuts the folder out of the theory above."""
    stanzas, subdirs = [], None
    for kind, value in dune_file(text, path):
        if kind == "rocq.theory":
            stanzas.append(value)
        elif kind == "include_subdirs" and subdirs is None:
            subdirs = value
        else:
            raise DuneError(path, "a stanza (%s ...)%s, which the build files of a theory's folder do not model"
                            % (kind, " again" if kind == "include_subdirs" else ""))
    if len(stanzas) > 1:
        raise DuneError(path, "two rocq.theory stanzas")
    if not stanzas:
        if subdirs is not False:
            raise DuneError(path, "no rocq.theory stanza and no (include_subdirs no)")
        return None
    facts = stanzas[0]
    facts["subdirs"] = bool(subdirs)
    return facts


def images(text, path):
    """[(module, its ELF's path from the root, elf-snapshot's arguments after the module's file, its targets)] of each
    rule of a unit's images/dune."""
    out = []
    for kind, value in dune_file(text, path):
        if kind != "rule" or value[0] != "elf-snapshot":
            raise DuneError(path, "a stanza (%s ...) that is no elf-snapshot rule, which a unit's images/dune holds "
                            "alone" % kind)
        module, elf, args, targets = value[1]
        if not elf.startswith(PROJECT_ROOT):
            raise DuneError(path, "the ELF of %s, %s, which is not %s<path>" % (module, elf, PROJECT_ROOT))
        out.append((module, elf[len(PROJECT_ROOT):], args, targets))
    return out


def read_file(root, rel):
    """Refuse the file at rel from root unless it is a dune or dune-project file that holds only the allowlist's
    shapes."""
    name = rel.rsplit("/", 1)[-1]
    if name in REFUSED_FILES:
        raise DuneError(rel, "a file named %s, which %s" % (name, REFUSED_FILES[name]))
    if name not in FILES:
        raise DuneError(rel, "neither a dune nor a dune-project file")
    try:
        with open(os.path.join(root, rel), encoding="utf-8", newline="") as f:
            text = f.read()
    except (OSError, UnicodeDecodeError) as e:
        raise DuneError(rel, "unread (%s)" % e) from None
    if name == "dune":
        dune_file(text, rel)
    else:
        project(text, rel)


def _files(root, paths):
    """Each path from root of paths' files, and of those named as FILES in paths' folders."""
    for p in paths:
        full = os.path.join(root, p)
        if not os.path.isdir(full):
            yield os.path.normpath(p)
            continue
        for top, dirs, names in os.walk(full):
            dirs[:] = sorted(d for d in dirs if d not in SKIP)
            for n in sorted(names):
                if n in FILES:
                    yield os.path.relpath(os.path.join(top, n), root)


def scan(root, paths):
    """(the number of files read, [the message of each refused one]) of _files(root, paths)."""
    count, refused = 0, []
    for rel in _files(root, paths):
        count += 1
        try:
            read_file(root, rel)
        except DuneError as e:
            refused.append(str(e))
    return count, refused


def main(argv=None):
    a = argparse.ArgumentParser(prog="buck2/gen/dune.py", description="Refuse each dune, dune-project and dune-file "
                                "file that leaves the allowlist of OSS Verify's dune reader.")
    a.add_argument("--root", default=".")
    a.add_argument("paths", nargs="*", default=["."], metavar="PATH")
    args = a.parse_args(argv)
    if not os.path.isdir(args.root):
        a.error("--root %s is no folder" % args.root)
    count, refused = scan(args.root, args.paths)
    for line in refused:
        print(line)
    if not count:
        print("dune.py: no dune or dune-project file at %s" % " ".join(args.paths))
        return 1
    print("dune.py: %d file(s) read, %d refused" % (count, len(refused)), file=sys.stderr)
    return 1 if refused else 0


if __name__ == "__main__":
    sys.exit(main())
