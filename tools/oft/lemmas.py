"""The list of top lemmas of a whole program's proof library (OSSV-980, R4): the file top-lemmas.txt in the library,
lib/ of the unit's proofs folder (layout.proof_lib_dir), which names the lemmas that `oft check --parts lemmas`
compiles and audits, whether the unit has statements or not.

The file holds one name a line, `<module>.<lemma>`: the module is the path of a file of the library with `.` for `/`
and no `.v` (`Closed` for lib/Closed.v, `Mem.Heap` for lib/Mem/Heap.v), and the lemma is defined at the top of that
file.  A line whose first character but blanks is `#` is a comment, and a blank line is nothing.  A line that is not
UTF-8 text, a name that is not of that form, and a name listed twice, are refused (parse), by oft check and by lint.

The check writes one wrapper for each module of the list (wrapper): it requires the module, then holds one
`Print Assumptions` of each of the module's lemmas a line, in list order, each into a file of its own; a wrapper that
does not compile names the line of its first error (failed_line), and so the lemma of that line.  judge says what the
axioms that Print Assumptions read of one lemma make of it.  check.check_lemmas compiles and reads; this module opens
no file."""
import re

LIST = "top-lemmas.txt"
# a Rocq identifier as a list names it, ASCII alone
_IDENT = r"[A-Za-z_][A-Za-z0-9_']*"
_NAME = re.compile(r"%s(?:\.%s)+" % (_IDENT, _IDENT))
# The wrapper's text: the line of its first lemma is FIRST_LINE, as in the wrapper whose outputs
# tests/fixtures/program/assumptions/ holds (its README.md), and the note that this tool wrote it is its last line
_WRAPPER_HEAD = """Require {module}.
Set Printing Fully Qualified.
"""
_WRAPPER_TAIL = "(* written by oft check; never supplied by a pull request: one lemma a line above *)\n"
FIRST_LINE = _WRAPPER_HEAD.count("\n") + 1
_LINE = 'Redirect "{out}" Print Assumptions {name}.\n'


def path(lib):
    """The list of the proof library lib (a path of the library's folder)."""
    return lib + "/" + LIST


def parse(data):
    """([(line number, name)] in list order, [(line number, why)] of each line refused) of the list's bytes, data: a
    line that is not UTF-8 text is refused, a comment's too, so that every reader of the list reads it alike."""
    names, refused, seen = [], [], {}
    for n, raw in enumerate(data.split(b"\n"), 1):
        try:
            line = raw.decode("utf-8")
        except UnicodeDecodeError as e:
            refused.append((n, "the line is not UTF-8 text (byte 0x%02x at column %d)" % (raw[e.start], e.start + 1)))
            continue
        name = line.strip(" \t\r")
        if not name or name.startswith("#"):
            continue
        if not _NAME.fullmatch(name):
            refused.append((n, "%r is not <module>.<lemma>: a module of the library, its path with '.' for '/', then "
                               "the lemma's name, each part a Rocq identifier" % name))
        elif name in seen:
            refused.append((n, "%s is listed twice (line %d first)" % (name, seen[name])))
        else:
            seen[name] = n
            names.append((n, name))
    return names, refused


def modules(names):
    """[(module, [lemma])] of the names, each module in the order of its first name, its lemmas in list order."""
    out = {}
    for name in names:
        module, _, lemma = name.rpartition(".")
        out.setdefault(module, []).append(lemma)
    return list(out.items())


def wrapper(prefix, module, lemmas):
    """(the text, {line number: lemma}) of the wrapper of one module of the library whose theory is prefix: the
    module's lemmas, one a line, each into the file <lemma>.out of the compile's working directory."""
    lines = {FIRST_LINE + i: lemma for i, lemma in enumerate(lemmas)}
    text = _WRAPPER_HEAD.format(module="%s.%s" % (prefix, module)) + "".join(
        _LINE.format(out=lemma, name="%s.%s.%s" % (prefix, module, lemma)) for lemma in lemmas) + _WRAPPER_TAIL
    return text, lines


_ERROR_AT = re.compile(r'^File "[^"\n]*Wrapper\.v", line (\d+), characters', re.M)


def failed_line(log_text):
    """The line of the wrapper that Rocq's first error in log_text names, or None."""
    m = _ERROR_AT.search(log_text)
    return int(m.group(1)) if m else None


def judge(full, axioms, allowed):
    """Why the lemma whose full name is full fails, given the axioms Print Assumptions read of it and the allowlist;
    None when it passes.  A lemma among its own axioms is one: Admitted, Axiom or Parameter, not a proof closed by Qed
    or Defined."""
    if full in axioms:
        return "is an axiom (Admitted, Axiom or Parameter), not a lemma whose proof is closed by Qed or Defined"
    outside = sorted(axioms - allowed)
    if outside:
        return "assumes axioms outside the allowlist: %s" % ", ".join(outside)
    return None
