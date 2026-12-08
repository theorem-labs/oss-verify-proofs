#!/usr/bin/env python3
"""The rules of the review workflow that code applies, whatever the model wrote (docs/review.md and
docs/review-answer.md).

    python3 .github/review/rules.py soundness <the .review directory> <section file> <summary section file> [blocking]
    python3 .github/review/rules.py dunes <tree>
    python3 .github/review/rules.py rocq <changed> <tree> <blobs>
    python3 .github/review/rules.py state <verdict> <items.json> <soundness: true or false>
    python3 .github/review/rules.py verdict <verdict> <items.json>
    python3 .github/review/rules.py fixes <commits.jsonl> <reviews.jsonl> <head>
    python3 .github/review/rules.py suggestions <fix.json> <pr.diff>
    python3 .github/review/rules.py import <head> <state> <screened> <hold> <paths.json> <CODEOWNERS> [<import paths>]
    python3 .github/review/rules.py table <author> <route> <outcome>
    python3 .github/review/rules.py marker <head> [<import paths>]
    python3 .github/review/rules.py newer-word <head> <read> <state> <run> <started> <step> [shows] [shown]

soundness: the fixed section of "The soundness of a Rocq proof", written to <section file> for the comment and to
<summary section file> for the run's summary, when the pull request adds or changes a Rocq proof: each changed file
that <directory>/rocq.json names (rocq, below), with each .v file under <directory>/head/, which holds each changed file
that the review reads as the pull request has it. Both files are empty when it changes none; status 1 when there is no
rocq.json. The review job applies it to an outside pull request alone. When <section file> is not empty, the review
job's comment step sets the verdict to person, unless `verdict` (below) gives blocking. A blocking verdict stays, so the
fix of a blocking finding runs first. With the word blocking, the section says that a person at Theorem reviews the
soundness when a later automated review gives no blocking finding, not next. Until the internal check of Theorem's copy
of a pull request runs Theorem's Rocq fork, with the fixes for rocq-prover/rocq#22651, #22760 and #22772, a pass of `oft
check` on the stock Rocq 9.2.0 checker does not show a proof sound: that checker accepts three public proofs of False.
The section says so, and lists, for the person who reviews the soundness, each line of the changed .v files that names
one of USES, starts an array literal, or names make in a file that names the array module: a search of the text, so a
name in a comment or a string counts too. None of these lines fails the pull request: sound proofs use the same
constructs. The search reads the changed .v files that the review read and no other file, so it follows no re-export,
and the section says so (REEXPORT): the list helps the person, and the verdict is the same whatever it lists. A proof
with no such line gets the section too, with the list of the words and marks that the search looks for: a tactic such as
lia can use the VM, and make can make a primitive array with no array literal, so a search of the text cannot exclude a
forgery, and the section says so, also for a .v file that the review read only in part. The section shows a path that
holds a control character, a ", a \\, a < or a > in quotes, with escapes as git writes them (path_text), so that no path
ends a line of the comment or writes HTML there. The comment's section lists at most LISTED lines, and says how many
more there are; the summary's lists lines up to SUMMARY_CHARS characters (GitHub drops a summary over 1 MiB), and says
how many more there are. Each .v file that <directory>/omitted.txt names as cut at 2 MiB was read only in part: the
section names it, and never says that no line names one of USES. When the review did not read each changed .v file, the
section says that no line names one of USES only of the .v files that it read. It names each other changed file of
rocq.json that the review read, and each one that it did not read (deleted, not a regular file, or removed with a
directory of the instructions of Claude Code), with why. The review job adds the section also to a comment that is the
one line of a possible undisclosed bug (docs/review.md, question 4), which names no file.

dunes: the object of each file of DUNE_FILES at the head, one on each line, for the gather job to fetch and read
(git cat-file --batch). <tree> is each file at the head (git ls-tree -r -z: git takes no glob there).

rocq: the changed files that "The soundness of a Rocq proof" takes, as JSON on standard output, [{path, why}], for
<directory>/rocq.json: a .v file, a dune, dune-project or dune-workspace file, and a file that a dune rule reads or
writes, at any depth (rocq_changes). <changed> is the changed paths (git diff --name-only -z), <tree> each file at the
head (git ls-tree -r -z), and <blobs> the texts of its files of DUNE_FILES (git cat-file --batch on what dunes gives).
Status 1 when one is not there.

state: the label state that a posted review ends in (docs/review.md, "Labels"), for the label block of review.yml.
- person: a person verdict.
- owner: a person verdict whose only points for a person are a code owner's approval of a steering file change (each
  question of the list that is not optional has the words "code owner", and there is no soundness section).
- change: a blocking verdict or a pass, with a change that is not optional in its list.
- decide: a pass whose items are each optional.
A blocking verdict with no such change names no change for the author, so its state is a person verdict's. So is the
state of a pass with a question that is not optional and no such change.

verdict: the verdict that the comment step takes for the model's verdict and list, on standard output. It is
blocking when state gives change, pass when state gives decide, and person for person and owner. Status 1 for a
verdict that is not pass, person or blocking.

fixes: the count of the fix reviews since the author's last own push (docs/review-answer.md, "The fix"), on standard
output. <commits.jsonl> is head's history as the API gives it (repos/<repo>/commits?sha=<head>), <reviews.jsonl> the
pull request's reviews, one JSON object on each line. A fix review is a review of github-actions[bot] whose body holds
the marker <!-- review-fix <commit> -->. It counts when <commit> is head, or a commit before head back to the author's
last own push: GitHub made each commit between them from a suggested change (committer web-flow, and a message that
starts with "Apply suggestion" or has the co-author line of github-actions[bot]), and that is not the author's own
push. So a fix review of an older push counts no more. Status 1 when head is not in <commits.jsonl>.

suggestions: the fix of <fix.json> ({summary, suggestions}, docs/review-answer.md), as JSON on standard output:
{summary, suggestions, off}. Under suggestions are only the suggestions whose lines are right-side lines of one hunk
of <pr.diff>: GitHub shows a suggested change only on the lines of one hunk. Under off is each other one. trim.py fix
posts it in the body of the review, with its replacement in a code block (none for a deletion), for the author to
make by hand. An off suggestion keeps any path that the model gave, and trim.py shows it as path_text does, so that
no path breaks the body.

import: the decision of docs/review.md, "Theorem's import", for the head <head> of an outside pull request, as JSON on
standard output: {record, state, marker, shown, why, owners, owned}. record is true when the rules of this decision
let the check run repo-pairs/import-approved record on <head>. The post job then makes its own checks (below). state
is the label state that the pull request ends in. marker is the line <!-- repo-pairs-import-paths <head>: <value> -->
of the check run's output text and of the label comment, where
<value> is <import paths> as one JSON string, or null when it is not given, so that each decision keeps the value it
rested on with the head it judged (review.yml keeps the time of the decision beside it in the label comment). shown is
<value> in a Markdown code span, the copy of it that a reader of the check run sees, since GitHub shows no HTML
comment. why lists each condition that keeps the check run off, for the run's log. owners, for a state whose next step
is the approval of a code owner (owner, owner-import, person-owner-import), is the owners that <CODEOWNERS> gives the
changed steering files, one list for each set of them, and owned is the line <!-- review-owners <owners> --> of the
label comment, whose text names them; for any other state, [] and "". <state> is the state that the
review of <head> ends in (state, above, or a state of the fix), or, for a relabel, the label state of the last
decision at <head>, or withdrawn: no comment says why a later run withdrew an approval of <head> (docs/review.md,
"Theorem's import"). <screened> is true when this run's screen passed <head>, when <head> has the check run already, or,
for a relabel, when the line repo-pairs-import-from of the last decision at <head> in its label comment ends in the
word screened: a screen passed <head> at that decision. <hold> is true while "The soundness of a Rocq proof" applies:
then each changed file must be a Markdown file.
<paths.json> is the list of the changed paths as the API gives them, the old path of a renamed file among them.
<CODEOWNERS> is .github/CODEOWNERS as main has it. <import paths> is the repository variable REPO_PAIRS_IMPORT_PATHS,
the paths of Theorem's import, one pattern on each line; with none given, the import does not run. When decision() gives
record true, import also reads the git mode of each changed file at <head> (modes_of, with gh and the repository REPO of
its environment). Later in the same step, review.yml makes its own checks, such as the author's kind, the route and the
token. Each changed file that <head> holds must be a regular file (mode 100644). A symbolic link or an executable file
gets no check run. A path at which <head> holds nothing, such as a deleted file or the old path of a rename, has no mode
and passes, when the answer of GitHub shows it (modes_of). A deleted path at which <head> holds a directory or a
submodule gets no check run, and so does a path whose directory is a file at <head>. Status 1 when a pattern or a path
is one that the import refuses. When decision() gives record true, status 1 also when REPO is not set or modes_of fails.
A state that the decision passes through (one of neither PASSED nor POINTS) needs neither the changed paths nor
CODEOWNERS: an empty list and an empty file do.

table: the row of one cell of TABLE, as JSON on standard output: what a run does, by the kind of the item's author
(AUTHORS: writer, outsider or unknown, which the trust job of review.yml decides once), the route (ROUTES: the task of
the trust job, or unscreened, a review with no screen of its own) and the outcome (OUTCOMES: the state that the run ends
in, or none, or runs-approved, or pending, an earlier withdrawal of the head whose comment stands). The row has these
fields: label, the label that the run sets (keep: it writes none; off: both labels come off; waits-on-author;
waits-on-theorem); waits and who, the last marker line of the label comment, which also gives its title; comment,
whether the run writes the label comment; approve, whether the run approves held runs; record, rule when decision()
decides at this cell whether the run records the check run repo-pairs/import-approved, else never; and withdraw,
whether the run withdraws an approval of the head for its own outcome. Each step of review.yml that labels, approves,
records or withdraws reads the row. Status 1 for a cell that TABLE does not hold: UNREACHABLE gives why the workflow
cannot reach it.

marker: the marker line <!-- repo-pairs-import-paths <head>: <value> --> of the label comment of a pull request at
<head>, with <import paths> as the value, as import writes it.

newer-word: the newest word on <head> of another run that outranks the word of this run (newer_word;
docs/automated-review.md, "The order of the words on a head"), for a step of review.yml that writes on <head>.
Standard input holds the item's comments, one JSON object on each line, as the API lists them. The first line of the
output is "<what> <time> <run>" of that word (review, hold, mark or label; - for a time or a run that is not known), or
- when no such word is there. The second line is the line that the step writes in its log when it gives way
(gives_way). <read> is the time from which this run counts, its read of the head (- when it keeps none), <state> the
state of the word of this run (kind_of), <run> the id of this run, <started> the time when its trust job started, and
<step> a key of GIVES_WAY. With the argument shows, only the words of runs that show a label count (their comments
have no line <!-- review-author <kind> -->). With the argument shown, a hold comment of the review that names no head
counts as the hold of a screen of <head>, as when the label comment shows the state screen: a relabel passes it when
its working job took the label of a screen's hold off.

The standard library of Python 3 alone.
"""

import fnmatch
import json
import os
import posixpath
import re
import subprocess
import sys

# Each construct of "The soundness of a Rocq proof" that a line can use: its name in the section, and its pattern.
USES = (
    ("vm_compute", re.compile(r"\bvm_compute\b")),
    ("vm_cast_no_check", re.compile(r"\bvm_cast_no_check\b")),
    ("native_compute", re.compile(r"\bnative_compute\b")),
    ("native_cast_no_check", re.compile(r"\bnative_cast_no_check\b")),
    ("<:", re.compile(r"(?<!<)<:")),
    ("<<:", re.compile(r"<<:")),
    ("PArray", re.compile(r"\bPArray\b")),
    ("PrimArray", re.compile(r"\bPrimArray\b")),
    # The primitives of the array type, which a file can register itself with no PArray (Primitive array := ...).
    ("#array_", re.compile(r"#array_\w*")),
)
# An array literal, [| a; b | default |], which can span lines, and whose elements can hold brackets (base.[0]), bars
# (a || b, the | of a match) and literals: literals() reads [| and |] as Rocq's tokens. An intro pattern such as
# [|n IH], [|[|]] or [|destruct n as [|]] is none, since a ] closes its [|.
BRACKETS = re.compile(r"\[\||\|\]|[\[\]|]")
# make of the array module: make in a file that names the array module or its primitives.
MAKE = re.compile(r"\bmake\b")
ARRAY_MODULE = re.compile(r"\bPArray\b|\bPrimArray\b|#array_")
# The search reads the words of the changed .v files that the review read, and of no other file, so it does not see a
# construct that such a file uses through a name or a module of another file. The section says so. The verdict does
# not rest on what the search lists.
REEXPORT = ("The search reads the changed `.v` files that the review read, and no other file. It does not find a "
            "construct that such a file uses through a name or a module of another file, for example through a "
            "re-export.")
# The most lines the section of the comment lists, and the most characters of the lines that the section in the run's
# summary lists: GitHub drops a step summary over 1 MiB.
LISTED = 100
SUMMARY_CHARS = 200_000
# The line of omitted.txt for a changed file that the gather job cut at 2 MiB (review.yml), after its path.
CUT_LINE = r": cut at 2 MiB of its [0-9]+ bytes$"

# The words "code owner" or "code owners", which the question of a steering file's approval holds (docs/review.md).
CODE_OWNER = re.compile(r"(?i)\bcode owners?\b")

# The fix: the account of this workflow's reviews, the marker of a fix review, and the header of a hunk of a git diff
# (its first line and its count of lines on each side, 1 when the diff leaves the count out).
BOT = "github-actions[bot]"
FIX_MARKER = re.compile(r"(?:^|\n)<!-- review-fix ([0-9a-f]{40}) -->(?:\n|$)")
# The line that GitHub adds to the message of a commit that applies a suggestion of github-actions[bot].
COAUTHOR = re.compile(r"(?mi)^co-authored-by: github-actions\[bot\] <41898282\+github-actions\[bot\]"
                      r"@users\.noreply\.github\.com>[ \t\r]*$")
HUNK = re.compile(r"@@ -\d+(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
# The escapes of a path that git writes in quotes (core.quotePath): a byte in octal, and these.
ESCAPES = {"a": 7, "b": 8, "t": 9, "n": 10, "v": 11, "f": 12, "r": 13, '"': 34, "\\": 92}

# What "The soundness of a Rocq proof" takes, besides a .v file: the files that dune reads as its own, at any depth;
# and the stanzas of a dune file that read files of its directory, and of each directory under it, that they name by
# no path (OCaml libraries, executables and tests, the preprocessing of a Rocq plugin, and an included file, whose own
# stanzas this file does not read). A Rocq theory (rocq.theory) builds its .v files alone, which count by their name.
DUNE_FILES = ("dune", "dune-project", "dune-workspace")
BUILDS_DIRECTORY = re.compile(r"\((?:library|executables?|tests?|(?:rocq|coq)\.pp|menhir|ocamllex|ocamlyacc"
                              r"|foreign_library|cinaps|include|dynamic_include)(?=[\s()]|$)")
# The tokens of a dune file (an atom, or a quoted string with its escapes), and its comments.
ATOM = re.compile(r'"((?:[^"\\]|\\.)*)"|;[^\n]*|#\|.*?\|#|[^\s()";]+', re.S)
# What splits a quoted string into the words of a shell command, such as the argument of bash or system in an action.
WORDS = re.compile(r"[\s<>|&;()='\x22`]+")
# %{project_root} and %{workspace_root}: the top of this repository, which has one dune-project there.
ROOT = re.compile(r"%\{(?:project_root|workspace_root)\}")


def present(review):
    """Each file under <review>/head/, as paths of the pull request, in order: each changed file that the review
    reads."""
    head = os.path.join(review, "head")
    found = []
    for root, _dirs, files in os.walk(head):
        for name in files:
            found.append(os.path.relpath(os.path.join(root, name), head).replace(os.sep, "/"))
    return sorted(found)


def omitted_text(review):
    try:
        with open(os.path.join(review, "omitted.txt"), encoding="utf-8", errors="surrogateescape", newline="") as f:
            return f.read()
    except FileNotFoundError:
        return ""


def cut_proofs(review, proofs):
    """The .v files of proofs that <review>/omitted.txt names as cut at 2 MiB: only their first 2 MiB are there."""
    omitted = omitted_text(review)
    return [p for p in proofs if re.search("(?m)^" + re.escape(p) + CUT_LINE, omitted)]


def unread(review, path):
    """Why the review did not read a changed file, as <review>/omitted.txt says: deleted, not a regular file, or
    removed with a directory of the instructions of Claude Code."""
    omitted = omitted_text(review)
    m = re.search("(?m)^" + re.escape(path) + r": (deleted|not a regular file \(mode [0-9]+\))$", omitted)
    if m:
        return m.group(1)
    for line in omitted.split("\n"):
        top, sep, _ = line.rpartition(": removed (instructions for Claude Code)")
        if sep and not _ and (path == top or path.startswith(top + "/")):
            return f"removed with {code(path_text(top))} (instructions for Claude Code)"
    return "not read"


def atoms(text):
    """Each atom and quoted string of a dune file, in order, with its comments taken out; and after a quoted string,
    each of its words (WORDS), since an action can run it as a shell command that reads or writes a path."""
    found = []
    for m in ATOM.finditer(text):
        if m.group(1) is not None:
            found.append(m.group(1))
            found += [w for w in WORDS.split(m.group(1)) if w and w != m.group(1)]
        elif not m.group(0).startswith((";", "#|")):
            found.append(m.group(0))
    return found


def named(atom, here):
    """The path of the repository, from the top, that an atom of the dune file in the directory here names, or None.
    %{project_root} and %{workspace_root} are the top, %{<kind>:<path>} is that path, and any other %{...} is taken
    out (so %{targets} alone names nothing); a glob names the directory before its first part with a glob character.
    A path outside the repository names nothing."""
    atom = ROOT.sub("\0", atom)
    atom = re.sub(r"%\{[A-Za-z0-9_-]+:([^{}]*)\}", r"\1", atom)
    atom = re.sub(r"%\{[^{}]*\}", "", atom)
    if "\0" in atom:
        atom, here = atom.rpartition("\0")[2].lstrip("/"), ""
    elif not atom or atom.startswith("/"):
        return None
    glob = None if " " in atom else re.search(r"[*?\[{]", atom)
    if glob:
        atom = atom[:glob.start()].rpartition("/")[0]
    path = posixpath.normpath(posixpath.join(here, atom)) if atom else (here or ".")
    if path == ".." or path.startswith("../"):
        return None
    return "" if path == "." else path


def rocq_changes(changed, dunes):
    """[(path, why)] of each path of changed that "The soundness of a Rocq proof" takes, in order: a .v file, a file
    of DUNE_FILES, a path that a dune file of the head names (named; a directory names each file under it), and a file
    under the directory of a dune file with a stanza of BUILDS_DIRECTORY. A subdir stanza's paths are from its
    directory too. dunes: {path: text} of each file of DUNE_FILES at the head."""
    names, builds = {}, {}
    for dune, text in sorted(dunes.items()):
        here = posixpath.dirname(dune)
        dirs = [here] + [posixpath.normpath(posixpath.join(here, s))
                         for s in re.findall(r"\(subdir\s+([^\s()]+)", text)]
        if BUILDS_DIRECTORY.search(text):
            builds.setdefault(here, dune)
        for atom in atoms(text):
            for d in dirs:
                path = named(atom, d)
                if path is not None:
                    names.setdefault(path, dune)
    found = []
    for path in changed:
        base = posixpath.basename(path)
        tops = [path] + [path.rsplit("/", n)[0] for n in range(1, path.count("/") + 1)] + [""]
        if base.endswith(".v"):
            why = f"a {code('.v')} file"
        elif base in DUNE_FILES:
            why = f"a {code(base)} file"
        elif (top := next((t for t in tops if t in names), None)) is not None:
            why = f"a path that {code(path_text(names[top]))} names"
        elif (top := next((t for t in tops[1:] if t in builds), None)) is not None:
            why = f"in the directory that {code(path_text(builds[top]))} builds"
        else:
            continue
        found.append((path, why))
    return found


def read_rocq(review):
    """[(path, why)] of <review>/rocq.json, which the gather job writes (rules.py rocq) for a pull request: each
    changed file that the rule takes, also one that the review does not read. A ValueError when it is not there."""
    try:
        with open(os.path.join(review, "rocq.json"), encoding="utf-8") as f:
            got = json.load(f)
    except FileNotFoundError:
        raise ValueError("no rocq.json: the gather job names the changed files that the soundness section takes")
    if not (isinstance(got, list) and all(isinstance(c, dict) and isinstance(c.get("path"), str)
                                          and isinstance(c.get("why"), str) for c in got)):
        raise ValueError("rocq.json is not a list of {path, why}")
    return [(c["path"], c["why"]) for c in got]


def uses(review, proofs):
    """[(path, line, [construct, ...])] of each line of proofs, the changed .v files under <review>/head/, that uses a
    construct of USES, an array literal or make of the array module, in the order of the files and their lines. Only a
    newline ends a line, as git numbers the lines of a diff."""
    found = []
    for path in proofs:
        with open(os.path.join(review, "head", path), encoding="utf-8", errors="replace", newline="") as f:
            text = f.read()
        lines = text.split("\n")
        at = {}
        for n, line in enumerate(lines, 1):
            for name, pattern in USES:
                if pattern.search(line):
                    at.setdefault(n, []).append(name)
        # Each literal's line, counted on from the one before it: once for a line with more than one literal.
        n, last = 1, 0
        for start in literals(text):
            n += text.count("\n", last, start)
            last = start
            if "[| |]" not in at.setdefault(n, []):
                at[n].append("[| |]")
        if ARRAY_MODULE.search(text):
            for n, line in enumerate(lines, 1):
                if MAKE.search(line):
                    at.setdefault(n, []).append("make")
        found += [(path, n, names) for n, names in sorted(at.items())]
    return found


def literals(text):
    """Where each array literal of text starts, in order: each [| that a |] closes, with a | of its own between them.
    A [ or a [| opens a level, and a ] or a |] closes the last one that is open, so a [| that a ] closes is no literal
    (BRACKETS)."""
    starts, levels = [], []   # levels: [where it opens, [ or [|, whether a | of its own was found] of each open one
    for m in BRACKETS.finditer(text):
        token = m.group(0)
        if token in ("[", "[|"):
            levels.append([m.start(), token, False])
        elif token == "|":
            if levels:
                levels[-1][2] = True
        elif levels:
            start, opened, bar = levels.pop()
            if token == "|]" and opened == "[|" and bar:
                starts.append(start)
    return sorted(starts)


def code(text):
    """text as one Markdown code span, in a fence longer than each run of backticks in it (trim.py's code)."""
    ticks = "`" * (max((len(r) for r in re.findall(r"`+", text)), default=0) + 1)
    pad = " " if text.startswith("`") or text.endswith("`") else ""
    return f"{ticks}{pad}{text}{pad}{ticks}"


# The escape of each character that git writes with a letter when it quotes a path (core.quotePath), and the
# characters that path_text quotes a path for: those that git quotes it for (a control character, a " and a \), and
# the < and > of HTML.
QUOTED = {chr(n): c for c, n in ESCAPES.items()}
QUOTES = re.compile(r'[\x00-\x1f\x7f-\x9f"\\<>]')


def path_text(path):
    """path as the section shows it, in a code span (trim.py's path_text): as it is, or, when it holds a character of
    QUOTES, in quotes with git's escapes (\\n, \\t, \\", \\\\), and the octal UTF-8 bytes of any other such character
    (\\074 for <). Git takes any byte but NUL in a path, a line break and <!-- too: so no path can end a line of the
    comment or start an HTML comment or a tag in it, and no path can read as another one."""
    if not QUOTES.search(path):
        return path
    return '"' + QUOTES.sub(lambda m: "\\" + QUOTED[m.group(0)] if m.group(0) in QUOTED
                            else "".join(f"\\{b:03o}" for b in m.group(0).encode("utf-8")), path) + '"'


def counted(n, word):
    """n and word, with an s after word unless n is 1: 1 more file, 2 more files."""
    return f"{n} {word}" + ("" if n == 1 else "s")


def listing(found, summary):
    """The list lines of the section for found: LISTED lines at most, or, for the run's summary, lines up to
    SUMMARY_CHARS characters."""
    lines, size = [], 0
    for path, n, names in found:
        line = f"- {code(f'{path_text(path)}:{n}')}: {', '.join(code(name) for name in names)}"
        size += len(line) + 1
        if (size > SUMMARY_CHARS) if summary else (len(lines) == LISTED):
            break
        lines.append(line)
    return lines


def files(entries, summary):
    """The list lines of the section for entries, [(path, why)]: LISTED at most, or, for the run's summary, lines up
    to SUMMARY_CHARS characters, and a line that counts the rest and, in the comment, says where they are listed."""
    def listed(summary):
        lines, size = [], 0
        for path, why in entries:
            line = f"- {code(path_text(path))}: {why}"
            size += len(line) + 1
            if (size > SUMMARY_CHARS) if summary else (len(lines) == LISTED):
                break
            lines.append(line)
        return lines
    lines = listed(summary)
    rest = len(entries) - len(lines)
    if rest and summary:
        lines.append(f"- {counted(rest, 'more file')}, which this list does not show.")
    elif rest:
        whole = len(listed(True))
        if whole == len(entries):
            lines.append(f"- {counted(rest, 'more file')}, which the run's summary lists.")
        else:
            lines.append(f"- {counted(rest, 'more file')}. The run's summary lists the first {counted(whole, 'file')}.")
    return "\n".join(lines)


def section(found, cut=(), other=(), unread=(), summary=False, proofs=True, blocking=False):
    """The fixed section on the soundness of a changed proof, with the lines that found holds, the .v files that were
    read only in part (cut), the other changed files of the rule that the review read (other) and the changed files of
    the rule that it did not read (unread), each [(path, why)]. proofs: whether the review read a changed .v file.
    summary: the section of the run's summary, which lists more lines. blocking: the review has a blocking finding, so
    the person's review of the soundness comes after the fix, once a later automated review gives no blocking finding.
    The kinds of file that the head names are the reasons that rocq_changes gives."""
    when = ("When a later automated review gives no blocking finding, a person at Theorem reviews it." if blocking
            else "A person at Theorem reviews it next.")
    head = (f"**Soundness of the proof.** You need to do nothing for this point. {when} "
            "This pull request adds, changes or deletes a file of one of these kinds:\n\n"
            "- a Rocq proof, a `.v` file\n"
            "- a dune file: `dune`, `dune-project` or `dune-workspace`\n"
            "- a path that a dune file names\n"
            "- a file in a directory that a dune file builds\n\n"
            "When `oft check` passes on the stock Rocq 9.2.0 checker, that does not show that the proof is sound. That "
            "checker accepts three public proofs of `False`: rocq-prover/rocq#22651, #22760 and #22772.")
    what = "the VM, the native compiler, a cast with no check, or a primitive array"
    parts = [head]
    if found:
        lines = listing(found, summary)
        rest = len(found) - len(lines)
        if rest and summary:
            lines.append(f"- {counted(rest, 'more line')}, which this list does not show.")
        elif rest:
            whole = len(listing(found, True))
            if whole == len(found):
                lines.append(f"- {counted(rest, 'more line')}, which the run's summary lists.")
            else:
                lines.append(f"- {counted(rest, 'more line')}. The run's summary lists the first "
                             f"{counted(whole, 'line')}.")
        # REEXPORT is a paragraph of its own, below the list, so that no paragraph has more than 6 sentences.
        parts.append("A search of the changed `.v` files found these lines. A line marked `make` has that word in a "
                     "file that names the array module or one of its primitives. Each other line has a word or a mark "
                     f"that can show a use of {what}. These lines do not fail the pull request. Sound proofs use the "
                     "same constructs.\n\n" + "\n".join(lines))
        parts.append(REEXPORT)
    # The search finds the words and marks of USES, array literals and make of the array module, and no other way to use
    # the constructs that they stand for: Ltac2's Std.vm uses the VM with none of them. So a sentence says which lines
    # the search lists, or that no line has a word or a mark of its list, and never that no line names a construct. The
    # sentence shows that list (marks), and the warning that a search of the text cannot show the proof uses none of the
    # constructs follows it, also when the review read a .v file only in part.
    marks = ("- " + ", ".join(code(name) for name, _ in USES if name != "#array_") + "\n"
             "- a word that starts with `#array_`\n"
             "- an array literal, `[| |]`\n"
             "- `make` in a file that names the array module or one of its primitives")
    stands = (f"Each of these words and marks can show a use of {what}. A search of the text cannot show that the "
              "proof uses none of these constructs. A tactic such as `lia` can use the VM. A proof can make a "
              "primitive array with `make` in a file that names neither the array module nor one of its primitives.")
    if cut:
        parts.append("These changed `.v` files are longer than 2 MiB. The review read only their first 2 MiB, so this "
                     "section lists no line after that:\n\n" + "\n".join(f"- {code(path_text(p))}" for p in cut))
        if not found:
            # REEXPORT names "the search": the sentence before the list says what the search found in the text that the
            # review read, which holds only the first 2 MiB of a cut file. No sentence says that no line of a cut file
            # has a word or a mark of the list. REEXPORT is a paragraph of its own, so that no paragraph has more than
            # 6 sentences.
            parts.append("A search of the text that the review read found no line with one of these words or marks:"
                         f"\n\n{marks}\n\n{stands}")
            parts.append(REEXPORT)
    elif not found and proofs:
        # A changed .v file that the review did not read (unread) is not searched: the sentence names only the files
        # that it read. REEXPORT is a paragraph of its own, so that no paragraph has more than 6 sentences.
        searched = " that the review read" if any(p.endswith(".v") for p, _ in unread) else ""
        parts.append(f"No line of the changed `.v` files{searched} has one of these words or marks:\n\n{marks}\n\n"
                     f"{stands}")
        parts.append(REEXPORT)
    if other:
        parts.append("These changed files are not `.v` files:\n\n" + files(other, summary))
    if unread:
        parts.append("The review did not read these changed files, so this section lists no line of them:\n\n"
                     + files(unread, summary))
    return "\n\n".join(parts)


def state(verdict, items, soundness):
    """The label state of a posted review. For the words blocking and pass, it follows the list, not the word of the
    verdict (docs/review.md, "The output"). A person verdict is person or owner, whatever its list holds.
    - A blocking verdict or a pass with a change that is not optional in its list is change.
    - A blocking verdict with no such change names no change for the author. Its state is person or owner, as for a
      list that holds only the soundness question.
    - A pass with a question that is not optional, and no such change, is person or owner too.
    - A pass whose items are each optional is decide.
    The comment step of review.yml reads this rule first (verdict, below), before it writes the soundness section."""
    if verdict not in ("pass", "person", "blocking"):
        raise ValueError(f"not a verdict: {verdict!r}")
    if verdict != "person" and any(i.get("kind") == "change" and not i.get("optional") for i in items):
        return "change"
    questions = [i for i in items if i.get("kind") == "question" and not i.get("optional")]
    if verdict == "pass" and not questions:
        return "decide"
    if not soundness and questions and all(CODE_OWNER.search(i.get("text") or "") for i in questions):
        return "owner"
    return "person"


def verdict_of(verdict, items):
    """The verdict that the comment step of review.yml takes for the model's verdict and list. It is blocking when
    state (with no soundness section) gives change, pass when it gives decide, and person for person or owner."""
    return VERDICTS[state(verdict, items, False)]


# --- the fix ------------------------------------------------------------------------------------------------------

def suggested(commit):
    """Whether GitHub made the commit from a suggested change: its committer is web-flow, and its message starts with
    "Apply suggestion" (GitHub's "Apply suggestion from @<login>" and "Apply suggestions from code review") or has the
    co-author line of github-actions[bot] (GitHub's dialog lets the author type the message, and it makes the account
    of each suggestion that the commit applies a co-author of it)."""
    message = (commit.get("commit") or {}).get("message") or ""
    return ((commit.get("committer") or {}).get("login") == "web-flow"
            and (message.startswith("Apply suggestion") or bool(COAUTHOR.search(message))))


def since_push(commits, head):
    """The commits from the author's last own push to head, newest first: head, and each first parent while GitHub
    made the commit from a suggested change, up to the first commit that GitHub did not make so. commits is head's
    history as the API gives it; a ValueError when head is not in it."""
    by_sha = {c.get("sha"): c for c in commits}
    if head not in by_sha:
        raise ValueError(f"{head} is not in the commits of its history")
    found, sha = [], head
    while sha in by_sha and sha not in found:
        found.append(sha)
        commit = by_sha[sha]
        parents = commit.get("parents") or []
        if not suggested(commit) or not parents:
            break
        sha = parents[0].get("sha")
    return found


def fixes(commits, reviews, head):
    """The fix reviews of github-actions[bot] for head or a commit back to the author's last own push."""
    since = set(since_push(commits, head))
    count = 0
    for review in reviews:
        m = FIX_MARKER.search(review.get("body") or "")
        if (review.get("user") or {}).get("login") == BOT and m and m.group(1) in since:
            count += 1
    return count


def unquote(path):
    """A path of a git diff as the file system names it. git writes a path with a quote, a backslash or a control
    character in quotes, with escapes, and also one with a byte over 127 unless core.quotePath is false. This takes
    either form: the gather's diff quotes only a control character, a " or a \\."""
    if not (len(path) >= 2 and path[0] == path[-1] == '"'):
        return path
    body, out, i = path[1:-1], bytearray(), 0
    while i < len(body):
        if body[i] == "\\" and re.match(r"[0-7]{3}", body[i + 1:i + 4]):
            out.append(int(body[i + 1:i + 4], 8))
            i += 4
        elif body[i] == "\\" and body[i + 1:i + 2] in ESCAPES:
            out.append(ESCAPES[body[i + 1]])
            i += 2
        else:
            out += body[i].encode("utf-8", "surrogateescape")
            i += 1
    return out.decode("utf-8", "surrogateescape")


def hunks(diff):
    """{path: [(first, last)]}: the right-side lines of each hunk of a git diff, by the path of its right side. Each
    line of a hunk is counted against its header, so a line of a file that starts as a header does (+++, diff --git)
    is read as the file's line."""
    found, path, old, new = {}, None, 0, 0
    for line in diff.split("\n"):
        if old > 0 or new > 0:
            tag = line[:1]
            if tag == "\\":
                continue
            old -= tag in (" ", "-")
            new -= tag in (" ", "+")
            continue
        if line.startswith("diff --git "):
            path = None
        elif line.startswith("+++ "):
            # git ends the name with a tab when it holds a space; a name that holds a tab is in quotes, so a raw tab at
            # its end is always git's.
            right = unquote(line[4:].removesuffix("\t"))
            path = right[2:] if right.startswith("b/") else None
        elif path is not None and (m := HUNK.match(line)):
            old = int(m.group(1) or 1)
            first, new = int(m.group(2)), int(m.group(3) or 1)
            if new:
                found.setdefault(path, []).append((first, first + new - 1))
    return found


def whole(n):
    return isinstance(n, int) and not isinstance(n, bool)


def on_diff(suggestion, found):
    """Whether each line that the suggestion replaces is a right-side line of one hunk of the diff."""
    first, last = suggestion["start_line"], suggestion["line"]
    return 1 <= first <= last and any(a <= first and last <= b for a, b in found.get(suggestion["path"], ()))


def suggestions(fix, diff):
    """{summary, suggestions, off} of the fix: under suggestions the suggestions on the diff, and under off each other
    one, in the order of the fix. A ValueError when the fix is not {summary, suggestions} of docs/review-answer.md."""
    if not (isinstance(fix, dict) and isinstance(fix.get("summary"), str) and isinstance(fix.get("suggestions"), list)):
        raise ValueError("the fix is not {summary, suggestions}")
    found, kept, off = hunks(diff), [], []
    for s in fix["suggestions"]:
        if not (isinstance(s, dict) and isinstance(s.get("path"), str) and whole(s.get("start_line"))
                and whole(s.get("line")) and isinstance(s.get("replacement"), str) and isinstance(s.get("why"), str)):
            raise ValueError("a suggestion is not {path, start_line, line, replacement, why}")
        s = {k: s[k] for k in ("path", "start_line", "line", "replacement", "why")}
        (kept if on_diff(s, found) else off).append(s)
    return {"summary": fix["summary"].strip(), "suggestions": kept, "off": off}


# --- Theorem's import (docs/review.md, "Theorem's import") ---------------------------------------------------------

# The glob rules of Theorem's import: Compile and Match of repo-pairs/paths/paths.go in Theorem's infrastructure
# repository at commit 9ba4230c5a3b8d9b05d04946d6456ead882abe19, the one path matcher of the import, ported. It answers
# as Copybara's glob() does: a pattern is a Java glob over the whole path. * matches a run of characters inside one
# part of the path, and ? one character; ** matches a run of characters across parts, so dir/** covers each file under
# dir/, and **/x matches x only below the top folder; [...] matches one character of a set and [!...] one outside it,
# and neither matches /; {a,b} matches either; \ makes the next character literal. Java's . does not match a line
# terminator, so ** stops at \n, \r, U+0085, U+2028 and U+2029, which *, ? and a bracket expression match. It refuses
# what Copybara refuses (an empty pattern, a . or .. part, a leading /, a glob that Java cannot translate) and the few
# patterns that paths.go refuses though Copybara accepts them; a path that is not valid UTF-8 is an error, never a
# nonmatch. Each case of paths_test.go at that commit is a test vector of tools/oft/tests/test_review.py.
ANY_RUN = "[^\n\r\x85\u2028\u2029]*"   # Java's .*
RELATIVISM = re.compile(f"(?:{ANY_RUN}/)?\\.\\.?(?:/{ANY_RUN})?")   # Copybara's FileUtil.RELATIVISM


def glob(pattern):
    """The regular expression of one pattern of the import, which matches a whole path; a ValueError when the import
    refuses the pattern (paths.go's compile)."""
    # Go reads each invalid UTF-8 byte of a pattern as U+FFFD; surrogateescape makes each one a lone surrogate.
    pattern = re.sub("[\ud800-\udfff]", "\ufffd", pattern)
    if pattern == "":
        raise ValueError("an empty pattern")
    if RELATIVISM.fullmatch(pattern):
        raise ValueError("a `.` or `..` part")
    if pattern.startswith("/"):
        raise ValueError("a leading /")
    return re.compile(f"(?:{translate(pattern)})")


def translate(pattern):
    """Java's sun.nio.fs.Globs.toUnixRegexPattern for Python's regular expressions (paths.go's translate)."""
    out, i, n, group = [], 0, len(pattern), False
    while i < n:
        c = pattern[i]
        i += 1
        if c == "\\":
            if i >= n:
                raise ValueError("no character to escape at the end")
            out.append(re.escape(pattern[i]))
            i += 1
        elif c == "[":
            found, i = bracket(pattern, i)
            out.append(found)
        elif c == "{":
            if group:
                raise ValueError("a group inside a group")
            out.append("(?:(?:")
            group = True
        elif c == "}":
            out.append("))" if group else r"\}")
            group = False
        elif c == ",":
            out.append(")|(?:" if group else ",")
        elif c == "*":
            if i < n and pattern[i] == "*":
                out.append(ANY_RUN)
                i += 1
            else:
                out.append("[^/]*")
        elif c == "?":
            out.append("[^/]")
        else:
            out.append("/" if c == "/" else re.escape(c))
    if group:
        raise ValueError("a group with no closing }")
    return "".join(out)


def bracket(pattern, i):
    """(a character class, the index after its ]) of the bracket expression whose [ is just before pattern[i], as Java
    reads it (paths.go's bracket). Java's translation reads it in UTF-16 code units: a leading ^ is a literal ^;
    otherwise a leading ! negates, and a - after it, or first, is a literal -. Then a unit other than -, / and ] that
    ends no range starts one, and a - after a range start makes a range to the next unit, refused when that unit is
    below the start's; a - with no range start, or a /, refuses the pattern. ] closes it, also in place of a range end,
    which leaves that - a literal -; the end of the pattern, or a NUL in place of a range end, leaves it open. Java's
    regular expression then reads the characters whole: a character, a - and one more character make a range, refused
    when its end is below its start. A range that ends on \\, on [ or on & before & is refused (paths.go's comment)."""
    data = pattern[i:].encode("utf-16-le")
    units = [int.from_bytes(data[k:k + 2], "little") for k in range(0, len(data), 2)]

    def unit(k):   # Java's next(): 0 past the end
        return units[k] if k < len(units) else 0

    k, negate, found = 0, False, []
    if unit(k) == ord("^"):
        found.append((ord("^"), ord("^")))
        k += 1
    else:
        if unit(k) == ord("!"):
            negate = True
            k += 1
        if unit(k) == ord("-"):
            found.append((ord("-"), ord("-")))
            k += 1
    start, has_start, last, closed = k, False, 0, False
    while k < len(units):
        c = units[k]
        k += 1
        if c == ord("]"):
            closed = True
            break
        if c == ord("/"):
            raise ValueError("a / inside a bracket expression")
        if c != ord("-"):
            has_start, last = True, c
            continue
        if not has_start:
            raise ValueError("a range with no start in a bracket expression")
        end = unit(k)
        k += 1
        if end == 0:
            break
        if end == ord("]"):
            closed = True
            break
        if end < last:
            raise ValueError("a range whose end is before its start in UTF-16 code units, in a bracket expression")
        if end in (ord("\\"), ord("[")) or (end == ord("&") and unit(k) == ord("&")):
            raise ValueError("a range that ends on \\, on [ or on && in a bracket expression")
        has_start = False
    if not closed:
        raise ValueError("a bracket expression with no closing ]")
    # The prefix is ASCII, and no surrogate pair holds a ], so the characters up to the first ] are the expression's.
    body = pattern[i + start:]
    body = body[:body.index("]")]
    rest = i + start + len(body) + 1
    j = 0
    while j < len(body):
        lo = hi = ord(body[j])
        j += 1
        if j + 1 < len(body) and body[j] == "-":
            hi = ord(body[j + 1])
            j += 2
            if hi < lo:
                raise ValueError("a range whose end is before its start in a bracket expression")
        found.append((lo, hi))
    if not found:
        raise ValueError("an empty bracket expression")
    if negate:   # Java's [[^/]&&[^set]]: neither the set nor /
        return "[^/" + "".join(span(r) for r in found) + "]", rest
    # Java's [[^/]&&[set]]: the set without /, which only a range can hold.
    kept = [part for r in found for part in without_slash(r)]
    if not kept:
        return r"[^\x00-\U0010ffff]", rest
    return "[" + "".join(span(r) for r in kept) + "]", rest


def without_slash(r):
    lo, hi = r
    if lo > ord("/") or hi < ord("/"):
        return [r]
    return ([(lo, ord("/") - 1)] if lo < ord("/") else []) + ([(ord("/") + 1, hi)] if hi > ord("/") else [])


def span(r):
    lo, hi = r
    return f"\\U{lo:08x}" + (f"-\\U{hi:08x}" if hi != lo else "")


def compile_globs(patterns):
    """The patterns of the import, compiled: a path matches when any of them does, and an empty list matches nothing."""
    found = []
    for p in patterns:
        try:
            found.append(glob(p))
        except ValueError as e:
            raise ValueError(f"path pattern {p!r}: {e}") from None
    return found


def matches(globs, path):
    """Whether path, relative to the top of the repository as git gives it, matches any of globs; a ValueError when it
    is not valid UTF-8 (a lone surrogate, as surrogateescape gives an invalid byte), also for an empty list."""
    try:
        path.encode("utf-8")
    except UnicodeEncodeError:
        raise ValueError(f"path {path!r}: not valid UTF-8") from None
    return any(g.fullmatch(path) for g in globs)


# The steering files (docs/review.md, "A change to a steering file"): each path that .github/CODEOWNERS on main gives
# an owner, and these, at any depth, whatever that file says.
ALWAYS = ("made_from.py", "AGENTS*.md", "CLAUDE*.md")
# The names whose files the gather job deletes from .review/head/, which holds the changed files of the head
# (review.yml, find -iname). .review/pr.diff still holds their changes. A path with a part of one of these names, in
# any letter case, is a steering file too. Each name is a pattern of fnmatch, in lower case.
REMOVED = (".claude", "agents*.md", "claude*.md")


def owner_regex(pattern):
    """The regular expression of a pattern of a CODEOWNERS file, which matches a whole path, as GitHub reads it (its
    page "About code owners"). A pattern with a / at its start or in its middle is anchored at the top of the
    repository; any other matches at any depth. * matches a run of characters inside one part of a path and ? one
    character; a part ** matches a run of parts (**/x, x/**, x/**/y); \\ makes the next character literal; [ ] and !
    are no syntax there. A pattern matches a path, or a directory that holds it, except that a trailing / matches only
    what such a directory holds, and a last part that is * alone matches only the files of its directory (GitHub's
    example docs/*)."""
    anchored = pattern.startswith("/")
    body = pattern[1:] if anchored else pattern
    directory = body.endswith("/")
    if directory:
        body = body[:-1]
    anchored = anchored or "/" in body
    parts = body.split("/")
    rx = "" if anchored else "(?:.*/)?"
    for i, part in enumerate(parts):
        if part == "**":
            if len(parts) == 1:
                rx += ".*"
            elif i == 0:
                rx += "(?:.*/)?"
            elif i == len(parts) - 1:
                rx += "/.*"
            else:
                rx += "/(?:.*/)?"
            continue
        if i > 0 and parts[i - 1] != "**":
            rx += "/"
        j = 0
        while j < len(part):
            if part[j] == "\\" and j + 1 < len(part):
                rx += re.escape(part[j + 1])
                j += 2
                continue
            rx += {"*": "[^/]*", "?": "[^/]"}.get(part[j]) or re.escape(part[j])
            j += 1
    if parts[-1] != "**" and directory:
        rx += "/.*"
    elif parts[-1] not in ("*", "**"):
        rx += "(?:/.*)?"
    return re.compile(rx, re.S)


ALWAYS_RE = [owner_regex(p) for p in ALWAYS]


def owner_rules(text):
    """[(regex, owners)] of each line of a CODEOWNERS file that holds a pattern, in order. A line whose first word
    starts with # is a comment, and a word that starts with # ends the owners."""
    found = []
    for line in text.split("\n"):
        words = line.split()
        if not words or words[0].startswith("#"):
            continue
        owners = []
        for word in words[1:]:
            if word.startswith("#"):
                break
            owners.append(word)
        found.append((owner_regex(words[0]), owners))
    return found


def owners_of(rules, path):
    """The owners that the last line of the CODEOWNERS file whose pattern matches path names (GitHub takes that line);
    none when no line matches."""
    for regex, owners in reversed(rules):
        if regex.fullmatch(path):
            return owners
    return []


def steering(rules, path):
    """Whether path is a steering file, at any depth. It is one in each of these cases:
    - it is one of ALWAYS
    - a part of it matches one of REMOVED in any letter case (the gather job deletes such a file from .review/head/)
    - the CODEOWNERS file gives it an owner (owners_of)."""
    return (any(r.fullmatch(path) for r in ALWAYS_RE)
            or any(fnmatch.fnmatchcase(part.lower(), name) for part in path.split("/") for name in REMOVED)
            or bool(owners_of(rules, path)))


# The git mode of a regular file that is not executable. A check run approves a head only when each changed file that
# the head holds has this mode. A path at which the head holds nothing has no mode. A directory or a submodule at a
# deleted path has its own mode (0o40000 or 0o160000), so the head gets no approval.
REGULAR = 0o100644
# The most trees of directories that one query of modes_of asks GitHub for.
TREES = 100


def modes_of(repo, head, paths, gh="gh"):
    """The git mode at head of each of paths, as {path: mode}. The modes come from the tree of the directory of each
    path, as GitHub's GraphQL API gives it (TreeEntry.mode). One query asks for at most TREES trees, with the gh
    command gh. The mode is None when the answer shows that head holds nothing at that path. A deleted file and the old
    path of a rename are such paths. The answer shows it with a tree that lists no such entry. It also shows it with a
    null object for a directory that head does not hold. A directory or a submodule at a path gives its own mode. Each
    other answer gives a ValueError, for example:
    - gh fails (a gh that is not found raises FileNotFoundError, and one that cannot start for another cause raises
      another OSError)
    - the answer is not JSON, or it has errors
    - the answer does not hold a directory that the query asked for
    - the object of a directory has no list of entries (it is no tree, such as a file at the directory's path, or its
      entries are not a list)
    - an entry has no name, or its mode is not a whole number."""
    owner, _, name = repo.partition("/")
    dirs = sorted({posixpath.dirname(p) for p in paths})
    found = {}
    for start in range(0, len(dirs), TREES):
        part = dirs[start:start + TREES]
        asked = " ".join(f"d{i}: object(expression: {json.dumps(head + ':' + d)}) "
                         "{ ... on Tree { entries { name mode } } }" for i, d in enumerate(part))
        query = f"query {{ repository(owner: {json.dumps(owner)}, name: {json.dumps(name)}) {{ {asked} }} }}"
        out = subprocess.run([gh, "api", "graphql", "-f", f"query={query}"], capture_output=True, text=True)
        try:
            got = json.loads(out.stdout)
        except ValueError:
            got = None
        if isinstance(got, dict) and got.get("errors"):
            raise ValueError(f"GitHub answered the query of the trees of the changed files at {head} with errors: "
                             f"{out.stdout.strip()[-300:]}")
        if out.returncode != 0:
            raise ValueError(f"GitHub gave no trees of the changed files at {head}: "
                             f"{(out.stderr or out.stdout).strip()[-300:]}")
        try:
            repository = got["data"]["repository"]
            for i, d in enumerate(part):
                tree = repository[f"d{i}"]
                if tree is None:  # a null object: head holds no such directory
                    continue
                if not isinstance(tree["entries"], list):
                    raise TypeError
                for e in tree["entries"]:
                    if type(e["mode"]) is not int:
                        raise TypeError
                    found[posixpath.join(d, e["name"])] = e["mode"]
        except (TypeError, KeyError, AttributeError):
            raise ValueError(f"GitHub's answer does not give the mode of each changed file at {head}: "
                             f"{out.stdout.strip()[-300:]}") from None
    return {p: found.get(p) for p in paths}


# A path that the check run can approve: under projects/<project>/<harness>/proofs/, or that unit's README.md.
UNIT = re.compile(r"projects/[^/]+/[^/]+/(?:proofs/.+|README\.md)", re.S)
# The label states of an outside pull request with no blocking finding (docs/review.md, "Labels"): with no point for a
# person at Theorem, and with points (a person verdict, a code owner's approval among them).
PASSED = ("decide", "import", "copy", "owner-import", "approved")
POINTS = ("person", "owner", "person-decide", "person-import", "person-copy", "person-owner-import")
# The states whose next step is an approval of the code owners of the changed steering files, whom their label comment
# names (owned).
OWNED = ("owner", "owner-import", "person-owner-import")


def decision(state, screened, hold, paths, owners, value, modes=None):
    """{record, state, why, owners} of the import subcommand (above), with owners the text of the CODEOWNERS file and
    value the variable's text or None. modes is what modes_of gives for paths: a changed file with a mode at the head
    other than REGULAR gets no check run. With modes None, this rule is not applied: the import subcommand calls with
    no modes first, and calls again with the modes when that first answer records. A state that is not one of PASSED
    or POINTS (a blocking finding, say) stays as it is, with no check run."""
    if not (isinstance(paths, list) and all(isinstance(p, str) for p in paths)):
        raise ValueError("the changed paths are not a list of strings")
    if state not in PASSED + POINTS:
        return {"record": False, "state": state, "why": [f"the review of this head ends in the state {state}"],
                "owners": []}
    points = state in POINTS
    globs = None if value is None else compile_globs([line for line in value.split("\n") if line])
    rules = owner_rules(owners)
    why = [] if screened else ["the screen of this run did not read this head, and it has no check run"]
    if points:
        why.append("the review names points for a person at Theorem")
    why += [f"{json.dumps(p)}: not under projects/<project>/<harness>/proofs/, and not that unit's README.md"
            for p in paths if not UNIT.fullmatch(p)]
    steer = [p for p in paths if steering(rules, p)]
    why += [f"{json.dumps(p)}: a steering file" for p in steer]
    why += [f"{json.dumps(p)}: not a regular file (git mode {modes[p]:o})" for p in paths
            if modes is not None and modes.get(p) not in (None, REGULAR)]
    # The code owners whose approval the changed steering files need: one list for each set of owners that the
    # CODEOWNERS file gives them. GitHub needs the approval of one owner of each file.
    named = []
    for p in steer:
        got = owners_of(rules, p)
        if got and got not in named:
            named.append(got)
    if hold:
        why += [f"{json.dumps(p)}: not a Markdown file, while the soundness hold lasts"
                for p in paths if not p.endswith(".md")]
    out = [] if globs is None else [p for p in paths if not matches(globs, p)]
    why += [f"{json.dumps(p)}: not a path of Theorem's import" for p in out]
    record = not why
    if globs is None:
        end = "decide"
    elif out:
        end = "copy"
    elif record:
        end = "approved"
    elif named:
        end = "owner-import"
    else:
        end = "import"
    # A code owner's approval alone (owner) stays the next step that the label names with no variable; with the
    # variable, the import's approval of a steering file's change names the code owners too (owner-import). Other
    # points for a person come first: that review, then the next step of the import. With no code owner to name (the
    # CODEOWNERS file gives no owner to a changed file of ALWAYS, or to any changed file), a person at Theorem takes
    # that step.
    if state == "owner" and end == "decide" and named:
        end = "owner"
    elif points and state != "owner" and end == "owner-import":
        end = "person-owner-import"
    elif points and end in ("decide", "import", "copy"):
        end = "person-" + end
    return {"record": record, "state": end, "why": why, "owners": named if end in OWNED else []}


def value_text(value):
    """The variable's text of a decision as one JSON string, or null for none, in ASCII and with no < or >, so that it
    cannot end the HTML comment of the marker line."""
    return json.dumps(value).replace("<", "\\u003c").replace(">", "\\u003e")


def marker(head, value):
    """The marker line of a decision: the head, and value_text of the variable."""
    return f"<!-- repo-pairs-import-paths {head}: {value_text(value)} -->"


def shown(value):
    """value_text of the variable in a Markdown code span: the copy that a reader of the check run sees, since GitHub
    shows no HTML comment."""
    return code(value_text(value))


def owned(named):
    """The line of the label comment that keeps the code owners that an owner state's text names (OWNED): named, the
    owners of decision, as JSON in ASCII and with no < or >, as value_text writes it; none when named is empty."""
    return f"<!-- review-owners {value_text(named)} -->" if named else ""


# --- the author's kind, and what a run does by it ----------------------------------------------------------------

# The kinds of an item's author, which the trust job of review.yml decides once, by trusted: writer, an account that
# has write access or is one of the APPS; outsider, an account with no write access, or an App that is not one of the
# APPS; unknown, an account whose access GitHub did not say. HANDS_OFF is a check that comes before this table.
AUTHORS = ("writer", "outsider", "unknown")
# The routes: the tasks of the trust job, but measure, which reads no item. catchup is the catch-up of a head with no
# review (the close and the reopen), and every other catch-up gets the task review, answer or draft. unscreened is a
# review or a rescreen with no screen of its own (the trust job's route review): the post job's steps of Theorem's
# import and of its withdrawal read its cells (docs/review.md, "Theorem's import"). Such a review records no check
# run, and a failed condition of the files withdraws nothing. It withdraws by the rule of the reviews of the head,
# which review.yml's import step applies. Each other output of its cells is that of the route review.
ROUTES = ("review", "rescreen", "answer", "draft", "reply", "approve", "conflict", "catchup", "relabel", "stop",
          "unscreened")
# Each state of the label comment (docs/review.md, "Labels"), with the label that an outside item gets in it and whom
# that label waits on: Sami, or the code owners that the comment's line review-owners names. None for no label.
LABELS = {
    "fix": ("waits-on-author", None), "change": ("waits-on-author", None),
    "fix-soundness": ("waits-on-author", None), "change-soundness": ("waits-on-author", None),
    "conflict": ("waits-on-author", None), "replied": ("waits-on-author", None),
    "draft": ("waits-on-theorem", "Sami"), "person": ("waits-on-theorem", "Sami"),
    "owner": ("waits-on-theorem", "owners"), "screen": ("waits-on-theorem", "Sami"),
    "runs": ("waits-on-theorem", "Sami"), "runs-app": ("waits-on-theorem", "Sami"),
    "will-fix": ("waits-on-theorem", "Sami"), "fix-stop": ("waits-on-theorem", "Sami"),
    "stopped": ("waits-on-theorem", "Sami"), "decide": ("waits-on-theorem", "Sami"),
    "import": ("waits-on-theorem", "Sami"), "copy": ("waits-on-theorem", "Sami"),
    "owner-import": ("waits-on-theorem", "owners"), "person-decide": ("waits-on-theorem", "Sami"),
    "person-import": ("waits-on-theorem", "Sami"), "person-copy": ("waits-on-theorem", "Sami"),
    "person-owner-import": ("waits-on-theorem", "Sami"), "withdrawn": ("waits-on-theorem", "Sami"),
    "approved": (None, None), "working": (None, None), "held": (None, None),
}
STATES = tuple(LABELS)
# The outcomes: each state, and three words that are no state. none: the run ends in no state, only in marker lines
# (mark keeps the state that the label comment shows). runs-approved: the approval of a first-time contributor's held
# runs after a clean screen. pending: an earlier withdrawal of the head whose comment stands (the comment of
# github-actions[bot] on the item whose first line is <!-- review-withdraw-pending <head> -->), which a run that reads
# the head withdraws again. The comment can stand after the change of the check runs completed, when the deletion of
# the comment failed.
OUTCOMES = STATES + ("none", "runs-approved", "pending")
# The groups of outcomes that the rows below name. DECIDED: the states that the decision on Theorem's import gives.
# BLOCKING: a blocking finding and the states of its fix. HOLDS: the states of a hold. ISSUE: the states of an issue.
# PULL: the states of a pull request.
DECIDED = PASSED + POINTS
BLOCKING = ("change", "fix", "will-fix", "fix-stop", "change-soundness", "fix-soundness")
HOLDS = ("screen", "held", "stopped")
ISSUE = ("draft", "replied", "working") + HOLDS
PULL = tuple(s for s in STATES if s not in ("draft", "replied"))
# The states that wait on the author (LABELS) but replied, and fix-stop, which waits on Theorem but whose text asks the
# author for a change too: the stop of the held work of an answer keeps the one that the label comment keeps. A held
# answer answers the question that the author wrote after the reply, so its stop keeps no replied.
ASKED = tuple(s for s, (label, _who) in LABELS.items()
              if label == "waits-on-author" and s != "replied") + ("fix-stop",)
# What withdraws an approval for Theorem's import (R20), in four cases. On a route that reviews or screens the head of
# a pull request (JUDGES): a person verdict, a blocking finding, or a screen that did not pass (CAUSES). On a route whose
# review decides on the import with a screen of its own or of an earlier run (DECIDES): a decision that does not record
# the check run (FILES). On a relabel: a review of the head since its newest screened review with a person verdict or
# a blocking finding (POINTS and BLOCKING: the relabel reads it as its outcome). On a route that reads the head (READS:
# a relabel, or a review with no screen of its own): an earlier withdrawal whose comment stands (pending). REVIEWS: the
# routes whose cells are the review's.
JUDGES = ("review", "rescreen", "answer", "approve")
DECIDES = ("review", "rescreen")
REVIEWS = DECIDES + ("unscreened",)
READS = ("relabel", "unscreened")
CAUSES = POINTS + BLOCKING + ("screen",)
FILES = ("decide", "import", "copy", "owner-import")
# The states whose decision can record the check run: decision() gives record true only with them.
RECORDED = ("approved", "decide")


def cell(author, route, outcome):
    """The outputs of a cell, by the rules that docs/review.md, "Labels" and "Theorem's import" give:
    label: keep (the run writes no label), off (both labels come off), waits-on-author or waits-on-theorem;
    waits and who: the last marker line of the label comment (<!-- waits-on-author --> or
    <!-- waits-on-theorem: <who> -->) and its title, None for none; comment: whether the run writes the label comment,
    with the outcome as its state (with no label and no waits line, only when the item has a label comment);
    approve: whether the run approves held runs; record: rule, when decision() decides the record at this cell, else
    never; withdraw: whether the run withdraws a standing approval of the head, when the outcome is its own.
    An outsider gets the label of the state (R5). A writer gets no label, and no label comment, but for a screen's
    hold of a review: its label comment then waits on Theorem, with no label. An unknown author keeps its label, and
    the run writes none. A rule that holds back (withdraw) reads each kind alike, but for the cause access below; a rule
    that grants (approve, record) reads outsider alone. The route unscreened gives the cells of the route review, with
    no record and with no withdrawal for a failed condition of the files, but for a writer or an unknown author: a pass
    of such a run withdraws an earlier approval for the cause access, since only an outsider's pass approves. A route
    that reads the head (READS) withdraws for the outcome pending, which no other route reaches."""
    judged = "review" if route == "unscreened" else route
    label, who = LABELS.get(outcome, (None, None))
    shown = author == "outsider" and outcome in LABELS
    held = author == "writer" and judged in DECIDES and outcome == "screen"
    if shown:
        got = {"label": label or "off", "waits": label, "who": who, "comment": True}
    elif held:
        got = {"label": "off", "waits": "waits-on-theorem", "who": "Sami", "comment": True}
    else:
        got = {"label": "off" if author == "writer" else "keep", "waits": None, "who": None, "comment": False}
    got["approve"] = author == "outsider" and route == "approve" and outcome == "runs-approved"
    got["record"] = "rule" if (author == "outsider" and route in DECIDES + ("relabel",)
                               and outcome in RECORDED) else "never"
    got["withdraw"] = ((judged in JUDGES and outcome in CAUSES) or (judged in DECIDES and outcome in FILES
                                                                     and (route != "unscreened" or author != "outsider"))
                       or (route == "relabel" and outcome in POINTS + BLOCKING)
                       or (route in READS and outcome == "pending"))
    return got


# The cells that the workflow reaches: (authors, routes, outcomes, where review.yml reaches them).
ROWS = (
    (("outsider",), REVIEWS, PULL,
     "the post job's state (the review's, its fix's, the decision's), the working job's start, a hold, and the state "
     "that a hold gives back after a run by hand with no screen. At unscreened: the decision of a review with no screen "
     "of its own"),
    (("outsider",), ("answer",), STATES + ("none",),
     "the answer's own state, the state that it gives back, the one that mark keeps, the working job's start and a hold"),
    (("outsider",), ("draft",), ISSUE, "the draft, the working job's start, a hold and the state that a hold gives back"),
    (("outsider",), ("reply",), ("replied", "held", "stopped"),
     "the approved reply, and the holds of its post job: held, or at REVIEW_TRIES tries replied or stopped"),
    (("outsider",), ("approve",), ("runs-approved", "runs", "runs-app", "none", "working") + HOLDS,
     "the approval of the held runs, the state of a head whose runs a person approves, the working job's start, a hold"),
    (("outsider",), ("conflict",), ("conflict", "held"),
     "the request to resolve the conflict, and the holds of its post job: held, or at REVIEW_TRIES tries conflict"),
    (("outsider",), ("catchup",), PULL + ("none",),
     "the record of the catch-up, the state that mark keeps, and the hold of a close that did not open again"),
    (("outsider",), ("relabel",), PULL,
     "the decision again, the state that it gives back, the working job's start, the hold of its post job, the "
     "verdict of a review of the head since its newest screened review, which withdraws, and withdrawn, while the "
     "comment of an earlier withdrawal of the head stands and no comment carries its verdict"),
    (("outsider",), ("stop",), ("stopped", "screen") + ASKED,
     "the stop of a held work or of the runs of one name, of a screen's hold of the head now, which stays the "
     "screen's, and of the held work of an answer whose label comment keeps a state of ASKED"),
    (("outsider",), READS, ("pending",),
     "a relabel and a review with no screen of its own while the comment of an earlier withdrawal of the head stands"),
    (("writer",), REVIEWS, DECIDED + ("change",) + HOLDS,
     "the post job's state (the review's and the decision's), and a hold of a screen of an outsider's push"),
    (("writer",), ("reply",), ("replied",), "the approved reply"),
    (("writer",), ("conflict",), ("conflict",), "the request to resolve the conflict of a run by hand"),
    (("writer",), ("stop",), ("stopped", "screen"),
     "the stop of a held work, and of a screen's hold of the head now, which stays the screen's"),
    (("writer",), ("unscreened",), ("pending",),
     "a review with no screen of its own while the comment of an earlier withdrawal of the head stands"),
    (("unknown",), ("review", "unscreened"), DECIDED + ("change", "change-soundness") + HOLDS,
     "a run by hand of the task review: the post job's state, and a hold of the screen that the run asks for"),
    (("unknown",), ("draft",), ("draft",) + HOLDS, "a run by hand of the task review of an issue: the draft, a hold"),
    (("unknown",), ("conflict",), ("conflict",), "a run by hand of the task review of a pull request with a conflict"),
    (("unknown",), ("relabel",), DECIDED + ("change", "withdrawn"),
     "a relabel of a head that has the App's check run, the verdict of a review of the head since its newest "
     "screened review, which withdraws, and withdrawn"),
    (("unknown",), READS, ("pending",),
     "a relabel and a review by hand with no screen while the comment of an earlier withdrawal of the head stands"),
)


def others(*reached):
    """Each outcome that is none of reached."""
    kept = set().union(*reached)
    return tuple(o for o in OUTCOMES if o not in kept)


# Why a route that READS does not hold never gets the outcome pending, for an outsider and for an unknown author
# (UNREACHED).
NOT_PENDING = ("only a relabel, or a review with no screen of its own, gets the outcome pending from the comment of an "
               "earlier withdrawal")
# The cells that the workflow cannot reach: (authors, routes, outcomes, why).
UNREACHED = (
    (("outsider",), REVIEWS, ("draft", "replied"), "an outside issue gets the task draft, never a review"),
    (("outsider",), REVIEWS + ("relabel",), ("none",), "the run ends in a state, or its label job does not run"),
    (("outsider",), REVIEWS + ("answer", "catchup", "relabel"), ("runs-approved",),
     "only the task approve approves held runs"),
    (("outsider",), ("draft",), others(ISSUE), "the draft is an issue's, and it ends in a state"),
    (("outsider",), ("reply",), others(("replied", "held", "stopped")),
     "a reply ends in its post, or in a hold of its post job"),
    (("outsider",), ("approve",), others(("runs-approved", "runs", "runs-app", "none", "working"), HOLDS),
     "an approval ends in its approval of the held runs, the state of its head's held runs, or a hold"),
    (("outsider",), ("conflict",), others(("conflict", "held")),
     "the request ends in its post, or in a hold of its post job, which ends in held, or in conflict at REVIEW_TRIES "
     "tries"),
    (("outsider",), ("catchup", "relabel"), ("draft", "replied"), "the task is a pull request's"),
    (("outsider",), ("stop",), others(("stopped", "screen"), ASKED),
     "the stop ends in stopped or screen, or in a state that an answer's label comment keeps: a fix, a change, "
     "fix-stop or conflict"),
    (("outsider",), ("review", "rescreen", "answer", "catchup"), ("pending",), NOT_PENDING),
    (("writer",), REVIEWS, BLOCKING[1:],
     "only an outsider's pull request gets a fix, and the text of the soundness rule in its label comment"),
    (("writer",), REVIEWS, ("working",), "the working job runs for an outsider's item alone"),
    (("writer",), REVIEWS, ("runs", "runs-app", "runs-approved"), "the approval of held runs is an outsider's task"),
    (("writer",), REVIEWS, ("conflict", "draft", "replied", "none"),
     "a review ends in its own state: a merge conflict gets the task conflict, and an issue's review is no draft"),
    (("writer",), REVIEWS, ("withdrawn",),
     "only a relabel gives this state, and a writer's item gets no relabel and no label comment that keeps a state"),
    (("writer",), ("answer", "draft", "approve", "catchup", "relabel"), OUTCOMES,
     "the trust job gives this task only for an outsider's item"),
    (("writer",), ("reply",), others(("replied",)), "a reply posts, and no hold follows a writer's post job"),
    (("writer",), ("conflict",), others(("conflict",)), "the request posts, and no hold follows a writer's post job"),
    (("writer",), ("stop",), others(("stopped", "screen")), "the stop ends in the state stopped, or screen"),
    (("writer",), DECIDES, ("pending",),
     "only a review with no screen of its own gets the outcome pending from the comment of an earlier withdrawal"),
    (("unknown",), ("rescreen", "answer", "reply", "approve", "catchup", "stop"), OUTCOMES,
     "the trust job stops the run red when GitHub did not say whether the author has write access"),
    (("unknown",), ("review", "unscreened"), others(DECIDED, ("change", "change-soundness", "pending"), HOLDS),
     "a run by hand of the task review: no fix, no working job, no approval and no hold that gives a state back"),
    (("unknown",), ("review",), ("pending",), NOT_PENDING),
    (("unknown",), ("draft",), others(("draft",), HOLDS), "the draft is an issue's, and it ends in a state"),
    (("unknown",), ("conflict",), others(("conflict",)), "the request posts, and no hold follows its post job"),
    (("unknown",), ("relabel",), others(DECIDED, ("change", "pending", "withdrawn")),
     "no working job reads a state to give back, so the relabel decides again, decides none, withdraws for a newer "
     "review's verdict, or gives withdrawn"),
)


def expand(specs, value):
    """{(author, route, outcome): value(author, route, outcome, why)} of each cell of specs; a ValueError when two
    specs give the same cell."""
    got = {}
    for authors, routes, outcomes, why in specs:
        for key in ((a, r, o) for a in authors for r in routes for o in outcomes):
            if key in got:
                raise ValueError(f"two rows give the cell {key}")
            got[key] = value(*key, why)
    return got


TABLE = expand(ROWS, lambda a, r, o, _why: cell(a, r, o))
UNREACHABLE = expand(UNREACHED, lambda _a, _r, _o, why: why)


def lookup(author, route, outcome):
    """The row of a cell of TABLE; a ValueError for any other cell."""
    key = (author, route, outcome)
    if key not in TABLE:
        why = UNREACHABLE.get(key, "no such cell")
        raise ValueError(f"not a cell of the table: {author} {route} {outcome}: {why}")
    return TABLE[key]


# --- the order of the words on a head ------------------------------------------------------------------------------
# word_time, comment_word, word_key, outranks and newer_word are copied from theorem-labs/rocq-linux-process-semantics
# .github/review/rules.py at e29eab6c (its pull request #152) and adapted to this repository: its markers (the states
# of the line review-verdict, the line review-read of a review comment and of a hold comment, the run line of a review
# comment and of a mark, the line review-withdraw-pending-read of a mark, and the line review-author), its hold comments
# of before the line review-screen-held, and a run whose review keeps no time of its read. label_word adds the label
# comment, which keeps the read of the word that it shows. docs/automated-review.md, "The order of the words on a head",
# gives the rule. The post step and the hold job, which run before any checkout of .github/review, hold the same rule in
# jq (the block "words" of review.yml). Only the hold job's call (L) counts the label comment there.
RANKS = {"read": 0, "pass": 1, "blocking": 2, "person": 2, "hold": 3}
# The kind of the word of each state of a review's line <!-- review-verdict <state> -->.
VERDICTS = {"decide": "pass", "person": "person", "owner": "person", "change": "blocking", "will-fix": "blocking",
            "fix-stop": "blocking", "fix": "blocking"}
TIME = r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z"
REVIEW_READ = re.compile(rf"<!-- review-read ({TIME}) -->")
REVIEW_VERDICT = re.compile(r"<!-- review-verdict ([a-z-]+) -->")
REVIEW_STATE = re.compile(r"<!-- review-state ([a-z-]+) -->")
# The marker of a hold that the rescreen pass tries again: <!-- review-held-<kind> <origin> <tries> <by> <head> -->,
# where by is the run that wrote the hold.
HELD_BY = re.compile(r"<!-- review-held-[a-z]+ [0-9]+ [0-9]+ ([0-9]+) .*")
PENDING_RUN = re.compile(r"<!-- review-withdraw-pending-run ([1-9][0-9]*) hold -->")
PENDING_READ = re.compile(rf"<!-- review-withdraw-pending-read ({TIME}) -->")
# The run that posted a review comment: the post step writes this line into its header.
REVIEW_RUN = re.compile(r"<!-- review-run ([1-9][0-9]*) -->")
# What a run that gives way calls its own word, and the sentence of what it does not do, by its step (gives_way).
GIVES_WAY = {"import": ("the verdict of this run", "This run records no check run."),
             "label": ("the state of this run", "The label job of this run writes no label and no label comment."),
             "relabel": ("that screened review", "This relabel records no check run.")}


def header(lines):
    """The lines at the start of lines that are HTML comments of one line: the markers of a comment of the workflow."""
    top = []
    for line in lines:
        if not re.fullmatch(r"<!-- [^>]* -->", line):
            break
        top.append(line)
    return top


def last_match(pattern, lines):
    """The first group of the last line of lines that pattern matches whole, or None."""
    found = [m.group(1) for m in map(pattern.fullmatch, lines) if m]
    return found[-1] if found else None


def kind_of(state):
    """The kind of the word (RANKS) that a run gives with state, a state of a review's verdict or of the label comment:
    hold for screen, read for a state that gives no word."""
    if state in RANKS:
        return state
    base = state.removesuffix("-soundness")
    if state in VERDICTS or base in VERDICTS:
        return VERDICTS.get(state) or VERDICTS[base]
    return "hold" if state == "screen" else "pass" if state in PASSED else "person" if state in POINTS else "read"


def word_key(read, kind):
    """The place of the word (read, kind) in the order of the words on a head: by read, a time as GitHub gives it, or
    "" (no time, before each time), then by the rank of kind (RANKS)."""
    return read or "", RANKS[kind]


def outranks(word, other):
    """Whether word, (read, kind), comes after other in the order of the words on a head (word_key)."""
    return word_key(*word) > word_key(*other)


def word_time(c, lines, top, kind):
    """The time from which c, a comment of BOT as the API lists it, counts as a word of kind on its head: the time when
    its run read the head (its line review-read, or for a mark its line review-withdraw-pending-read), never the time
    when it posted. With no such line, a review that passes counts at no time ("", before each time), and any other
    comment from when GitHub last changed it (updated_at): both fail closed."""
    read = last_match(PENDING_READ if lines[0].startswith("<!-- review-withdraw-pending ") else REVIEW_READ, top)
    return read or ("" if kind == "pass" else c.get("updated_at") or "")


def comment_word(c, head, shown):
    """(time, kind, run, what, shows) of the word on head that c, a comment of BOT as the API lists it, gives, or None.
    time is its word_time; run is the run that wrote it, "" when it names none (a review comment of before the line
    review-run names none); shows is False when its line <!-- review-author <kind> --> says that its run shows no label.
    - review: a review comment of head with its line review-verdict; kind is the kind of that verdict (VERDICTS), and
      run is the run of its line review-run.
    - hold: a hold comment of the screen of head (its line <!-- review-screen-held <head> -->), or, while shown (the
      newest label comment shows the state screen and names head), a hold comment of the review that names no head.
    - mark: a comment of a withdrawal of head whose run line names a hold: the mark of a screen that held head, which
      counts as the hold of its run from the time when that run read the head."""
    if (c.get("user") or {}).get("login") != BOT:
        return None
    lines = (c.get("body") or "").split("\n")
    top = header(lines)
    shows = not any(line.startswith("<!-- review-author ") for line in top)
    if lines[:2] == ["<!-- review -->", f"<!-- review-head {head} -->"]:
        kind = VERDICTS.get(last_match(REVIEW_VERDICT, top) or "")
        run = last_match(REVIEW_RUN, top) or ""
        return (word_time(c, lines, top, kind), kind, run, "review", shows) if kind else None
    if lines[0] == "<!-- review-held -->":
        if f"<!-- review-screen-held {head} -->" in lines or (shown and lines[1:2] != ["<!-- review-held-for answer -->"]
                                                              and not any(x.startswith("<!-- review-screen-held ")
                                                                          for x in lines)):
            return word_time(c, lines, top, "hold"), "hold", last_match(HELD_BY, lines) or "", "hold", shows
        return None
    run = PENDING_RUN.fullmatch(lines[1]) if lines[1:] else None
    if lines[0] == f"<!-- review-withdraw-pending {head} -->" and run:
        return word_time(c, lines, top, "hold"), "hold", run.group(1), "mark", shows
    return None


def newest_label(comments):
    """The lines of the newest label comment of BOT among comments, or [] when there is none."""
    labels = [(c.get("body") or "").split("\n") for c in comments if (c.get("user") or {}).get("login") == BOT
              and (c.get("body") or "").startswith("<!-- review-label -->\n")]
    return labels[-1] if labels else []


def names_head(lines, head):
    """Whether the lines of a label comment name head in its marker line repo-pairs-import-paths."""
    return any(line.startswith(f"<!-- repo-pairs-import-paths {head}: ") for line in lines)


def screen_shown(comments, head):
    """Whether the newest label comment of BOT among comments shows the state screen and names head in its marker line:
    then a hold comment of the review that names no head (one of before the line review-screen-held) is the hold of a
    screen of head."""
    lines = newest_label(comments)
    return lines[1:2] == ["<!-- review-state screen -->"] and names_head(lines, head)


def label_word(comments, head):
    """The word on head that the newest label comment of BOT among comments gives, as comment_word gives it, or None.
    The comment names head in its marker line, and its line review-read keeps the read of the run whose word its state
    shows: a word of a run that shows a label, of the kind of that state (kind_of). A state that gives no word, and a
    comment with no line review-read (one of before that line), give none."""
    lines = newest_label(comments)
    state = REVIEW_STATE.fullmatch(lines[1]) if lines[1:] else None
    read = last_match(REVIEW_READ, lines)
    kind = kind_of(state.group(1)) if state else "read"
    return (read, kind, "", "label", True) if read and kind != "read" and names_head(lines, head) else None


def newer_word(comments, head, read, kind, started, run, shows=False, shown=False):
    """The newest word on head of another run that outranks the own word of this run, (read, kind), as comment_word
    and label_word give it, or None. comments are the item's comments as the API lists them. read is the time when this
    run read the head, or "" when it keeps none: against a hold, a mark or the label comment it then counts at no time,
    which fails closed, and against a review from started, the time when this run's trust job started. run is the id of
    this run: a word that names this run never counts, as an earlier attempt of this run can have written it. With
    shows, only the words of runs that show a label count. With shown, a hold comment that names no head counts as a
    hold of head (screen_shown). Of such words, the newest (word_key), and the later in the list at the same place."""
    shown = shown or screen_shown(comments, head)
    found = None
    for word in [comment_word(c, head, shown) for c in comments] + [label_word(comments, head)]:
        if not word or (run and word[2] == run) or (shows and not word[4]):
            continue
        mine = (read or ("" if word[3] != "review" else started), kind)
        if outranks(word[:2], mine) and (found is None or word_key(*word[:2]) >= word_key(*found[:2])):
            found = word
    return found


def gives_way(word, head, read, started, step):
    """The line of the run's log of a run whose step gives way to word, the newer word of another run (newer_word):
    which word, the time from which it counts, the time from which this run counts (read and started, as newer_word
    reads them), that the word comes after the own word of this run, and what the step does not do (GIVES_WAY)."""
    at, kind, run, what = word[:4]
    own, undone = GIVES_WAY[step]
    if step == "relabel":
        mine = (f"The run of the newest screened review of {head} read {head} at {read}." if read
                else f"The newest screened review of {head} keeps no time of the read of its run.")
    elif read and read != started:
        mine = f"This run read {head} at {read}."
    elif read:
        mine = f"This run keeps no time of its read of {head}, so it counts from the start of its trust job, {read}."
    else:
        mine = f"This run keeps no time of its read of {head}."
    if what == "review":
        said, name = f"Another run posted a review of {head}. That review counts from {at or 'no time'}.", "review"
    elif what == "mark":
        said, name = (f"The screen of run {run} held {head}, and that run wrote a comment of a withdrawal of {head}. "
                      f"That comment counts from {at}."), "comment"
    elif what == "label":
        said, name = (f"The label comment shows the state of another run of {head}. That run read {head} at "
                      f"{at}."), "state"
    else:
        said, name = f"The screen of another run held {head}. That hold counts from {at}.", "hold"
    return f"{said} {mine} That {name} comes after {own} (by time, then by rank). {undone}"


def json_lines(path):
    with open(path, encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def zero_list(path):
    """The NUL-separated records of a file that git wrote with -z, as the file system names them."""
    with open(path, "rb") as f:
        return [r.decode("utf-8", "surrogateescape") for r in f.read().split(b"\0") if r]


def dune_entries(tree):
    """[(object, path)] of each blob of tree (git ls-tree -r -z of the head) whose name is one of DUNE_FILES, in its
    order."""
    entries = []
    for record in zero_list(tree):
        meta, _, path = record.partition("\t")
        kind = meta.split(" ")
        if len(kind) == 3 and kind[1] == "blob" and posixpath.basename(path) in DUNE_FILES:
            entries.append((kind[2], path))
    return entries


def dune_texts(tree, blobs):
    """{path: text} of each entry of dune_entries(tree), from blobs (git cat-file --batch on the objects that dunes
    names). A ValueError when git did not give one of them."""
    with open(blobs, "rb") as f:
        data = f.read()
    objects, at = {}, 0
    while at < len(data):
        end = data.find(b"\n", at)
        header = data[at:end if end >= 0 else len(data)].decode("ascii", "replace").split(" ")
        if end < 0 or len(header) != 3 or header[1] != "blob" or not header[2].isdigit():
            raise ValueError(f"git gave no blob: {' '.join(header)[:100]}")
        size = int(header[2])
        objects[header[0]] = data[end + 1:end + 1 + size].decode("utf-8", "replace")
        at = end + 1 + size + 1
    texts = {}
    for oid, path in dune_entries(tree):
        if oid not in objects:
            raise ValueError(f"git gave no object {oid} of {path}")
        texts[path] = objects[oid]
    return texts


def main(argv):
    if len(argv) in (4, 5) and argv[0] == "soundness" and argv[4:] in ([], ["blocking"]):
        review = argv[1]
        try:
            rocq = dict(read_rocq(review))
        except ValueError as e:
            print(f"rules.py: {e}", file=sys.stderr)
            return 1
        kept = present(review)
        proofs = [p for p in kept if p.endswith(".v")]
        kept = set(kept)
        for p in proofs:
            rocq.setdefault(p, f"a {code('.v')} file")
        texts = ["", ""]
        if rocq:
            other = [(p, why) for p, why in sorted(rocq.items()) if not p.endswith(".v") and p in kept]
            missed = [(p, unread(review, p) + ("" if p.endswith(".v") else f", {why}"))
                      for p, why in sorted(rocq.items()) if p not in kept]
            found, cut = uses(review, proofs), cut_proofs(review, proofs)
            texts = [section(found, cut, other, missed, summary=summary, proofs=bool(proofs),
                             blocking=len(argv) == 5) + "\n" for summary in (False, True)]
        for path, text in zip(argv[2:4], texts):
            with open(path, "w", encoding="utf-8", errors="surrogateescape") as f:
                f.write(text)
        return 0
    if len(argv) == 4 and argv[0] == "rocq":
        try:
            changes = rocq_changes(zero_list(argv[1]), dune_texts(argv[2], argv[3]))
        except ValueError as e:
            print(f"rules.py: {e}", file=sys.stderr)
            return 1
        sys.stdout.write(json.dumps([{"path": p, "why": why} for p, why in changes]) + "\n")
        return 0
    if len(argv) == 2 and argv[0] == "dunes":
        sys.stdout.write("".join(f"{oid}\n" for oid in dict.fromkeys(oid for oid, _ in dune_entries(argv[1]))))
        return 0
    if len(argv) == 4 and argv[0] == "state" and argv[3] in ("true", "false"):
        with open(argv[2], encoding="utf-8") as f:
            items = json.load(f)
        print(state(argv[1], items, argv[3] == "true"))
        return 0
    if len(argv) == 3 and argv[0] == "verdict":
        with open(argv[2], encoding="utf-8") as f:
            items = json.load(f)
        try:
            print(verdict_of(argv[1], items))
        except ValueError as e:
            print(f"rules.py: {e}", file=sys.stderr)
            return 1
        return 0
    if len(argv) == 4 and argv[0] == "fixes" and re.fullmatch(r"[0-9a-f]{40}", argv[3]):
        try:
            print(fixes(json_lines(argv[1]), json_lines(argv[2]), argv[3]))
        except ValueError as e:
            print(f"rules.py: {e}", file=sys.stderr)
            return 1
        return 0
    if len(argv) == 3 and argv[0] == "suggestions":
        with open(argv[1], encoding="utf-8") as f:
            fix = json.load(f)
        with open(argv[2], "rb") as f:
            diff = f.read().decode("utf-8", "surrogateescape")
        try:
            kept = suggestions(fix, diff)
        except ValueError as e:
            print(f"rules.py: {e}", file=sys.stderr)
            return 1
        sys.stdout.write(json.dumps(kept, ensure_ascii=False) + "\n")
        return 0
    if (len(argv) in (7, 8) and argv[0] == "import" and re.fullmatch(r"[0-9a-f]{40}", argv[1])
            and argv[3] in ("true", "false") and argv[4] in ("true", "false")):
        with open(argv[5], encoding="utf-8") as f:
            paths = json.load(f)
        with open(argv[6], encoding="utf-8", errors="replace") as f:
            owners = f.read()
        value = argv[7] if len(argv) == 8 else None
        try:
            args = (argv[2], argv[3] == "true", argv[4] == "true", paths, owners, value)
            got = decision(*args)
            # The modes cost a read of GitHub, so import reads them only when decision() gives record true. Later in
            # the same step, review.yml checks the author's kind, the route and the token.
            if got["record"]:
                if not os.environ.get("REPO"):
                    raise ValueError("no REPO in the environment, so the modes of the changed files are not known")
                got = decision(*args, modes=modes_of(os.environ["REPO"], argv[1], paths))
        except ValueError as e:
            print(f"rules.py: {e}", file=sys.stderr)
            return 1
        got["marker"], got["shown"], got["owned"] = marker(argv[1], value), shown(value), owned(got["owners"])
        print(json.dumps(got))
        return 0
    if len(argv) == 4 and argv[0] == "table":
        try:
            row = lookup(*argv[1:])
        except ValueError as e:
            print(f"rules.py: {e}", file=sys.stderr)
            return 1
        print(json.dumps(row))
        return 0
    if len(argv) in (2, 3) and argv[0] == "marker" and re.fullmatch(r"[0-9a-f]{40}", argv[1]):
        print(marker(argv[1], argv[2] if len(argv) == 3 else None))
        return 0
    if (len(argv) in (7, 8, 9) and argv[0] == "newer-word" and re.fullmatch(r"[0-9a-f]{40}", argv[1])
            and re.fullmatch(f"{TIME}|-", argv[2]) and re.fullmatch(r"[0-9]+|-", argv[4])
            and re.fullmatch(f"{TIME}|-", argv[5]) and argv[6] in GIVES_WAY and set(argv[7:]) <= {"shows", "shown"}):
        head, read, given, run, started, step = argv[1:7]
        read, started, run = ("" if x == "-" else x for x in (read, started, run))
        comments = [json.loads(line) for line in sys.stdin if line.strip()]
        if not all(isinstance(c, dict) for c in comments):
            print("rules.py: a line of standard input is not a comment", file=sys.stderr)
            return 1
        word = newer_word(comments, head, read, kind_of(given), started, run, "shows" in argv[7:], "shown" in argv[7:])
        if word:
            print(f"{word[3]} {word[0] or '-'} {word[2] or '-'}")
            print(gives_way(word, head, read, started, step))
        else:
            print("-")
        return 0
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
