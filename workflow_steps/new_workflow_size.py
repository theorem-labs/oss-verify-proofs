r"""R53's count of the new workflow's files, apart from R53's total: while the head's git tree holds pr.yml, ci.yml
(less its top-level env.STALL_GUARD value where that equals pr.yml's) and every blob under each .github/scripts/ci* and
.github/actions/ci-* entry, names that only ci.yml's own folders may take (a blob at one fails), are at most CAP bytes,
read from the git tree with lazy fetch off.  A line of them that names another path of this tree, or climbs from a
folder, fails by the rows of tests/test_new_workflow_size.py, for an honest author whose files a person reviews; known
misses: Python fed on stdin (| python3 -, <<<, - <<\PY), a long option before -c (--check-hash-based-pycs default -c), a
quoted flag word (-'c', "-c"), in a -W/-X value any shell syntax outside its grammar (a deeper nesting, a part over
lines, a ) or ` quoted inside a substitution, $'…', <(…), {a,b}), a job's defaults: run: shell: python, a {0} shell, a
flow-style step, a quoted "shell": key; and a false failure: python3 -X <value> in a backtick or quoted span, whose
closer the value reads as a new part when a later span on its line holds -c and a climb (a=`python3 -Xdev`;
b=`jq -c .parents f`, or echo "python3 -X dev" and "jq -c .parents f").  The step new-set-count runs the base's copy;
standard library only."""

import bisect
import collections
import json
import os
import re
import subprocess
import sys

CAP = 12_300
NEW, OLD, WORKFLOWS = ".github/workflows/ci.yml", ".github/workflows/pr.yml", ".github/workflows"
# where a link or a submodule would hide a file that the count reads, besides the folders and what lies below them
HELD = (".github", ".github/scripts", ".github/actions", WORKFLOWS, NEW)
# the judged texts that may name a path outside the folders, each whole: the call of fetch-drafts.yml, which pr.yml
# calls too, so that R53's total counts it; the stall guard's file; the base's workflows, which a sparse checkout and
# a hashFiles() name
ALLOWED_OUTSIDE = (".github/workflows/fetch-drafts.yml", ".github/workflows/stall-guard.py", ".github/workflows",
                   ".github/workflows/ci.yml")
# ci.yml's own folders: in the tree, every entry of scripts/ whose name starts ci and of actions/ whose name starts ci-,
# whatever follows; in a judged text, ci itself or a literal ci-<name>, so that no token that the tree leaves out passes
SCRIPTS, ACTIONS = ".github/scripts/ci", ".github/actions/ci-"
JUDGED = re.compile(r"(?:%s|%s[A-Za-z0-9_.-]+)(?:/|$)" % (re.escape(SCRIPTS), re.escape(ACTIONS)))
# what ends a path token
ENDS = r"\s'\"`;)},|&"
TOKEN = re.compile("[^%s]+" % ENDS)
GITHUB = re.compile(r"\.github", re.I)
# a word before .github makes it part of a longer name (vnd.github.raw), but for the n or t of a \n or \t escape
LONGER = re.compile(r"[\w.-]")
# a file's own place, from which only a climb leads elsewhere
PLACE = re.compile(r"\$0|\$\{0|BASH_SOURCE|__file__|GITHUB_ACTION_PATH|(?i:\$\{\{\s*github\.action_path\s*\}\})")
# dirname, and a suffix strip whose pattern holds more than its leading / (not ${dir%/}, which climbs nowhere)
CLIMB = re.compile(r"\bdirname\b|%%?/" + TOKEN.pattern)
PYTHON_CLIMB = re.compile(r"\.parents?\b|\bos\.pardir\b|\bsys\.argv\[0\]")
LAUNCHER = r"\bpython(?:3(?:\.\d+)?)?"
HEREDOC = re.compile(LAUNCHER + r"\b.*<<-?[ \t]*(['\"]?)(\w+)\1")
# a -W or -X value: one word of parts, each read one way by its first character: quoted; a backtick substitution; a $
# with the ${{ … }}, ${…} or $(…) it opens, spaces and $ and all, each part leaving out its own opener and closer but
# for a single { or } in ${{ … }} and one nested (…) in $(…), as in $(dirname $(pwd)) or $((1+2)); a bare $ only where
# no { or ( follows, so that a $ part is never read again as a bare $ and plain text, as in $(jq -c .parents f), whose
# -c is jq's; or plain, where a comma does not end it.  As in CPython, a value may start with -, so -X -c takes -c as
# the value and -X-c is the option with the joined value -c
QUOTED = r"'[^'\n]*'|\"[^\"\n]*\""
DOLLAR = r"\$(?:\{\{(?:[^{}\n]|\{(?!\{)|\}(?!\}))*\}\}|\{[^{}\n]*\}|\((?:[^()\n]|\([^()\n]*\))*\)|(?![{(]))"
VALUE = r"(?:%s|`[^`\n]*`|%s|[^%s$])+" % (QUOTED, DOLLAR, ENDS.replace(",", ""))
# a -W or -X flag and its value, joined to it or the next word
WITH_VALUE = r"[WX][ \t]*" + VALUE
# a flag letter that neither starts a value (W, X), takes the rest of the word as a module (m), nor is c
FLAG = "[A-VYZabd-ln-z]"
# its flags before -c, each read one way only: a joined one such as -Ic, one with a value such as -X dev, and joined
# ones that end in one with a value, such as -IX dev; the body may follow -c with no space
DASH_C = re.compile(LAUNCHER + r"(?:[ \t]+-(?:" + WITH_VALUE + "|" + FLAG + "+(?:" + WITH_VALUE + r")?))*"
                    r"[ \t]+-" + FLAG + r"*c[ \t]*")
# the rest of a -c body after its opening quote
BODY = {"'": re.compile(r"[^']*"), '"': re.compile(r'(?:[^"\\]|\\.?)*', re.S)}
# a line whose run: key holds a YAML single-quoted scalar, in which '' is one '
QUOTED_RUN = re.compile(r"[ \t]*(?:-[ \t]+)?run:[ \t]*'")
# a key whose value is a YAML block scalar, whose lines are its value's, never keys
BLOCK_KEY = re.compile(r"[^#]*:[ \t]*[|>][-+0-9]*[ \t]*(?:#.*)?")
SHELL_PYTHON = re.compile(r" *(?:-[ \t]+)?shell:[ \t]*['\"]?python")
ITEM = re.compile(r" *-[ \t]+")
GUARD_KEY = re.compile(rb"( +)STALL_GUARD:[ \t]*[>|][-+]?[ \t]*")
TREE_ENTRY = re.compile(rb"(\d{6}) \w+ ([0-9a-f]+) +(\S+)\t(.*)", re.S)
BLOB = ("100644", "100755")
TO_DO = (": keep each file that only ci.yml calls in .github/scripts/ci/ or a .github/actions/ci-<name>/ folder, and "
         "name it by its literal path there or, in an action, as $GITHUB_ACTION_PATH/<file>")
LINE = "%(file)s line %(line)d: %(token)s "
# each rule, the token rules first in the order of a token's entries, and its message
RULES = {
    "repository": LINE + "names this repository (GITHUB_REPOSITORY), at a path the count does not read" + TO_DO,
    "local": LINE + "is a local path outside ci.yml's own folders" + TO_DO,
    "outside": LINE + "names a .github path outside ci.yml's own folders that is not one of "
               + ", ".join(ALLOWED_OUTSIDE) + TO_DO,
    "dotdot": LINE + "holds a .. path segment, which can leave ci.yml's own folders" + TO_DO,
    "climb": LINE + "climbs from a folder on a line that names a .github path or a file's own place ($0, ${0, "
             "BASH_SOURCE, __file__, GITHUB_ACTION_PATH, ${{ github.action_path }})" + TO_DO,
    "python": LINE + "climbs from a folder in Python text" + TO_DO,
    "link": "%(file)s (mode %(token)s) is a symbolic link in the git tree, which the count does not follow",
    "submodule": "%(file)s (mode %(token)s) is a submodule, whose files the count does not read",
    "no-tree": "%(file)s (mode %(token)s) is the path of one of ci.yml's own folders, but no folder in the git tree",
    "missing": "%(file)s is a blob that the clone lacks (%(token)s), and the count fetches none: check out .github/ "
               "whole",
    "cap": "%(subject)s: %(token)s bytes, over the cap of " + str(CAP) + " that R53 sets while the tree holds " + OLD
           + ": move text out of them",
    "no-repository": "GITHUB_REPOSITORY is not set, and the count needs it to find this repository's name in a uses: "
                     "or any other line",
    "git": "git could not read the head's tree: %(token)s",
    "no-workflows": "the head's git tree holds no %(token)s, so it is no checkout of this repository, and its empty "
                    "count fails",
}
SUBJECT = "ci.yml and the files of its own folders"
Entry = collections.namedtuple("Entry", "file line token rule")


class CountError(Exception):
    """The count fails; each of ENTRIES, an Entry, says why."""

    def __init__(self, entries):
        super().__init__("\n".join(map(str, entries)))
        self.entries = entries


REPOSITORY_ENV = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE", "GIT_NAMESPACE",
                  "GIT_CEILING_DIRECTORIES", "GIT_DISCOVERY_ACROSS_FILESYSTEM")


# GIT_NO_LAZY_FETCH (git 2.44 and later; an older git fetches, which fails with the job's persist-credentials: false):
# a blob that the clone lacks is named as missing, never fetched, so the checkout's patterns cannot hide a file
def _git(repo, *args, data=None):
    command = ["git", "-C", repo, *args]
    if not os.path.lexists(os.path.join(repo, ".git")):
        checkout_reader = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(__file__))),
                                       "dev", "stream", "src", "ossv", "vcs.py")
        if os.path.isfile(checkout_reader):
            command = [sys.executable, "-I", "-B", checkout_reader, os.fspath(repo), *args]
        elif os.path.lexists(os.path.join(repo, ".jj")):
            raise CountError([Entry(None, None, "the shared Jujutsu checkout reader is missing for %s" % repo, "git")])
    env = {key: value for key, value in os.environ.items() if key not in REPOSITORY_ENV}
    done = subprocess.run(command, input=data, capture_output=True, env=dict(env, GIT_NO_LAZY_FETCH="1"))
    if done.returncode:
        raise CountError([Entry(None, None, "; ".join(done.stderr.decode(errors="replace").strip().splitlines()),
                                "git")])
    return done.stdout


def _tree(repo):
    """{path: (mode, object, size, or None for a blob that the clone lacks or no blob)} of every entry at or below
    .github in the head's git tree; a name that is not UTF-8 keeps its bytes (surrogateescape), so no two names meet."""
    if not os.path.lexists(os.path.join(repo, ".git")) and _git(repo, "rev-parse", "--show-prefix").strip():
        raise CountError([Entry(None, None, "%s is not the root of its checkout" % repo, "git")])
    tree = {}
    for record in _git(repo, "ls-tree", "-r", "-t", "-l", "-z", "--full-tree", "HEAD", "--", ".github").split(b"\0"):
        if record:
            mode, oid, size, path = TREE_ENTRY.fullmatch(record).groups()
            tree[path.decode(errors="surrogateescape")] = (mode.decode(), oid.decode(),
                                                           int(size) if size.isdigit() else None)
    return tree


def _blobs(repo, oids):
    """{object: bytes} of OIDS, blobs that the clone holds."""
    if not oids:
        return {}
    out, at, found = _git(repo, "cat-file", "--batch", data=b"".join(o.encode() + b"\n" for o in oids)), 0, {}
    for oid in oids:
        end = out.index(b"\n", at)
        size = int(out[at:end].split()[2])
        found[oid], at = out[end + 1:end + 1 + size], end + 2 + size
    return found


def _guard(text):
    """(first line, end line, value) of the block scalar of TEXT's top-level env.STALL_GUARD, with the value's line ends
    and without the blank lines after it; None where TEXT has none."""
    lines = text.split(b"\n")
    in_env, keys = False, None
    for n, line in enumerate(lines):
        if not line.strip() or line.lstrip().startswith(b"#"):
            continue
        indent = len(line) - len(line.lstrip(b" "))
        if not indent:
            in_env, keys = line.rstrip() == b"env:", None
            continue
        keys = indent if keys is None else keys
        if in_env and indent == keys and GUARD_KEY.fullmatch(line.rstrip(b"\r")):
            end = k = n + 1
            while k < len(lines) and (not lines[k].strip() or len(lines[k]) - len(lines[k].lstrip(b" ")) > indent):
                end = k + 1 if lines[k].strip() else end
                k += 1
            return n + 1, end, b"\n".join(lines[n + 1:end]) + (b"\n" if end < len(lines) else b"")
    return None


def _indent(line):
    return len(line) - len(line.lstrip(" "))


def _item(line, key):
    """Whether LINE starts a sequence item whose keys are at column KEY, however many spaces follow its dash."""
    dash = ITEM.match(line)
    return bool(dash) and dash.end() == key


def _key(line):
    """The column of LINE's first key: past a sequence item's dash and the spaces after it, else LINE's indent."""
    dash = ITEM.match(line)
    return dash.end() if dash else _indent(line)


def _block_end(lines, n, indent):
    """The first of LINES from N on that holds text at column INDENT or less: the end of the lines indented past it."""
    while n < len(lines) and (not lines[n].strip() or _indent(lines[n]) > indent):
        n += 1
    return n


def _run_of_python_step(lines, n, key):
    """The lines (first, end) of the run: of the step whose `shell: python` is at line N, its keys at column KEY."""
    first = n
    while first > 0 and not _item(lines[first], key):
        above = lines[first - 1]
        if above.strip() and _indent(above) < key and not _item(above, key):
            break
        first -= 1
    end = _block_end(lines, n + 1, key - 1)
    for k in range(first, end):
        line = lines[k]
        if _key(line) == key and line[key:].startswith("run:"):
            if line[key + 4:].strip()[:1] not in ("|", ">"):
                return k, k + 1
            return k + 1, _block_end(lines, k + 1, key)
    return n, n


def _dash_c(text):
    """The spans of TEXT that are the bodies of python -c, quoted or not."""
    spans = []
    for found in DASH_C.finditer(text):
        at = found.end()
        quote = text[at:at + 1]
        if quote in BODY:
            spans.append((at + 1, BODY[quote].match(text, at + 1).end()))
        else:
            spans.append((at, re.compile(r"\S*").match(text, at).end()))
    return spans


def _single_quoted(text, at):
    """The value of the YAML single-quoted scalar whose quote is at AT in TEXT, each '' as one ', and the offset in
    TEXT of each of its characters."""
    chars, offsets, k = [], [], at + 1
    while k < len(text) and not (text[k] == "'" and text[k + 1:k + 2] != "'"):
        k += text[k] == "'"
        chars.append(text[k])
        offsets.append(k)
        k += 1
    return "".join(chars), offsets


def _python(path, text, lines, starts):
    """The spans of TEXT, the file PATH, that are Python: the whole of a .py file or of one with a python shebang, and
    elsewhere the body of a heredoc that a python command opens, a python -c body and a shell: python step's run; in a
    YAML file also the -c body of a single-quoted run: at a key, outside block scalars."""
    if path.endswith(".py") or (lines[0].startswith("#!") and "python" in lines[0]):
        return [(0, len(text))]
    offset = starts + [len(text)]
    spans, n = [], 0
    while n < len(lines):
        opened = HEREDOC.search(lines[n])
        if opened:
            end = next((k for k in range(n + 1, len(lines)) if lines[k].strip() == opened.group(2)), len(lines))
            spans.append((offset[n + 1], offset[end]))
            n = end
        n += 1
    spans += _dash_c(text)
    if path.endswith((".yml", ".yaml")):
        n = 0
        while n < len(lines):
            run = QUOTED_RUN.match(lines[n])
            if run:
                value, offsets = _single_quoted(text, starts[n] + run.end() - 1)
                spans += [(offsets[first], offsets[end - 1] + 1) for first, end in _dash_c(value) if end > first]
            elif BLOCK_KEY.fullmatch(lines[n]):
                n = _block_end(lines, n + 1, _key(lines[n]))
                continue
            n += 1
    for n, line in enumerate(lines):
        if SHELL_PYTHON.match(line):
            first, end = _run_of_python_step(lines, n, _key(line))
            spans.append((offset[first], offset[end]))
    return spans


def _judge(token, repository):
    """The rules TOKEN, a path token, fails, and whether a .github in it starts a judged text."""
    starts = [m.start() for m in GITHUB.finditer(token)
              if not (m.start() and LONGER.match(token[m.start() - 1]))
              or token[max(m.start() - 2, 0):m.start()] in ("\\n", "\\t")]
    failed = []
    if token.lower().startswith(repository.lower()) and token[len(repository):len(repository) + 1] in ("/", "@"):
        failed.append("repository")
    if token.startswith("./") and 2 not in starts:
        failed.append("local")
    if any(token[i:] not in ALLOWED_OUTSIDE and not JUDGED.match(token, i) for i in starts):
        failed.append("outside")
    if ".." in token.split("/"):
        failed.append("dotdot")
    return failed, bool(starts)


def _scan(path, data, cut, repository):
    """The entries of DATA, the bytes of the file PATH, less the lines of CUT (first, end)."""
    text = data.decode("utf-8", "replace")
    lines = text.split("\n")
    starts = [0]
    for line in lines[:-1]:
        starts.append(starts[-1] + len(line) + 1)
    order = list(RULES)
    found = []
    for n, line in enumerate(lines):
        if cut and cut[0] <= n < cut[1]:
            continue
        named = False
        for token in TOKEN.finditer(line):
            failed, github = _judge(token.group(), repository)
            named = named or github
            found += [(n, token.start(), order.index(rule), token.group(), rule) for rule in failed]
        if named or PLACE.search(line):
            found += [(n, m.start(), order.index("climb"), m.group(), "climb") for m in CLIMB.finditer(line)]
    for first, end in _python(path, text, lines, starts):
        for m in PYTHON_CLIMB.finditer(text, first, end):
            n = bisect.bisect_right(starts, m.start()) - 1
            if not (cut and cut[0] <= n < cut[1]):
                found.append((n, m.start() - starts[n], order.index("python"), m.group(), "python"))
    return list(dict.fromkeys(Entry(path, n + 1, token, rule) for n, _, _, token, rule in sorted(found)))


def counted(repo, environ=os.environ):
    """{path: counted bytes} of R53's set of new workflow files in the head commit of REPO, a git checkout: ci.yml, less
    its STALL_GUARD value where that equals pr.yml's, and every blob of ci.yml's own folders; None in a tree whose
    .github/workflows holds no pr.yml, where R53's total counts every file.  CountError lists every problem, the cap's
    among them; a tree with no .github/workflows fails on its links, submodules and blobs at folders, or on
    no-workflows where it has none."""
    repository = environ.get("GITHUB_REPOSITORY")
    if not repository:
        raise CountError([Entry(None, None, "GITHUB_REPOSITORY", "no-repository")])
    tree = _tree(repo)
    folders = [p for p in tree if any(p.startswith(name) and "/" not in p[len(name):] for name in (SCRIPTS, ACTIONS))]
    below = [p for p in tree if any(p.startswith(f + "/") for f in folders)]
    problems = []
    for path in sorted(tree):
        mode = tree[path][0]
        if (path in HELD or path in folders or path in below) and mode in ("120000", "160000"):
            problems.append(Entry(path, None, mode, "link" if mode == "120000" else "submodule"))
        elif path in folders and mode != "040000":
            problems.append(Entry(path, None, mode, "no-tree"))
    # a tree with no .github/workflows is no checkout of this repository, so its empty count fails; a link at .github,
    # which hides the folder, is named as one
    if WORKFLOWS not in tree:
        raise CountError(problems or [Entry(None, None, WORKFLOWS, "no-workflows")])
    if OLD not in tree:
        if problems:
            raise CountError(problems)
        return None
    old_mode, old_oid, old_size = tree[OLD]
    value = None
    if old_mode in BLOB and old_size is None:
        problems.append(Entry(OLD, None, old_oid, "missing"))
    elif old_mode in BLOB:
        guard = _guard(_blobs(repo, [old_oid])[old_oid])
        value = guard[2] if guard else None
    limit, read = CAP + len(value or b""), []
    for path in [NEW] + sorted(below):
        if path not in tree or tree[path][0] not in BLOB:
            continue
        oid, size = tree[path][1:]
        if size is None:
            problems.append(Entry(path, None, oid, "missing"))
        elif size > limit:
            problems.append(Entry(path, None, str(size), "cap"))
        else:
            read.append(path)
    texts = _blobs(repo, [tree[p][1] for p in read])
    sizes = {}
    for path in read:
        data = texts[tree[path][1]]
        own = _guard(data) if path == NEW and value is not None else None
        cut = own[:2] if own and own[2] == value else None
        sizes[path] = len(data) - (len(value) if cut else 0)
        problems += _scan(path, data, cut, repository)
    if sum(sizes.values()) > CAP:
        problems.append(Entry(None, None, str(sum(sizes.values())), "cap"))
    if problems:
        raise CountError(problems)
    return sizes


def total(repo, environ=os.environ):
    """The bytes that R53's count of the new workflow's files counts apart in REPO's head commit (counted)."""
    return sum((counted(repo, environ) or {}).values())


def parent_problem(repo, environ):
    """Why the base that step b read is not this event's, or None: for a pull request into a base other than main, the
    first parent of the head commit of REPO must be the event's pull_request.base.sha.  A merge group's base is its
    event's base_sha, and a pull request into main takes that first parent itself, so neither is checked."""
    if environ.get("GITHUB_EVENT_NAME") != "pull_request":
        return None
    try:
        with open(environ["GITHUB_EVENT_PATH"], encoding="utf-8") as f:
            base = json.load(f)["pull_request"]["base"]
        ref, sha = base["ref"], base["sha"]
    except (KeyError, TypeError, OSError, ValueError) as e:
        return "the pull request's event file gives no base (%s: %s)" % (type(e).__name__, e)
    if ref == "main":
        return None
    try:
        commit = _git(repo, "cat-file", "commit", "HEAD").decode(errors="replace")
    except CountError as e:
        return "git read no head commit at %s: %s" % (repo, e.entries[0].token)
    parents = re.findall(r"^parent ([0-9a-f]+)$", commit.split("\n\n", 1)[0], re.M)
    first = parents[0] if parents else "none"
    if first != sha:
        return ("this pull request is into %s, and the head's first parent is %s, not the event's base %s: step b "
                "read the base from that parent, so it is not this event's base" % (ref, first, sha))
    return None


def _escape(text, value=False):
    """TEXT escaped as a workflow command's message, or with VALUE as a property's value, as actions/toolkit's
    packages/core/src/command.ts (escapeData, escapeProperty) escapes them, so that no character of a path or a token
    ends the command."""
    for raw, escaped in (("%", "%25"), ("\r", "%0D"), ("\n", "%0A")) + ((":", "%3A"), (",", "%2C")) * value:
        text = text.replace(raw, escaped)
    return text


def _error(entry):
    """ENTRY as a GitHub error annotation on its file and line."""
    where = ",".join(p for p in ("file=" + _escape(entry.file, True) if entry.file else "",
                                 "line=%d" % entry.line if entry.line else "") if p)
    message = RULES[entry.rule] % dict(entry._asdict(), subject=entry.file or SUBJECT)
    return "::error%s::%s" % (" " + where if where else "", _escape(message))


def main(argv):
    # a name that is not UTF-8 (surrogateescape) prints as its escapes, never stopping the step
    sys.stdout.reconfigure(errors="backslashreplace")
    if len(argv) != 2:
        print("usage: new_workflow_size.py <the head checkout, a git repository>", file=sys.stderr)
        return 2
    version = subprocess.run(["git", "--version"], capture_output=True, text=True).stdout.strip()
    print("the head's git tree and blobs, read by %s with lazy fetch off" % version)
    errors = []
    problem = parent_problem(argv[1], os.environ)
    if problem:
        errors.append("::error::" + _escape(problem))
    try:
        found = counted(argv[1], os.environ)
    except CountError as e:
        errors += [_error(entry) for entry in e.entries]
    else:
        if found is None:
            print("no %s in the head's tree: nothing is counted apart, and R53's total counts every file" % OLD)
        else:
            for path, size in found.items():
                print("%s: %d bytes counted" % (_escape(path), size))
            print("%s are %d counted bytes, at most %d" % (SUBJECT, sum(found.values()), CAP))
    for error in errors:
        print(error)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
