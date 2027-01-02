"""The rules of the tool tests: one Buck2 action for each test target that buck2/python/gen.py writes, and the checks
of the build files that it writes.

A test's inputs are its list alone: the files that its build file names, each taken from the export of its package
(PyPathsInfo, keyed by the path from the root) at that path, with the environment of its group, so that no other file
of an export moves its key. A set of many small files that the target lays for one of its entries, which gen.py names
in `packs`, comes to the action as one archive of exactly those files (ossv_py_pack, one action for every target that
declares the entry), which run_test.py unpacks into its tree: the action fetches one file in place of thousands, and a
file outside the set moves neither the archive nor the key. Each action runs on the shared pool, in the test image or
on the platform `checker` in the checker's (buck2/platforms/BUCK), and takes its environment from shared_env(), so that
one move of the pool's epoch moves each of their keys. What the analysis refuses comes from plain functions that return
their refusals, which the rules pass to fail() and ossv_rule_checks_test calls over planted values. No string here
names a path that only some trees hold: the build files give each path as an attribute.
"""

load("//buck2/platforms:defs.bzl", "IN_CHECKER", "shared_env")
load("@prelude//:artifacts.bzl", "ArtifactGroupInfo")
load("//buck2/rules:check.bzl", "CHECK_ATTRS", "run_check")
load("//buck2/rules:run_inputs.bzl", "stored", "stored_file")
load("//buck2/rules/rocq:check.bzl", "ProjectFactsInfo")
load("@toolchains//rocq:defs.bzl", "PATHS")
load(":bounds.bzl", "TEST_TIMEOUT_S", "TIMEOUT_S")
load(":commit_inputs.bzl", "ARCHIVES", "ARCHIVE_SETS")
load(":groups.bzl", "GROUPS")
load(":outside.bzl", "OUTSIDE")
load(":wheels.bzl", "WHEELS")

# The folder of each cell of .buckconfig that is no external cell, from the root.
CELLS = {"none": "none", "root": "", "toolchains": "buck2/toolchains"}

# What a target of these rules asks for, unless its cases need the checker's image.
TESTS = ["root//buck2/platforms:py_tests"]

PLATFORMS = {"checker": IN_CHECKER, "tests": TESTS}

_SWITCH = PATHS["checker"]["ocamlpath"].removesuffix("/lib")
CHECKER_ENV = {
    "CAML_LD_LIBRARY_PATH": "/{0}/lib/stublibs:/{0}/lib/ocaml/stublibs:/{0}/lib/ocaml".format(_SWITCH),
    "OPAM_SWITCH_PREFIX": "/" + _SWITCH,
    "PATH": "/" + _SWITCH + "/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin",
}

# The search path of an action's programs, so that python3 and tar are the image's own wherever its image keeps them.
SEARCH_PATH = "/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

# make_env.py copies the interpreter that --python names into the environment, so it takes the image's python3 by
# its path.
_ENV_COMMAND = 'python=$(command -v python3) && exec "$python" -I -B "$@" --python "$python"'

_PY = "buck2/python/"

PyPathsInfo = provider(fields = {
    # Each file of the exports, by its path from the root.
    "files": provider_field(dict[str, Artifact]),
    # The package of the export that gives each path, `<cell>//<package>` for a cell other than root.
    "packages": provider_field(dict[str, str]),
    # The sorted paths, one a line, with those of the target's names, written at analysis.
    "paths": provider_field(Artifact),
    # The same paths, sorted, so that the paths under a folder are found by bisection.
    "order": provider_field(list[str]),
})

CutInfo = provider(fields = {
    "cut": provider_field(Artifact),
    "files": provider_field(Artifact),
    "written": provider_field(Artifact),
    "late": provider_field(Artifact),
    "groups": provider_field(Artifact),
    "change_names": provider_field(Artifact),
    "paths": provider_field(typing.Any),
    "previous": provider_field(Artifact),
})

CommitsInfo = provider(fields = {
    "commits": provider_field(Artifact),
    "late": provider_field(Artifact),
    "messages": provider_field(Artifact),
})

PyEnvInfo = provider(fields = {
    "env": provider_field(Artifact),
    "lock": provider_field(Artifact),
})

PyTestInfo = provider(fields = {
    "test": provider_field(str),
    "files": provider_field(list[str]),
    "modules": provider_field(list[str]),
    "programs": provider_field(list[str]),
    "folders": provider_field(list[str]),
    # Each pattern with the files of its aggregate that it matches.
    "patterns": provider_field(dict[str, list[str]]),
    "exists": provider_field(dict[str, str]),
    "outside": provider_field(dict[str, str]),
    # Each file of the input list, those under a folder, those that a pattern matches and those of a scan among them.
    "reads": provider_field(dict[str, Artifact]),
    # The packages of the target's exports that give each declared file and folder.
    "claims": provider_field(dict[str, list[str]]),
})

PyCheckInfo = provider(fields = {
    # For each test target: its label, its test file and each path that it declares with the package that claims it.
    "declared": provider_field(list[typing.Any]),
    # Each test target's PyTestInfo.reads, by its label.
    "reads": provider_field(dict[str, dict[str, Artifact]]),
})

PyPackInfo = provider(fields = {
    # The archive of the files, which pack.py writes.
    "archive": provider_field(Artifact),
    # The kind of the entry of a test target whose files these are: facts, folder or pattern.
    "kind": provider_field(str),
    # The facts target's label, the folder or the pattern.
    "entry": provider_field(str),
    # The path of each file, sorted.
    "paths": provider_field(list[str]),
})

# The checks of the analysis, each over plain values, returning its refusals.

def missing_paths(label: str, wanted: list[str], given: dict[str, typing.Any]) -> list[str]:
    """Each path of wanted that given, the paths of the exports, lacks."""
    return ["{}: {} is a path that no export of the target gives".format(label, p) for p in wanted if p not in given]

def listed_twice(label: str, laid: list[str]) -> list[str]:
    """Each path that laid, every path that the target lays, holds more than once."""
    seen, twice = {}, []
    for p in laid:
        if p in seen and p not in twice:
            twice.append(p)
        seen[p] = True
    return ["{}: {} is listed twice".format(label, p) for p in twice]

def unknown_rows(label: str, outside: dict[str, str], rows: dict[str, typing.Any], sets: dict[str, typing.Any]) -> list[str]:
    """Each row of outside that is neither a row of rows (OUTSIDE) nor, as `set:<name>`, a set of sets (ARCHIVE_SETS)."""
    return [
        "{}: the outside row {} is neither a row of the downloads' table nor a set of archives".format(label, name)
        for name in sorted(outside)
        if not (name[len("set:"):] in sets if name.startswith("set:") else name in rows)
    ]

def pack_refusals(label: str, packs: list[typing.Any], laid: dict[str, typing.Any]) -> list[str]:
    """Each pack of packs, (its target, `<kind> <entry>`, its paths), whose key laid lacks, laid holding the paths that
    the target lays for each entry that it declares, or whose paths are not exactly that entry's: a pack neither
    widens nor narrows the inputs of the action that takes it in place of the entry's files."""
    out = []
    for name, key, paths in packs:
        if key not in laid:
            out.append("{}: the pack {} holds the files of the {}, which the target does not declare".format(label, name, key))
        elif sorted(paths) != sorted(laid[key]):
            out.append("{}: the pack {} holds other files than those that the target lays for the {}".format(label, name, key))
    return out

def pack_order(packs: list[typing.Any]) -> list[typing.Any]:
    """packs, each (name, kind), in the order that the action unpacks them, the facts' last: run_test.py keeps a file
    that an earlier pack laid, and a facts stand-in is an empty file where another entry lays the real one."""
    return [p for p in packs if p[1] != "facts"] + [p for p in packs if p[1] == "facts"]

# The path of a client row's cas_artifact. Buck2 names it in the error of an action whose blob the store lacks, so it
# names the row and the route that puts the file: ci.yml's build job, whose runner image holds it (client_pins.py's
# runner-image rule). run.py's CLIENT_BLOB is the same.
CLIENT_BLOB = "client/{}.put-by-ci.yml-build"

def _is_client(rows: dict[str, typing.Any], name: str) -> bool:
    return name in rows and rows[name][0] == "client"

def client_refusals(label: str, outside: dict[str, str], rows: dict[str, typing.Any], clients: dict[str, str]) -> list[str]:
    """Each client row of outside, a row of rows (OUTSIDE) of the kind client, that clients, the SHA-256 that gen.py
    writes from client_pins.py's FILES, lacks, and each entry of clients that is no client row of
    outside."""
    return [
        "{}: the client row {} has no SHA-256 in clients".format(label, name)
        for name in sorted(outside)
        if _is_client(rows, name) and name not in clients
    ] + [
        "{}: clients names {}, which is no client row of the target's outside".format(label, name)
        for name in sorted(clients)
        if not (name in outside and _is_client(rows, name))
    ]

def client_file(path: str, tool: str, sha256: str) -> str:
    """Where the action lays the file of the client row tool whose outside path is path: as cas_client.py's cache
    folder holds it (its _cached), so that a test that points XDG_CACHE_HOME at path finds it there, and several client
    rows share one path."""
    return "{}/ossv-{}/{}/{}".format(path, tool, sha256[:16], tool)

def laid_outside(outside: dict[str, str], rows: dict[str, typing.Any], clients: dict[str, str]) -> list[str]:
    """The path where the action lays each row of outside but a set of archives: a client row's file at client_file,
    each other row at its own path."""
    return [
        client_file(p, name, clients.get(name, "")) if _is_client(rows, name) else p
        for name, p in sorted(outside.items())
        if not name.startswith("set:")
    ]

def _part_matches(pattern: str, name: str) -> bool:
    pieces = pattern.split("*")
    if len(pieces) == 1:
        return pattern == name
    if len(name) < len(pieces[0]) + len(pieces[-1]) or not name.startswith(pieces[0]) or not name.endswith(pieces[-1]):
        return False
    at, end = len(pieces[0]), len(name) - len(pieces[-1])
    for piece in pieces[1:-1]:
        found = name.find(piece, at)
        if found < 0 or found + len(piece) > end:
            return False
        at = found + len(piece)
    return True

# The name of a package's timing table, gen.py's TIMES. A declared folder or pattern never lays one, nor a test file
# (gen.py's TEST_NAME, a name `test_*.py`) but by a pattern whose last part begins with `test_`: one laid by any other
# entry would move the key of each action whose folder or pattern holds it at every rewrite of the table or edit of the
# test file. No action reads a table, and a test that reads another test file imports it, names it or names the test
# files that it scans by such a pattern, so that its own list holds the file.
TABLE = "test-times.tsv"

def laid_by_entry(path: str, pattern: str = "") -> bool:
    """Whether the declared folder, or the declared pattern, that holds path lays it: every path but a timing table's,
    a build file's, which a pattern lays and a folder does not, and a test file's, which only a pattern whose last part
    begins with `test_` lays, as gen.py's laid_by_entry."""
    name = path.rsplit("/", 1)[-1]
    tested = name.startswith("test_") and name.endswith(".py")
    return name != TABLE and (pattern != "" or name != "BUCK") and (not tested or pattern.rsplit("/", 1)[-1].startswith("test_"))

def pattern_matches(pattern: str, paths: typing.Any) -> list[str]:
    """The paths that pattern matches and lays (laid_by_entry), as gen.py reads TEST_PATTERNS: `*` any part of one part
    of a path, a last part `**` every path under each folder that the rest matches, and a `**` right before a last part
    that begins with test_ any number of folders, none among them. It fails on any other `**`, as gen.py refuses it."""
    parts = pattern.split("/")
    deep = parts[-1] == "**"
    tests = len(parts) > 1 and parts[-2] == "**" and parts[-1].startswith("test_")
    kept = len(parts) - 1 if deep and len(parts) > 1 else len(parts) - 2 if tests else -1
    if [p for i, p in enumerate(parts) if "**" in p and i != kept]:
        fail("the pattern {} holds a ** that is neither its last part nor right before a last part that begins with test_".format(pattern))
    if deep:
        parts = parts[:-1]
    heads = parts[:-2] if tests else parts
    pieces = "/".join(parts).split("*")
    # Analysis collects no garbage: a target's analysis keeps each string that it makes till it ends, and an aggregate
    # holds 300k paths, so a path is split only once these comparisons, which make no string, let it through.
    slashes, head = len(parts) - 1, pieces[0]
    tail = "" if deep else parts[-1].split("*")[-1] if tests else pieces[-1]
    out = []
    for p in paths:
        depth = p.count("/")
        if (depth <= slashes if deep else depth < slashes - 1 if tests else depth != slashes) or not p.startswith(head) or not p.endswith(tail):
            continue
        names = p.split("/")
        if all([_part_matches(x, n) for x, n in zip(heads, names)]) and (not tests or _part_matches(parts[-1], names[-1])) and laid_by_entry(p, pattern):
            out.append(p)
    return sorted(out)

def _first(order: list[str], key: str) -> int:
    """The place in order, sorted paths, of the first that is not before key."""
    lo, hi = 0, len(order)
    for _ in range(64):
        if lo >= hi:
            break
        mid = (lo + hi) // 2
        if order[mid] < key:
            lo = mid + 1
        else:
            hi = mid
    return lo

def _name_kinds(kinds: list[str]) -> list[typing.Any]:
    """Each kind of files as _named reads it: whether a name is of it by not matching (a leading `!`), the pattern of
    the name and the pattern's end."""
    out = []
    for kind in kinds:
        pattern = kind.removeprefix("!")
        out.append((pattern != kind, pattern, pattern.split("*")[-1]))
    return out

def _named(path: str, kinds: list[typing.Any]) -> bool:
    """Whether the name of the file path is of one of kinds, from _name_kinds. The end is compared first, which makes no
    string (pattern_matches says why)."""
    for other, pattern, tail in kinds:
        if (path.endswith(tail) and _part_matches(pattern, path.rsplit("/", 1)[-1])) != other:
            return True
    return False

def scan_paths(root: str, kinds: list[str], excluded: list[str], order: list[str]) -> list[str]:
    """The files of order, the sorted paths of an export, that the scan of root lays, as gen.py reads TEST_SCANS: each
    file under root whose name is of one of kinds, every file where there is none, but those at or under a path of
    excluded and those whose name is of a kind of excluded, an entry with a `*`. A test file and a timing table among
    them, which no declared folder lays (laid_by_entry): a test that scans the tree reads them."""
    left = _name_kinds([e for e in excluded if "*" in e])
    paths = {e: True for e in excluded if "*" not in e}
    wanted = _name_kinds(kinds)

    # `0` comes right after `/`, so the paths under a folder are those from `<folder>/` to `<folder>0`
    at, end = (_first(order, root + "/"), _first(order, root + "0")) if root else (0, len(order))
    out = []
    for lo, hi in sorted([(_first(order, p + "/"), _first(order, p + "0")) for p in paths]) + [(end, end)]:
        for i in range(at, min(lo, end)):
            p = order[i]
            if p not in paths and (not wanted or _named(p, wanted)) and not _named(p, left):
                out.append(p)
        at = max(at, hi)
    return out

def empty_scans(label: str, scanned: dict[str, list[str]]) -> list[str]:
    """Each scan that lays no file."""
    return ["{}: the scan of {} lays no file of its exports".format(label, root or ".") for root in sorted(scanned) if not scanned[root]]

def empty_facts(label: str, facts) -> list[str]:
    """The refusal of a cut that holds no file of the facts that a target takes."""
    return [] if facts.srcs else ["{}: the cut holds no file of its facts".format(label)]

def scanned_exists(label: str, exists: dict[str, str], scanned: dict[str, list[str]]) -> list[str]:
    """Each existence-only path that a scan lays, whose stand-in would take the place of the file."""
    laid = {p: True for paths in scanned.values() for p in paths}
    return ["{}: the existence-only path {} is one that a scan lays".format(label, p) for p in sorted(exists) if p in laid]

def empty_patterns(label: str, matches: dict[str, list[str]], whole_tree: bool) -> list[str]:
    """Each pattern that matches no file of its aggregate; none in a released tree, which can lack every project that a
    pattern matches."""
    if not whole_tree:
        return []
    return ["{}: the pattern {} matches no file of its aggregate".format(label, p) for p in sorted(matches) if not matches[p]]

def empty_path_lists(label: str, listed: dict[str, list[str]], whole_tree: bool) -> list[str]:
    """Each path list that names no file of its exports; none in a released tree, which can lack the folder."""
    if not whole_tree:
        return []
    return ["{}: the path list {} names no file".format(label, p) for p in sorted(listed) if not listed[p]]

def needed_stand_ins(exists: dict[str, str], laid: list[str]) -> dict[str, str]:
    """The entries of exists that need a stand-in: all but a path of laid, whose file stays, and a folder with a path of
    laid or another entry under it, which makes the folder. A build file still names such a folder, since the release
    cut can take what lies under it here."""
    held = {p: True for p in laid}
    below = laid + list(exists)
    out = {}
    for p, kind in exists.items():
        prefix = p + "/"
        if p not in held and (kind != "dir" or not any([q.startswith(prefix) for q in below])):
            out[p] = kind
    return out

def left_out_folders(left: list[str], orders: list[list[str]], held: list[str], stood: list[str]) -> list[str]:
    """The folders among left, what the scans of a target leave out, that hold no path of held, those that the target
    lays or declares, and that lie under no other of them nor under stood, its stand-ins; orders holds the sorted paths
    of the scans' exports, which name each file under a scan's root. An empty folder stands for each in the action: a
    walk does not enter a folder that is not there, so listed_folders.py would hear nothing of a test that walks past
    it."""
    out = []
    for path in sorted({p: True for p in left if "*" not in p}.keys()):
        prefix = path + "/"
        starts = [(order, _first(order, prefix)) for order in orders]
        folder = any([i < len(order) and order[i].startswith(prefix) for order, i in starts])
        if folder and not any([prefix.startswith(p + "/") for p in stood + out]) and not any([q == path or q.startswith(prefix) for q in held]):
            out.append(path)
    return out

def overlapping_exists(label: str, exists: dict[str, str], laid: list[str]) -> list[str]:
    """Each existence-only path at or under another path that the action lays, the stand-in of a file among them."""
    out = []
    for p in sorted(exists):
        for q in laid + [e for e, kind in exists.items() if e != p and kind != "dir"]:
            if q == p or p.startswith(q + "/"):
                out.append("{}: the existence-only path {} lies at or under {}, which the action lays".format(label, p, q))
                break
    return out

def stand_in(kind: str) -> str | None:
    """What stands in for an existence-only path of kind: an empty file or an empty folder."""
    return {"dir": "an empty folder", "file": "an empty file"}.get(kind)

def stand_in_refusals(label: str, exists: dict[str, str]) -> list[str]:
    """Each existence-only path whose kind no stand-in has."""
    return [
        "{}: the existence-only path {} is of the kind {}, neither file nor dir".format(label, p, k)
        for p, k in sorted(exists.items())
        if stand_in(k) == None
    ]

def case_refusals(label: str, part: typing.Any, cases: typing.Any, script: typing.Any) -> list[str]:
    """A case set other than `only` (the cases of IMAGE_CASES' entry for this platform) and `without`, and a script with
    a part or a case set."""
    out = []
    if cases != None and cases[0] not in ("only", "without"):
        out.append("{}: the case set {} is neither only nor without".format(label, cases[0]))
    if script != None and (part != None or cases != None):
        out.append("{}: a script target takes no part and no cases".format(label))
    return out

def order_refusals(label: str, order: list[str], script: typing.Any, options: list[str]) -> list[str]:
    """An order of work units with a unit listed twice, on a script, or beside options that give pytest-xdist no
    --dist, whose units it orders."""
    seen, twice = {}, []
    for u in order:
        if u in seen and u not in twice:
            twice.append(u)
        seen[u] = True
    out = ["{}: the order lists the unit {} twice".format(label, u) for u in twice]
    if order and script != None:
        out.append("{}: a script target takes no order".format(label))
    if order and "--dist" not in options:
        out.append("{}: an order of work units goes with pytest-xdist's --dist, which the options do not give".format(label))
    return out

def with_run_input_cases(cases: typing.Any, run_input_cases: list[str]) -> typing.Any:
    """cases less the cases of run_input_cases, which targets of their own run with the run's inputs."""
    if not run_input_cases:
        return cases
    if cases == None:
        return ("without", sorted(run_input_cases))
    if cases[0] == "only":
        return ("only", [i for i in cases[1] if i not in run_input_cases])
    return (cases[0], sorted(cases[1] + run_input_cases))

# The kinds of the run's inputs, run_input_table.py's KINDS: run_test.py takes a history input as the run's
# own archive and a refs input as its refs, and each other as a --run-input.
RUN_INPUT_KINDS = ("base", "tree", "modes", "file", "urls", "history", "refs", "paths", "commit", "diff", "base_changed",
                   "reads", "old", "public", "commits", "run_id", "changed_lines", "path_names", "changed_names", "moves")

def run_input_refusals(label: str, run_inputs: dict[str, str], kinds: dict[str, str]) -> list[str]:
    """A run input with a path and no kind or a kind and no path, a kind that run_inputs.py does not make, and more
    than one history input or refs input, or a refs input with no history input."""
    out = ["{}: the run input {} has a path and no kind".format(label, n) for n in sorted(run_inputs) if n not in kinds]
    out += ["{}: the run input {} has a kind and no path".format(label, n) for n in sorted(kinds) if n not in run_inputs]
    out += [
        "{}: the run input {} is of the kind {}, none of {}".format(label, n, k, ", ".join(RUN_INPUT_KINDS))
        for n, k in sorted(kinds.items())
        if k not in RUN_INPUT_KINDS
    ]
    counts = {k: len([n for n in kinds if kinds[n] == k]) for k in ("history", "refs")}
    if counts["history"] > 1 or counts["refs"] > 1 or counts["refs"] > counts["history"]:
        out.append("{}: a target takes at most one history input and one refs input, the refs with the history".format(label))
    return out

def run_input_pin(name: str, value: str) -> tuple[str, int] | str:
    """The SHA-256 and the size of the value of ossv_run_inputs.<name>, or why it is no <sha256>:<size>."""
    sha256, sep, size = value.partition(":")
    if not sep or len(sha256) != 64 or sha256.lstrip("0123456789abcdef") or not size.isdigit():
        return "ossv_run_inputs.{} is {}, no <sha256>:<size>".format(name, value)
    return (sha256, int(size))

def anchor_refusals(label: str, anchor: typing.Any, kinds: dict[str, str], files: list[str]) -> list[str]:
    """An anchor, (archive, record, module), with no history input, an archive that is no <sha256>:<size>, and a record
    or module that is no file of the target."""
    if anchor == None:
        return []
    archive, record, module = anchor
    out = [] if "history" in kinds.values() else ["{}: an anchor with no history input".format(label)]
    if type(run_input_pin("anchor", archive)) == "string":
        out.append("{}: the anchor's archive {} is no <sha256>:<size>".format(label, archive))
    out += ["{}: the anchor's {} {} is no file of the target".format(label, what, p) for what, p in [("record", record), ("module", module)] if p not in files]
    return out

def unlaid_tests(order: list[str], folder: str, laid: typing.Any) -> list[str]:
    """The folders at or under the declared folder that hold a test file of order, the sorted paths of an export, which
    is not in laid: a declared folder lays none (laid_by_entry)."""
    at, end = (_first(order, folder + "/"), _first(order, folder + "0")) if folder else (0, len(order))
    out = {}
    for i in range(at, end):
        p = order[i]
        if p.endswith(".py") and "test_" in p and not laid_by_entry(p) and p not in laid:
            out[p.rpartition("/")[0]] = True
    return sorted(out.keys())

def unlaid_by_pattern(pattern: str, paths: typing.Any, laid: typing.Any) -> list[str]:
    """The folders that hold a test file of paths which pattern takes, is not in laid and which pattern does not lay, as
    its last part does not begin with test_ (laid_by_entry)."""
    folder, _, last = pattern.rpartition("/")
    parts = folder.split("/") if folder else []
    out = {}
    for p in paths:
        if not p.endswith(".py") or "test_" not in p or p in laid or laid_by_entry(p, pattern):
            continue
        at, _, name = p.rpartition("/")
        names = at.split("/") if at else []
        deep = last == "**" and len(names) > len(parts)
        if (deep or len(names) == len(parts)) and (last == "**" or _part_matches(last, name)) and all([_part_matches(x, n) for x, n in zip(parts, names)]):
            out[at] = True
    return sorted(out.keys())

def lays_lines(scans: dict[str, typing.Any], given: typing.Any, folders: typing.Any, patterns: typing.Any, part: typing.Any, lists: typing.Any) -> list[str]:
    """What the declarations of a target lay, in the lines of listed_folders.py's --ossv-lays; scans maps each root of a
    scan to its kinds and to what the scan leaves out, of which a kind of files, an entry with a `*`, is no folder."""
    by_kind = [root for root, (kinds, excluded) in scans.items() if kinds or [e for e in excluded if "*" in e]]
    said = [("scan", scans), ("kinds", by_kind), ("given", given), ("folder", folders), ("pattern", patterns), ("part", part), ("list", lists)]
    lines = ["{} {}".format(kind, path) for kind, paths in said for path in sorted({p: True for p in paths}.keys())]
    return lines + ["left {}\t{}".format(root, path) for root in sorted(scans) for path in sorted(scans[root][1]) if "*" not in path]

def cut_args(whole_tree: bool) -> list[str]:
    """gen.py's sign of a released tree: --cut where the configuration does not set whole_tree."""
    return [] if whole_tree else ["--cut"]

def walked_entries(paths: typing.Any, walked: list[str]) -> dict[str, str]:
    """{path: "" for a file, "dir" for a folder} of each entry right inside a folder of walked (`.` the root), read from
    paths, the files of the exports."""
    out = {}
    for w in walked:
        folder = _root(w)
        start = len(folder) + 1 if folder else 0
        for p in paths:
            if folder and not (p.startswith(folder) and p.find("/", len(folder), start) == len(folder)):
                continue
            end = p.find("/", start)
            out[p[:end] if end >= 0 else p] = "dir" if end >= 0 else ""
    return out

# The paths of the exports.

def _under(path: str, folder: str) -> bool:
    return folder == "" or (path.startswith(folder) and (len(path) == len(folder) or path.find("/", len(folder), len(folder) + 1) == len(folder)))

def _root(path: str) -> str:
    return "" if path in (".", "") else path

def _relative(path: str, folder: str) -> str:
    """path from folder, both from the root."""
    if _under(path, folder):
        return path[len(folder) + 1:] if folder else path
    up, down = folder.split("/"), path.split("/")
    common = 0
    for i in range(min(len(up), len(down))):
        if up[i] != down[i]:
            break
        common = i + 1
    return "/".join([".."] * (len(up) - common) + down[common:])

def _package(label) -> str:
    if label.cell not in CELLS:
        fail("{} is in the cell {}, which CELLS lacks".format(label, label.cell))
    return label.package if label.cell == "root" else "{}//{}".format(label.cell, label.package)

def _paths_of(deps) -> tuple:
    """{path: file} and {path: package} of deps, each a PyPathsInfo target, a filegroup or an export_file, whose
    artifacts' paths are their package's from the root and their short_path joined."""
    files, packages = {}, {}
    for dep in deps:
        info = dep.get(PyPathsInfo)
        if info:
            for p, f in info.files.items():
                if p not in files:
                    files[p] = f
                    packages[p] = info.packages[p]
            continue
        package = _package(dep.label)
        folder = "/".join([p for p in [CELLS[dep.label.cell], dep.label.package] if p])
        group = dep.get(ArtifactGroupInfo)
        for f in (group.artifacts if group else dep[DefaultInfo].default_outputs):
            p = folder + "/" + f.short_path if folder else f.short_path
            if p not in files:
                files[p] = f
                packages[p] = package
    return files, packages

def _paths_info(ctx: AnalysisContext, files: dict[str, Artifact], packages: dict[str, str], names: list[str] = []) -> list[Provider]:
    order = sorted(files)
    listed = ctx.actions.write(ctx.label.name + ".paths", "".join([p + "\n" for p in sorted(order + names)]))
    return [DefaultInfo(default_output = listed), PyPathsInfo(files = files, packages = packages, paths = listed, order = order)]

def _paths_under(info, folder: str) -> list[str]:
    """The paths of info at or under folder, the root for "", that a declared folder lays (laid_by_entry): a range of
    its sorted paths, found by bisection, since a scan of an aggregate's 300k paths for each folder of each target takes
    seconds."""
    if not folder:
        return [p for p in info.order if laid_by_entry(p)]
    order, prefix = info.order, folder + "/"
    out = [folder] if folder in info.files and laid_by_entry(folder) else []
    for i in range(_first(order, prefix), len(order)):
        if not order[i].startswith(prefix):
            break
        if laid_by_entry(order[i]):
            out.append(order[i])
    return out

def _paths_impl(ctx: AnalysisContext) -> list[Provider]:
    files, packages = _paths_of(ctx.attrs.exports)
    return _paths_info(ctx, files, packages, ctx.attrs.names)

ossv_py_paths = rule(
    impl = _paths_impl,
    attrs = {
        "exports": attrs.list(attrs.dep(), doc = "Filegroups and PyPathsInfo targets, whose paths this joins."),
        "names": attrs.list(attrs.string(), default = [], doc = "Paths that the tree holds and no export gives: the list names them, and no target takes their files."),
    },
)

def _files_impl(ctx: AnalysisContext) -> list[Provider]:
    given, packages = _paths_of(ctx.attrs.exports)
    refusals = missing_paths(str(ctx.label.raw_target()), ctx.attrs.files, given)
    if refusals:
        fail("\n".join(refusals))
    return _paths_info(ctx, {p: given[p] for p in ctx.attrs.files}, {p: packages[p] for p in ctx.attrs.files})

# The files of `files` alone, from the exports that give them.
ossv_py_files = rule(
    impl = _files_impl,
    attrs = {
        "exports": attrs.list(attrs.dep(providers = [PyPathsInfo])),
        "files": attrs.list(attrs.string()),
    },
)

# The facts files and stand-ins of the projects, as the globs of each project's project_facts take them
# (buck2/gen/facts_inputs.py's UNIT_GLOBS and STAND_IN_GLOBS): what TEST_FACTS lays under projects/, by which
# listed_folders.py judges a listing there. ossv_py_facts fails on a file that none of them takes.
FACTS_FILE_PATTERNS = [
    "projects/*/" + files
    for files in [
        "project.yaml",
        "unpatched.yaml",
        "patches/**",
        "*/harness.yaml",
        "*/Distribution.v",
        "*/source/**",
        "*/symbols/**",
        "*/shape/*.v",
        "*/proofs/*/proof.yaml",
        "*/proofs/provenance/PROVENANCE.yaml",
        "*/proofs/provenance/recipe/**",
        "*/proofs/provenance/port/**",
        "*/proofs/provenance/evidence/instances/**",
        "*/proofs/lib/top-lemmas.txt",
        "*/proofs/lib/dependencies.yaml",
        "*/counterexamples/*/expect.yaml",
        "*/counterexamples/*/input.bin",
        "*/counterexamples/*/control.bin",
        "*/findings/**",
    ]
]
FACTS_STAND_IN_PATTERNS = [
    "projects/*/" + files
    for files in [
        "*/proofs/*/Proof.v",
        "*/proofs/*/Refutation.v",
        "*/proofs/dune",
        "*/proofs/lib/dune",
        "*/counterexamples/dune",
        "*/proofs/uses-common",
    ]
]
FACTS_PATTERNS = FACTS_FILE_PATTERNS + FACTS_STAND_IN_PATTERNS

def unpatterned(paths: list[str], patterns: list[str]) -> list[str]:
    """The paths under projects/ that none of patterns takes, `*` any part of one name and a last part `**` every path
    below: a file of any name, unlike pattern_matches."""
    split = [pattern.split("/") for pattern in patterns]
    out = []
    for path in paths:
        names = path.split("/")
        if names[0] == "projects" and not any([
            (len(names) >= len(parts) if parts[-1] == "**" else len(names) == len(parts)) and
            all([part == "**" or _part_matches(part, name) for part, name in zip(parts, names)])
            for parts in split
        ]):
            out.append(path)
    return out

def _facts_impl(ctx: AnalysisContext) -> list[Provider]:
    srcs, stand_ins, units = {}, [], []
    for dep in ctx.attrs.facts:
        info = dep[ProjectFactsInfo]
        srcs.update(info.srcs)
        stand_ins += info.stand_ins
        units += info.units
    refusals = ["{}: no pattern of FACTS_PATTERNS takes the facts file {}".format(ctx.label.raw_target(), p) for p in unpatterned(list(srcs) + stand_ins, FACTS_PATTERNS)]
    if refusals:
        fail("\n".join(refusals[:20]))
    return [DefaultInfo(), ProjectFactsInfo(srcs = srcs, stand_ins = stand_ins, units = units)]

# The facts files and stand-ins of each project_facts target of facts, which the whole tree's facts action takes.
ossv_py_facts = rule(impl = _facts_impl, attrs = {"facts": attrs.list(attrs.dep(providers = [ProjectFactsInfo]))})

# The environment and the downloads.

def _env_impl(ctx: AnalysisContext) -> list[Provider]:
    pins = {w["file"]: w for w in WHEELS}
    wheels = [stored(ctx, "wheels/" + f, pins[f]["sha256"], pins[f]["size"]) for f in GROUPS[ctx.attrs.group]]
    out = ctx.actions.declare_output("env-" + ctx.attrs.group, dir = True)
    ctx.actions.run(
        cmd_args("/bin/sh", "-c", _ENV_COMMAND, "make_env", ctx.attrs._make_env, "--out", out.as_output(), wheels, hidden = ctx.attrs._lock),
        env = shared_env() | {"PATH": SEARCH_PATH},
        category = "py_env",
        identifier = ctx.attrs.group,
        timeout_seconds = TIMEOUT_S,
    )
    return [DefaultInfo(default_output = out), PyEnvInfo(env = out, lock = ctx.attrs._lock)]

ossv_py_env_rule = rule(
    impl = _env_impl,
    attrs = {
        "group": attrs.string(),
        "sha256s": attrs.list(attrs.string(), doc = "The SHA-256 of each wheel, which the store step's query reads."),
        "_lock": attrs.source(default = "root//buck2/python:uv.lock"),
        "_make_env": attrs.source(default = "root//buck2/python:make_env.py"),
    },
)

def ossv_py_env(name, group, platform = "tests", visibility = ["PUBLIC"]):
    """The environment of group: make_env.py over each wheel of GROUPS[group], each from the store by its SHA-256."""
    pins = {w["file"]: w for w in WHEELS}
    ossv_py_env_rule(
        name = name,
        group = group,
        sha256s = [pins[f]["sha256"] for f in GROUPS[group]],
        exec_compatible_with = PLATFORMS[platform],
        visibility = visibility,
    )

def _unpack_impl(ctx: AnalysisContext) -> list[Provider]:
    row = OUTSIDE[ctx.attrs.row]
    archive = stored(ctx, "outside/" + row[2], row[2], row[3])
    out = ctx.actions.declare_output(ctx.attrs.row, dir = True)
    ctx.actions.run(
        cmd_args("/bin/sh", "-c", 'mkdir -p "$2" && exec tar -xf "$1" -C "$2"', "unpack", archive, out.as_output()),
        env = shared_env() | {"PATH": SEARCH_PATH},
        category = "py_unpack",
        identifier = ctx.attrs.row,
        timeout_seconds = TIMEOUT_S,
    )
    return [DefaultInfo(default_output = out)]

ossv_py_unpack_rule = rule(
    impl = _unpack_impl,
    attrs = {
        "row": attrs.string(),
        "sha256s": attrs.list(attrs.string(), doc = "The SHA-256 of the row's archive, which the store step's query reads."),
    },
)

def ossv_py_unpack(name, row, visibility = ["PUBLIC"]):
    """The archive of OUTSIDE's row, unpacked by the image's tar."""
    ossv_py_unpack_rule(
        name = name,
        row = row,
        sha256s = [OUTSIDE[row][2]],
        exec_compatible_with = TESTS,
        visibility = visibility,
    )

def _pack_impl(ctx: AnalysisContext) -> list[Provider]:
    a = ctx.attrs
    given = [k for k, v in [("facts", a.facts), ("folder", a.folder), ("pattern", a.pattern)] if v != None]
    if len(given) != 1:
        fail("{}: a pack holds the files of one entry, facts, a folder or a pattern, not of {}".format(ctx.label, given))
    files = {}
    if a.facts != None:
        kind, entry = "facts", str(a.facts.label.raw_target())
        facts = a.facts[ProjectFactsInfo]
        files = dict(facts.srcs)
        for p in facts.stand_ins:
            if p not in files:
                files[p] = ctx.actions.write("stand-ins/" + p, "")
    elif a.folder != None:
        kind, entry = "folder", a.folder
        for dep in a.exports:
            info = dep[PyPathsInfo]
            for p in _paths_under(info, a.folder):
                files.setdefault(p, info.files[p])
    else:
        kind, entry = "pattern", a.pattern
        exported = _paths_of(a.exports)[0]
        files = {p: exported[p] for p in pattern_matches(a.pattern, exported)}
    if not files:
        fail("{}: the {} {} holds no file of its exports".format(ctx.label, kind, entry))
    packer = a._packer[PyPathsInfo].files
    if a.archiver not in packer:
        fail("{}: the archiver {} is no file of {}".format(ctx.label, a.archiver, a._packer.label))
    paths = sorted(files)
    listed = ctx.actions.write("pack.paths", "".join([p + "\n" for p in paths]))
    out = ctx.actions.declare_output(ctx.label.name + ".tar")
    ctx.actions.run(
        _python(packer[_PY + "pack.py"], "--archiver", packer[a.archiver], "--root", ctx.actions.copied_dir("files", files), "--list", listed, "--out", out.as_output(), hidden = packer.values()),
        env = shared_env(),
        category = "py_pack",
        identifier = ctx.label.name,
        timeout_seconds = TIMEOUT_S,
    )
    return [DefaultInfo(default_output = out), PyPackInfo(archive = out, kind = kind, entry = entry, paths = paths)]

ossv_py_pack_rule = rule(
    impl = _pack_impl,
    attrs = {
        "archiver": attrs.string(doc = "The file of the packer whose archive function writes the pack, run_inputs.py."),
        "exports": attrs.list(attrs.dep(providers = [PyPathsInfo]), default = [], doc = "Of a folder, the exports that give its files; of a pattern, its aggregate."),
        "facts": attrs.option(attrs.dep(providers = [ProjectFactsInfo]), default = None),
        "folder": attrs.option(attrs.string(), default = None),
        "pattern": attrs.option(attrs.string(), default = None),
        "_packer": attrs.dep(providers = [PyPathsInfo], default = "root//buck2/python:packer"),
    },
)

def ossv_py_pack(name, archiver, exports = [], facts = None, folder = None, pattern = None, visibility = ["PUBLIC"]):
    """One archive, pack.py's, of the files that a test target lays for one entry: the facts files and stand-ins of
    facts, each file under folder or each file that pattern matches, of exports. Each target that declares the entry
    takes the archive in its place (ossv_py_test's packs)."""
    ossv_py_pack_rule(
        name = name,
        archiver = archiver,
        exports = exports,
        facts = facts,
        folder = folder,
        pattern = pattern,
        exec_compatible_with = TESTS,
        visibility = visibility,
    )

# The test action.

# Each file of this folder that every test action takes, with the attribute of the test rule that gives it.
_FIXED = {
    "case_key.py": "_case_key",
    "declared_skips.py": "_declared_skips",
    "git_objects.py": "_git_objects",
    "listed_folders.py": "_listed_folders",
    "run_test.py": "_run_test",
    "select_cases.py": "_select_cases",
    "uv.lock": "_uv_lock",
}

def _given(a) -> typing.Any:
    """What gives the files of a test target's lists: the PyPathsInfo of each of its exports and of the exports of each
    pattern, scan and list of paths."""
    return struct(
        exports = [dep[PyPathsInfo] for dep in a.exports],
        gone_patterns = [],
        path_lists = {p: (folder, [dep[PyPathsInfo] for dep in deps]) for p, (folder, deps) in a.path_lists.items()},
        patterns = {pattern: dep[PyPathsInfo] for pattern, dep in a.patterns.items()},
        scans = {root: ([dep[PyPathsInfo] for dep in deps], kinds, excluded) for root, (deps, kinds, excluded) in a.scans.items()},
    )

def _lists(a, label: str, given, strict: bool) -> tuple:
    """(reads, claims, matches, scanned) of a test target's lists over the files of given, failing on each refusal of
    the check functions, among them an entry that matches nothing: a pattern and a list of paths where strict alone."""
    exports = given.exports
    reads, claims = {}, {}
    for p in a.files:
        for info in exports:
            if p in info.files:
                reads[p] = info.files[p]
                if p not in a.modules:
                    claims[p] = [info.packages[p]]
                break
    refusals = case_refusals(label, a.part, a.cases, a.script)
    refusals += missing_paths(label, a.files, reads)
    for folder in a.folders:
        under = {}
        for info in exports:
            for p in _paths_under(info, folder):
                if p not in under:
                    under[p] = info.packages[p]
                    reads.setdefault(p, info.files[p])
        if not under:
            refusals += missing_paths(label, [folder], {})
        claims[folder] = sorted({package: True for package in under.values()}.keys())
    matches = {}
    for pattern, info in given.patterns.items():
        aggregate = info.files
        matches[pattern] = pattern_matches(pattern, aggregate)
        for p in matches[pattern]:
            reads[p] = aggregate[p]
    scanned = {}
    for root, (infos, kinds, excluded) in given.scans.items():
        laid_there = {}
        for info in infos:
            for p in scan_paths(root, kinds, excluded, info.order):
                laid_there[p] = True
                reads.setdefault(p, info.files[p])
        scanned[root] = laid_there.keys()
    refusals += empty_patterns(label, {p: found for p, found in matches.items() if p not in given.gone_patterns}, strict)
    refusals += empty_scans(label, scanned)
    refusals += scanned_exists(label, a.exists, scanned)
    refusals += unknown_rows(label, a.outside, OUTSIDE, ARCHIVE_SETS)
    refusals += client_refusals(label, a.outside, OUTSIDE, a.clients)
    refusals += stand_in_refusals(label, a.exists)
    refusals += run_input_refusals(label, a.run_inputs, a.run_input_kinds)
    refusals += anchor_refusals(label, a.run_input_anchor, a.run_input_kinds, a.files)
    refusals += ["{}: {}".format(label, p) for p in [run_input_pin(n, v) for n, v in sorted(a.run_input_pins.items())] if type(p) == "string"]
    laid = list(a.files) + list(a.folders) + list(given.path_lists) + laid_outside(a.outside, OUTSIDE, a.clients)
    laid += [p for n, p in sorted(a.run_inputs.items()) if a.run_input_kinds.get(n) != "refs"]
    refusals += listed_twice(label, laid + list(a.exists))
    refusals += overlapping_exists(label, a.exists, laid)
    if refusals:
        fail("\n".join(refusals))
    return reads, claims, matches, scanned

def _test_info(a, reads, claims, matches) -> Provider:
    return PyTestInfo(
        test = a.test,
        files = a.files,
        modules = a.modules,
        programs = a.programs,
        folders = a.folders,
        patterns = matches,
        exists = a.exists,
        outside = a.outside,
        reads = reads,
        claims = claims,
    )

# Beside its declarations, what listed_folders.py judges a listing by in a release: the cut leaves no file of a project
# in a target's lists, so no case of a release's test action reads one, and a plain listing of the folder stands.
RELEASE_PATTERNS = ["projects/*"]

def _lays(a, given, reads) -> list[str]:
    """lays_lines of a test target's attributes, reads the files that its lists lay."""
    outside = laid_outside(a.outside, OUTSIDE, a.clients) + list(a.run_inputs.values())
    part = [p for folder in a.folders for info in given.exports for p in unlaid_tests(info.order, folder, reads)]
    part += [p for pattern, info in given.patterns.items() for p in unlaid_by_pattern(pattern, info.files, reads)]
    patterns = list(given.patterns) + (FACTS_PATTERNS if a.facts else []) + ([] if a.whole_tree else RELEASE_PATTERNS)
    return lays_lines({root: scan[1:] for root, scan in given.scans.items()}, outside, a.folders, patterns, part, a.lists)

def _test_packs(a, label: str, given, matches: dict[str, list[str]], scanned: dict[str, list[str]]) -> list[typing.Any]:
    """The PyPackInfo of each pack of a test target, in the order that run_test.py unpacks them, failing on each
    refusal of pack_refusals."""
    packs = [(str(dep.label.raw_target()), dep[PyPackInfo]) for dep in a.packs]
    laid = {}
    for _, info in packs:
        key = info.kind + " " + info.entry
        if info.kind == "folder" and info.entry in a.folders:
            laid[key] = list({p: True for e in given.exports for p in _paths_under(e, info.entry)}.keys())
        elif info.kind == "pattern" and info.entry in matches:
            laid[key] = matches[info.entry]
        elif info.kind in ("folder", "pattern") and scanned:
            of_scans = {p: True for paths in scanned.values() for p in paths}
            laid[key] = [p for p in info.paths if p in of_scans]
        elif info.kind == "facts" and a.facts != None and str(a.facts.label.raw_target()) == info.entry:
            facts = a.facts[ProjectFactsInfo]
            laid[key] = list(facts.srcs.keys()) + [p for p in facts.stand_ins if p not in facts.srcs]
    refusals = pack_refusals(label, [(n, i.kind + " " + i.entry, i.paths) for n, i in packs], laid)
    if refusals:
        fail("\n".join(refusals))
    return [p[0] for p in pack_order([(i, i.kind) for _, i in packs])]

def _values(a) -> dict[str, typing.Any]:
    """The attributes of a test target that _lists and _declare read, less what _given gives: each dependency by the
    value of it that they take, since a dynamic action takes values and no dependency."""
    return {
        "cases": a.cases,
        "clients": a.clients,
        "cut_skip_reasons": a.cut_skip_reasons,
        "cwd": a.cwd,
        "env": a.env[PyEnvInfo].env,
        "exists": a.exists,
        "facts": a.facts[ProjectFactsInfo] if a.facts != None else None,
        "files": a.files,
        "fixed": {_PY + name: getattr(a, attribute) for name, attribute in _FIXED.items()},
        "folders": a.folders,
        "image_env": a.image_env,
        "lists": a.lists,
        "modules": a.modules,
        "options": a.options,
        "order": a.order,
        "outside": a.outside,
        "part": a.part,
        "pythonpath": a.pythonpath,
        "run_input_anchor": a.run_input_anchor,
        "run_input_kinds": a.run_input_kinds,
        "run_input_pins": a.run_input_pins,
        "run_inputs": a.run_inputs,
        "script": a.script,
        "script_case": a.script_case,
        "script_case_py": a._script_case,
        "sha256s": a.sha256s,
        "skip_reasons": a.skip_reasons,
        "test": a.test,
        "unpacked": {row: dep[DefaultInfo].default_outputs[0] for row, dep in a.unpacked.items()},
    }

def _declare(actions, a, label: str, given, reads, packs: list[typing.Any], out, strict: bool, in_tree: bool):
    """The action of a test target, which writes out: a is _values of its attributes, given and reads what _lists took
    and gave, strict as _lists takes it, and in_tree whether the action finds its files in a folder of its own even
    where each of them is a source file at its own path."""
    refusals = order_refusals(label, a.order, a.script, a.options)
    if refusals:
        fail("\n".join(refusals))
    fixed = dict(a.fixed)
    test = a.test
    if a.script != None:
        fixed[_PY + "script_case.py"] = a.script_case_py
        test = _PY + "script_case.py"
    if a.script_case != None:
        fixed[_PY + "script_case.py"] = a.script_case_py
    packed = {p: True for info in packs if info.kind != "facts" for p in info.paths}
    inputs = {p: f for p, f in reads.items() if p not in packed} | fixed
    if a.facts and not [info for info in packs if info.kind == "facts"]:
        for p, f in a.facts.srcs.items():
            inputs.setdefault(p, f)
        for p in a.facts.stand_ins:
            if p not in inputs and p not in packed:
                inputs[p] = actions.write("facts-stand-ins/" + p, "")
    laid = list(inputs) + list(packed) + list(given.path_lists) + laid_outside(a.outside, OUTSIDE, a.clients)
    if a.facts:
        laid += list(a.facts.srcs)
    stand_ins = needed_stand_ins(a.exists, laid)
    left = left_out_folders(
        [p for _, _, excluded in given.scans.values() for p in excluded],
        [info.order for infos, _, _ in given.scans.values() for info in infos],
        laid + list(a.exists) + list(a.run_inputs.values()) + (list(a.facts.stand_ins) if a.facts else []),
        list(stand_ins),
    )
    stand_ins = stand_ins | {p: "dir" for p in left}
    for p, kind in stand_ins.items():
        inputs[p] = actions.write("exists/" + p, "") if kind == "file" else actions.copied_dir("exists/" + p, {})
    path_lists = {}
    for p, entry in given.path_lists.items():
        folder, infos = _root(entry[0]), entry[1]
        if not folder and len(infos) == 1:
            path_lists[p] = infos[0].order
            inputs[p] = infos[0].paths
        else:
            path_lists[p] = sorted({q: True for info in infos for q in info.order if _under(q, folder)}.keys())
            inputs[p] = actions.write("path-lists/" + p, "".join([q + "\n" for q in path_lists[p]]))
    refusals = empty_path_lists(label, path_lists, strict)
    if refusals:
        fail("\n".join(refusals))

    def take(path, sha256, size, is_executable = False):
        return stored_file(actions, label, a.sha256s, path, sha256, size, is_executable = is_executable)

    objects, archives, laid_objects = [], {}, {}
    for row, p in sorted(a.outside.items()):
        if row.startswith("set:"):
            for sha256 in ARCHIVE_SETS[row[len("set:"):]]:
                if sha256 not in archives:
                    archives[sha256] = take("archives/" + sha256, sha256, ARCHIVES[sha256])
                if (sha256, p) not in laid_objects:
                    laid_objects[(sha256, p)] = True
                    objects.append((sha256, archives[sha256], p))
        elif row in a.unpacked:
            inputs[p] = a.unpacked[row]
        elif OUTSIDE[row][0] == "client":
            # Executable, as cas_client.py writes each copy into its cache folder.
            sha256 = a.clients[row]
            inputs[client_file(p, row, sha256)] = take(CLIENT_BLOB.format(row), sha256, OUTSIDE[row][1], is_executable = True)
        else:
            inputs[p] = take("outside/" + OUTSIDE[row][2], OUTSIDE[row][2], OUTSIDE[row][3])
    run_args, blobs = [], {}
    for row in sorted(a.run_inputs):
        sha256, size = run_input_pin(row, a.run_input_pins[row])
        if sha256 not in blobs:
            blobs[sha256] = take("run-inputs/" + sha256, sha256, size)
        run_args.append((a.run_input_kinds[row], blobs[sha256], a.run_inputs[row]))
    anchor = None
    if a.run_input_anchor != None:
        archive, record, module = a.run_input_anchor
        sha256, size = run_input_pin("anchor", archive)
        if sha256 not in blobs:
            blobs[sha256] = take("run-inputs/" + sha256, sha256, size)
        anchor = (blobs[sha256], record, module)

    hidden = [a.env] + [f for _, f, _ in objects]
    tree = None
    if in_tree or stand_ins or given.path_lists or a.outside or a.facts:
        tree = actions.copied_dir("tree", inputs)
        hidden.append(tree)
    else:
        hidden += inputs.values()

    def at(path):
        if tree == None:
            return path if path else "."
        return cmd_args(tree, format = "{}/" + path if path else "{}")

    cwd = _root(a.cwd)
    argv = [
        cmd_args(a.env, format = "{}/bin/python3"),
        "-B",
        at(_PY + "run_test.py"),
        "--cwd",
        at(cwd),
        "--path",
        [at(_root(p)) for p in a.pythonpath],
        "--out",
        out,
        "--tree",
        at(""),
        actions.write("lays.txt", "".join([line + "\n" for line in _lays(a, given, reads)])),
        "--timeout",
        str(TEST_TIMEOUT_S),
    ]
    if packs:
        argv += ["--pack"] + [info.archive for info in packs]
    outside_paths = laid_outside(a.outside, OUTSIDE, a.clients)
    if outside_paths:
        argv += ["--outside"] + [at(p) for p in outside_paths]
    if "jj" in a.outside:
        argv += ["--bin", at(a.outside["jj"])]
    for variable, value in sorted(a.image_env.items()):
        argv += ["--env", variable + "=" + value]
    if a.script != None:
        argv += ["--env", "OSSV_SCRIPT=" + a.test, "--env", "OSSV_SCRIPT_ARGS=" + json.encode(a.script)]
    if a.script_case != None:
        argv += ["--env", "OSSV_SCRIPT=" + a.script_case[0], "--env", "OSSV_SCRIPT_ARGS=" + json.encode(a.script_case[1:])]
    for sha256, archive, p in objects:
        argv += ["--objects", sha256, archive, at(p)]
    for kind, blob, p in run_args:
        if kind == "history":
            argv += ["--objects", "-", blob, at(p), "--work-tree", at("")]
            if anchor != None:
                argv += ["--anchor", anchor[0], at(anchor[1]), at(anchor[2])]
        elif kind == "refs":
            argv += ["--refs", blob]
        else:
            argv += ["--run-input", kind, blob, at(p)]
    if a.part != None:
        argv += ["--part", a.part[0], a.part[1]]
    if a.cases != None:
        argv += ["--" + a.cases[0]] + a.cases[1]
    skip_reasons = a.skip_reasons + ([] if a.whole_tree else a.cut_skip_reasons)
    if skip_reasons:
        argv += ["--skip-reasons", actions.write("skip-reasons.txt", "".join([r + "\n" for r in skip_reasons]))]
    if a.order:
        argv += ["--order", actions.write("order.txt", "".join([u + "\n" for u in a.order]))]
    if a.whole_tree:
        argv.append("--whole-tree")
    argv += ["--"] + a.options + ([_relative(_PY + "script_case.py", cwd)] if a.script_case != None else []) + [_relative(test, cwd)]
    actions.run(
        cmd_args(argv, hidden = hidden),
        env = shared_env(),
        category = "python_run_input_test" if a.run_inputs else "py_test",
        identifier = a.test + (" {}..{}".format(a.part[0], a.part[1]) if a.part != None else ""),
        timeout_seconds = TIMEOUT_S,
    )

def _test_impl(ctx: AnalysisContext) -> list[Provider]:
    a, label, given = ctx.attrs, str(ctx.label.raw_target()), _given(ctx.attrs)
    reads, claims, matches, scanned = _lists(a, label, given, a.whole_tree)
    packs = _test_packs(a, label, given, matches, scanned)
    out = ctx.actions.declare_output(ctx.label.name + ".result")
    _declare(ctx.actions, struct(**(_values(a) | {"whole_tree": a.whole_tree})), label, given, reads, packs, out.as_output(), strict = a.whole_tree, in_tree = False)
    return [DefaultInfo(default_output = out), _test_info(a, reads, claims, matches)]

# The attributes of a test target, over the tree and over a cut of it.
_TEST_ATTRS = {
    "cases": attrs.option(attrs.tuple(attrs.string(), attrs.list(attrs.string())), default = None),
    "clients": attrs.dict(attrs.string(), attrs.string(), default = {}, doc = "The SHA-256 of each client row of outside, which gen.py writes from client_pins.py's FILES."),
    "cwd": attrs.string(),
    "env": attrs.dep(providers = [PyEnvInfo]),
    "exists": attrs.dict(attrs.string(), attrs.string(), default = {}),
    "facts": attrs.option(attrs.dep(providers = [ProjectFactsInfo]), default = None),
    "files": attrs.list(attrs.string()),
    "folders": attrs.list(attrs.string(), default = []),
    "image_env": attrs.dict(attrs.string(), attrs.string(), default = {}),
    "lists": attrs.list(attrs.string(), default = [], doc = "Each folder that a case lists on purpose though the target does not lay it whole, which listed_folders.py passes."),
    "modules": attrs.list(attrs.string(), default = []),
    "order": attrs.list(attrs.string(), default = [], doc = "The work units of the target's cases in the order that pytest-xdist deals them, which run_test.py's --order sorts the collected cases by."),
    "options": attrs.list(attrs.string(), default = []),
    "outside": attrs.dict(attrs.string(), attrs.string(), default = {}),
    "part": attrs.option(attrs.tuple(attrs.string(), attrs.string()), default = None),
    "programs": attrs.list(attrs.string(), default = []),
    "pythonpath": attrs.list(attrs.string()),
    "script": attrs.option(attrs.list(attrs.string()), default = None),
    "script_case": attrs.option(attrs.list(attrs.string()), default = None, doc = "A script, from the root, and its arguments, which one more case runs as script_case.py runs a script target's file."),
    "run_input_anchor": attrs.option(attrs.tuple(attrs.string(), attrs.string(), attrs.string()), default = None, doc = "The history input's anchor part: its archive's <sha256>:<size>, its record and history_inputs.py, which run_test.py's --anchor takes."),
    "run_input_kinds": attrs.dict(attrs.string(), attrs.string(), default = {}, doc = "Each run input's kind."),
    "run_input_pins": attrs.dict(attrs.string(), attrs.string(), default = {}, doc = "Each run input's <sha256>:<size>, as [ossv_run_inputs] gives it."),
    "run_inputs": attrs.dict(attrs.string(), attrs.string(), default = {}, doc = "Each run input's path, where the case reads it."),
    "sha256s": attrs.list(attrs.string(), default = [], doc = "The SHA-256 of each download, client file and archive of the target, which the store step's query reads."),
    "skip_reasons": attrs.list(attrs.string(), default = []),
    "cut_skip_reasons": attrs.list(attrs.string(), default = []),
    "test": attrs.string(),
    "unpacked": attrs.dict(attrs.string(), attrs.dep(), default = {}, doc = "The ossv_py_unpack target of each row of outside that is unpacked."),
    "_case_key": attrs.source(default = "root//buck2/python:case_key.py"),
    "_declared_skips": attrs.source(default = "root//buck2/python:declared_skips.py"),
    "_git_objects": attrs.source(default = "root//buck2/python:git_objects.py"),
    "_listed_folders": attrs.source(default = "root//buck2/python:listed_folders.py"),
    "_run_test": attrs.source(default = "root//buck2/python:run_test.py"),
    "_script_case": attrs.source(default = "root//buck2/python:script_case.py"),
    "_select_cases": attrs.source(default = "root//buck2/python:select_cases.py"),
    "_uv_lock": attrs.source(default = "root//buck2/python:uv.lock"),
}

ossv_py_test_rule = rule(
    impl = _test_impl,
    attrs = _TEST_ATTRS | {
        "exports": attrs.list(attrs.dep(providers = [PyPathsInfo])),
        "packs": attrs.list(attrs.dep(providers = [PyPackInfo]), default = [], doc = "The ossv_py_pack target of each entry whose files the action takes as one archive, which run_test.py unpacks."),
        "path_lists": attrs.dict(attrs.string(), attrs.tuple(attrs.string(), attrs.list(attrs.dep(providers = [PyPathsInfo]))), default = {}),
        "patterns": attrs.dict(attrs.string(), attrs.dep(providers = [PyPathsInfo]), default = {}),
        "scans": attrs.dict(attrs.string(), attrs.tuple(attrs.list(attrs.dep(providers = [PyPathsInfo])), attrs.list(attrs.string()), attrs.list(attrs.string())), default = {}, doc = "Each root that a case scans, with the exports that give its files, the kinds of files that the scan takes and what it leaves out (scan_paths)."),
        "whole_tree": attrs.bool(default = False),
        "_must_hold": attrs.string(doc = "The category of the target's one action and its count, which CI holds each build to (buck2/rules/check.bzl)."),
    },
)

def _cut_test_action_impl(actions, label, lists, out, paths, values):
    info = paths.providers[PyPathsInfo]
    given = struct(
        exports = [info],
        gone_patterns = lists.gone_patterns,
        path_lists = {p: (folder, [info]) for p, folder in lists.path_lists.items()},
        patterns = {pattern: info for pattern in lists.patterns + lists.gone_patterns},
        scans = {root: ([info], kinds, excluded) for root, (kinds, excluded) in lists.scans.items()},
    )
    facts = values["facts"]
    if facts != None:
        facts = struct(srcs = {p: info.files[p] for p in facts.srcs if p in info.files}, stand_ins = [p for p in facts.stand_ins if p in info.files])
        refusals = empty_facts(label, facts)
        if refusals:
            fail("\n".join(refusals))
    files = values["files"] + [p for p in lists.project_files if p in info.files]
    a = struct(**(values | {"facts": facts, "files": files, "whole_tree": False}))
    reads, _, _, _ = _lists(a, label, given, True)
    _declare(actions, a, label, given, reads, [], out, strict = True, in_tree = True)
    return []

_cut_test_action = dynamic_actions(
    impl = _cut_test_action_impl,
    attrs = {
        "label": dynattrs.value(str),
        "lists": dynattrs.value(typing.Any),
        "out": dynattrs.output(),
        "paths": dynattrs.dynamic_value(),
        "values": dynattrs.value(typing.Any),
    },
)

def _cut_test_impl(ctx: AnalysisContext) -> list[Provider]:
    a = ctx.attrs
    out = ctx.actions.declare_output(ctx.label.name + ".result", has_content_based_path = False)
    ctx.actions.dynamic_output_new(_cut_test_action(
        label = str(ctx.label.raw_target()),
        lists = struct(gone_patterns = a.gone_patterns, path_lists = a.path_lists, patterns = a.patterns, project_files = a.project_files, scans = a.scans),
        out = out.as_output(),
        paths = a.cut[CutInfo].paths,
        values = _values(a),
    ))
    return [DefaultInfo(default_output = out)]

# A test over the release cut. The cut runs in each run, so the target has the mark of a changing input. Its action takes
# the files of its lists alone, each as the cut holds it, and none of the cut's own outputs, so that it is a hit where
# the cut left them as they were. No other rule may hold the mark that way.
ossv_py_cut_test_rule = rule(
    impl = _cut_test_impl,
    attrs = _TEST_ATTRS | {
        "cut": attrs.dep(providers = [CutInfo]),
        "gone_patterns": attrs.list(attrs.string(), default = [], doc = "Each pattern of the test whose every file the cut removes: a case lists its folders and finds none."),
        "path_lists": attrs.dict(attrs.string(), attrs.string(), default = {}),
        "patterns": attrs.list(attrs.string(), default = []),
        "project_files": attrs.list(attrs.string(), default = [], doc = "Each file of a project that the test declares, which the action takes where the cut holds it: a release can leave out the project."),
        "scans": attrs.dict(attrs.string(), attrs.tuple(attrs.list(attrs.string()), attrs.list(attrs.string())), default = {}),
        "_must_hold": attrs.default_only(attrs.string(default = "py_test:1")),
        "_per_run": attrs.default_only(attrs.string(default = "each")),
    },
)

def _lists_impl(ctx: AnalysisContext) -> list[Provider]:
    a = ctx.attrs
    reads, claims, matches, _ = _lists(a, str(ctx.label.raw_target()), _given(a), a.whole_tree)
    return [DefaultInfo(), _test_info(a, reads, claims, matches)]

# The lists alone of a target with run inputs (gen.py's LISTS), with no action and no constraint of its own: the
# package's check takes it in the target's place, so that a build with the run inputs unset, which skips the target,
# still checks the package.
ossv_py_lists_rule = rule(
    impl = _lists_impl,
    attrs = {
        "cases": attrs.option(attrs.tuple(attrs.string(), attrs.list(attrs.string())), default = None),
        "clients": attrs.dict(attrs.string(), attrs.string(), default = {}),
        "exists": attrs.dict(attrs.string(), attrs.string(), default = {}),
        "exports": attrs.list(attrs.dep(providers = [PyPathsInfo])),
        "files": attrs.list(attrs.string()),
        "folders": attrs.list(attrs.string(), default = []),
        "modules": attrs.list(attrs.string(), default = []),
        "outside": attrs.dict(attrs.string(), attrs.string(), default = {}),
        "part": attrs.option(attrs.tuple(attrs.string(), attrs.string()), default = None),
        "path_lists": attrs.dict(attrs.string(), attrs.tuple(attrs.string(), attrs.list(attrs.dep(providers = [PyPathsInfo]))), default = {}),
        "patterns": attrs.dict(attrs.string(), attrs.dep(providers = [PyPathsInfo]), default = {}),
        "programs": attrs.list(attrs.string(), default = []),
        "scans": attrs.dict(attrs.string(), attrs.tuple(attrs.list(attrs.dep(providers = [PyPathsInfo])), attrs.list(attrs.string()), attrs.list(attrs.string())), default = {}),
        "script": attrs.option(attrs.list(attrs.string()), default = None),
        "run_input_anchor": attrs.option(attrs.tuple(attrs.string(), attrs.string(), attrs.string()), default = None),
        "run_input_kinds": attrs.dict(attrs.string(), attrs.string(), default = {}),
        "run_input_pins": attrs.dict(attrs.string(), attrs.string(), default = {}),
        "run_inputs": attrs.dict(attrs.string(), attrs.string(), default = {}),
        "test": attrs.string(),
        "whole_tree": attrs.bool(),
        "_must_hold": attrs.string(default = "", doc = "While a run input is unset, the action of the target that Buck2 then skips, whose own _must_hold no query names; else empty."),
    },
)

def _whole_tree() -> bool:
    return read_config("ossv_tests", "whole_tree", "") == "true"

def _outside_attrs(outside, clients) -> dict[str, typing.Any]:
    """The attributes of a test target that follow from its rows of outside: the target of each unpacked one, and the
    SHA-256 of each download, client file and archive."""
    unpacked = {row: "//buck2/python:unpack-" + row for row in outside if row in OUTSIDE and OUTSIDE[row][0] == "public" and OUTSIDE[row][4]}
    sha256s = [OUTSIDE[row][2] for row in sorted(outside) if row in OUTSIDE and OUTSIDE[row][0] == "public" and row not in unpacked]
    sha256s += [clients[row] for row in sorted(clients)]
    for row in sorted(outside):
        if row.startswith("set:") and row[len("set:"):] in ARCHIVE_SETS:
            sha256s += ARCHIVE_SETS[row[len("set:"):]]
    return {"clients": clients, "outside": outside, "sha256s": sha256s, "unpacked": unpacked}

def ossv_py_test(
        name,
        test,
        files,
        folders,
        exports,
        group,
        cwd,
        pythonpath,
        modules = [],
        programs = [],
        patterns = {},
        scans = {},
        lists = [],
        exists = {},
        path_lists = {},
        facts = None,
        packs = [],
        options = [],
        part = None,
        cases = None,
        run_input_cases = [],
        skip_reasons = [],
        cut_skip_reasons = [],
        order = [],
        outside = {},
        clients = {},
        script = None,
        script_case = None,
        run_inputs = {},
        run_input_kinds = {},
        run_input_anchor = None,
        platform = "tests",
        container = False):
    """The action of one test file, or of one part of it: run_test.py with the environment of group over the target's
    list. `container`, which the render of buck2/python/BUCK reads from the build files' text, adds nothing.

    run_inputs maps each of the run's inputs that the case reads, a name of the table tool-test-run-inputs.tsv,
    to the path where it reads it, run_input_kinds to its kind; each value comes from [ossv_run_inputs] of the
    configuration, `<sha256>:<size>`, which only the CI command and fetch --pod's arguments file give. Where one is not
    set, the target asks for a constraint that no platform holds, named for the input and the route that gives it, so
    that a build of a pattern skips it and a build that names it is refused naming them; beside it, `<name>.lists` gives
    its lists alone with no constraint, which the package's check takes. run_input_cases are the cases of the file that
    such targets of their own run, which this target leaves out. run_input_anchor is the fixed anchor part of the history
    input, whose archive the table pins and the store holds. clients maps each client row of outside to its SHA-256,
    which gen.py writes from client_pins.py's FILES; the action lays its file as cas_client.py's cache holds it
    (client_file). scans maps each root that a case scans to the exports of its files, the kinds that it takes and what
    it leaves out: the action lays each file that scan_paths takes, so a new folder is laid with no new build file.
    lists are the folders that a case lists on purpose though the target does not lay them whole (listed_folders.py).
    packs are the ossv_py_pack targets of the entries of folders, patterns and facts, and of the folders that scans
    take, whose files the action takes as one archive each, in place of those files; the lists, and so the checks,
    still hold the files.
    order holds the work units of the target's cases, as gen.py's order_of writes them, in the order that pytest-xdist
    deals them: the action sorts its collected cases by it, and no action reads a timing table."""
    _ = container
    pins = {row: read_config("ossv_run_inputs", row, "") for row in sorted(run_inputs)}
    unset = [row for row in sorted(pins) if not pins[row]]
    old_reader = read_config("ossv_run_inputs", "reader", "") != "stage3"
    new_kinds = ["file", "commits", "base_changed", "reads", "paths", "diff", "commit", "run_id", "old", "public",
                 "changed_lines", "path_names", "changed_names", "moves"]
    skipped_by_reader = old_reader and any([run_input_kinds.get(row) in new_kinds for row in unset])
    if unset:
        native.constraint_setting(name = name + ".run_inputs")
        for row in unset:
            native.constraint_value(name = "{}.ossv_run_inputs.{}.unset.run.py-fetch-gives-it".format(name, row), constraint_setting = ":" + name + ".run_inputs")
    given = _outside_attrs(outside, clients)
    sha256s = given["sha256s"] + [pins[row].partition(":")[0] for row in sorted(pins) if pins[row]]
    if run_input_anchor != None:
        sha256s.append(run_input_anchor[0].partition(":")[0])
    ossv_py_test_rule(
        name = name,
        test = test,
        files = files,
        modules = modules,
        programs = programs,
        folders = folders,
        patterns = patterns,
        scans = scans,
        lists = lists,
        exists = exists,
        exports = exports,
        path_lists = path_lists,
        facts = facts,
        packs = packs,
        env = "//buck2/python:env-" + group + ("" if platform == "tests" else "-" + platform),
        image_env = CHECKER_ENV if platform == "checker" else {},
        cwd = cwd,
        pythonpath = pythonpath,
        options = options,
        part = part,
        cases = with_run_input_cases(cases, run_input_cases),
        skip_reasons = skip_reasons,
        cut_skip_reasons = cut_skip_reasons,
        order = order,
        outside = outside,
        clients = clients,
        unpacked = given["unpacked"],
        script = script,
        script_case = script_case,
        sha256s = sha256s,
        run_inputs = run_inputs,
        run_input_kinds = run_input_kinds,
        run_input_pins = {row: pins[row] for row in pins if pins[row]},
        run_input_anchor = run_input_anchor,
        whole_tree = _whole_tree(),
        _must_hold = "python_run_input_test:1" if run_inputs else "py_test:1",
        exec_compatible_with = PLATFORMS[platform],
        target_compatible_with = [":{}.ossv_run_inputs.{}.unset.run.py-fetch-gives-it".format(name, row) for row in unset],
        visibility = ["PUBLIC"],
    )
    if run_inputs:
        ossv_py_lists_rule(
            name = name + ".lists",
            test = test,
            files = files,
            modules = modules,
            programs = programs,
            folders = folders,
            patterns = patterns,
            scans = scans,
            exists = exists,
            exports = exports,
            path_lists = path_lists,
            part = part,
            cases = with_run_input_cases(cases, run_input_cases),
            outside = outside,
            clients = clients,
            script = script,
            run_inputs = run_inputs,
            run_input_kinds = run_input_kinds,
            run_input_pins = {row: pins[row] for row in pins if pins[row]},
            run_input_anchor = run_input_anchor,
            whole_tree = _whole_tree(),
            _must_hold = "python_run_input_test:1" if unset and not skipped_by_reader else "",
            visibility = ["PUBLIC"],
        )

def ossv_py_cut_test(
        name,
        cut,
        test,
        files,
        folders,
        group,
        cwd,
        pythonpath,
        modules = [],
        programs = [],
        patterns = [],
        gone_patterns = [],
        scans = {},
        lists = [],
        exists = {},
        path_lists = {},
        facts = None,
        project_files = [],
        options = [],
        part = None,
        cases = None,
        skip_reasons = [],
        cut_skip_reasons = [],
        order = [],
        outside = {},
        clients = {},
        script = None,
        script_case = None,
        platform = "tests"):
    """The action of ossv_py_test over the files of cut, a target that gives CutInfo, in place of the tree's. The target
    names no export, since the cut gives each file: patterns, scans and path_lists are ossv_py_test's without the labels
    of theirs. An entry that matches no file of the cut fails the target, but for gone_patterns, the patterns whose files
    the cut removes, for project_files, the files of projects that the test declares, and for the facts, of which the
    action takes those that the cut holds."""
    given = _outside_attrs(outside, clients)
    ossv_py_cut_test_rule(
        name = name,
        cut = cut,
        test = test,
        files = files,
        modules = modules,
        programs = programs,
        folders = folders,
        patterns = patterns,
        gone_patterns = gone_patterns,
        scans = scans,
        lists = lists,
        exists = exists,
        path_lists = path_lists,
        facts = facts,
        project_files = project_files,
        env = "//buck2/python:env-" + group + ("" if platform == "tests" else "-" + platform),
        image_env = CHECKER_ENV if platform == "checker" else {},
        cwd = cwd,
        pythonpath = pythonpath,
        options = options,
        part = part,
        cases = cases,
        skip_reasons = skip_reasons,
        cut_skip_reasons = cut_skip_reasons,
        order = order,
        outside = outside,
        clients = clients,
        unpacked = given["unpacked"],
        script = script,
        script_case = script_case,
        sha256s = given["sha256s"],
        exec_compatible_with = PLATFORMS[platform],
        visibility = ["PUBLIC"],
    )

# The checks of the build files.

_GEN = _PY + "gen.py"

# python3 and its flags in each check and pack action. pycache_prefix names a cache outside the checkout, which no
# image holds and -B writes none of, so that Python runs no .pyc of a __pycache__ in the tree, whose unchecked
# hash-based form it would run in place of its source.
_PYTHON = ["python3", "-I", "-B", "-X", "pycache_prefix=/nonexistent/ossv-pycache"]

def _python(*args, hidden = []) -> cmd_args:
    return cmd_args(["/usr/bin/env", "PATH=" + SEARCH_PATH] + _PYTHON + list(args), hidden = hidden)

def _check_impl(ctx: AnalysisContext) -> list[Provider]:
    package = ctx.label.package
    generator = ctx.attrs._generator[PyPathsInfo].files
    own = ctx.attrs.own[PyPathsInfo].files
    given, _ = _paths_of(ctx.attrs.paths)
    content = dict(generator)
    for name in ("BUCK", TABLE):
        if package + "/" + name in own:
            content[package + "/" + name] = own[package + "/" + name]
    listing, declared, reads = {}, [], {}
    texts = _name_kinds(ctx.attrs.texts)
    for dep in ctx.attrs.test_targets:
        info = dep[PyTestInfo]
        target = str(dep.label.raw_target())
        for p in [info.test] + info.modules + info.programs:
            content[p] = info.reads[p]
        for p in info.reads:
            listing[p] = ""
            if _named(p, texts):
                content[p] = info.reads[p]
        listing.update(info.exists)
        entries = [{"kind": "file", "package": info.claims[p][0], "path": p} for p in sorted(info.claims) if p not in info.folders]
        entries += [{"kind": "folder", "package": ", ".join(info.claims[p]), "path": p} for p in info.folders]
        entries += [{"kind": "pattern", "package": "", "path": p.split("*")[0].rsplit("/", 1)[0]} for p in sorted(info.patterns)]
        entries += [{"kind": "exists", "package": "", "path": p} for p in sorted(info.exists)]
        declared.append({"declared": entries, "target": target, "test": info.test})
        reads[target] = info.reads
    for root in ctx.attrs.roots:
        for p in given:
            if _under(p, _root(root)):
                listing.setdefault(p, "")
    for p, kind in walked_entries(given, ctx.attrs.walked).items():
        listing.setdefault(p, kind)
    for p in listing:
        if p.endswith("/.gitignore") and p in given:
            content[p] = given[p]
    paths = ctx.actions.write("check.paths", "".join([p + ("\t" + k if k else "") + "\n" for p, k in sorted(listing.items())]))
    tree = ctx.actions.copied_dir("check", content)
    command = _python(cmd_args(tree, format = "{}/" + _GEN), "--check", cut_args(ctx.attrs.whole_tree), "--package", package, "--paths", paths)
    return run_check(ctx, command) + [PyCheckInfo(declared = declared, reads = reads)]

ossv_py_check_rule = rule(
    impl = _check_impl,
    attrs = {
        "own": attrs.dep(providers = [PyPathsInfo], doc = "The package's own export, which holds its BUCK and test-times.tsv."),
        "paths": attrs.list(attrs.dep(providers = [PyPathsInfo])),
        "roots": attrs.list(attrs.string()),
        "test_targets": attrs.list(attrs.dep(providers = [PyTestInfo]), doc = "The package's test targets (`tests` of the macro, a name that Buck2 keeps)."),
        "texts": attrs.list(attrs.string(), default = [], doc = "The names and kinds, as a scan's, of the files that the render reads the text of: each that a test target lays is laid whole."),
        "whole_tree": attrs.bool(),
        "walked": attrs.list(attrs.string(), default = [], doc = "Folders listed by their own entries alone, each file and folder right inside: those that the imports look in and that no folder of roots covers."),
        "_generator": attrs.dep(providers = [PyPathsInfo], default = "root//buck2/python:generator"),
    } | CHECK_ATTRS,
)

def ossv_py_check(name, tests, paths, roots, walked = [], texts = []):
    """The check of the package's build file: gen.py --check over its tests' modules, programs and test-times.tsv, over
    the files that they lay whose names texts holds, and over the paths of the exports of paths under roots, the entries
    right inside each folder of walked and the declared paths, with no other file's content."""
    ossv_py_check_rule(
        name = name,
        test_targets = tests,
        paths = paths,
        roots = roots,
        walked = walked,
        texts = texts,
        own = ":py.paths",
        whole_tree = _whole_tree(),
        exec_compatible_with = TESTS,
        visibility = ["PUBLIC"],
    )

def pin_reads(reads, files):
    """The paths of reads, a test target's files, that can hold a pin of a download: each .lock and .txt file, and each
    of files."""
    return [p for p in sorted(reads) if p.endswith(".lock") or p.endswith(".txt") or p in files]

def _gen_check_impl(ctx: AnalysisContext) -> list[Provider]:
    given, _ = _paths_of(ctx.attrs.exports)
    refusals = missing_paths(str(ctx.label.raw_target()), ctx.attrs.files, given)
    if refusals:
        fail("\n".join(refusals))
    inputs = [given[p] for p in ctx.attrs.files]
    target_reads = {}
    for dep in ctx.attrs.reads_of:
        for target, reads in sorted(dep[PyCheckInfo].reads.items()):
            for p in pin_reads(reads, ctx.attrs.files):
                if p not in target_reads:
                    inputs.append(reads[p])
                    target_reads[p] = target
    cut = cut_args(ctx.attrs.whole_tree) if ctx.attrs.whole_tree != None else []
    # A file, since the tests that scan the tree read more of these than a command line holds.
    listed = ["--target-reads", ctx.actions.write_json("target-reads.json", target_reads)] if ctx.attrs.reads_of else []
    return run_check(ctx, _python(ctx.attrs.args, cut, listed, hidden = inputs))

ossv_gen_check_rule = rule(
    impl = _gen_check_impl,
    attrs = {
        "args": attrs.list(attrs.string(), doc = "The program, from the root, and its arguments."),
        "exports": attrs.list(attrs.dep(providers = [PyPathsInfo])),
        "files": attrs.list(attrs.string(), doc = "The files that the program reads, each from the exports."),
        "reads_of": attrs.list(attrs.dep(providers = [PyCheckInfo]), default = []),
        "whole_tree": attrs.option(attrs.bool(), default = None),
    } | CHECK_ATTRS,
)

def ossv_gen_check(name, args, files, exports, reads_of = [], whole_tree = None):
    """A golden check, python3 over args from the root, over the single files of files; with reads_of, pin_reads of
    each test target of each check, each file with a target that reads it, in the file of --target-reads; with
    whole_tree, --cut where it is false."""
    ossv_gen_check_rule(
        name = name,
        args = args,
        files = files,
        exports = exports,
        reads_of = reads_of,
        whole_tree = whole_tree,
        exec_compatible_with = TESTS,
        visibility = ["PUBLIC"],
    )

def _is_test_name(name: str) -> bool:
    return name.startswith("test_") and name.endswith(".py")

def _layout_impl(ctx: AnalysisContext) -> list[Provider]:
    info = ctx.attrs.exports[PyPathsInfo]
    folders = {}
    for dep in ctx.attrs.checks:
        for t in dep[PyCheckInfo].declared:
            for d in t["declared"]:
                if d["kind"] == "folder":
                    folders[d["path"]] = {}
    exports = {}
    for p, package in info.packages.items():
        if _is_test_name(p.rsplit("/", 1)[-1]):
            exports[p] = package
        parts = p.split("/")
        for i in range(1, len(parts)):
            folder = "/".join(parts[:i])
            if folder in folders:
                folders[folder][package] = True
    tests = []
    for dep in ctx.attrs.checks:
        for t in dep[PyCheckInfo].declared:
            exports[t["test"]] = info.packages.get(t["test"], "")
            entries = []
            for d in t["declared"]:
                now = []
                if d["kind"] == "file":
                    now = [info.packages[d["path"]]] if d["path"] in info.packages else []
                elif d["kind"] == "folder":
                    now = sorted(folders[d["path"]].keys())
                entries.append({"kind": d["kind"], "now": now, "package": d["package"], "path": d["path"]})
            tests.append({"declared": entries, "target": t["target"], "test": t["test"]})
    layout = ctx.actions.write_json("layout.json", {"exports": exports, "tests": tests})
    generator = ctx.attrs._generator[PyPathsInfo].files
    return run_check(ctx, _python(generator[_GEN], "--check-layout", cut_args(ctx.attrs.whole_tree), "--layout", layout, hidden = generator.values()))

ossv_layout_check_rule = rule(
    impl = _layout_impl,
    attrs = {
        "checks": attrs.list(attrs.dep(providers = [PyCheckInfo])),
        "exports": attrs.dep(providers = [PyPathsInfo]),
        "whole_tree": attrs.bool(),
        "_generator": attrs.dep(providers = [PyPathsInfo], default = "root//buck2/python:generator"),
    } | CHECK_ATTRS,
)

def ossv_layout_check(name, exports, checks):
    """The check of the tree's layout, gen.py --check-layout over one file written at analysis from the paths of
    exports and the declared paths of the tests of checks, with no file's content."""
    ossv_layout_check_rule(name = name, exports = exports, checks = checks, whole_tree = _whole_tree(), exec_compatible_with = TESTS, visibility = ["PUBLIC"])

def _checks_impl(ctx: AnalysisContext) -> list[Provider]:
    return [DefaultInfo(default_outputs = [f for dep in ctx.attrs.srcs for f in dep[DefaultInfo].default_outputs])]

# Every check of srcs: building this target builds each of them.
ossv_checks = rule(impl = _checks_impl, attrs = {"srcs": attrs.list(attrs.dep())})

# The test of the analysis's checks: each over planted values, failing the analysis on an outcome that differs.

def _expect(what: str, got: typing.Any, want: typing.Any):
    if got != want:
        fail("ossv_rule_checks_test: {} gave {}, not {}".format(what, got, want))

def _rule_checks_impl(_ctx: AnalysisContext) -> list[Provider]:
    t = "//p:t"
    _expect("missing_paths", missing_paths(t, ["a/b.py", "a/c.txt"], {"a/b.py": None}), [
        "//p:t: a/c.txt is a path that no export of the target gives",
    ])
    _expect("pin_reads", pin_reads(["a.py", "b/pins.tsv", "c.lock"], ["b/pins.tsv"]), ["b/pins.tsv", "c.lock"])
    _expect("listed_twice", listed_twice(t, ["a", "b", "a", "a"]), ["//p:t: a is listed twice"])
    _expect("unknown_rows", unknown_rows(t, {"go": "x", "nope": "y", "set:s": "z", "set:none": "w"}, {"go": ()}, {"s": []}), [
        "//p:t: the outside row nope is neither a row of the downloads' table nor a set of archives",
        "//p:t: the outside row set:none is neither a row of the downloads' table nor a set of archives",
    ])
    laid = {"folder d": ["d/a", "d/b"], "pattern p/*.yaml": ["p/x.yaml"], "facts //:f": ["p/f", "p/s"]}
    _expect("pack_refusals of packs equal to the entries", pack_refusals(t, [
        ("//:pd", "folder d", ["d/b", "d/a"]),
        ("//:pp", "pattern p/*.yaml", ["p/x.yaml"]),
        ("//:pf", "facts //:f", ["p/f", "p/s"]),
    ], laid), [])
    _expect("pack_refusals of an entry not declared, a wider set and a narrower one", pack_refusals(t, [
        ("//:pe", "folder e", ["e/a"]),
        ("//:pd", "folder d", ["d/a", "d/b", "d/c"]),
        ("//:pf", "facts //:f", ["p/f"]),
    ], laid), [
        "//p:t: the pack //:pe holds the files of the folder e, which the target does not declare",
        "//p:t: the pack //:pd holds other files than those that the target lays for the folder d",
        "//p:t: the pack //:pf holds other files than those that the target lays for the facts //:f",
    ])
    _expect("pack_order", pack_order([("f", "facts"), ("b", "pattern"), ("a", "folder")]), [("b", "pattern"), ("a", "folder"), ("f", "facts")])
    client_rows = {"go": ("public", "u", "a" * 64, 1, True), "tool": ("client", 2), "other": ("client", 3)}
    _expect("client_refusals", client_refusals(t, {"go": "x", "tool": "c", "other": "c"}, client_rows, {"tool": "b" * 64, "go": "a" * 64}), [
        "//p:t: the client row other has no SHA-256 in clients",
        "//p:t: clients names go, which is no client row of the target's outside",
    ])
    _expect("client_refusals of a whole map", client_refusals(t, {"go": "x", "tool": "c"}, client_rows, {"tool": "b" * 64}), [])
    _expect("client_file", client_file("a/c", "tool", "0123456789abcdef" + "b" * 48), "a/c/ossv-tool/0123456789abcdef/tool")
    _expect("laid_outside", laid_outside({"go": "x", "tool": "c", "other": "c", "set:s": "s"}, client_rows, {"tool": "b" * 64, "other": "c" * 64}), [
        "x",
        "c/ossv-other/{}/other".format("c" * 16),
        "c/ossv-tool/{}/tool".format("b" * 16),
    ])
    _expect("pattern_matches", pattern_matches("p/*/*/h.yaml", ["p/a/b/h.yaml", "p/a/h.yaml", "p/a/b/c/h.yaml", "q/a/b/h.yaml"]), ["p/a/b/h.yaml"])
    _expect("the build files that an entry lays", [laid_by_entry("a/BUCK"), laid_by_entry("a/BUCK", "a/*")], [False, True])
    _expect("pattern_matches of one file", pattern_matches("a/test_b.py", ["a/test_b.py", "a/test_b.pyc", "a/b/test_b.py", "test_b.py"]), ["a/test_b.py"])
    _expect("pattern_matches of a part", pattern_matches("a/x*y*z", ["a/xyz", "a/x1y2z", "a/xzy", "a/xy"]), ["a/x1y2z", "a/xyz"])
    _expect("pattern_matches of a head and a tail", [
        pattern_matches("a/*b", ["ab", "a/b", "a/xb", "a/x/b", "a/bb/"]),
        pattern_matches("ab*/c", ["ab/c", "abx/c", "a/bc"]),
        pattern_matches("a/b.py", ["a/b.py", "a/b.pyc", "xa/b.py"]),
    ], [["a/b", "a/xb"], ["ab/c", "abx/c"], ["a/b.py"]])
    _expect("pattern_matches of a last part **", [
        pattern_matches("p/*/c/**", ["p/a/c/x", "p/a/c/x/y", "p/a/c", "p/a/cd/x", "p/a/b/c/x", "q/a/c/x"]),
        pattern_matches("a/b/**", ["a/b/c", "a/bc/d", "a/b"]),
    ], [["p/a/c/x", "p/a/c/x/y"], ["a/b/c"]])
    _expect("pattern_matches of a ** right before a last part that begins with test_", [
        pattern_matches("a/**/test_*.py", ["a/test_x.py", "a/b/c/d/test_y.py", "a/b/c/d/x.py", "a/b/test_z.pyc", "b/test_w.py", "ab/test_v.py", "a/b/my_test_u.py"]),
        pattern_matches("**/test_*.py", ["test_a.py", "x/y/test_b.py", "x/c.py"]),
        pattern_matches("a/*/**/test_x.py", ["a/test_x.py", "a/b/test_x.py", "a/b/c/test_x.py", "a/b/c/test_y.py"]),
    ], [["a/b/c/d/test_y.py", "a/test_x.py"], ["test_a.py", "x/y/test_b.py"], ["a/b/c/test_x.py", "a/b/test_x.py"]])
    _expect("_under", [_under("a/b", "a"), _under("ab", "a"), _under("a", "a"), _under("a/b", ""), _under("a", "a/b")], [True, False, True, True, False])
    planted = struct(order = ["a.txt", "a/b/c", "a/d", "ab/e", "b"], files = {})
    _expect("_paths_under", [_paths_under(planted, f) for f in ["a", "a/b", "", "z", "ab"]], [
        ["a/b/c", "a/d"],
        ["a/b/c"],
        ["a.txt", "a/b/c", "a/d", "ab/e", "b"],
        [],
        ["ab/e"],
    ])
    tabled = struct(order = [
        "a/b/test-times.tsv",
        "a/b/test_x.py",
        "a/b/x",
        "a/my_test_y.py",
        "a/test-times.tsv",
        "a/test-times.tsv.old",
        "a/test_y.py",
        "a/test_y.pyc",
        "test-times.tsv",
        "test_w.py",
    ], files = {})
    kept = ["a/b/x", "a/my_test_y.py", "a/test-times.tsv.old", "a/test_y.pyc"]
    _expect("_paths_under and pattern_matches leave out a timing table, and a test file but by a pattern whose last part begins with test_", [
        _paths_under(tabled, "a"),
        _paths_under(tabled, ""),
        pattern_matches("a/**", tabled.order),
        pattern_matches("a/*/test-times.tsv", tabled.order),
        pattern_matches("a/*/test_*.py", tabled.order),
        pattern_matches("a/test_*", tabled.order),
        pattern_matches("test_*", tabled.order),
        pattern_matches("a/*test_*", tabled.order),
    ], [kept, kept, kept, [], ["a/b/test_x.py"], ["a/test_y.py", "a/test_y.pyc"], ["test_w.py"], ["a/my_test_y.py", "a/test_y.pyc"]])
    scanned = ["a", "a.py", "a/b.py", "a/b/c.py", "a/b/c.v", "a/b0", "a/bb/x.py", "a/test_q.py", "a/x/BUCK", "a/x/tool", "test-times.tsv", "z/w.py"]
    _expect("scan_paths", [
        scan_paths("", [], [], scanned),
        scan_paths("a", [], ["a/b", "a/b.py", "*_q.py"], scanned),
        scan_paths("a/b", ["*.py"], [], scanned),
        scan_paths("", ["BUCK", "test-*"], ["a/b/c.v"], scanned),
        scan_paths("a", ["!*.*"], ["a/x/BUCK"], scanned),
        scan_paths("none", [], [], scanned),
    ], [
        scanned,
        ["a/b0", "a/bb/x.py", "a/x/BUCK", "a/x/tool"],
        ["a/b/c.py"],
        ["a/x/BUCK", "test-times.tsv"],
        ["a/b0", "a/x/tool"],
        [],
    ])
    tested = ["a/b/test_x.py", "a/b/y.py", "a/c/test_z.py", "a/d/test-times.tsv", "a/test_x/y.py", "ab/test_w.py", "test_v.py"]
    _expect("unlaid_tests", [
        unlaid_tests(tested, "a", {}),
        unlaid_tests(tested, "a", {"a/c/test_z.py": True}),
        unlaid_tests(tested, "a/c", {}),
        unlaid_tests(tested, "", {}),
    ], [["a/b", "a/c"], ["a/b"], ["a/c"], ["", "a/b", "a/c", "ab"]])
    _expect("unlaid_by_pattern", [
        unlaid_by_pattern("a/b/*", tested, {}),
        unlaid_by_pattern("a/*/*.py", tested, {"a/c/test_z.py": True}),
        unlaid_by_pattern("a/**", tested, {}),
        unlaid_by_pattern("*", tested, {}),
        unlaid_by_pattern("a/*", tested, {}),
        unlaid_by_pattern("a/b/*.tsv", tested, {}),
        unlaid_by_pattern("a/*/test_*", tested, {}),
    ], [["a/b"], ["a/b"], ["a/b", "a/c"], [""], [], [], []])
    _expect("lays_lines", lays_lines({"a": ([], ["a/y", "*.v", "a/x"]), "": ([], []), "b": (["*.py"], []), "c": ([], ["c/d"])}, ["o"], ["f", "e", "f"], ["p/*"], ["e/x"], ["", "l"]), [
        "scan ",
        "scan a",
        "scan b",
        "scan c",
        "kinds a",
        "kinds b",
        "given o",
        "folder e",
        "folder f",
        "pattern p/*",
        "part e/x",
        "list ",
        "list l",
        "left a\ta/x",
        "left a\ta/y",
        "left c\tc/d",
    ])
    # built from its parts: a release refuses a string of this file that names a path under projects/
    top = "projects"
    project = top + "/p/"
    _expect("unpatterned", unpatterned(
        [project + "project.yaml", project + "h/findings/a/test_x.py", project + "h/findings", project + "h/x.md", "theories/T.v", project + "h/project.yaml"],
        FACTS_PATTERNS,
    ), [project + "h/findings", project + "h/x.md", project + "h/project.yaml"])
    _expect("empty_scans", empty_scans(t, {"": ["a"], "b": []}), ["//p:t: the scan of b lays no file of its exports"])
    _expect("empty_facts", [empty_facts(t, struct(srcs = srcs)) for srcs in ({}, {project + "project.yaml": "f"})], [
        ["//p:t: the cut holds no file of its facts"],
        [],
    ])
    _expect("scanned_exists", scanned_exists(t, {"a": "file", "b": "file"}, {"": ["b", "c"]}), [
        "//p:t: the existence-only path b is one that a scan lays",
    ])
    empty = {"p/*/h.yaml": [], "q/*": ["q/a"]}
    _expect("empty_patterns", [empty_patterns(t, empty, True), empty_patterns(t, empty, False)], [
        ["//p:t: the pattern p/*/h.yaml matches no file of its aggregate"],
        [],
    ])
    _expect("empty_path_lists", [empty_path_lists(t, {"a/x.paths": [], "a/y.paths": ["b"]}, whole) for whole in (True, False)], [
        ["//p:t: the path list a/x.paths names no file"],
        [],
    ])
    _expect("needed_stand_ins", [
        needed_stand_ins({"a": "dir", "a/b": "dir", "c": "dir", "d": "dir", "e": "file"}, ["c/x", "dd/x"]),
        needed_stand_ins({"a": "file", "b": "file"}, ["a"]),
    ], [{"a/b": "dir", "d": "dir", "e": "file"}, {"b": "file"}])
    folders = [["a/one/x.py", "a/onex.py", "a/two/y.py", "a/two/z/w.py"], ["b/three/v.py"]]
    _expect("left_out_folders", [
        left_out_folders(["a/one", "a/onex.py", "*.md", "a/none", "a/two/z", "a/two", "b/three", "a/one"], folders, [], []),
        left_out_folders(["a/one", "a/two", "b/three"], folders, ["a/one/x.py", "a/two", "b/threex"], []),
        left_out_folders(["a/two", "a/two/z"], folders, ["a/two"], ["a/two"]),
        left_out_folders(["a/two", "a/two/z"], folders, ["a/two/y.py"], []),
    ], [["a/one", "a/two", "b/three"], ["b/three"], [], ["a/two/z"]])
    _expect("overlapping_exists", overlapping_exists(t, {"a/b": "dir", "a/b/c": "file", "a/b/c/x": "file", "d": "file", "e/f": "file"}, ["d", "e"]), [
        "//p:t: the existence-only path a/b/c/x lies at or under a/b/c, which the action lays",
        "//p:t: the existence-only path d lies at or under d, which the action lays",
        "//p:t: the existence-only path e/f lies at or under e, which the action lays",
    ])
    _expect("stand_in", [stand_in(k) for k in ["file", "dir", "link"]], ["an empty file", "an empty folder", None])
    _expect("stand_in_refusals", stand_in_refusals(t, {"a": "file", "b": "dir", "c": "link"}), [
        "//p:t: the existence-only path c is of the kind link, neither file nor dir",
    ])
    _expect("run_input_refusals", run_input_refusals(t, {"a": "x", "b": "y", "d": "v", "f": "w", "h": "z", "raw": "r"}, {"a": "base", "b": "tags", "c": "tree", "f": "refs", "h": "history", "raw": "file"}), [
        "//p:t: the run input d has a path and no kind",
        "//p:t: the run input c has a kind and no path",
        "//p:t: the run input b is of the kind tags, none of base, tree, modes, file, urls, history, refs, paths, commit, diff, base_changed, reads, old, public, commits, run_id, changed_lines, path_names, changed_names, moves",
    ])
    _expect("run_input_refusals of two history inputs and refs alone", run_input_refusals(t, {"h": "x", "i": "y"}, {"h": "history", "i": "history"}) + run_input_refusals(t, {"f": "x"}, {"f": "refs"}), [
        "//p:t: a target takes at most one history input and one refs input, the refs with the history",
        "//p:t: a target takes at most one history input and one refs input, the refs with the history",
    ])
    _expect("run_input_pin", [run_input_pin("n", v) for v in ["a" * 64 + ":12", "A" * 64 + ":12", "a" * 64, "a" * 63 + ":12", "a" * 64 + ":1x"]], [
        ("a" * 64, 12),
        "ossv_run_inputs.n is {}:12, no <sha256>:<size>".format("A" * 64),
        "ossv_run_inputs.n is {}, no <sha256>:<size>".format("a" * 64),
        "ossv_run_inputs.n is {}:12, no <sha256>:<size>".format("a" * 63),
        "ossv_run_inputs.n is {}:1x, no <sha256>:<size>".format("a" * 64),
    ])
    _expect("anchor_refusals", anchor_refusals(t, ("a" * 64 + ":12", "r.json", "h.py"), {"h": "history"}, ["r.json", "h.py"]) + anchor_refusals(t, None, {}, []), [])
    _expect("anchor_refusals of a wrong anchor", anchor_refusals(t, ("a" * 64, "r.json", "h.py"), {"f": "refs"}, []), [
        "//p:t: an anchor with no history input",
        "//p:t: the anchor's archive {} is no <sha256>:<size>".format("a" * 64),
        "//p:t: the anchor's record r.json is no file of the target",
        "//p:t: the anchor's module h.py is no file of the target",
    ])
    _expect("case_refusals of only and another set", case_refusals(t, None, ("only", ["x"]), None) + case_refusals(t, None, ("all", ["x"]), None), [
        "//p:t: the case set all is neither only nor without",
    ])
    _expect("case_refusals of a script", case_refusals(t, ("-", "b"), None, ["--x"]) + case_refusals(t, None, ("without", ["x"]), ["--x"]), [
        "//p:t: a script target takes no part and no cases",
        "//p:t: a script target takes no part and no cases",
    ])
    _expect("case_refusals of without", case_refusals(t, ("-", "b"), ("without", ["x"]), None), [])
    _expect("order_refusals", order_refusals(t, ["a", "@g", "a", "b", "a"], None, ["-n", "4", "--dist", "loadgroup"]), [
        "//p:t: the order lists the unit a twice",
    ])
    _expect("order_refusals of a script and of no --dist", order_refusals(t, ["a"], ["x"], ["-n", "4"]) + order_refusals(t, [], ["x"], []), [
        "//p:t: a script target takes no order",
        "//p:t: an order of work units goes with pytest-xdist's --dist, which the options do not give",
    ])
    _expect("with_run_input_cases", [
        with_run_input_cases(None, []),
        with_run_input_cases(None, ["f.py::B", "f.py::A"]),
        with_run_input_cases(("without", ["f.py::C"]), ["f.py::A"]),
        with_run_input_cases(("only", ["f.py::A", "f.py::C"]), ["f.py::A"]),
    ], [
        None,
        ("without", ["f.py::A", "f.py::B"]),
        ("without", ["f.py::A", "f.py::C"]),
        ("only", ["f.py::C"]),
    ])
    _expect("cut_args", [cut_args(True), cut_args(False)], [[], ["--cut"]])
    _expect("walked_entries", walked_entries(["top.py", "a/b/c.py", "a/d.txt", "x/y/z.txt"], [".", "a"]), {
        "top.py": "",
        "a": "dir",
        "a/b": "dir",
        "a/d.txt": "",
        "x": "dir",
    })
    _expect("walked_entries of a folder that begins a sibling's name", walked_entries(["ab/c.py", "a/x.py", "a"], ["a"]), {"a/x.py": ""})
    return [DefaultInfo()]

ossv_rule_checks_test = rule(impl = _rule_checks_impl, attrs = {})
