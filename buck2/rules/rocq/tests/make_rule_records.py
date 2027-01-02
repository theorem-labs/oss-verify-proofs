#!/usr/bin/env python3
"""Makes the records of records/ again, from builds of a scratch tree of the Rocq rules on the build service.

    make_rule_records.py make --work DIR --run NAME [--lock FILE]
    make_rule_records.py publish --work DIR [--work DIR]...

Run `make` with BUILD_SERVICE_ENDPOINT set by the token route's `start`, after `buck2/bin/buck2` has its release
(BUCK2_CACHE, as the wrapper reads it). It lays in DIR/tree a scratch Buck2 project of this tree's configuration,
platforms, rules and toolchain, tools/oft, and the BUCK file and theories below, and builds it through
`buck2/bin/buck2 build --remote-only` on the run name rocq/test/run/NAME, each build in a daemon of its own, a new
run name giving every action a cold cache. It is the rules' small case:

  cold          the small case's targets: the theory demo (A importing B importing C, which imports Statements,
                compiled from the output of its code action, and an image module from avahi's archive) with the stock
                checker, with the stub toolchain (stub, its stand-in compiler) and with the stub's interface entry
                (ifc); the code of the unit's folder; PYDEPS; and two planted controls, a compile that gives `rocq c` a
                path that holds the isolation dir and a write_json that writes an artifact's path from the project root
  iso           the same build with --no-remote-cache under a new --isolation-dir

For each build it keeps in DIR/logs/<build>/ the event log, the build report and `buck2 log graph` over the event log,
and each compile's flags output, by its path below buck-out/<isolation dir>/. `publish` writes the records of records/
from them: `<build>.graph.jsonl` (the log graph cut to what chain.py reads, each of its ids raised by ID_SHIFT),
`cold.flags.json` (each compile's flags, by the path of its flags output) and `cold.json-lines` (the event log, cut to
the events that the CI record reads, less the graph producers of each action). The working folder, the home folder and
the host name are replaced by fixed stand-ins, since the tree's lint refuses a host path and a host name, and `publish`
stops on a record that still holds a host path, or that holds three numbers below 256 in a row (BYTE_RUN).
"""
import argparse
import contextlib
import fcntl
import json
import os
import re
import shutil
import socket
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RECORDS = HERE / "records"
WRAPPER = ROOT / "buck2" / "bin" / "buck2"
LOCAL_CONFIG = ".buckconfig" ".local"
TREE_FILES = (".buckconfig", LOCAL_CONFIG, "buck2/platforms/BUCK", "buck2/platforms/defs.bzl",
              "buck2/checker_files.bzl", "buck2/memory_classes.bzl", "buck2/gen/checker.bzl",
              "buck2/rules/rocq/BUCK", "buck2/rules/rocq/defs.bzl", "buck2/rules/rocq/check.bzl",
              "buck2/rules/rocq/unit.bzl", "buck2/rules/rocq/retained_facts.py", "buck2/rules/rocq/rocq_dep.py",
              "buck2/rules/rocq/statement_code.py", "buck2/rules/rocq/pydeps.py", "buck2/rules/rocq/unpack.py",
              "buck2/rules/rocq/unit_check.py", "buck2/rules/rocq/unit_facts.py", "buck2/rules/rocq/launch/command.bzl",
              "buck2/rules/rocq/launch/launch.c", "buck2/rules/rocq/tests/standin.c",
              "buck2/toolchains/rocq/BUCK", "buck2/toolchains/rocq/defs.bzl", "buck2/toolchains/rocq/images.bzl",
              "buck2/toolchains/rocq/wheels.bzl")
STEP_SECONDS = 3600
ISOLATION_DIR = "rules-iso"
STAND_IN_WORK = "/records"
STAND_IN_HOST = "records-host"
LEFT_OVER = re.compile(r"(?<![\w.~-])/(?:data|home(?!/opam\b)|srv|Users|legion|root|mnt/disks|mnt/nvme)/[\w.@+-]+")
# Where three numbers in a row are each below 256, the release's name scan can read them as the bytes of a name, so
# left_over finds them. The lookahead finds overlapping runs too.
BYTE_RUN = re.compile(r"(?<![0-9.])(?=(([0-9]{1,3})\s*,\s*([0-9]{1,3})\s*,\s*([0-9]{1,3}))(?![0-9]))")
# The events that the CI record reads (buck2/internal/ci's record), as `<SpanStart|Instant>.<kind>`.
KEPT = frozenset(["SpanStart." + k for k in ("Command", "ActionExecution", "ExecutorStage", "ReUpload", "ReSubmit",
                                             "Load", "LoadPackage", "Analysis", "DynamicLambda")] +
                 ["Instant." + k for k in ("DiceStateSnapshot", "ActionGraphFooter", "ActionError", "StructuredError",
                                           "ConsoleMessage", "ConsoleWarning")])
GRAPH_FIELDS = {
    "header": (),
    "action": ("span", "key", "category", "identifier", "deps", "reused", "tsets"),
    "lambda_inputs": ("span", "deps", "reused", "tsets"),
    "tset": ("id", "own", "reused", "children"),
    "structure": ("id", "key", "category", "identifier", "deps", "reused", "tsets"),
    "alias": ("id", "canonical_span", "canonical_id"),
    "dangling": ("span", "referenced_by"),
    "dangling_tset": ("id",),
    "dangling_reused": ("id",),
    "stats": ("complete", "integrity", "footer", "dangling", "dangling_tsets", "dangling_reused"),
}
# The fields of GRAPH_FIELDS that hold an id or a list of ids, of a span, a tset, an alias or a structure. Buck2
# numbers each kind from 0, so a list of ids can hold a BYTE_RUN: cut_graph raises each id by ID_SHIFT, past 255.
GRAPH_IDS = frozenset(["span", "id", "deps", "reused", "tsets", "own", "children", "canonical_span", "canonical_id",
                       "referenced_by"])
ID_SHIFT = 1000

UNIT = "projects/demo/fuzz-one"
PLANTED = "projects/demo/planted"
TWO = "projects/demo/fuzz-two"
CHECKER = ("ghcr.io/theorem-labs/oss-fuzz-theorems-checker"
           "@sha256:7033a7562df39cd1b7f7cf5399c26673c52dd1f86c9b2c3d38a93e4f35869a7f")
# avahi's published archive (projects/avahi/project.yaml) and the plain build of fuzz-domain in it, whose
# harness.yaml gives four segments of one chunk each.
ARCHIVE = ("avahi-bin", "01af1acedb1395f5eac2597e0c373f0e291f07cd9040cc6e745fc026238fb6a3", 337814)
ELF = "fuzz-domain/fuzz-domain.plain"
SEGMENTS = [1, 1, 1, 1]

STATEMENTS = """\
(* The statements of the demo unit. *)
Definition halts : Prop := True.
"""
C_V = """\
Require Demo.Statements.

(* A tactic, whose body a .vo keeps with the path of its source. *)
Ltac c_tac := exact I.

Lemma c : Demo.Statements.halts.
Proof.
  c_tac.
Qed.
"""
B_V = "Require Demo.C.\n\nLemma b : True.\nProof.\n  exact Demo.C.c.\nQed.\n"
A_V = "Require Demo.B.\n\nLemma a : True.\nProof.\n  exact Demo.B.b.\nQed.\n"
I_V = "Ltac i_tac := exact I.\n\nLemma i : True.\nProof.\n  i_tac.\nQed.\n"
M_V = "Require Two.I.\n\nLemma m : True.\nProof.\n  exact Two.I.i.\nQed.\n"
LEAKY_V = "Ltac leaky := exact I.\n\nLemma l : True.\nProof.\n  leaky.\nQed.\n"
FILES = {
    UNIT + "/Statements.v": STATEMENTS,
    UNIT + "/C.v": C_V,
    UNIT + "/B.v": B_V,
    UNIT + "/A.v": A_V,
    PLANTED + "/P.v": "Definition p := Type.\n",
    PLANTED + "/Leaky.v": LEAKY_V,
    TWO + "/I.v": I_V,
    TWO + "/M.v": M_V,
}

DEFS = """\
load("@toolchains//rocq:defs.bzl", "RocqToolchainInfo", "VIEW_SHIM", "VIEW_TREE")

def _leaky_compile_impl(ctx):
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    src = ctx.actions.copy_file("leaky/Leaky.v", ctx.attrs.src, has_content_based_path = False)
    vo = ctx.actions.declare_output("leaky/Leaky.vo", has_content_based_path = False)
    glob = ctx.actions.declare_output("leaky/Leaky.glob", has_content_based_path = False)
    view = ctx.actions.declare_output("view.json")
    links = [VIEW_TREE, tc.tree]
    for path in sorted(tc.shim):
        links += [path, tc.shim[path]]
    ctx.actions.write_json(view, {"folders": [], "links": cmd_args(links, relative_to = (view, 1)), "outputs": []})
    env = cmd_args()
    for name in sorted(tc.env):
        value = VIEW_SHIM if name == "OCAMLPATH" else ":".join([VIEW_TREE + "/" + p for p in tc.env[name]])
        env.add("--env", name + "=" + value)
    ctx.actions.run(
        cmd_args(
            tc.launcher, "--view", view, "--loader", VIEW_TREE + "/" + tc.loader, env, "--",
            VIEW_TREE + "/" + tc.rocq, "compile", "-q", "-boot", "-R", VIEW_TREE + "/" + tc.coqlib + "/theories",
            "Corelib", "-R", cmd_args(src, parent = 1, format = "../{}"), "Leaky", cmd_args(src, format = "../{}"),
            hidden = [tc.tree, src, vo.as_output(), glob.as_output()] + tc.shim.values(),
        ),
        category = "leaky_compile",
    )
    return [DefaultInfo(default_output = vo)]

# A compile that gives `rocq c` its source by a path that holds the isolation dir.
leaky_compile = rule(impl = _leaky_compile_impl, attrs = {
    "src": attrs.source(),
    "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
})

def _leaky_json_impl(ctx):
    copy = ctx.actions.copy_file("p.v", ctx.attrs.src, has_content_based_path = False)
    out = ctx.actions.write_json("leaky.json", {"path": copy}, has_content_based_path = False)
    return [DefaultInfo(default_output = out)]

# A write_json that writes an artifact's path from the project root.
leaky_json = rule(impl = _leaky_json_impl, attrs = {"src": attrs.source()})
"""

STANDIN_BUILD = """\
load("//buck2/rules/rocq:defs.bzl", "rocq_static_program")

rocq_static_program(name = "standin", src = "standin.c")
"""

# The flags that the stub toolchains of the root BUCK files declare, as the tree's flags.bzl, the one source of them;
# each of a shape that the compile launcher admits, the stub's a `-w` value that the stand-in ignores.
STUB_FLAGS = 'DECLARED_FLAGS = {"root//:stub": ["-w", "-stub-declared"], "root//:stub-ifc": ["-write-interface"]}\n'

BUILD = """\
load("@toolchains//rocq:defs.bzl", "rocq_toolchain", "toolchain_name")
load(
    "//buck2/rules/rocq:defs.bzl",
    "ossv_archive",
    "rocq_code",
    "rocq_elf_snapshot",
    "rocq_pydeps",
    "rocq_statement_code",
    "rocq_theory",
)
load("//controls:defs.bzl", "leaky_compile", "leaky_json")

CHECKER = "toolchains//rocq:" + toolchain_name("{checker}")
TREE = CHECKER + "-tree"
TOOLS = glob(["tools/oft/*.py", "tools/oft/*.yaml", "tools/oft/schemas/**", "tools/oft/templates/**"])
UNIT = "{unit}"
LOADPATH = ["Stdlib", "ReadFile", "LinuxProcessSemantics"]

rocq_toolchain(name = "stub", tree = TREE, compile = "//buck2/rules/rocq/tests:standin", visibility = ["PUBLIC"])

rocq_toolchain(
    name = "stub-ifc",
    tree = TREE,
    compile = "//buck2/rules/rocq/tests:standin",
    interface = True,
    visibility = ["PUBLIC"],
)

rocq_pydeps(name = "pydeps", requirements = "tools/oft/requirements.txt", toolchain = CHECKER)

rocq_statement_code(
    name = "statements-code",
    src = UNIT + "/Statements.v",
    tools = TOOLS,
    pydeps = ":pydeps",
    toolchain = CHECKER,
)

rocq_code(
    name = "code",
    srcs = {{f.removeprefix(UNIT + "/"): f for f in glob([UNIT + "/*.v"])}},
    tools = TOOLS,
    pydeps = ":pydeps",
    toolchain = CHECKER,
)

ossv_archive(name = "{archive}", sha256 = "{sha256}", size = {size})

rocq_elf_snapshot(
    name = "image",
    archive = ":{archive}",
    elf = "{elf}",
    module = "Plain",
    args = ["--prefix", "Plain", "--module-name", "M", "--namespace", "Demo.images"],
    segments = {segments},
    toolchain = CHECKER,
)

SRCS = {{
    "A.v": UNIT + "/A.v",
    "B.v": UNIT + "/B.v",
    "C.v": UNIT + "/C.v",
    "Statements.v": ":statements-code",
}}

IMAGE = {{"images/" + f: ":image[" + f + "]" for f in ["Plain.v"] + ["Plain_seg_00%d.hex" % i for i in range(4)]}}

MEMORY = {{UNIT + "/C.v": "large"}}

rocq_theory(
    name = "demo-stock",
    logical = "Demo",
    root = UNIT,
    srcs = SRCS | IMAGE,
    loadpath = LOADPATH,
    memory = MEMORY,
    toolchain = CHECKER,
)

rocq_theory(
    name = "demo-stub",
    logical = "Demo",
    root = UNIT,
    srcs = SRCS,
    loadpath = LOADPATH,
    memory = MEMORY,
    toolchain = ":stub",
)

rocq_theory(
    name = "demo-ifc",
    logical = "Demo",
    root = UNIT,
    srcs = SRCS,
    loadpath = LOADPATH,
    memory = MEMORY,
    toolchain = ":stub-ifc",
)

rocq_theory(
    name = "two",
    logical = "Two",
    root = "{two}",
    srcs = {{"I.v": "{two}/I.v", "M.v": "{two}/M.v"}},
    loadpath = [],
    toolchain = ":stub-ifc",
)

leaky_compile(
    name = "leaky-compile",
    src = "{planted}/Leaky.v",
    toolchain = CHECKER,
    exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:std"],
)

leaky_json(name = "leaky-json", src = "{planted}/P.v")
"""

SMALL_TARGETS = ("//:demo-stock", "//:demo-stub", "//:demo-ifc", "//:code", "//:statements-code", "//:image",
                 "//:pydeps", "//:" + ARCHIVE[0], "//:leaky-compile", "//:leaky-json")


class Sessions:
    """A tree whose Buck2 commands run in daemons of their own: its subclass gives `lock`, the file whose lock each
    daemon holds, or None, and `buck2(args)`, which runs one Buck2 command in the tree."""

    @contextlib.contextmanager
    def session(self, isolation=()):
        """One Buck2 daemon's life, holding the lock, if any, from its first command to its kill."""
        with contextlib.ExitStack() as stack:
            if self.lock:
                fd = stack.enter_context(open(self.lock, "a"))
                fcntl.flock(fd, fcntl.LOCK_EX)
            try:
                yield
            finally:
                self.buck2([*isolation, "kill"])


class Project(Sessions):
    def __init__(self, work, run, lock):
        self.work = Path(work)
        self.tree = self.work / "tree"
        self.home = self.work / "home"
        self.tmp = self.work / "tmp"
        self.logs = self.work / "logs"
        self.lock = lock
        for d in (self.tree, self.home, self.tmp, self.logs):
            d.mkdir(parents=True, exist_ok=True)
        for rel in TREE_FILES:
            (self.tree / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, self.tree / rel)
        local = self.tree / LOCAL_CONFIG
        text, n = re.subn(r"(?m)^(\s*instance_name\s*=\s*).*$", lambda m: m.group(1) + "rocq/test/run/" + run,
                          local.read_text())
        if n != 1:
            raise SystemExit("make_rule_records.py: %s holds no one instance_name" % LOCAL_CONFIG)
        local.write_text(text)
        (self.tree / ".buckroot").write_text("")
        shutil.copytree(ROOT / "tools" / "oft", self.tree / "tools" / "oft", dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns("tests", "__pycache__", "ci"))
        self.plant(FILES)
        self.plant({
            "BUCK": BUILD.format(checker=CHECKER, unit=UNIT, planted=PLANTED, two=TWO, archive=ARCHIVE[0],
                                 sha256=ARCHIVE[1], size=ARCHIVE[2], elf=ELF, segments=SEGMENTS),
            "controls/BUCK": "",
            "buck2/rules/rocq/tests/BUCK": STANDIN_BUILD,
            "buck2/toolchains/rocq/flags.bzl": STUB_FLAGS,
            "controls/defs.bzl": DEFS,
        })
        self.git("init", "-q")
        self.commit("the base")

    def plant(self, files):
        for rel, text in files.items():
            (self.tree / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.tree / rel).write_text(text)

    def git(self, *args):
        return subprocess.run(["git", "-C", str(self.tree), "-c", "user.name=records", "-c",
                               "user.email=records@invalid", *args], check=True, capture_output=True,
                              text=True).stdout.strip()

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)

    def env(self):
        return {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "HOME": str(self.home), "TMPDIR": str(self.tmp),
                "LANG": "C.UTF-8", "BUCK2_CACHE": os.environ.get("BUCK2_CACHE", str(self.home / "buck2-cache")),
                "BUILD_SERVICE_ENDPOINT": os.environ["BUILD_SERVICE_ENDPOINT"]}

    def buck2(self, args, **kwargs):
        return subprocess.run([str(WRAPPER), *args], cwd=self.tree, env=self.env(), stdin=subprocess.DEVNULL,
                              timeout=STEP_SECONDS, check=False, **kwargs)

    def build(self, name, targets, flags=()):
        """One build in a daemon of its own; keeps its logs in logs/<name>/."""
        out = self.logs / name
        shutil.rmtree(out, ignore_errors=True)
        out.mkdir(parents=True)
        log, report = out / "event.json-lines", out / "report.json"
        isolation = ["--isolation-dir", ISOLATION_DIR] if "--no-remote-cache" in flags else []
        with self.session(isolation):
            run = self.buck2([*isolation, "build", "--remote-only", *flags, "--event-log", str(log), "--build-report",
                              str(report), *targets])
        print("make_rule_records.py: %s: buck2 build exited %d" % (name, run.returncode), file=sys.stderr)
        r = self.buck2(["log", "graph", str(log)], capture_output=True, text=True)
        (out / "graph.jsonl").write_text(r.stdout)
        buck_out = self.tree / "buck-out" / (ISOLATION_DIR if isolation else "v2")
        self.keep_flags(out, buck_out)
        return run.returncode

    def keep_flags(self, out, buck_out):
        """Each compile's flags output that the build materialised, by its path below buck-out/<isolation dir>/."""
        flags = {os.path.relpath(f, buck_out): json.loads(f.read_text()) for top in ("art", "gen")
                 for f in sorted((buck_out / top).rglob("*.flags")) if f.is_file() and not f.is_symlink()}
        (out / "flags-by-path.json").write_text(json.dumps(flags, indent=1, sort_keys=True) + "\n")


def make(args):
    if not os.environ.get("BUILD_SERVICE_ENDPOINT"):
        raise SystemExit("make_rule_records.py: BUILD_SERVICE_ENDPOINT is unset: start the token route first")
    p = Project(args.work, args.run, args.lock)
    failed = []
    for name, flags in (("cold", ()), ("iso", ("--no-remote-cache",))):
        if p.build(name, SMALL_TARGETS, flags):
            failed.append(name)
    if failed:
        raise SystemExit("make_rule_records.py: the builds %s failed; their logs are in %s"
                         % (", ".join(failed), p.logs))
    return 0


def stand_ins(work):
    """(text, stand-in) pairs, the longest text first."""
    pairs = [(str(Path(work).resolve()), STAND_IN_WORK), (str(work), STAND_IN_WORK),
             (os.environ.get("BUCK2_CACHE", ""), STAND_IN_WORK + "/buck2-cache"),
             (socket.gethostname(), STAND_IN_HOST),
             (os.path.expanduser("~"), STAND_IN_WORK + "/user-home")]
    return sorted(((t, s) for t, s in pairs if t), key=lambda pair: -len(pair[0]))


def left_over(text):
    """The first host path (LEFT_OVER), or BYTE_RUN of numbers below 256, that text holds, or None."""
    found = LEFT_OVER.search(text)
    if found:
        return found.group(0)
    return next((m.group(1) for m in BYTE_RUN.finditer(text) if all(int(n) < 256 for n in m.group(2, 3, 4))), None)


def cleaner(work, maker):
    """The clean of each record that maker writes from the builds of the work folder: its text with the stand-ins of
    stand_ins(work); a stop that names maker and the record where left_over finds anything in it."""
    pairs = stand_ins(work)

    def clean(name, text):
        for old, new in pairs:
            text = text.replace(old, new)
        found = left_over(text)
        if found:
            raise SystemExit("%s: %s: %r is left after the stand-ins" % (maker, name, found))
        return text
    return clean


def shifted(value):
    """value, an id of a log graph, a list of ids or null, with ID_SHIFT added to each id."""
    if isinstance(value, list):
        return [shifted(v) for v in value]
    return None if value is None else value + ID_SHIFT


def cut_graph(text):
    """The records of GRAPH_FIELDS' kinds, each with those fields alone and each id raised by ID_SHIFT."""
    out = []
    for line in text.splitlines():
        record = json.loads(line)
        fields = GRAPH_FIELDS.get(record["kind"])
        if fields is not None:
            record = {"kind": record["kind"], **{f: shifted(record[f]) if f in GRAPH_IDS else record[f]
                                                 for f in fields if f in record}}
            if record.get("key"):
                record["key"] = {"owner": record["key"]["owner"]}
            out.append(json.dumps(record, sort_keys=True) + "\n")
    return "".join(out)


def cut_events(lines):
    """The header and the events of KEPT, each DiceStateSnapshot among them only once, less the graph producers of each
    action's end: the ids of its producers in the log graph, which the CI record does not read and whose lists can hold
    a BYTE_RUN."""
    out, spans, seen_snapshot = [lines[0]], set(), False
    for line in lines[1:]:
        try:
            value = json.loads(line)
        except ValueError:
            continue
        event = value.get("Event")
        if not event:
            continue
        (where, body), = event["data"].items()
        what = next(iter(body.get("data") or {"": None}))
        if where == "SpanEnd":
            if event.get("span_id") in spans:
                if what == "ActionExecution" and body["data"][what].pop("graph_producers", None) is not None:
                    # Buck2 writes each event as compact JSON, so the line is written again the same but for the field.
                    line = json.dumps(value, separators=(",", ":"), ensure_ascii=False)
                out.append(line)
            continue
        if "%s.%s" % (where, what) not in KEPT:
            continue
        if what == "DiceStateSnapshot":
            if seen_snapshot:
                continue
            seen_snapshot = True
        if where == "SpanStart":
            spans.add(event.get("span_id"))
        out.append(line)
    return out


def publish(args):
    """Writes records/ again, whole, from the builds of each work folder."""
    if RECORDS.exists():
        shutil.rmtree(RECORDS)
    RECORDS.mkdir()
    for work in map(Path, args.work):
        clean = cleaner(work, "make_rule_records.py")
        for build in sorted(p for p in (work / "logs").iterdir() if p.is_dir()):
            name = build.name
            (RECORDS / (name + ".graph.jsonl")).write_text(
                clean(name, cut_graph((build / "graph.jsonl").read_text())))
            if name == "cold":
                (RECORDS / (name + ".flags.json")).write_text(clean(name, (build / "flags-by-path.json").read_text()))
                lines = (build / "event.json-lines").read_text().splitlines()
                (RECORDS / (name + ".json-lines")).write_text(clean(name, "\n".join(cut_events(lines)) + "\n"))
    return 0


def main(argv=None):
    p = argparse.ArgumentParser(prog="make_rule_records.py")
    sub = p.add_subparsers(dest="command", required=True)
    m = sub.add_parser("make")
    m.add_argument("--work", required=True)
    m.add_argument("--run", required=True)
    m.add_argument("--lock")
    sub.add_parser("publish").add_argument("--work", required=True, action="append")
    args = p.parse_args(argv)
    return make(args) if args.command == "make" else publish(args)


if __name__ == "__main__":
    sys.exit(main())
