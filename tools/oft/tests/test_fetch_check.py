"""oft fetch, verify-sha and check, against stand-in archives and tools."""
import contextlib
import functools
import hashlib
import io
import json
import os
import re
import resource
import shlex
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import types
import unittest
from unittest import mock

from oft import (check, dependencies, facts, fetch, generate, layout, names, plan, port, proofrule, rules, schema,
                 symbols, unitmodel, unitpaths, yamlio)
from oft.tests import test_binary_code
from oft.tests.helpers import (A_CHECKER, A_COMMIT, B_CHECKER, B_COMMIT, DFLT, INTERNAL, NEXT_RECIPE, OWN, OWN_RECIPE,
                               OWN_YAML, PROGRAM, PROGRAM_HARNESS, PROGRAM_LEMMA, PROGRAM_MODEL, PROGRAM_MODEL_FILES,
                               PROGRAM_PROJECT, PROGRAM_SHAPE, PROGRAM_UNIT, PROGRAM_UNTIL_STOPPED, PUBLIC, PUB_YAML,
                               REPO, SIB, SIB_YAML, Tree, TreeCopy, add_findings, edit, fork_build, gh_text, gh_value,
                               git_commit, git_repo, later_release, name_harness_model, older_shape, own_recipe,
                               program_binary, program_lib, program_tree, pub_fixture, recipe_built_zlib,
                               recipe_only_rebuild, rename_namespace, tree, unread_reads, with_record, with_scripts)

HAVE_ZSTD = shutil.which("zstd") is not None
PR_YML = os.path.join(REPO, ".github", "workflows", "pr.yml")
HAVE_PR_YML = os.path.exists(PR_YML)     # the runner image, which runs these tests, holds only tools/oft
IMAGES_YML = os.path.join(REPO, ".github", "workflows", "images.yml")


def make_release(t, assets, members=None, tamper=None, padding=0):
    """Give zlib's published builds stand-in bytes, pack them as the release
    asset in `assets`, and record both levels of SHA-256 in the facts.
    `padding` zero bytes follow the tar's end-of-archive blocks, as a tar
    written with a large blocking factor has."""
    proj = facts.load(t.root).projects["zlib"]
    files = {}
    for h in proj.harnesses.values():
        y = t.yaml(os.path.join(h.dir, "harness.yaml"))
        for b, rec in h.builds():
            data = b"\x7fELF stand-in for " + rec["file"].encode()
            files["%s/%s" % (h.name, rec["file"])] = data
            y["builds"][b]["bytes"] = len(data)
            y["builds"][b]["sha256"] = hashlib.sha256(data).hexdigest()
            fact = layout.symbol_fact(proj.name, h.name, b)
            if os.path.exists(t.path(fact)):
                # a symbol fact is of the binary harness.yaml pins (lint, schema): the stand-in one follows the pin
                t.write(fact, symbols.HEADER % y["builds"][b]["sha256"] + "\n" + t.read(fact).partition("\n")[2])
        t.put_yaml(os.path.join(h.dir, "harness.yaml"), y)
    if tamper:
        files = tamper(files)
    pack_release(t, "projects/zlib/project.yaml", members or files, os.path.join(assets, "zlib-bin.tar"), padding)
    return files


def pack_release(t, project_yaml, members, tar, padding=0):
    """Pack members ({name: bytes}) as the tar at the path tar, padding zero bytes after its end-of-archive blocks,
    compress it with zstd to tar + .zst, the release asset, and pin that archive's bytes and SHA-256 in the
    project.yaml at project_yaml; then render."""
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w") as tf:
        for name, data in members.items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))
    with open(tar, "wb") as f:
        f.write(raw.getvalue() + b"\0" * padding)
    subprocess.run(["zstd", "-q", "-f", "--rm", tar], check=True)
    p = t.yaml(project_yaml)
    p["assets"]["bin"].update(bytes=os.path.getsize(tar + ".zst"), sha256=facts.sha256_file(tar + ".zst"))
    t.put_yaml(project_yaml, p)
    assert t.generate() == 0, t.last_output


def program_release(t, assets):
    """Pack the toy's binary as its project's release asset in assets, and pin the archive in its project.yaml, as
    make_release does for zlib's: check-units.sh then fetches the toy's binaries from it."""
    os.makedirs(assets, exist_ok=True)
    tar = os.path.join(assets, t.yaml(PROGRAM_PROJECT)["assets"]["bin"]["file"][:-len(".zst")])
    pack_release(t, PROGRAM_PROJECT, {"prog/" + rec["file"]: program_binary("toy.stripped")
                                      for rec in t.yaml(PROGRAM_HARNESS)["builds"].values()}, tar)


JSON_PLAIN = "projects/json/bin/fuzzer-parse_bjdata/fuzzer-parse_bjdata.plain"


def json_binary(t, content="stand-in", pin=True):
    """Put `content` where json/fuzzer-parse_bjdata's plain build goes, the build its counterexample runs on, and
    with `pin` make harness.yaml pin exactly those bytes, as a fetched tree has them.  Without `pin` the file is
    another archive's: there, and not the program this tree pins."""
    t.write(JSON_PLAIN, content)
    if pin:
        y = t.yaml("projects/json/fuzzer-parse_bjdata/harness.yaml")
        y["builds"]["plain"]["bytes"] = len(content.encode())
        y["builds"]["plain"]["sha256"] = hashlib.sha256(content.encode()).hexdigest()
        t.put_yaml("projects/json/fuzzer-parse_bjdata/harness.yaml", y)
    return JSON_PLAIN


# A project's own model and checker (OSSV-769, tools/oft/unitmodel.py): release.yaml's semantics at the commit curl's
# port names, and a checker of the form images.yml pushes, the shared fixture's model A (helpers), by the names this
# file's cases and the files that import it use
OWN_COMMIT, OWN_CHECKER = A_COMMIT, A_CHECKER


def name_own_model(t, project, blocks=("semantics", "images"), **semantics):
    """Make project in t a `release: private` project that names its own model, as OSSV-292's spec v33 (part 7) says
    one does: its project.yaml's semantics is release.yaml's at OWN_COMMIT with semantics' fields over it, and its
    images.checker is OWN_CHECKER.  Only the blocks named are written and the other is removed, so that one block
    alone can be written too."""
    rel = "projects/%s/project.yaml" % project
    y = t.yaml(rel)
    y["release"] = "private"
    given = {"semantics": {**t.yaml("release.yaml")["semantics"], "commit": OWN_COMMIT, **semantics},
             "images": {"checker": OWN_CHECKER}}
    for block, value in given.items():
        y.pop(block, None)
        if block in blocks:
            y[block] = value
    t.put_yaml(rel, y)


def place_binaries(t, project, harness):
    """Put stand-in bytes where each published build of project/harness goes and pin them in its harness.yaml, as a
    fetched tree has them, with no release asset (make_release packs zlib's); rendered again."""
    rel = "projects/%s/%s/harness.yaml" % (project, harness)
    y = t.yaml(rel)
    for b, rec in y["builds"].items():
        data = b"\x7fELF stand-in for " + rec["file"].encode()
        t.write("projects/%s/bin/%s/%s" % (project, harness, rec["file"]), data.decode())
        rec.update(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
        fact = layout.symbol_fact(project, harness, b)
        if os.path.exists(t.path(fact)):
            t.write(fact, symbols.HEADER % rec["sha256"] + "\n" + t.read(fact).partition("\n")[2])
    t.put_yaml(rel, y)
    assert t.generate() == 0, t.last_output


def regular(name):
    return tarfile.TarInfo(name)


def directory(name):
    info = tarfile.TarInfo(name)
    info.type = tarfile.DIRTYPE
    return info


def release_with(t, assets, extra, before=()):
    """make_release's archive with `extra`, a list of (TarInfo, its bytes or None for a member that has none),
    written after the pinned binaries, and `before`, a list of the same written ahead of them; pinned in
    project.yaml.  For the members a dict of name to bytes cannot express: a directory, a symbolic link, a member
    that must come first, a pax record."""
    files = make_release(t, assets)
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w") as tf:
        pinned = [(tarfile.TarInfo(name), data) for name, data in files.items()]
        for info, data in [*before, *pinned, *extra]:
            if data is not None:
                info.size = len(data)
            tf.addfile(info, io.BytesIO(data) if data is not None else None)
    tar = os.path.join(assets, "zlib-bin.tar")
    with open(tar, "wb") as f:
        f.write(raw.getvalue())
    subprocess.run(["zstd", "-q", "-f", "--rm", tar], check=True)
    arc = tar + ".zst"
    p = t.yaml("projects/zlib/project.yaml")
    p["assets"]["bin"]["bytes"] = os.path.getsize(arc)
    p["assets"]["bin"]["sha256"] = facts.sha256_file(arc)
    t.put_yaml("projects/zlib/project.yaml", p)
    assert t.generate() == 0, t.last_output
    return files


def run(fn, *a, **kw):
    buf = io.StringIO()
    rc = fn(*a, out=buf, **kw)
    return rc, buf.getvalue()


def live_code_unit(t, assets, words=None, fact=None, binary=None):
    """zlib/checksum_fuzzer as Check.ready makes it (the release, its fetch, the allowlist), with its first check
    stops_with: trap and live: code, and its plain and asan builds replaced by riscv64 binaries written here
    (test_binary_code.elf) of the words of .text (by default test_binary_code.TRAP, a branch to unimp), or of the
    bytes binary, pinned in harness.yaml, each with the line fact whose one sequence gives the branch the first line
    of the check's where (fact, when given, maps a build to the text its line fact holds in place of that).  Each
    symbol fact of the two builds names the new pin, and the pages are rendered again, so the tree also lints with
    no stale file.  The helper of the tool-check tests here and in test_keys.py, so it asserts with assert and takes
    no TestCase."""
    make_release(t, assets)
    rc, out = run(fetch.fetch, t.root, ["zlib"], source=assets)
    assert rc == 0, out
    t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
    yml = "projects/zlib/checksum_fuzzer/harness.yaml"
    y = t.yaml(yml)
    c = y["checks"][0]
    c.update(stops_with="trap", live="code")
    where, _, rng = c["where"].rpartition(":")
    line = int(rng.partition("-")[0])
    bincode = test_binary_code
    blob = binary or bincode.elf(bincode.TRAP if words is None else words, [(bincode.TEXT, 16)])
    sha = hashlib.sha256(blob).hexdigest()
    for b in facts.WITHOUT_UBSAN:
        rec = y["builds"][b]
        rec.update(bytes=len(blob), sha256=sha)
        with open(t.path("projects/zlib/bin/checksum_fuzzer", rec["file"]), "wb") as f:
            f.write(blob)
        text = bincode.line_fact(sha, [[((bincode.TEXT, line),), bincode.TEXT + 16]],
                                 asan=bincode.TEXT + 8 if b == "asan" else None, where=where)
        t.write(layout.line_fact("zlib", "checksum_fuzzer", b), (fact or {}).get(b, text))
        symbol_fact = layout.symbol_fact("zlib", "checksum_fuzzer", b)
        if os.path.exists(t.path(symbol_fact)):
            t.write(symbol_fact, symbols.HEADER % sha + "\n" + t.read(symbol_fact).partition("\n")[2])
    t.put_yaml(yml, y)
    assert t.generate() == 0, t.last_output
    return c


def withdraw_every_statement(t, harness):
    """Withdraw every statement of zlib's harness, as the schema allows of a harness with published builds, and render
    again: its Statements.v then defines none, and it has no Characterise.v."""
    rel = "projects/zlib/%s/harness.yaml" % harness
    y = t.yaml(rel)
    for st in y["statements"].values():
        for k in ("basis", "reason", "witness", "withheld", "gap"):
            st.pop(k, None)
        st.update(status="withdrawn", reason="a test")
    t.put_yaml(rel, y)
    characterise = t.path("projects/zlib/%s/Characterise.v" % harness)
    if os.path.exists(characterise):
        os.remove(characterise)
    assert t.generate() == 0, t.last_output


def same_run(out):
    """out with each path under the check's work directory, which every run makes anew, as WORK."""
    return re.sub(r"/\S*?oft-check-[^\s)]*", "WORK", out)


# What a view of the unit p/h holds besides the root's build files: its project's project.yaml and the unit's own
# paths, as tools/oft/keys.py keys them, in either layout (projects/{p}/{h} holds the per-project ones), with the
# binaries fetched into them (layout.unpatched_bin_dir for the findings').
VIEW_PATHS = ("projects/{p}/project.yaml", "projects/{p}/{h}", "projects/{p}/bin/{h}",
              "projects/{p}/unpatched-bin/{h}", "projects/{p}/unpatched.yaml", "proofs/{p}/{h}",
              "counterexamples/{p}/{h}", "findings/{p}/unpatched.yaml", "findings/{p}/{h}")
# The root entries a view leaves out: those that hold the files of every unit, and release.yaml.
NOT_IN_VIEW = {"projects", "proofs", "counterexamples", "findings", "notes", "patches", "index", "analyses",
               "release.yaml"}


def unit_view(t, unit, dest):
    """dest, made to hold only what a view of unit holds: the root's build files (dune-project, theories/,
    toolchain/), and VIEW_PATHS of the unit.  No release.yaml and no file of another unit."""
    p, h = unit.split("/")
    copies = [name for name in os.listdir(t.root) if name not in NOT_IN_VIEW]
    copies += [rel.format(p=p, h=h) for rel in VIEW_PATHS if os.path.exists(t.path(rel.format(p=p, h=h)))]
    for rel in copies:
        os.makedirs(os.path.dirname(os.path.join(dest, rel)), exist_ok=True)
        (shutil.copytree if os.path.isdir(t.path(rel)) else shutil.copy2)(t.path(rel), os.path.join(dest, rel))
    return dest


# Stands in for docker in check-units.sh.  It logs each call to $CHECK_UNITS_LOG.  `run` lays out each -v mount of
# the call in a directory of its own, as a copy of the mount's source at the mount's path, the shallower mounts
# first, and takes the write permission off each copy of a `:ro` mount once every mount is laid out (the containers
# run as a user, -u, so a write there fails as it does on a read-only mount).  It runs the container's command,
# `python3 -m oft.*` (what follows the image, which is the first argument that is not an option), on the host with
# /work and /facts as those copies, the trusted tools at $TOOLS, and each --ulimit stack=SOFT:HARD (bytes) set, and
# copies a writable /facts back to its source.  So a check sees what its mounts give it, and nothing else of the tree.
# With FAKE_DOCKER_KEEP set to a folder, it copies the /work of each run of a unit's part (`--facts-from /facts UNIT
# --parts PARTS`) there first, as <UNIT with / as __>.<PARTS>, so that a test reads the bytes the view gave the check.
FAKE_DOCKER = r'''import os, resource, shutil, stat, subprocess, sys, tempfile
with open(os.environ["CHECK_UNITS_LOG"], "a") as f:
    f.write("docker " + " ".join(sys.argv[1:]) + "\n")
args = sys.argv[1:]
if args[0] == "pull":
    sys.exit(0)
assert args[0] == "run", args
mounts, stack, i = [], None, 1
while args[i].startswith("-"):
    if args[i] == "-v":
        src, dst, *mode = args[i + 1].split(":")
        mounts.append((src, dst, mode == ["ro"]))
    if args[i] == "--ulimit" and args[i + 1].startswith("stack="):
        stack = tuple(int(x) for x in args[i + 1][len("stack="):].split(":"))
    i += 2 if args[i] in ("-v", "-u", "-e", "-w", "--network", "--cpuset-cpus", "--ulimit") else 1
i += 1  # the image
if args[i + 1:i + 2] == ["-c"]:
    # check-units.sh's probe of an image's own CPython: FAKE_IMAGE_PYTHON gives, per image, the version it answers
    # ("<image>=<major.minor> ..."); any other image answers with this python's
    said = dict(w.split("=", 1) for w in os.environ.get("FAKE_IMAGE_PYTHON", "").split())
    if args[i - 1] in said:
        print(said[args[i - 1]])
        sys.exit(0)
    sys.exit(subprocess.run([sys.executable, "-c", args[i + 2]]).returncode)
root = tempfile.mkdtemp(prefix="container-")
for src, dst, _ro in sorted(mounts, key=lambda m: m[1].count("/")):
    if dst in ("/tools", "/pydeps"):
        continue
    at = root + dst
    if os.path.isdir(at):
        shutil.rmtree(at)  # an empty mount point in the view
    if os.path.isdir(src):
        shutil.copytree(src, at, symlinks=True)
    else:
        os.makedirs(os.path.dirname(at), exist_ok=True)
        shutil.copy2(src, at)

keep = os.environ.get("FAKE_DOCKER_KEEP")
if keep and "--facts-from" in args:
    unit = args[args.index("--facts-from") + 2]
    shutil.copytree(root + "/work", os.path.join(keep, "%s.%s" % (unit.replace("/", "__"),
                                                                  args[args.index("--parts") + 1])), symlinks=True)

def chmod_tree(top, writable):
    paths = [top] if not os.path.isdir(top) else [top] + [os.path.join(dp, n) for dp, dn, fn in os.walk(top)
                                                           for n in dn + fn]
    for p in paths:
        if not os.path.islink(p):
            m = os.stat(p).st_mode
            os.chmod(p, (m | stat.S_IWUSR) if writable else (m & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH)))

for src, dst, ro in mounts:
    if ro and dst not in ("/tools", "/pydeps"):
        chmod_tree(root + dst, writable=False)
cmd = [root + a if a in ("/work", "/facts") else a for a in args[i:]]
os.makedirs(root + "/work", exist_ok=True)

def set_stack():
    # as docker would, unless the host's hard limit is lower: a test cannot raise it, and the check then refuses it
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    if hard == resource.RLIM_INFINITY or hard >= stack[1]:
        resource.setrlimit(resource.RLIMIT_STACK, stack)

rc = subprocess.run(cmd, cwd=root + "/work", env=dict(os.environ, PYTHONPATH=os.environ["TOOLS"]),
                    preexec_fn=set_stack if stack else None).returncode
for src, dst, ro in mounts:
    if dst == "/facts" and not ro:
        shutil.copytree(root + dst, src, dirs_exist_ok=True)
chmod_tree(root, writable=True)
shutil.rmtree(root)
sys.exit(rc)
'''


def fake_docker(tl, d):
    """Put FAKE_DOCKER on tl's PATH as docker, its script in d."""
    script = os.path.join(d, "fake-docker.py")
    with open(script, "w") as f:
        f.write(FAKE_DOCKER)
    tl.put("docker", 'exec "%s" "%s" "$@"\n' % (sys.executable, script))


def check_units(tl, d, root, **env):
    """Run check-units.sh over the tree at root with a docker that runs oft here (fake_docker), its log in d and its
    release assets in d/assets (where make_release or program_release put them), for the projects zlib unless env gives
    PROJECTS; env gives the rest of the job (UNITS, PROOF_UNITS, ...) and may change any of these: (the completed
    process, the docker calls)."""
    log = os.path.join(d, "check-units.log")
    open(log, "w").close()
    fake_docker(tl, d)
    tools = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    env = dict(os.environ, **dict(dict(
        WORK=root, TOOLS=os.path.dirname(tools), PROJECTS="zlib", CX_UNITS="", FINDINGS="",
        ASSETS=os.path.join(d, "assets"), PYDEPS=d, GITHUB_REPOSITORY="example/proofs", CHECK_UNITS_LOG=log,
        PYTHONDONTWRITEBYTECODE="1"), **env))
    r = subprocess.run(["bash", os.path.join(tools, "ci", "check-units.sh")], env=env, capture_output=True, text=True)
    with open(log) as f:
        return r, f.read()


def docker_mounts(calls, unit):
    """{mount point: its source} of the docker run of unit's build in calls, check_units' docker calls."""
    line = next(l for l in calls.splitlines() if " --facts-from /facts %s --parts " % unit in l)
    return dict(reversed(m.split(":", 1)) for m in re.findall(r"-v (\S+)", line))


# Stands in for `rocq compile .../Defined.v` (check.check_defined): each name in the tuple oft_listed must be the
# Definition of a statement in the harness's Statements.v (the source beside the -Q mapping of its _build directory,
# not the core's nor a dependency's: tools/oft/dependencies.py);
# one stated by Axiom or Parameter, or closed by Admitted, is an axiom Print Assumptions lists, as the kernel's does.
DEFINED_STUB = r'''import re, sys
args = sys.argv[1:]
src = None
for i, a in enumerate(args[:-2]):
    if a == "-Q" and args[i + 2] not in ("OssFuzzTheorems.Core", "OftDefined", "GatewayModel"):
        src = args[i + 1].replace("/_build/default/", "/")
listed = re.search(r"Definition oft_listed := \((.*)\)\.", open(args[-1]).read()).group(1)
try:
    stmts = open(src + "/Statements.v").read()
except OSError:
    sys.exit("Cannot find a physical path bound to logical path Statements.")
axioms = ["Corelib.Init.Something.prim : Prop"]
for name in (t.strip().lstrip("@") for t in listed.split(",")):
    s = name.rsplit(".", 1)[1]
    m = re.search(r"^(Definition|Axiom|Parameter) %s\b(.*?)(?=^Definition |\Z)" % re.escape(s), stmts, re.M | re.S)
    if not m:
        print("The reference %s was not found in the current environment." % name)
        sys.exit(1)
    if m.group(1) != "Definition" or "Admitted." in m.group(2):
        axioms.append("%s : Prop" % name)
# Defined.v prints its assumptions with Redirect "assumptions": into assumptions.out in the compile's working directory
with open("assumptions.out", "w") as f:
    f.write("Axioms:\n" + "\n".join(axioms) + "\n")
'''

# the outputs Rocq 9.2 wrote for the wrapper of fixtures/program/README.md, which LEMMA_STUB answers with
ASSUMPTIONS = os.path.join(PROGRAM, "assumptions")
# Stands in for `rocq compile .../Wrapper.v` of check.check_lemmas, as the kernel answers it: the module each wrapper
# requires is the library's file beside the -Q mapping of its _build directory (as DEFINED_STUB reads Statements.v),
# and each `Redirect "<out>" Print Assumptions <name>.` line, read in order, writes <out>.out in the compile's working
# directory with what Rocq 9.2 printed for a lemma of that kind (ASSUMPTIONS): a lemma closed by Qed or Defined that
# names proof_irrelevance prints axiom.out, any other closed.out; one closed by Admitted, or declared by Axiom or
# Parameter, prints admitted.out with its own name.  A name the file does not define fails as missing.err does, on its
# line; a lemma whose text holds `(* overflows the stack *)` fails on its line as Rocq's Stack_overflow does; a module
# the library does not have fails on the Require line.
LEMMA_STUB = r'''import os, re, sys
args = sys.argv[1:]
wrapper = args[-1]
text = open(wrapper).read().split("\n")
module = re.fullmatch(r"Require (\S+)\.", text[0]).group(1)
src = None
for i, a in enumerate(args[:-1]):
    if a == "-Q" and module.startswith(args[i + 2] + "."):
        src = os.path.join(args[i + 1].replace("/_build/default/", "/"),
                           *module[len(args[i + 2]) + 1:].split(".")) + ".v"
if src is None or not os.path.isfile(src):
    sys.stderr.write('File "%s", line 1, characters 8-%d:\nError: Unable to locate library\n%s (while searching for a '
                     '.vos file).\n\n' % (wrapper, 8 + len(module), module))
    sys.exit(1)
body = open(src).read()
def captured(name):
    return open(os.path.join(os.environ["ASSUMPTIONS"], name), newline="").read()
for n, line in enumerate(text, 1):
    m = re.fullmatch(r'Redirect "([^"]+)" Print Assumptions (\S+)\.', line)
    if not m:
        continue
    out, name = m.groups()
    open(out + ".out", "w").close()   # Redirect makes the file before the command runs (missing.out)
    lemma = name.rsplit(".", 1)[1]
    d = re.search(r"^(Lemma|Theorem|Definition|Axiom|Parameter) %s\b(.*?)(?=^(?:Lemma|Theorem|Definition|Axiom|Parameter"
                  r"|From) |\Z)" % re.escape(lemma), body, re.M | re.S)
    if d is None:
        sys.stderr.write(captured("missing.err").replace('"./Wrapper.v", line 6', '"%s", line %d' % (wrapper, n))
                         .replace("Lib.L.nothere", name))
        sys.exit(1)
    if "(* overflows the stack *)" in d.group(2):
        sys.stderr.write('File "%s", line %d, characters 0-%d:\nError: Stack overflow.\n\n' % (wrapper, n, len(line)))
        sys.exit(1)
    if d.group(1) in ("Axiom", "Parameter") or "Admitted." in d.group(2):
        said = captured("admitted.out").replace("Lib.L.admitted_one", name)
    elif "proof_irrelevance" in d.group(2):
        said = captured("axiom.out")
    else:
        said = captured("closed.out")
    with open(out + ".out", "w", newline="") as f:
        f.write(said)
'''


@unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
class Fetch(unittest.TestCase):
    def test_fetch_and_verify(self):
        with tree() as t, tempfile.TemporaryDirectory() as a:
            files = make_release(t, a)
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 0, out)
            self.assertIn("8 binaries, each SHA-256 checked", out)
            for name, data in files.items():
                with open(t.path("projects/zlib/bin", name), "rb") as f:
                    self.assertEqual(f.read(), data)
            self.assertEqual(run(fetch.verify_sha, t.root, ["zlib"])[0], 0)

    def test_an_archive_that_is_not_the_pinned_one(self):
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a)
            with open(os.path.join(a, "zlib-bin.tar.zst"), "ab") as f:
                f.write(b"x")
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 1)
            self.assertIn("project.yaml pins", out)

    def test_an_archive_with_padding_after_its_last_member(self):
        """tarfile stops at the end-of-archive blocks while zstd still has the
        padding after them to write; 4 MiB of it, more than a pipe holds, keeps
        zstd writing, so a fetch that closed the pipe early would kill it."""
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a, padding=4 << 20)
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 0, out)
            self.assertIn("8 binaries, each SHA-256 checked", out)

    def test_an_archive_cut_off_in_its_zstd_stream(self):
        """The pinned archive is cut off halfway: zstd fails on it, the project's fetch fails by name, nothing is
        unpacked or left staged, and the fetch goes on to the next project."""
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a)
            arc = os.path.join(a, "zlib-bin.tar.zst")
            os.truncate(arc, os.path.getsize(arc) // 2)
            p = t.yaml("projects/zlib/project.yaml")
            p["assets"]["bin"]["bytes"] = os.path.getsize(arc)
            p["assets"]["bin"]["sha256"] = facts.sha256_file(arc)
            t.put_yaml("projects/zlib/project.yaml", p)
            rc, out = run(fetch.fetch, t.root, ["zlib", "imagemagick"], source=a)
            self.assertEqual(rc, 1)
            self.assertRegex(out, r"(?m)^zlib: zstd failed on \S+\.tar\.zst$")
            self.assertIn("imagemagick: imagemagick has no binaries in this release", out)
            self.assertEqual(os.listdir(t.path("projects/zlib/bin")), [])

    def test_an_archive_whose_first_tar_header_tarfile_cannot_parse(self):
        """OSSV-918: the pinned archive's first member, which tarfile writes in PAX format, has the pax record
        GNU.sparse.size "zz", on which tarfile raises ValueError, not a TarError: the project's fetch fails by name as
        an archive that is no readable tar, and nothing is unpacked or left staged.  The member is the first, so its
        header is the first one tarfile reads, before _stage refuses any member it does not expect."""
        bad = tarfile.TarInfo("x.txt")
        bad.pax_headers = {"GNU.sparse.size": "zz"}
        with tree() as t, tempfile.TemporaryDirectory() as a:
            release_with(t, a, [], before=[(bad, b"x")])
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 1)
            self.assertRegex(out, r"(?m)^zlib: \S+\.tar\.zst: not a readable tar archive: invalid literal for int\(\) "
                                  r"with base 10: 'zz'$")
            self.assertEqual(os.listdir(t.path("projects/zlib/bin")), [])

    def test_a_member_that_is_not_a_harness_file(self):
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a, tamper=lambda f: dict(f, **{"../escape": b"x"}))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 1)
            self.assertIn("unexpected member", out)
            self.assertFalse(os.path.exists(t.path("projects/zlib/escape")))

    def test_a_harness_the_tree_has_no_home_for_is_skipped(self):
        """The release archive is built from the whole project, so it carries the binaries of harnesses this tree
        holds no build record of: minigzip_fuzzer, which projects/zlib/project.yaml lists and whose folder the tree
        does not hold.  Its members are skipped, never written, and the pinned ones land unchanged."""
        other = {"minigzip_fuzzer/minigzip_fuzzer.plain": b"\x7fELF another harness",
                 "minigzip_fuzzer/minigzip_fuzzer.asan": b"\x7fELF another harness, asan"}
        with tree() as t, tempfile.TemporaryDirectory() as a:
            files = make_release(t, a, tamper=lambda f: dict(f, **other))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 0, out)
            self.assertIn("8 binaries, each SHA-256 checked; 2 files of minigzip_fuzzer skipped, which this tree "
                          "has no home for", out)
            self.assertFalse(os.path.exists(t.path("projects/zlib/bin/minigzip_fuzzer")))
            for name, data in files.items():
                if name in other:
                    continue
                with open(t.path("projects/zlib/bin", name), "rb") as f:
                    self.assertEqual(f.read(), data)
            self.assertEqual(run(fetch.verify_sha, t.root, ["zlib"])[0], 0)

    def test_a_directory_member_of_a_skipped_harness_is_skipped_and_counts_nothing(self):
        with tree() as t, tempfile.TemporaryDirectory() as a:
            release_with(t, a, [(directory("minigzip_fuzzer/"), None),
                                (regular("minigzip_fuzzer/minigzip_fuzzer.plain"), b"\x7fELF another")])
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 0, out)
            self.assertIn("8 binaries, each SHA-256 checked; 1 file of minigzip_fuzzer skipped", out)
            self.assertFalse(os.path.exists(t.path("projects/zlib/bin/minigzip_fuzzer")))

    def test_a_harness_no_project_yaml_names_is_still_refused(self):
        """The guard stands for a member the facts know nothing about: only the project's own harnesses are skipped."""
        for bad in ("other_fuzzer/other_fuzzer.plain", "minigzip_fuzzer/deeper/x", "minigzip_fuzzer"):
            with self.subTest(bad), tree() as t, tempfile.TemporaryDirectory() as a:
                make_release(t, a, tamper=lambda f: dict(f, **{bad: b"x"}))
                rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
                self.assertEqual(rc, 1, out)
                self.assertIn("unexpected member", out)
                self.assertEqual(os.listdir(t.path("projects/zlib/bin")), [], "nothing is unpacked or left staged")

    def test_an_unpinned_file_of_a_pinned_harness_is_still_refused(self):
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a, tamper=lambda f: dict(f, **{"checksum_fuzzer/checksum_fuzzer.extra": b"x"}))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 1, out)
            self.assertIn("unexpected member", out)
            self.assertEqual(os.listdir(t.path("projects/zlib/bin")), [])

    def test_a_member_of_a_skipped_harness_that_is_no_file_is_refused(self):
        """A skipped harness's member is skipped by its name, not trusted by it: a symbolic link there is refused,
        as it is anywhere else in the archive."""
        link = tarfile.TarInfo("minigzip_fuzzer/minigzip_fuzzer.plain")
        link.type, link.linkname = tarfile.SYMTYPE, "../../../etc/passwd"
        with tree() as t, tempfile.TemporaryDirectory() as a:
            release_with(t, a, [(link, None)])
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 1, out)
            self.assertIn("unexpected member", out)
            self.assertEqual(os.listdir(t.path("projects/zlib/bin")), [])

    def test_a_harness_whose_every_build_is_withheld_is_not_skipped(self):
        """A withheld build ships no binary, so a member of a harness this tree records and withholds is one the
        archive should not carry at all: it stays out of the skipped names, and _stage refuses it.  Only
        minigzip_fuzzer, which the tree holds no harness.yaml of, is skipped."""
        with tree() as t:
            proj = facts.load(t.root).projects["zlib"]
            self.assertEqual(fetch._other_harnesses(proj, fetch._expected(proj)), {"minigzip_fuzzer"})
            for rec in proj.harnesses["api-driver"].data["builds"].values():
                rec["withheld"] = "not-yet-published"
            self.assertEqual(fetch._expected(proj).keys() & {"api-driver/api-driver.plain"}, set())
            self.assertEqual(fetch._other_harnesses(proj, fetch._expected(proj)), {"minigzip_fuzzer"})

    def test_the_licence_files_of_the_copyleft_components(self):
        lic = {"LICENSES/zlib/LICENSE": b"zlib licence\n", "LICENSES/glib/COPYING": b"LGPL text\n"}
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a, tamper=lambda f: dict(f, **lic))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 0, out)
            self.assertIn("8 binaries, each SHA-256 checked; 2 licence files", out)
            for name, data in lic.items():
                with open(t.path("projects/zlib/bin", name), "rb") as f:
                    self.assertEqual(f.read(), data)
            # a later archive without them leaves none behind
            make_release(t, a)
            self.assertEqual(run(fetch.fetch, t.root, ["zlib"], source=a)[0], 0)
            self.assertFalse(os.path.exists(t.path("projects/zlib/bin/LICENSES")))

    def test_a_licence_member_outside_licenses_component_file(self):
        for bad in ("LICENSES/COPYING", "LICENSES/zlib/doc/COPYING", "LICENSES/../escape", "LICENSES/.hidden/x",
                    "LICENSES/zlib/LICENSE\n"):
            with self.subTest(bad), tree() as t, tempfile.TemporaryDirectory() as a:
                make_release(t, a, tamper=lambda f: dict(f, **{bad: b"x"}))
                rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
                self.assertEqual(rc, 1, out)
                self.assertIn("unexpected member", out)
                self.assertEqual(os.listdir(t.path("projects/zlib/bin")), [], "nothing is unpacked or left staged")

    def test_licence_files_whose_names_join_alike(self):
        """Each member is staged under a name of its own, so two whose component and file names joined with __ are
        alike each land with their own bytes."""
        lic = {"LICENSES/a__b/c": b"first\n", "LICENSES/a/b__c": b"second\n"}
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a, tamper=lambda f: dict(f, **lic))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 0, out)
            self.assertIn("8 binaries, each SHA-256 checked; 2 licence files", out)
            for name, data in lic.items():
                with open(t.path("projects/zlib/bin", name), "rb") as f:
                    self.assertEqual(f.read(), data)
            self.assertFalse([n for n in os.listdir(t.path("projects/zlib/bin")) if n.startswith(".fetch-")])

    def test_a_member_whose_bytes_are_not_pinned(self):
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a, tamper=lambda f: dict(f, **{"checksum_fuzzer/checksum_fuzzer.asan": b"\x7fELF other"}))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=a)
            self.assertEqual(rc, 1)
            self.assertIn("does not match its harness.yaml SHA-256", out)

    def test_verify_sha_notices_a_changed_or_missing_file(self):
        with tree() as t, tempfile.TemporaryDirectory() as a:
            make_release(t, a)
            self.assertEqual(run(fetch.fetch, t.root, ["zlib"], source=a)[0], 0)
            with open(t.path("projects/zlib/bin/checksum_fuzzer/checksum_fuzzer.plain"), "ab") as f:
                f.write(b"!")
            rc, out = run(fetch.verify_sha, t.root, ["zlib"])
            self.assertEqual(rc, 1)
            self.assertIn("does not match", out)

    def test_a_project_without_binaries(self):
        with tree() as t:
            rc, out = run(fetch.fetch, t.root, ["imagemagick"])
            self.assertEqual(rc, 1)
            self.assertIn("no binaries in this release", out)


class Listing(unittest.TestCase):
    """`oft fetch --list`, whose rows for one tag are what release.yml compares a draft with: each tag lists exactly
    the files the facts attach to it, the recipe each binary archive pins among them."""

    def listed(self, t, release):
        rc, out = run(fetch.fetch, t.root, [], release=release, listing=True)
        return rc, sorted(line.split()[1] for line in out.splitlines() if line.startswith(release + " "))

    def test_one_release_lists_every_file(self):
        with tree() as t:
            rc, files = self.listed(t, "v2026.11.0")
            self.assertEqual(rc, 0)
            self.assertIn("zlib-bin.tar.zst", files)
            self.assertIn("zlib-src.tar.zst", files)
            self.assertIn("zlib-src.MANIFEST.tsv", files)
            self.assertIn("recipe.tar.zst", files)

    def test_a_source_release_lists_the_source_assets_and_the_recipe_and_the_release_the_binaries(self):
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            for name in ("zlib", "json"):
                p = t.yaml("projects/%s/project.yaml" % name)
                for k in ("src", "src_manifest"):
                    if k in p["assets"]:
                        p["assets"][k]["release"] = "v2026.11.0-src"
                p["assets"]["bin"]["recipe"]["release"] = "v2026.11.0-src"
                t.put_yaml("projects/%s/project.yaml" % name, p)
            r = t.yaml("release.yaml")
            r["recipes"][0]["release"] = "v2026.11.0-src"
            t.put_yaml("release.yaml", r)
            self.assertEqual(t.generate(), 0, t.last_output)
            rc, main = self.listed(t, "v2026.11.0")
            self.assertEqual(rc, 0)
            self.assertNotIn("zlib-src.tar.zst", main)
            self.assertNotIn("recipe.tar.zst", main)
            self.assertIn("zlib-bin.tar.zst", main)
            self.assertTrue(all(f.endswith("-bin.tar.zst") for f in main), main)
            rc, src = self.listed(t, "v2026.11.0-src")
            self.assertEqual(rc, 0)
            self.assertEqual(src, ["recipe.tar.zst", "zlib-src.MANIFEST.tsv", "zlib-src.tar.zst"])

    def test_each_release_lists_what_it_adds(self):
        """Without copying, a release holds only the files it adds: json's new archive, source assets and recipe; zlib's
        unchanged ones stay in the release that first held them."""
        with tree() as t:
            later_release(t)
            rc, new = self.listed(t, "v2026.12.0-src")
            self.assertEqual(rc, 0)
            self.assertEqual(new, ["json-src.MANIFEST.tsv", "json-src.tar.zst", NEXT_RECIPE["file"]])
            self.assertEqual(self.listed(t, "v2026.12.0"), (0, ["json-bin.tar.zst"]))
            rc, old = self.listed(t, "v2026.11.0")
            self.assertEqual(rc, 0)
            self.assertEqual(old, ["recipe.tar.zst", "zlib-bin.tar.zst", "zlib-src.MANIFEST.tsv", "zlib-src.tar.zst"])

    def test_a_recipe_only_rebuild_lists_the_recipe_in_a_release_without_source_assets(self):
        """A rebuild with a new recipe adds the archive and the recipe it pins, and nothing else: the project's source
        asset and MANIFEST stay listed where they were."""
        with tree() as t:
            recipe_only_rebuild(t, record=False)
            self.assertEqual(self.listed(t, "v2026.12.0-src"), (0, [NEXT_RECIPE["file"]]))
            self.assertEqual(self.listed(t, "v2026.12.0"), (0, ["zlib-bin.tar.zst"]))
            rc, old = self.listed(t, "v2026.11.0")
            self.assertEqual(rc, 0)
            self.assertEqual(old, ["json-bin.tar.zst", "recipe.tar.zst", "zlib-src.MANIFEST.tsv", "zlib-src.tar.zst"])

    def test_the_shape_before_recipes_lists_the_same_files(self):
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            newer = self.listed(t, "v2026.11.0")
            older_shape(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(self.listed(t, "v2026.11.0"), newer)
            self.assertIn("recipe.tar.zst", newer[1])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_recipe_that_fails_its_check_names_the_file_that_pins_it(self):
        """A project's archive names its own recipe, so a recipe that does not match points at that project.yaml; in
        the shape before recipes, release.yaml's one recipe stands in for it, and release.yaml is named."""
        for shape in ("newer", "older"):
            with self.subTest(shape=shape), tree() as t, tempfile.TemporaryDirectory() as a:
                recipe_built_zlib(t, regenerate=True)
                if shape == "older":
                    older_shape(t)
                make_release(t, a)
                # only the binary archive and its recipe are checked: the source assets are not attached here
                p = t.yaml("projects/zlib/project.yaml")
                for k in ("src", "src_manifest"):
                    p["assets"].pop(k, None)
                t.put_yaml("projects/zlib/project.yaml", p)
                with open(os.path.join(a, "recipe.tar.zst"), "wb") as f:
                    f.write(b"not the pinned recipe")
                rc, out = run(fetch.fetch, t.root, ["zlib"], source=a, only_check_assets=True)
                self.assertEqual(rc, 1, out)
                want = "projects/zlib/project.yaml pins" if shape == "newer" else "release.yaml pins"
                self.assertIn(want, out)

    def test_two_pins_of_one_recipe_file_that_differ_are_refused_naming_both(self):
        """Two private projects that pin recipes of their own under one file of one release, with different SHA-256s:
        oft lint refuses such facts, and a direct `oft fetch` of a tree that has not passed it refuses them too,
        names both files that pin them, and lists neither. Two that pin the same recipe list it once."""
        for other, refused in ((dict(OWN_RECIPE, sha256="7b" * 32), True), (OWN_RECIPE, False)):
            with self.subTest(refused=refused), tree() as t:
                own_recipe(t, "zlib", OWN_RECIPE)
                own_recipe(t, "json", other)
                rc, out = run(fetch.fetch, t.root, ["zlib", "json"], listing=True)
                own = "v2026.11.7-src %s " % OWN_RECIPE["file"]
                listed = [line for line in out.splitlines() if line.startswith(own)]
                if refused:
                    self.assertEqual(rc, 1, out)
                    self.assertIn("v2026.11.7-src: %s is pinned differently: projects/zlib/project.yaml pins 4000000 "
                                  "bytes, %s; projects/json/project.yaml pins 4000000 bytes, %s"
                                  % (OWN_RECIPE["file"], "7a" * 32, "7b" * 32), out)
                    self.assertEqual(listed, [])
                else:
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(listed, [own + "7a" * 32])

    def test_a_project_that_attaches_nothing_is_not_an_error(self):
        """An available project that withholds every build has no `assets`: listing every project skips it."""
        with tree() as t:
            shutil.rmtree(t.path("counterexamples/json"))
            p = t.yaml("projects/json/project.yaml")
            del p["assets"]
            p["withheld"] = {"unpublished": True}
            t.put_yaml("projects/json/project.yaml", p)
            y = t.yaml("projects/json/fuzzer-parse_bjdata/harness.yaml")
            n = 0
            for b in y["builds"].values():
                b["withheld"] = "not-yet-published"
                for k in ("bytes", "sha256", "segments"):
                    del b[k]
                n += 1
            for s in y["statements"].values():
                for k in ("basis", "reason"):
                    s.pop(k, None)
                s["status"], s["withheld"] = "withheld", "not-yet-published"
            t.put_yaml("projects/json/fuzzer-parse_bjdata/harness.yaml", y)
            r = t.yaml("release.yaml")
            r["counts"]["binaries"] -= n
            t.put_yaml("release.yaml", r)
            self.assertEqual(t.generate(), 1)         # the statement files it rendered before are now stale
            for line in t.last_output.splitlines():
                if line.endswith("no longer produce; remove it"):
                    os.unlink(t.path(line.split(":")[0]))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            rc, out = run(fetch.fetch, t.root, [], all_projects=True, listing=True)
            self.assertEqual(rc, 0, out)
            files = sorted(line.split()[1] for line in out.splitlines())
            self.assertIn("zlib-bin.tar.zst", files)
            self.assertNotIn("json-bin.tar.zst", files)

    def test_a_project_that_publishes_builds_and_attaches_nothing_is_an_error(self):
        """lint refuses an available project with published builds and no `assets`; listing every project says so
        too, rather than hashing fewer files without a word."""
        with tree() as t:
            p = t.yaml("projects/json/project.yaml")
            del p["assets"]
            t.put_yaml("projects/json/project.yaml", p)
            self.assertTrue(any("an available project with published binaries needs 'assets'" in f.msg
                                for f in t.lint()))
            rc, out = run(fetch.fetch, t.root, [], all_projects=True, listing=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("json: json has no binaries in this release", out)


ROCQCHK_OK = """Checking library: X
CONTEXT SUMMARY
===============

* Theory: Set is predicative

* Axioms:
    Corelib.Init.Something.prim
%s
* Constants/Inductives relying on type-in-type: <none>

* Constants/Inductives relying on unsafe (co)fixpoints: %s

* Inductives whose positivity is assumed: <none>

Modules were successfully checked
"""


class Tools:
    """Stand-ins for dune, rocq, rocqchk and qemu-riscv64 on PATH."""

    def __init__(self, d, extra_axiom="", unsafe="<none>", wrapper_fails=False, dune_fails_on=None, wrapper_says="",
                 dune_fail_output=None):
        self.bin = os.path.join(d, "stub-bin")
        self.log = os.path.join(d, "calls.log")
        os.makedirs(self.bin)
        # dune copies each source it builds into _build/default (the real one does too), so the library's .v files are
        # there for given_lib to compare, and makes each .vo it is asked for as a path in _build/default, as
        # check.build_proof_dirs names a proof directory's.  dune_fails_on: a build whose arguments hold it fails and
        # makes nothing.  dune_fail_output: a file a build that fails (dune_fails_on) prints first, as the real dune
        # prints the rules it ran and their errors.
        self.put("dune", 'echo "dune $*" >> "%s"\n%s'
                         'root=""; prev=""; for a in "$@"; do [ "$prev" = --root ] && root="$a"; prev="$a"; done\n'
                         'for a in "$@"; do case "$a" in proofs/*/lib/*.vo|projects/*/proofs/lib/*.vo)\n'
                         '  mkdir -p "$root/_build/default/$(dirname "$a")" && cp "$root/${a%%.vo}.v" "$root/_build/default/${a%%.vo}.v" ;;\n'
                         '_build/default/*.vo) mkdir -p "$root/$(dirname "$a")" && : > "$root/$a" ;;\n'
                         'esac; done\nexit 0\n'
                 % (self.log, ('case "$*" in *%s*) %sexit 1 ;; esac\n' % (
                     dune_fails_on, 'cat "%s"; ' % dune_fail_output if dune_fail_output else ""))
                     if dune_fails_on else ""))
        body = ROCQCHK_OK % (("    " + extra_axiom + "\n") if extra_axiom else "", unsafe)
        with open(os.path.join(d, "rocqchk.out"), "w") as f:
            f.write(body)
        self.put("rocqchk", 'echo "rocqchk $*" >> "%s"\ncat "%s"\n' % (self.log, os.path.join(d, "rocqchk.out")))
        # what the wrapper's Print Assumptions prints (Set Printing Fully Qualified; Rocq 9.2.0's pr_assumptionset)
        wrapper = "Axioms:\nCorelib.Init.Something.prim : Prop\n"
        if extra_axiom:
            wrapper += extra_axiom + ("" if " : " in extra_axiom else " : False") + "\n"
        if unsafe != "<none>":
            wrapper += "%s is assumed to be guarded.\n" % unsafe
        with open(os.path.join(d, "wrapper.out"), "w") as f:
            f.write(wrapper)
        # A compile of check's Defined.v is answered as the kernel would (DEFINED_STUB).
        defined = os.path.join(d, "defined_stub.py")
        with open(defined, "w") as f:
            f.write(DEFINED_STUB)
        self.put("rocq", 'echo "rocq $*" >> "%s"\nulimit -s >> "%s"\n'
                         'case "$*" in *Defined.v) exec python3 "%s" "$@" ;; esac\n'
                         'case "$*" in *Wrapper.v*) cat "%s" > assumptions.out; printf %%s "%s"; %s ;; esac\n'
                         'exit 0\n'
                 % (self.log, self.log, defined, os.path.join(d, "wrapper.out"), wrapper_says,
                    "exit 1" if wrapper_fails else "exit 0"))
        # aborts on the 13-byte counterexample input, exits 0 on the 8-byte control
        # and records the core file limit it was started with
        self.put("qemu-riscv64", 'ulimit -c >> "%s"\n'
                                 'if [ "$(wc -c < "$2")" -gt 8 ]; then kill -ABRT $$; fi\nexit 0\n'
                 % os.path.join(d, "qemu-core-limit.log"))

    def put(self, name, body):
        p = os.path.join(self.bin, name)
        with open(p, "w") as f:
            f.write("#!/bin/sh\n" + body)
        os.chmod(p, os.stat(p).st_mode | stat.S_IEXEC)

    def calls(self):
        """Every call of a stand-in so far, one per line ("" when none ran)."""
        if not os.path.exists(self.log):
            return ""
        with open(self.log) as f:
            return f.read()


def lemma_tools(d, **kw):
    """Tools in d, on PATH, with LEMMA_STUB answering the compile of each lemmas wrapper."""
    tl = Tools(d, **kw)
    os.environ["PATH"] = tl.bin + os.pathsep + os.environ["PATH"]
    stub = os.path.join(d, "lemma_stub.py")
    with open(stub, "w") as f:
        f.write(LEMMA_STUB)
    tl.put("rocq", 'echo "rocq $*" >> "%s"\n'
                   'case "$*" in *Defined.v) exec python3 "%s" "$@" ;; esac\n'
                   'case "$*" in *Wrapper.v) ASSUMPTIONS="%s" exec python3 "%s" "$@" ;; esac\n'
                   'exit 0\n' % (tl.log, os.path.join(d, "defined_stub.py"), ASSUMPTIONS, stub))
    return tl


# The proofs of zlib/checksum_fuzzer's statements plain_halts and plain_halts_may_fail that most of oft check's tests
# give the fixture (add_proof): each a theorem of True, which the stand-in tools compile and prove (Tools)
PLAIN_HALTS_PROOF = "Theorem plain_halts_holds : True. Proof. exact I. Qed.\n"
MAY_FAIL_PROOF = "Theorem plain_halts_may_fail_holds : True. Proof. exact I. Qed.\n"


def fetched(t, assets):
    """Fetch zlib into t from make_release's archive of it, written in assets, and allow the one axiom the stand-in
    rocq and rocqchk print (Tools): the tree the checks of zlib's units run on (CheckCase.ready)."""
    make_release(t, assets)
    rc, out = run(fetch.fetch, t.root, ["zlib"], source=assets)
    assert rc == 0, out
    t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")


def add_proof(t, body=PLAIN_HALTS_PROOF, s="plain_halts"):
    """Give zlib/checksum_fuzzer's statement s a proof whose Proof.v is body, and render t again."""
    st = next(x for x in facts.load(t.root).statements() if x.id == "zlib/checksum_fuzzer/" + s)
    t.put_yaml("proofs/zlib/checksum_fuzzer/%s/proof.yaml" % s, {
        "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint})
    t.write("proofs/zlib/checksum_fuzzer/%s/Proof.v" % s, body)
    assert t.generate() == 0, t.last_output


def add_refutation(t, s):
    """Give zlib/checksum_fuzzer's statement s a refutation, and render t again."""
    st = next(x for x in facts.load(t.root).statements() if x.id == "zlib/checksum_fuzzer/" + s)
    t.put_yaml("proofs/zlib/checksum_fuzzer/%s/proof.yaml" % s, {
        "schema": "oss-fuzz-theorems/proof/1", "refutes": st.id, "fingerprint": st.fingerprint})
    t.write("proofs/zlib/checksum_fuzzer/%s/Refutation.v" % s,
            "Theorem %s_refuted : True. Proof. exact I. Qed.\n" % s)
    assert t.generate() == 0, t.last_output


def two_proofs_and_a_library(t):
    """Give zlib/checksum_fuzzer a proof library of two files, and proofs of plain_halts and plain_halts_may_fail."""
    t.write("proofs/zlib/checksum_fuzzer/lib/Base.v", "Definition one := 1.\n")
    t.write("proofs/zlib/checksum_fuzzer/lib/Sub/Deep.v", "Definition two := 2.\n")
    add_proof(t)
    add_proof(t, MAY_FAIL_PROOF, s="plain_halts_may_fail")


def port_layout(t):
    """Move t to the per-project layout, as `oft port-layout` does, and render it again: its proofs folder gets its
    barrier dune."""
    assert port.port_worktree(t.root, out=io.StringIO()) == 0
    assert t.generate() == 0, t.last_output


def two_units(t, assets):
    """After the two proofs of zlib/checksum_fuzzer, a refutation of its ubsan_halts; and json/fuzzer-parse_bjdata with
    the binary its counterexample runs on (and not its other binaries, so its statements fail)."""
    add_refutation(t, "ubsan_halts")
    json_binary(t)


# The trees most of oft check's tests start from, by name: (the name of the tree it is made from, None for the fixture
# as tree() renders it, and what is done to a copy of that one, given the folder of zlib's release asset).  A class
# makes each tree once, when a test first asks for it, and gives each test that asks a copy of its own, its files as
# they are and not rendered again (CheckCase.prepared, helpers.TreeCopy), which no other test sees.  A render of the
# fixture takes 0.2 to 0.35 s in the pod, zlib's release packed and fetched 0.35 s more, and each proof these trees hold
# 0.3 s, where a copy of a tree made takes about 0.05 s; most of the tests of the CheckCase classes start from one of
# these trees.
PREPARED = {
    "rendered": (None, lambda t, assets: None),
    # zlib fetched, with the allowlist (CheckCase.ready)
    "ready": ("rendered", fetched),
    # and the proof of plain_halts (CheckCase._proof)
    "proof": ("ready", lambda t, assets: add_proof(t)),
    # and that of plain_halts_may_fail
    "two proofs": ("proof", lambda t, assets: add_proof(t, MAY_FAIL_PROOF, s="plain_halts_may_fail")),
    # and two units (two_units)
    "two units": ("two proofs", two_units),
    # zlib fetched, with its proof library and both proofs (CheckCase._two_proofs_and_a_library)
    "library": ("ready", lambda t, assets: two_proofs_and_a_library(t)),
    # and moved to the per-project layout (port_layout)
    "ported": ("library", lambda t, assets: port_layout(t)),
}


def probe_cc(bin_dir, cc):
    """bin_dir, made to hold a `cc` that answers check.measure_stack's compile of the stack probe (`cc -O0 -o EXE
    tools/oft/stackprobe.c`) with a copy of the probe the cc at `cc` compiled here once, and hands any other call to
    that cc.  Each check.run, and each python3 -m oft.check that check-units.sh starts, compiles the same source with
    the same flags before it runs the probe it built: 0.3 s of each in the pod, more than the rest of most checks of
    the stand-in tools.  The check then runs this copy, a file of the same bytes, as it would run its own build."""
    os.makedirs(bin_dir)
    probe = os.path.join(bin_dir, "stackprobe")
    subprocess.run([cc, "-O0", "-o", probe, check.STACK_PROBE], check=True, capture_output=True)
    path = os.path.join(bin_dir, "cc")
    with open(path, "w") as f:
        f.write('#!/bin/sh\nif [ "$#" -eq 4 ] && [ "$1" = -O0 ] && [ "$2" = -o ] && [ "$4" = %s ]; then\n'
                '  exec cp %s "$3"\nfi\nexec %s "$@"\n'
                % (shlex.quote(check.STACK_PROBE), shlex.quote(probe), shlex.quote(cc)))
    os.chmod(path, 0o755)
    return bin_dir


class CheckCase:
    """What the classes of oft check's tests share: a folder of each test's own (self.d), for the stand-in tools
    (tools), the release asset and what else the test writes; the trees of PREPARED, made once a class; and the steps
    and the checks its tests make."""

    ZLIB, JSON = "zlib/checksum_fuzzer", "json/fuzzer-parse_bjdata"
    LIB_MOD = "OssFuzzTheorems.Proofs.zlib.checksum_fuzzer.lib"
    NEW_LIB = "projects/zlib/checksum_fuzzer/proofs/lib"
    GUARD_REFUSALS = {
        # a .v below the directory's top, for which oft generate's dune file gives dune no rule
        "a .v below the top": ("Sub/Helper.v", "Definition h := 1.\n", "a proof directory's .v files are at its top"),
        # a dune file that is not oft generate's
        "a dune file of its own": ("dune", "(rocq.theory (name X) (flags -type-in-type))\n",
                                   "differs from its rendering (run ./oft generate)"),
    }
    # while the class runs: ({name: the Tree of PREPARED made for it}, the folder of zlib's release asset in them)
    _prepared = None

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        made = tempfile.TemporaryDirectory(prefix="oft-prepared-")
        cls.addClassCleanup(made.cleanup)
        assets = os.path.join(made.name, "assets")
        os.makedirs(assets)
        cls._prepared = ({}, assets)

        def close():
            for t in cls._prepared[0].values():
                t.close()
            cls._prepared = None
        cls.addClassCleanup(close)
        # PYTHONDONTWRITEBYTECODE=1 for every process the class's tests start, which this process's -B does not reach:
        # the python -m oft.check of each statement that check.run starts for --proof-jobs (check.proofs_apart) has
        # this environment, and without it writes tools/oft/__pycache__ into the checkout, which its lint refuses
        environ = mock.patch.dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        environ.start()
        cls.addClassCleanup(environ.stop)
        # the stack probe's cc (probe_cc) first on PATH for the class's tests and every process they start; where
        # there is no cc the check says it did not measure
        cc = shutil.which("cc")
        if cc:
            cls.addClassCleanup(os.environ.__setitem__, "PATH", os.environ["PATH"])
            os.environ["PATH"] = probe_cc(os.path.join(made.name, "cc-bin"), cc) + os.pathsep + os.environ["PATH"]

    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        self.old_path = os.environ["PATH"]

    def tearDown(self):
        os.environ["PATH"] = self.old_path
        self.d.cleanup()

    def tools(self, **kw):
        tl = Tools(self.d.name, **kw)
        os.environ["PATH"] = tl.bin + os.pathsep + self.old_path
        return tl

    @contextlib.contextmanager
    def four_cpus(self):
        """check._jobs answers 4: an affinity of four CPUs and no cgroup CPU quota (a runner's own quota, such as a
        pod's 2 CPUs, would otherwise lower it)."""
        with mock.patch.object(check.os, "sched_getaffinity", return_value={0, 1, 2, 3}), \
                mock.patch.object(check, "CGROUP_ROOT", os.path.join(self.d.name, "no-cgroup")):
            yield

    def ready(self, t):
        assets = os.path.join(self.d.name, "assets")
        os.makedirs(assets)
        fetched(t, assets)

    def _made(self, name):
        """The Tree of PREPARED named name, made for this class when a test first asks for it."""
        trees, assets = type(self)._prepared
        if name not in trees:
            source, step = PREPARED[name]
            t = Tree() if source is None else TreeCopy(self._made(source).root)
            try:
                step(t, assets)
            except BaseException:
                t.close()
                raise
            trees[name] = t
        return trees[name]

    @contextlib.contextmanager
    def prepared(self, name):
        """A copy of its own of the tree of PREPARED named name, as tree() gives one of the fixture; with zlib's
        release asset in self.d/assets, where ready puts it, when the tree is made from ready's."""
        source = self._made(name)
        made_from = name
        while made_from not in (None, "ready"):
            made_from = PREPARED[made_from][0]
        if made_from == "ready":
            shutil.copytree(type(self)._prepared[1], os.path.join(self.d.name, "assets"))
        with TreeCopy(source.root) as t:
            yield t

    def assert_void(self, rc, out, cause):
        self.assertEqual(rc, 7, out)
        lines = [line for line in out.splitlines() if line.startswith("VOID: ")]
        self.assertEqual(len(lines), 1, out)
        self.assertIn(cause, lines[0])
        self.assertIn("not its proofs", lines[0])
        self.assertNotRegex(out, r"(?m)^(?:proofs|projects)/\S+: (proves|refutes) ")
        self.assertNotRegex(out, r"(?m)^oft check: [1-9][0-9]* step\(s\) passed")

    def _assert_guard_fail(self, rc, out, tl, refused):
        """rc and out of a run whose every proof directory (refused) the guard refused: a FAIL of each, never VOID, with
        COMPILED 0, since nothing was compiled or given to dune."""
        self.assertEqual(rc, 1, "a proof directory the guard refuses is a FAILED proof: %s" % out)
        self.assertNotIn("VOID:", out)
        for d, why in refused:
            self.assertRegex(out, r"(?m)^FAIL %s: .*%s" % (re.escape(d), re.escape(why)))
        self.assertIn("\nCOMPILED 0 file(s) with dune -j -\n", out)
        self.assertIn("oft check: 0 step(s) passed, %d failed; " % len(refused), out)
        self.assertNotIn("dune build", tl.calls())

    def _check_units(self, t, tl, **env):
        """check_units over t, with this case's stand-ins and assets (ready() and prepared() put the release asset
        there)."""
        return check_units(tl, self.d.name, t.root, **env)

    def _another_commits_binary(self, t, build="plain"):
        """Put another build's bytes where one published ELF of zlib/checksum_fuzzer is, as a bins archive staged
        at another commit does: the file is in place, and it is not the one harness.yaml pins.  Returns its path."""
        h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
        rel, other = h.elf_path(build), h.elf_path("ubsan" if build != "ubsan" else "asan")
        with open(t.path(other), "rb") as f:
            bytes_of_another_build = f.read()
        os.chmod(t.path(rel), 0o644)
        with open(t.path(rel), "wb") as f:
            f.write(bytes_of_another_build)
        return rel

    def _proof(self, t, body=PLAIN_HALTS_PROOF, s="plain_halts"):
        add_proof(t, body, s)

    def _two_proofs_and_a_library(self, t):
        two_proofs_and_a_library(t)

    def _lib_dir(self, t, ported=False):
        """Where compile_lib's dune build leaves the library (with ported, in the per-project layout): root's _build
        copy of it, on every proof's -Q path."""
        return t.path("_build", "default", self.NEW_LIB if ported else "proofs/zlib/checksum_fuzzer/lib")

    # the shared proof library common/, whose theory the proof theories and the proof library of a fuzz
    # target that opts in (layout.COMMON_MARKER) depend on (generate.theory_deps), and which a check of such a fuzz
    # target holds as it holds a proof library (check._guard_common); the marker is held to a Require of it
    # (check._common_use)
    COMMON_MOD = "OssFuzzTheorems.Common"
    MARKER = "proofs/zlib/checksum_fuzzer/uses-common"
    USES = "proofs/zlib/checksum_fuzzer/lib/UsesCommon.v"

    def _opt_in(self, t, where=None, require=None):
        """zlib/checksum_fuzzer's proofs opt in to the shared proof library: a module of it, common/Tiny.v; a Rocq file
        of its proofs folder (where, by default USES) that requires it with require (by default `From <its theory>
        Require Import Tiny.`); and the marker; rendered again."""
        t.write("common/Tiny.v", "Definition tiny := 0.\n")
        t.write(where or self.USES, "%s\nDefinition uses := 0.\n"
                % (require or "From %s Require Import Tiny." % self.COMMON_MOD))
        t.write(self.MARKER, "")
        self.assertEqual(t.generate(), 0, t.last_output)

    def _refused_with(self, rel, text, ported=False, mode="w", common=False):
        """check's output for a harness library that also holds file rel (with ported, in the per-project layout),
        written with text (with mode "a", text added to the file there); nothing is built.  common: the harness's
        proofs opt in to the shared proof library first (_opt_in, whose paths are the old layout's, so not with
        ported)."""
        if common and ported:
            raise ValueError("_opt_in writes the old layout's paths")
        with self.prepared("ported" if ported else "library") as t:
            if common:
                self._opt_in(t)
            t.write(rel, text, mode)
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertNotIn("dune build", tl.calls())
            return out

    def _facts_dir(self):
        return os.path.join(self.d.name, "facts")

    def _python(self, *args):
        """python3 args from tools/, as CI runs the checker."""
        return subprocess.run([sys.executable] + list(args),
                              cwd=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                              env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"), capture_output=True, text=True)


class CheckStatements(CheckCase, unittest.TestCase):
    """oft check of a unit's statements, the counts of what it compiled and the runs it voids, and CI's check job
    (check-units.sh) on a plan's job.  oft check's 107 tests, which take 180 to 300 s in the pod together as its load
    varies, where a class has 60 s on CI's runner, are this class's and those of the five below it."""

    def test_missing_facts_are_void_and_stop_before_the_next_unit(self):
        with self.prepared("rendered") as t:
            t.write("toolchain/allowed-axioms.txt", "x\n")
            tl = self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB, self.JSON], facts_from=self._facts_dir())
            self.assert_void(rc, out, "no facts file at " + check.facts_file(self._facts_dir(), self.ZLIB))
            self.assertNotIn("FAIL ", out)
            self.assertNotIn(self.JSON, out)
            self.assertEqual(tl.calls(), "")

    def test_wrong_facts_format_is_void(self):
        """Version 1, and version 2, which holds release.yaml's names and not its model and checker (so a check could
        not say whether its unit is at another model), are refused by their version, naming the file."""
        for version in (1, 2):
            with self.subTest(version=version), self.prepared("rendered") as t:
                t.write("toolchain/allowed-axioms.txt", "x\n")
                d = self._facts_dir()
                shutil.rmtree(d, ignore_errors=True)
                self.assertEqual(run(check.run, t.root, [self.ZLIB], facts_to=d)[0], 0)
                path = check.facts_file(d, self.ZLIB)
                data = yamlio.load_file(path)
                self.assertEqual(data["version"], 3)
                data["version"] = version
                del data["release"]
                with open(path, "w") as f:
                    f.write(yamlio.dump(data))
                rc, out = run(check.run, t.root, [self.ZLIB, self.JSON], facts_from=d)
                self.assert_void(rc, out, "format version %d, not 3" % version)
                self.assertIn(path, out)
                self.assertNotIn("FAIL ", out)
                self.assertNotIn(self.JSON, out)

    def test_facts_that_hold_no_model_and_checker_of_the_release_are_void(self):
        """A version 3 file whose release is missing, not of release.yaml's form, or names no checker: the check of a
        unit at another model would not know it is one, so none is read."""
        with self.prepared("rendered") as t:
            t.write("toolchain/allowed-axioms.txt", "x\n")
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB], facts_to=d)[0], 0)
            path = check.facts_file(d, self.ZLIB)
            data = yamlio.load_file(path)
            release = data["release"]
            self.assertEqual(sorted(release), ["images", "semantics"])
            self.assertEqual(list(release["semantics"]), list(unitmodel.MODEL_FIELDS))
            self.assertEqual(release["images"], {"checker": t.yaml("release.yaml")["images"]["checker"]})
            for bad, why in (({"images": release["images"]}, "release: not release.yaml's model"),
                             ({"semantics": release["semantics"], "images": {}}, "release: not release.yaml's model"),
                             (dict(release, semantics=dict(release["semantics"], published=True)),
                              "release: not release.yaml's model"),
                             (None, "release: not release.yaml's model")):
                with self.subTest(bad=bad):
                    with open(path, "w") as f:
                        f.write(yamlio.dump(dict(data, release=bad)))
                    rc, out = run(check.run, t.root, [self.ZLIB], facts_from=d)
                    self.assert_void(rc, out, why)
            with open(path, "w") as f:
                f.write(yamlio.dump({k: v for k, v in data.items() if k != "release"}))
            rc, out = run(check.run, t.root, [self.ZLIB], facts_from=d)
            self.assert_void(rc, out, "not a facts file of version 3: KeyError 'release'")

    def test_unparseable_facts_are_void_on_one_line(self):
        with self.prepared("rendered") as t:
            t.write("toolchain/allowed-axioms.txt", "x\n")
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB], facts_to=d)[0], 0)
            path = check.facts_file(d, self.ZLIB)
            with open(path, "w") as f:
                f.write("version: [\n")
            rc, out = run(check.run, t.root, [self.ZLIB, self.JSON], facts_from=d)
            self.assert_void(rc, out, "facts that do not read")
            self.assertIn(path, out)
            self.assertNotIn("FAIL ", out)
            self.assertNotIn(self.JSON, out)
            self.assertEqual(len(out.splitlines()), 2, out)  # stack measurement, then the one refusal line

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_nothing_compiled_for_statements_and_proofs_is_void(self):
        with self.prepared("ready") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="statements,proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("\nCOMPILED 0 file(s) with dune -j -\n", out)
            self.assertEqual(tl.calls(), "")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_every_dune_build_gets_a_positive_j_and_the_count_is_recorded(self):
        """What the empty-affinity tests used to assert, now that main's _jobs (#2121) ends in
        max(1, ...) and can never answer below 1: this tool always passes an explicit positive -j, so there
        is no "no job count" case to void HERE. The case is real one layer out, in the n6 pod, which can run
        a job for which no width was ever determined; it keeps that rule and reads its own record (#2108).
        What this class adds is that the count is RECORDED, which is what a reader needs."""
        with self.prepared("proof") as t, mock.patch.object(check.os, "sched_getaffinity", return_value=set()):
            tl = self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="statements,proofs")
            self.assertEqual(rc, 0, out)
            self.assertNotIn("VOID:", out)
            for line in [l for l in tl.calls().splitlines() if l.startswith("dune build")]:
                j = line.split(" -j ")[1].split()[0]
                self.assertGreaterEqual(int(j), 1, line)
            self.assertRegex(out, r"(?m)^COMPILED \d+ file\(s\) with dune -j [1-9]\d*$")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_compilation_counts_targets_cache_hits_and_proof_compiles(self):
        with self.prepared("library") as t, self.four_cpus():
            tl = self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="statements,proofs")
            self.assertEqual(rc, 0, out)
            self.assertNotIn("VOID:", out)
            h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
            side = len(check.statement_targets(t.root, h))
            # Option D: the statement side's targets (check_statements), Defined.v, the statement side's targets again
            # (compile_lib builds them first, in a cache of their own), two library targets, the two proof
            # directories' one .vo each (build_proof_dirs) and two wrappers.  The dune stand-in emits no build-rule
            # lines, as a wholly cached build may do: every target given to dune counts, built or taken from a cache.
            self.assertIn("oft check: 3 step(s) passed, 0 failed; work files in ", out)
            self.assertIn("\nCOMPILED %d file(s) with dune -j 4\n" % (side + 1 + side + 2 + 2 + 2), out)
            builds = [line for line in tl.calls().splitlines() if line.startswith("dune build")]
            self.assertEqual(len(builds), 4, "the statements, the statements again, the library, the proofs")
            for line in builds:
                self.assertIn(" -j 4 ", line)
            self.assertEqual(len([c for c in tl.calls().splitlines() if c.startswith("rocq compile")]), 3,
                             "Defined.v and two wrappers: dune compiled the proofs")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_real_proof_compile_failure_is_not_void(self):
        with self.prepared("proof") as t, self.four_cpus():
            tl = self.tools(dune_fails_on="/Proof.v")
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs")
            self.assertEqual(rc, 1, out)
            self.assertNotIn("VOID:", out)
            self.assertIn("dune built no", out)
            # no library: the proof directory's one .vo, given to the dune build that failed on it
            self.assertIn("\nCOMPILED 1 file(s) with dune -j 4\n", out)
            self.assertIn("/plain_halts/Proof.vo", tl.calls())
            self.assertNotIn("Wrapper.v", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_one_target_whose_cone_compiled_and_whose_target_failed_is_fail_never_void(self):
        """The inverted verdict LPS found in rocq-kit's `built 0 of N => VOID` rule (TOOLS, 2026-11-06): a
        round over ONE target with a real .v error compiles its cone, fails on the target, and builds 0 of 1.
        That is a FAIL. What this tool counts is the compiling work it ATTEMPTED -- every .vo target given to
        dune and every rocq compile started, failed ones included -- never the targets that succeeded, so a
        cone that compiled makes the count non-zero and no void rule can reach the round."""
        with self.prepared("ready") as t, self.four_cpus():
            self._proof(t, body="Theorem plain_halts_holds : True. Proof. exact nonsense. Qed.\n")
            tl = self.tools(dune_fails_on="/Proof.v")
            rc, out = run(check.run, t.root, [self.ZLIB], parts="statements,proofs")
            self.assertEqual(rc, 1, "a real .v error is a failure, not VOID: %s" % out)
            self.assertNotIn("VOID:", out)
            self.assertIn("dune built no", out)
            # the cone was built: the statements, then the proof directory, both went to dune
            self.assertNotIn("\nCOMPILED 0 ", out)
            self.assertIn(" -j 4 ", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_the_oft_check_line_is_the_last_line_and_compiled_comes_before_it(self):
        """The check-of-record tool's build-service rule takes the LAST non-blank line of job.log and
        requires it to be the `oft check: ` summary; the pod prints nothing after a pass, so a COMPILED line
        printed after it would leave every passing check of record `unresolved` (the second non-author
        review of #2109, 2026-11-06).  The build-cluster runner's RUN_SCRIPT and docs/check-of-record.md say the
        same.  So the counts go on the line BEFORE it, and that order is the contract."""
        with self.prepared("proof") as t, mock.patch.object(check.os, "sched_getaffinity", return_value={0, 1, 2, 3}):
            self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="statements,proofs")
            self.assertEqual(rc, 0, out)
            lines = [l for l in out.splitlines() if l.strip()]
            self.assertTrue(lines[-1].startswith("oft check: "), lines[-3:])
            self.assertRegex(lines[-1], r"^oft check: \d+ step\(s\) passed, \d+ failed; work files in \S+$")
            self.assertRegex(lines[-2], r"^COMPILED \d+ file\(s\) with dune -j \S+$")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_the_compile_helpers_keep_the_signatures_their_outside_callers_use(self):
        """The two gate-job scripts, under tools/publish/ and dev/stream/bin/, drive check_statements,
        compile_lib and
        check_proof themselves, positionally, from outside this module, and are not changed by this PR.  The
        compilation counter is therefore a KEYWORD parameter with a default on each, and a call that passes
        none compiles exactly as before, counting into a throwaway (2026-11-06 17:25Z)."""
        import inspect
        for fn, before in ((check.check_statements, ["root", "h", "allowed", "work", "out", "rocqchk"]),
                           (check.compile_lib, ["root", "h", "work", "libs", "out"]),
                           (check.check_proof,
                            ["root", "st", "pd", "allowed", "work", "out", "libs", "rocqchk"])):
            names = list(inspect.signature(fn).parameters)
            self.assertEqual(names[:len(before)], before,
                             "%s's old parameters must keep their places and their order" % fn.__name__)
            self.assertEqual(names[len(before):], ["compilation"])
            self.assertIsNone(inspect.signature(fn).parameters["compilation"].default)
        with self.prepared("proof") as t:
            self.tools()
            h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
            work = tempfile.mkdtemp()
            self.addCleanup(shutil.rmtree, work, True)
            # the old call, with no counter at all: it runs and answers a -Q mapping, raising nothing
            self.assertIsInstance(check.compile_lib(t.root, h, work, {}, io.StringIO()), list)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_split_job_of_a_library_less_unit_fails_on_a_broken_proof(self):
        """The route the sixth review of #2109 found. A unit too long for one job is checked one statement
        per job, as `--parts proofs --statements S`, which is the build cluster's split. With no proof library, the
        proof directory's dune build (build_proof_dirs, option D) is the FIRST thing that touches a .v file;
        uncounted, a proof that does not compile would leave the round at COMPILED 0 and VOID, and the build cluster
        reruns a void unit for ever, so the broken proof would never be reported.  Its targets are counted."""
        with self.prepared("proof") as t, self.four_cpus():
            # a proof dune cannot build: the case the review found, and the one that was voided
            tl = self.tools(dune_fails_on="/Proof.v")
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", statements=["plain_halts"])
            self.assertEqual(rc, 1, "a proof dune cannot build is a FAILED proof: %s" % out)
            self.assertNotIn("VOID:", out)
            self.assertIn("FAIL proofs/zlib/checksum_fuzzer/plain_halts: proofs/zlib/checksum_fuzzer/plain_halts: dune "
                          "built no proofs/zlib/checksum_fuzzer/plain_halts/Proof.vo", out)
            # the count is non-zero before any wrapper compiles, which is what keeps it a FAIL
            self.assertNotIn("\nCOMPILED 0 ", out)
            self.assertIn("\nCOMPILED 1 file(s) with dune -j 4\n", out)
            self.assertIn("/plain_halts/Proof.vo", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_split_job_of_a_library_less_unit_fails_on_a_proof_directory_the_guard_refuses(self):
        """The same route as the test above, when the guard refuses the proof directory (review 1 of OSSV-300, finding
        3): compile_lib has no library to build and build_proof_dirs runs no dune, so nothing is compiled, and the run
        would end at COMPILED 0 and VOID, which the build cluster reruns for ever.  The refusal is a verdict on the proof's own
        files, so the run FAILs with it; COMPILED stays 0, the compiles started."""
        pd = "proofs/zlib/checksum_fuzzer/plain_halts"
        for case, (rel, text, why) in self.GUARD_REFUSALS.items():
            self.d.cleanup()
            self.d = tempfile.TemporaryDirectory()
            with self.subTest(case=case), self.prepared("proof") as t, self.four_cpus():
                t.write("%s/%s" % (pd, rel), text)
                tl = self.tools()
                rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", statements=["plain_halts"])
                self._assert_guard_fail(rc, out, tl, [(pd, why)])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_proofs_apart_of_a_library_less_unit_fails_on_proof_directories_the_guard_refuses(self):
        """--proof-jobs: proofs_apart runs build_proof_dirs, which refuses both directories, so no process starts (and
        no line announces one) and nothing is compiled; the run FAILs both, never VOID.  A --proofs-built process runs
        no guard, so it cannot reach this case."""
        rel, text, why = self.GUARD_REFUSALS["a .v below the top"]
        with self.prepared("two proofs") as t, self.four_cpus():
            dirs = ["proofs/zlib/checksum_fuzzer/plain_halts", "proofs/zlib/checksum_fuzzer/plain_halts_may_fail"]
            for d in dirs:
                t.write("%s/%s" % (d, rel), text)
            tl = self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", proof_jobs=2)
            self._assert_guard_fail(rc, out, tl, [(d, why) for d in dirs])
            self.assertNotIn("each in a process of its own", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_parallel_proof_compiles_count_without_a_library(self):
        with self.prepared("two proofs") as t, self.four_cpus():
            self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", proof_jobs=2)
            self.assertEqual(rc, 0, out)
            self.assertNotIn("VOID:", out)
            self.assertIn("oft check: 2 step(s) passed, 0 failed; work files in ", out)
            # the parent's one dune build of both proof directories (a .vo each), then two children (--proofs-built),
            # each compiling its wrapper and no dune
            self.assertIn("\nCOMPILED 4 file(s) with dune -j 4\n", out)
            self.assertEqual(len(re.findall(r"(?m)^  \| COMPILED 1 file\(s\) with dune -j -$", out)), 2, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_statements(self):
        with self.prepared("ready") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
            self.assertEqual(rc, 0, out)
            self.assertIn("projects/zlib/checksum_fuzzer/Statements.vo", tl.calls())
            listed = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"].statements.values()
            self.assertIn("projects/zlib/checksum_fuzzer: statements compiled, each of the %d listed defined; 0 rules "
                          "run, 0 under theories/\n" % sum(st.rendered() for st in listed), out)
            self.assertNotIn("rocqchk", tl.calls(), "rocqchk runs only when asked")

    def live_code(self, t, **kw):
        """live_code_unit on t, and the stand-in tools on PATH, each in a folder of its own under this test's (a test
        may make several units); the check."""
        c = live_code_unit(t, tempfile.mkdtemp(dir=self.d.name), **kw)
        os.environ["PATH"] = Tools(tempfile.mkdtemp(dir=self.d.name)).bin + os.pathsep + self.old_path
        return c

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_the_statements_part_passes_a_live_code_check_the_tool_check_accepts(self):
        """The tool check runs in the statements part, after the build: each build without UBSan has its verdict line,
        and the part passes."""
        with tree() as t:
            c = self.live_code(t)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
            self.assertEqual(rc, 0, out)
            for b in ("plain", "asan"):
                self.assertIn("projects/zlib/checksum_fuzzer: live: code checks[0] %s %s: accepted\n" % (c["where"], b),
                              out)
            self.assertIn("projects/zlib/checksum_fuzzer: statements compiled, each of the", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_the_statements_part_fails_a_live_code_check_the_tool_check_refuses(self):
        """No branch to a trap in either build: the statements part fails (exit 1, a verdict, not VOID), naming the
        check and each build, in a whole check and in a check of the statements part alone."""
        test = test_binary_code
        for parts in (None, "statements"):
            with self.subTest(parts=parts), tree() as t:
                c = self.live_code(t, words=[test.beq(8), test.NOP, test.NOP, test.RET])
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], **({"parts": parts} if parts else {}))
                self.assertEqual(rc, 1, out)
                fail = [line for line in out.splitlines() if line.startswith("FAIL statements: ")]
                self.assertEqual(len(fail), 1, out)
                for b in ("plain", "asan"):
                    verdict = "checks[0] %s %s: refused: no conditional branch" % (c["where"], b)
                    self.assertIn(verdict, fail[0])
                    self.assertIn("live: code " + verdict, out)
                self.assertNotIn("statements compiled", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_malformed_line_fact_or_eh_frame_fails_the_part_with_no_traceback(self):
        """A line fact that does not parse (the asan one), and an .eh_frame with a 64-bit length (in both builds),
        fail the part with a verdict line, never a traceback, and the FAIL line gives each refusal's own cause."""
        test = test_binary_code
        bad_frame = test.elf(test.TRAP, [], frame=b"\xff\xff\xff\xff" + b"\0" * 12)
        for kw, builds, cause in (({"fact": {"asan": "not a line fact\n"}}, ["asan"], "line 1: not "),
                                  ({"binary": bad_frame}, ["plain", "asan"], "64-bit length")):
            with self.subTest(builds=builds), tree() as t:
                c = self.live_code(t, **kw)
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
                self.assertEqual(rc, 1, out)
                self.assertNotIn("Traceback", out)
                fail = [line for line in out.splitlines() if line.startswith("FAIL statements: ")]
                self.assertEqual(len(fail), 1, out)
                found = re.findall(r"checks\[0\] %s (\S+): refused: ([^;]*)" % re.escape(c["where"]), fail[0])
                self.assertEqual([b for b, _ in found], builds, fail[0])
                for _, sentence in found:
                    self.assertIn(cause, sentence)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_statements_v_that_defines_no_statement_harness_yaml_lists_fails(self):
        """It compiles, but it is a check of no statement: the kernel is asked for each one harness.yaml lists."""
        with self.prepared("ready") as t:
            self.tools()
            stmts = "projects/zlib/checksum_fuzzer/Statements.v"
            text = t.read(stmts)
            t.write(stmts, text[:text.index("\nDefinition ")] + "\n")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL statements: projects/zlib/checksum_fuzzer/Statements.v does not define every statement "
                          "harness.yaml lists", out)
            self.assertIn("0 step(s) passed, 1 failed", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_missing_statements_v_fails_before_any_build(self):
        with self.prepared("ready") as t:
            tl = self.tools()
            os.remove(t.path("projects/zlib/checksum_fuzzer/Statements.v"))
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("FAIL statements: projects/zlib/checksum_fuzzer/Statements.v is missing", out)
            self.assertFalse(os.path.exists(tl.log) and "dune build" in tl.calls(), "nothing is built")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_unit_whose_every_statement_is_withdrawn_has_no_statement_to_check(self):
        """The schema takes a harness with published builds whose every statement is withdrawn; its Statements.v then
        defines none."""
        with self.prepared("ready") as t:
            tl = self.tools()
            withdraw_every_statement(t, "checksum_fuzzer")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("is withheld or withdrawn, so Statements.v defines none: nothing to check", out)
            self.assertFalse(os.path.exists(tl.log) and "dune build" in tl.calls(), "nothing is built")

    def test_statements_of_a_unit_with_no_statement_compile_its_images_and_symbols(self):
        """A whole program may hold no statement (OSSV-980, D6): its statements part builds its statement side, its
        images and its Symbols.v, from the binary in place (no fetch), and has no statement to define."""
        with tree() as t:
            program_tree(t)
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            tl = self.tools()
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="statements")
            self.assertEqual(rc, 0, out)
            calls = tl.calls()
            for target in ("projects/toy/prog/Images.vo", "projects/toy/prog/Symbols.vo",
                           "@@projects/toy/prog/images/default"):
                self.assertIn(target, calls)
            self.assertNotIn("Statements.vo", calls)
            self.assertNotIn("Defined.v", calls, "no statement is defined")
            self.assertIn("projects/toy/prog: statement side compiled (its images and symbols); no statement is "
                          "listed, so none is defined; ", out)
            self.assertIn("oft check: 1 step(s) passed, 0 failed", out)

    def test_a_unit_with_shape_files_and_no_statement_compiles_them(self):
        """A whole program with shape files and no statement (shapes; OSSV-980, D13): its statements part builds the
        default alias of shape/ beside its images and its Symbols.v, defines no statement, and its line counts the shape
        files it compiled.  Its statement theory's dune file lists the model's theory, by its shape files alone
        (generate.harness_dune), and the check writes the model's dune file before that build."""
        with tree() as t:
            program_tree(t, "shapes")
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            tl = self.tools()
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="statements")
            self.assertEqual(rc, 0, out)
            calls = tl.calls()
            (build,) = [line for line in calls.splitlines() if line.startswith("dune build ")]
            for target in ("projects/toy/prog/Images.vo", "projects/toy/prog/Symbols.vo",
                           "@@projects/toy/prog/images/default", "@@" + PROGRAM_SHAPE + "/default"):
                self.assertIn(target, build.split())
            self.assertNotIn("Defined.v", calls, "no statement is defined")
            self.assertIn("projects/toy/prog: statement side compiled (its images and symbols, and its 3 shape files); "
                          "no statement is listed, so none is defined; ", out)
            self.assertIn("oft check: 1 step(s) passed, 0 failed", out)
            self.assertIn(" GatewayModel)", t.read("projects/toy/prog/dune"))
            self.assertLess(out.index("%s/dune: written as this oft generate renders it" % PROGRAM_MODEL),
                            out.index("statement side compiled"))

    def test_a_shape_file_that_does_not_compile_fails_and_is_named(self):
        """dune's own output for a shape file that does not compile (fixtures/program/dune-shape-error.txt, captured in
        the pod: Shape.v with a type error at its line 27): the statements part fails with a CheckError whose text
        names shape/Shape.v at that line and quotes the error."""
        with tree() as t:
            program_tree(t, "shapes")
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            self.tools(dune_fails_on="@@%s/default" % PROGRAM_SHAPE,
                       dune_fail_output=os.path.join(PROGRAM, "dune-shape-error.txt"))
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="statements")
            self.assertNotEqual(rc, 0, out)
            fail = out[out.index("FAIL statements: "):]
            self.assertTrue(fail.startswith("FAIL statements: dune build failed (see "), out)
            self.assertIn('| File "./projects/toy/prog/shape/Shape.v", line 27, characters 27-31:', fail)
            self.assertIn('| The term "true" has type "bool" while it is expected to have type "nat".', fail)
            self.assertNotIn("statement side compiled", out)
            h = facts.load(t.root).projects["toy"].harnesses["prog"]
            named = r'(?s)^dune build failed .*"\./projects/toy/prog/shape/Shape\.v", line 27'
            with self.assertRaisesRegex(check.CheckError, named):
                check.check_statements(t.root, h, {"Corelib.Init.Something.prim"}, self.d.name, io.StringIO())

    def test_a_unit_that_names_the_model_builds_it_and_asks_dune_for_nothing_of_extract(self):
        """The toy whose dependency file names the model (OSSV-980, R5), with a statement (full): oft check writes the
        model's dune file before it builds, a stanza of the theory GatewayModel that leaves out Extract, the module
        that writes a file; the statement side's dune file lists GatewayModel; dune is asked to build no module of the
        model itself (the unit's files require the ones it builds) and nothing named Extract; and the wrapper that
        defines the statements has the model's load path.  The same toy with no dependency file writes no such file
        and gives no such path."""
        model_dune = PROGRAM_MODEL + "/dune"
        with tree() as t:
            program_tree(t, "full")
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            tl = self.tools()
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="statements")
            self.assertEqual(rc, 0, out)
            self.assertIn("%s: written as this oft generate renders it" % model_dune, out)
            stem = facts.read_release_names(t.root)[1]
            self.assertEqual(t.read(model_dune), generate.dependency_dune("dev/gateway-model", stem))
            self.assertIn(" GatewayModel", t.read("projects/toy/prog/dune"))
            calls = tl.calls()
            builds = [l for l in calls.splitlines() if l.startswith("dune ")]
            self.assertTrue(builds)
            self.assertEqual([l for l in builds if "gateway-model" in l or "Extract" in l], [])
            defined = next(l for l in calls.splitlines() if l.startswith("rocq ") and l.endswith("Defined.v"))
            self.assertIn(" -Q %s GatewayModel " % os.path.join(t.root, "_build", "default", PROGRAM_MODEL), defined)
            # the same unit with no dependency file, and so with neither its until-stopped statements nor its shape
            # files, which only a whole program that names the model has
            os.remove(t.path(model_dune))
            os.remove(t.path(program_lib(t), "dependencies.yaml"))
            edit(t, PROGRAM_HARNESS, lambda y: [y["statements"].pop(n) for n in PROGRAM_UNTIL_STOPPED])
            shutil.rmtree(t.path(PROGRAM_SHAPE))
            self.assertEqual(t.generate(), 0, t.last_output)
            os.remove(tl.log)
            rc, out = run(check.run, t.root, [PROGRAM_UNIT], parts="statements")
            self.assertEqual(rc, 0, out)
            self.assertFalse(os.path.exists(t.path(model_dune)))
            self.assertNotIn("GatewayModel", tl.calls())

    def test_a_module_in_exclude_is_not_a_module_of_the_theory(self):
        """The model's stanza (generate.dependency_dune) is the rocq.theory GatewayModel of the core's package, with the
        registry's flags and theories and `(modules :standard \\ Extract)`: Extract.v, which runs Extraction, is no
        module of it, so dune has no rule to build it and none writes its file."""
        dep = "dev/gateway-model"
        text = generate.dependency_dune(dep, names.OPAM_STEM_DEFAULT)
        (stanza,) = [f for f in unitpaths.forms(text) if f.startswith("(rocq.theory")]
        fields = {f[1:].split(None, 1)[0]: f[1:-1].split(None, 1)[1]
                  for f in unitpaths.forms(stanza[len("(rocq.theory"):-1])}
        entry = dependencies.REGISTRY[dep]
        self.assertEqual(fields, {"name": "GatewayModel",
                                  "package": names.opam_package(names.OPAM_STEM_DEFAULT, "core"),
                                  "flags": ":standard " + entry["flags"], "theories": " ".join(entry["theories"]),
                                  "modules": ":standard \\ Extract"})
        self.assertEqual(entry["exclude"], ("Extract",))

    @unittest.skipUnless(shutil.which("dune") and shutil.which("rocq"), "dune and rocq are not both on PATH")
    def test_dune_builds_the_model_from_its_stanza_and_refuses_extract(self):
        """Where dune and rocq are on PATH (the checker image, the pod), dune builds the stand-in model's TraceProps
        from the model's stanza (generate.dependency_dune), has no rule to build Extract, and so writes none of the
        files the extraction would."""
        dep = "dev/gateway-model"
        text = generate.dependency_dune(dep, names.OPAM_STEM_DEFAULT)
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "dune-project"), "w") as f:
                f.write("(lang dune 3.23)\n(using rocq 0.13)\n(package (name %s))\n"
                        % names.opam_package(names.OPAM_STEM_DEFAULT, "core"))
            folder = os.path.join(d, dependencies.root(dep))
            shutil.copytree(os.path.join(PROGRAM, PROGRAM_MODEL), folder)
            with open(os.path.join(folder, "dune"), "w") as f:
                f.write(text)
            build = lambda target: subprocess.run(["dune", "build", "--root", d, target], capture_output=True,
                                                  text=True, env=dict(os.environ, DUNE_CACHE="disabled"))
            done = build(dependencies.root(dep) + "/TraceProps.vo")
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            built = os.path.join(d, "_build", "default", dependencies.root(dep))
            self.assertTrue(os.path.isfile(os.path.join(built, "Trace.vo")))
            done = build(dependencies.root(dep) + "/Extract.vo")
            self.assertNotEqual(done.returncode, 0, done.stdout + done.stderr)
            self.assertIn("Don't know how to build", done.stdout + done.stderr)
            self.assertEqual([os.path.join(dp, f) for dp, _ds, fs in os.walk(d) for f in fs
                              if f.startswith("trace.ml") or f.startswith("Extract.vo")], [])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_proofs_asked_of_a_unit_with_no_proof_fail(self):
        """--parts statements,proofs of a unit with no proof would pass on its statements alone."""
        with self.prepared("ready") as t:
            self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("FAIL zlib/checksum_fuzzer: nothing to check for part proofs: the unit has no proof", out)
            self.assertIn("0 step(s) passed, 1 failed", out)
            # with a proof, the same parts pass
            self._proof(t)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs")
            self.assertEqual(rc, 0, out)
            self.assertIn("2 step(s) passed, 0 failed", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_without_parts_a_unit_is_checked_on_the_parts_it_has(self):
        """`./oft check p/h`, as every harness README and docs/proving.md say to run it: an unproved unit passes on its
        statements, and a proved one is checked with its proofs."""
        with self.prepared("ready") as t:
            self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"])
            self.assertEqual(rc, 0, out)
            self.assertIn("1 step(s) passed, 0 failed", out)
            self._proof(t)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"])
            self.assertEqual(rc, 0, out)
            self.assertIn("proofs/zlib/checksum_fuzzer/plain_halts: proves", out)
            self.assertIn("2 step(s) passed, 0 failed", out)
            r = subprocess.run([sys.executable, "-m", "oft", "--root", t.root, "check", "zlib/checksum_fuzzer"],
                               cwd=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                               env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"), capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("2 step(s) passed, 0 failed", r.stdout)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_statement_stated_as_an_axiom_fails(self):
        """Under its own name, an Axiom, a Parameter or a Definition closed by Admitted is not a definition: Print
        Assumptions lists it."""
        for how in ("Axiom plain_halts : Prop.\n", "Parameter plain_halts : Prop.\n",
                    "Definition plain_halts : Prop.\nAdmitted.\n"):
            self.tearDown()  # a fresh stand-in directory for each
            self.setUp()
            with self.subTest(how=how), self.prepared("ready") as t:
                self.tools()
                stmts = "projects/zlib/checksum_fuzzer/Statements.v"
                text = t.read(stmts)
                i = text.index("Definition plain_halts : Prop :=")
                t.write(stmts, text[:i] + how + text[text.index("\nDefinition ", i + 1) + 1:])
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
                self.assertEqual(rc, 1, out)
                self.assertIn("Statements.v states plain_halts as an axiom (Axiom, Parameter or Admitted)", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_statements_that_assume_an_axiom_outside_the_allowlist_fail(self):
        with self.prepared("ready") as t:
            self.tools()
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.other\n")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
            self.assertEqual(rc, 1, out)
            self.assertIn("the statements assume axioms outside the allowlist: Corelib.Init.Something.prim", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_checks_a_unit_with_no_proof_by_its_statements_and_one_with_a_proof_with_its_proofs(self):
        """CI's check job (check-units.sh) on the plan's job: a unit the plan leaves out of proof_units is a
        statements-only run, which passes; one in it is checked with its proofs."""
        with self.prepared("proof") as t:
            tl = self.tools()
            # a shared proof library of one file, rendered (common/dune), which no unit's proofs opt in to
            t.write("common/Tiny.v", "Definition tiny := 0.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            # the plan, of a commit of this tree (a stand-in checker in tools/oft/, as keys.checker reads one)
            t.write("tools/oft/check.py", "check\n")
            git = ["git", "-C", t.root, "-c", "user.name=t", "-c", "user.email=t" + "@" + "example.invalid",
                   "-c", "commit.gpgsign=false"]
            for args in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "x"]):
                subprocess.run(git + args, check=True, capture_output=True,
                               env=dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1"))
            buf = io.StringIO()
            plan.plan(t.root, units={"zlib/checksum_fuzzer", "zlib/api-driver"}, max_jobs=1, out=buf)
            job = json.loads(buf.getvalue())["jobs"][0]
            self.assertEqual(job["check_units"], "zlib/api-driver zlib/checksum_fuzzer")
            self.assertEqual(job["proof_units"], "zlib/checksum_fuzzer")
            r, calls = self._check_units(t, tl, UNITS=job["check_units"],
                                         PROOF_UNITS=json.dumps(job["proof_units"]))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("python3 -m oft.check --root /work --facts-to /facts zlib/api-driver zlib/checksum_fuzzer\n",
                          calls)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts zlib/checksum_fuzzer "
                          "--parts statements,proofs\n", calls)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts zlib/api-driver --parts statements\n",
                          calls)
            self.assertIn("2 step(s) passed, 0 failed", r.stdout)
            self.assertIn("1 step(s) passed, 0 failed", r.stdout)
            # the facts' run mounts the whole tree read-only; checksum_fuzzer's mounts its view and nothing else
            facts_run = next(l for l in calls.splitlines() if "--facts-to" in l)
            self.assertIn("-v %s:/work:ro " % os.path.realpath(t.root), facts_run)
            mounts = dict(reversed(m.split(":", 1)) for m in re.findall(r"-v (\S+)", next(
                l for l in calls.splitlines() if "zlib/checksum_fuzzer --parts" in l)))
            others = sorted(d for d in os.listdir(t.path("projects/zlib"))
                            if os.path.isfile(t.path("projects/zlib", d, "harness.yaml")) and d != "checksum_fuzzer")
            self.assertTrue(others)
            # the statement folder by its entries, its README.md left out (unitpaths.HARNESS_DROP)
            work = ["projects/zlib/checksum_fuzzer/" + e for e in os.listdir(t.path("projects/zlib/checksum_fuzzer"))
                    if e not in unitpaths.HARNESS_DROP]
            # and not the shared proof library common/, which the unit's proofs do not opt in to
            work += ["projects/zlib/project.yaml", "projects/zlib/bin/checksum_fuzzer", "proofs/zlib/checksum_fuzzer",
                     "theories", "toolchain/allowed-axioms.txt"]
            self.assertTrue(os.path.isfile(t.path("common/dune")))
            work += ["projects/zlib/%s/harness.yaml" % d for d in others]
            self.assertTrue(all(os.path.exists(t.path(rel)) for rel in work))
            want = {"/work/%s:ro" % rel for rel in work} | {
                "/work", "/work/dune-project:ro", "/facts/zlib/checksum_fuzzer.yaml:ro", "/tools:ro", "/pydeps:ro"}
            self.assertEqual(set(mounts), want)
            # each path is mounted from the tree, but the view's dune-project, which check-units.sh writes (no sibling
            # here names a model, so no filtered copy of a sibling's harness.yaml is mounted)
            for dst, src in mounts.items():
                if dst.startswith("/work/") and dst != "/work/dune-project:ro":
                    self.assertEqual(src, os.path.join(os.path.realpath(t.root), dst[len("/work/"):-len(":ro")]))


class CheckUnits(CheckCase, unittest.TestCase):
    """check-units.sh: a unit whose view cannot be made, the parts a view leaves out, a job that does not say which
    units have proofs, and each unit in its project's checker."""

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_fails_a_unit_whose_view_cannot_be_made_and_checks_the_rest(self):
        """A unit's binaries directory that is a symbolic link, which a mount would follow out of the view: that unit
        fails, the next unit is still checked, and the job fails."""
        with self.prepared("ready") as t:
            tl = self.tools()
            outside = os.path.join(self.d.name, "outside-bin")
            shutil.move(t.path("projects/zlib/bin/checksum_fuzzer"), outside)
            os.symlink(outside, t.path("projects/zlib/bin/checksum_fuzzer"))
            r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer zlib/api-driver", PROOF_UNITS='""')
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("FAIL zlib/checksum_fuzzer: its build view could not be made", r.stderr)
            self.assertIn("symbolic link", r.stderr)
            self.assertNotIn("--facts-from /facts zlib/checksum_fuzzer", calls)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts zlib/api-driver --parts statements\n",
                          calls)
            self.assertIn("1 step(s) passed, 0 failed", r.stdout)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_checks_a_unit_in_a_view_without_the_dropped_parts_of_its_build_record(self):
        """The three parts of a unit's build record that unitpaths.PROOFS_DROP names -- its prose
        (provenance/PROVENANCE.md), its licence evidence (provenance/evidence/licence/: the made-from record and
        the script that writes it) and the index of its evidence directory (provenance/evidence/MANIFEST
        and MANIFEST.md) -- are in no key, so check-units.sh mounts none of them; the build check reads nothing
        there and passes without them."""
        with self.prepared("proof") as t:
            tl = self.tools()
            record = "proofs/zlib/checksum_fuzzer/provenance"
            licence = record + "/evidence/licence"
            t.write(licence + "/made-from.tsv", "path\tdecision\nlib/Common.v\tmade from lib/Other.v\n")
            t.write(licence + "/made_from.py", "# the script of record\n")
            t.write(licence + "/left-bare.tsv", "path\treason\nlib/Common.v\tours\n")
            t.write(record + "/PROVENANCE.md", "# Build record\n\nThe rule found 148 such files.\n")
            t.write(record + "/evidence/MANIFEST", "evidence/licence/made-from.tsv\n")
            t.write(record + "/evidence/MANIFEST.md", "# Evidence\n\n- licence/made-from.tsv\n")
            t.write(record + "/evidence/mutants/1/notes.md", "a mutant run\n")
            r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer",
                                         PROOF_UNITS=json.dumps("zlib/checksum_fuzzer"))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts zlib/checksum_fuzzer "
                          "--parts statements,proofs\n", calls)
            mounts = [m.split(":", 1)[0] for m in re.findall(r"-v (\S+)", next(
                l for l in calls.splitlines() if "zlib/checksum_fuzzer --parts" in l))]
            self.assertEqual([m for m in mounts if licence in m], [])
            self.assertEqual([m for m in mounts if m.endswith(record + "/PROVENANCE.md")], [])
            for index in ("MANIFEST", "MANIFEST.md"):
                self.assertEqual([m for m in mounts if m.endswith(record + "/evidence/" + index)], [], index)
            under = [m for m in mounts if "proofs/zlib/checksum_fuzzer" in m]
            self.assertTrue(under)
            # what is beside a dropped path is mounted, so the check still reads the rest of the proofs folder
            for rel in ("provenance/evidence/mutants", "plain_halts"):
                self.assertTrue(any(m.endswith("proofs/zlib/checksum_fuzzer/" + rel) for m in under), rel)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_refuses_a_job_that_does_not_say_which_units_have_proofs(self):
        """A plan without proof_units (null through toJSON), no PROOF_UNITS at all, or one that names a unit the job
        does not build: no unit is checked without its proofs because the plan said nothing."""
        with self.prepared("proof") as t:
            tl = self.tools()
            for env, why in (({}, "PROOF_UNITS is not set"), ({"PROOF_UNITS": "null"}, "PROOF_UNITS is null"),
                             ({"PROOF_UNITS": '"zlib/api-driver"'}, "PROOF_UNITS names zlib/api-driver")):
                with self.subTest(env=env):
                    r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer", **env)
                    self.assertNotEqual(r.returncode, 0, r.stdout + r.stderr)
                    self.assertIn(why, r.stderr)
                    self.assertNotIn("docker run", calls)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_checks_each_unit_in_its_project_s_checker(self):
        """OSSV-769: json names its own model and checker in project.yaml, so its unit is checked in that checker, as
        python3 -m oft.unitmodel says, and check.py names them first; zlib's units are checked in release.yaml's with
        the docker run they had before json named one, and the facts step stays in release.yaml's checker.  Each
        checker is pulled once.  A project.yaml with one block alone fails the job before any image is pulled,
        naming the file: no unit is checked in release.yaml's checker in its place."""
        json_unit, zlib_units = "json/fuzzer-parse_bjdata", ("zlib/api-driver", "zlib/checksum_fuzzer")
        units = " ".join((json_unit,) + zlib_units)

        def runs(calls):
            """{unit: its build's docker run, the scratch folder's random name left out}."""
            return {u: re.sub(r"check-units\.\w+", "check-units.X", next(
                l for l in calls.splitlines() if " --facts-from /facts %s --parts " % u in l)) for u in units.split()}

        with self.prepared("ready") as t:
            place_binaries(t, "json", "fuzzer-parse_bjdata")
            tl = self.tools()
            release = t.yaml("release.yaml")["images"]["checker"]
            r, calls = self._check_units(t, tl, UNITS=units, PROOF_UNITS='""')
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            before = runs(calls)
            self.assertNotIn(" python3 -c ", calls)  # no CPython probe when every unit keeps release.yaml's checker
            name_own_model(t, "json")
            r, calls = self._check_units(t, tl, UNITS=units, PROOF_UNITS='""')
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual([l for l in calls.splitlines() if l.startswith("docker pull ")],
                             ["docker pull --quiet " + release, "docker pull --quiet " + OWN_CHECKER])
            facts_run = next(l for l in calls.splitlines() if " --facts-to " in l)
            self.assertIn(":/pydeps:ro %s python3 -m oft.check --root /work --facts-to /facts %s\n"
                          % (release, " ".join(sorted(units.split()))), facts_run + "\n")
            after = runs(calls)
            for u in zlib_units:
                self.assertEqual(after[u], before[u])
                self.assertTrue(after[u].endswith(":/pydeps:ro %s python3 -m oft.check --root /work --facts-from "
                                                  "/facts %s --parts statements" % (release, u)), after[u])
            self.assertEqual(after[json_unit], before[json_unit].replace(" %s python3 " % release,
                                                                         " %s python3 " % OWN_CHECKER))
            self.assertNotIn(release, after[json_unit])
            self.assertIn("%s: model %s, checker %s (projects/json/project.yaml)\n"
                          % (json_unit, OWN_COMMIT, OWN_CHECKER), r.stdout)
            self.assertEqual(r.stdout.count(": model "), 1, r.stdout)
            # the project's checker runs release.yaml's checker's CPython (here both answer this python's), which
            # each tells before any unit runs; a job of release.yaml's checker alone asked neither
            probe = " python3 -c import sys; print(\"%d.%d\" % sys.version_info[:2])"
            self.assertEqual([l for l in calls.splitlines() if l.endswith(probe)],
                             ["docker run --rm --network none " + release + probe,
                              "docker run --rm --network none " + OWN_CHECKER + probe])
            self.assertLess(calls.index(OWN_CHECKER + probe), calls.index(" --facts-to "))
            with self.subTest("a project's checker of another CPython"):
                r, calls = self._check_units(t, tl, UNITS=units, PROOF_UNITS='""',
                                             FAKE_IMAGE_PYTHON=OWN_CHECKER + "=3.99")
                self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                self.assertIn("FAIL: the checker %s (projects/json/project.yaml) runs CPython 3.99 and release.yaml's "
                              "checker %s runs CPython %d.%d;" % ((OWN_CHECKER, release) + sys.version_info[:2]),
                              r.stderr)
                self.assertIn("so none is checked", r.stderr)
                self.assertNotIn(" --facts-to ", calls)
                self.assertNotIn(" --facts-from ", calls)
            for block in ("semantics", "images"):
                with self.subTest(block=block):
                    name_own_model(t, "json", blocks=(block,))
                    r, calls = self._check_units(t, tl, UNITS=units, PROOF_UNITS='""')
                    self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                    self.assertIn("oft.unitmodel: projects/json/project.yaml: names %s and no " % block, r.stderr)
                    self.assertIn("so none is checked", r.stderr)
                    self.assertEqual(calls, "")


class Check(CheckCase, unittest.TestCase):
    """check-units.sh on units at a model of their own (OSSV-769, OSSV-775) and in the per-project layout, and the load
    path of a check.  test_unitmodel.READERS names two of its tests in this class, and test_stack borrows CheckCase's
    helpers through it."""

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_checks_a_unit_at_another_model_in_a_view_without_premises_v(self):
        """OSSV-769: theories/ holds Premises.v, which compiles at release.yaml's model alone.  json names its own
        model and checker, so its build view holds of theories/ only the files that compile at every model and
        theories/dune (unitpaths.view reads its model from WORK's release.yaml and project.yaml), and its check, which
        reads that from its facts, builds their .vo and not theories/'s default alias.  zlib's unit, at release.yaml's
        model, mounts theories/ whole and builds its default alias, as before."""
        json_unit, zlib_unit = "json/fuzzer-parse_bjdata", "zlib/checksum_fuzzer"
        with self.prepared("ready") as t:
            place_binaries(t, "json", "fuzzer-parse_bjdata")
            t.write("theories/Premises.v", "Definition premise := 0.\n")
            t.write("theories/dune", "(rocq.theory (name OssFuzzTheorems.Core))\n")
            name_own_model(t, "json")
            tl = self.tools()
            r, calls = self._check_units(t, tl, UNITS="%s %s" % (json_unit, zlib_unit), PROOF_UNITS='""')
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

            def theories(unit):
                """The mount points under /work/theories of unit's build."""
                line = next(l for l in calls.splitlines() if " --facts-from /facts %s --parts " % unit in l)
                return sorted(m.split(":")[1] for m in re.findall(r"-v (\S+)", line) if ":/work/theories" in m)
            self.assertEqual(theories(json_unit),
                             ["/work/theories/Images.v", "/work/theories/Shapes.v", "/work/theories/dune"])
            self.assertEqual(theories(zlib_unit), ["/work/theories"])
            builds = [l for l in tl.calls().splitlines() if l.startswith("dune build")]
            mine = {u: [l for l in builds if " projects/%s/" % u.split("/")[0] in l] for u in (json_unit, zlib_unit)}
            self.assertTrue(all(mine.values()), builds)
            for line in mine[json_unit]:
                self.assertIn(" theories/Shapes.vo theories/Images.vo projects/json/", line)
                self.assertNotIn("@@theories/default", line)
                self.assertNotIn("Premises", line)
            for line in mine[zlib_unit]:
                self.assertIn(" @@theories/default projects/zlib/", line)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_checks_a_harness_at_its_own_model_in_its_checker_and_its_sibling_in_its_project_s(self):
        """OSSV-775 (R1: oft check, pr.yml's check job), on the shared fixture, where zlib/checksum_fuzzer stands for
        pub/own and zlib/api-driver for pub/sib: python3 -m oft.unitmodel names each unit's checker, so pub/own is
        checked in the checker its harness.yaml names, and check.py's notice before it names that model, that checker
        and that harness.yaml (UnitModel.where); pub/sib is checked in pub's, its notice naming pub's project.yaml;
        and dflt's unit in release.yaml's, with no notice.  Each checker is pulled once.  Both of pub's units are at
        another model, so each builds of theories/ only the files that compile at every model, in a view that holds
        them and theories/dune alone; dflt's unit builds and views all of theories/.  A harness.yaml that names one
        block alone fails the job before any image is pulled, naming that file."""
        units = (OWN, SIB, DFLT)
        with self.prepared("ready") as t:
            place_binaries(t, "json", "fuzzer-parse_bjdata")
            t.write("theories/Premises.v", "Definition premise := 0.\n")
            t.write("theories/dune", "(rocq.theory (name OssFuzzTheorems.Core))\n")
            pub_fixture(t)
            tl = self.tools()
            release = t.yaml("release.yaml")["images"]["checker"]
            r, calls = self._check_units(t, tl, UNITS=" ".join(units), PROOF_UNITS='""')
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual([l for l in calls.splitlines() if l.startswith("docker pull ")],
                             ["docker pull --quiet " + c for c in (release, A_CHECKER, B_CHECKER)])
            lines = calls.splitlines()
            runs = {u: next(l for l in lines if " --facts-from /facts %s --parts " % u in l) for u in units}
            for u, checker in ((OWN, B_CHECKER), (SIB, A_CHECKER), (DFLT, release)):
                self.assertTrue(runs[u].endswith(":/pydeps:ro %s python3 -m oft.check --root /work --facts-from /facts "
                                                 "%s --parts statements" % (checker, u)), runs[u])
            self.assertIn("%s: model %s, checker %s (%s)\n" % (OWN, B_COMMIT, B_CHECKER, OWN_YAML), r.stdout)
            self.assertIn("%s: model %s, checker %s (%s)\n" % (SIB, A_COMMIT, A_CHECKER, PUB_YAML), r.stdout)
            self.assertEqual(r.stdout.count(": model "), 2, r.stdout)

            def theories(unit):
                """The mount points under /work/theories of unit's build."""
                return sorted(m.split(":")[1] for m in re.findall(r"-v (\S+)", runs[unit]) if ":/work/theories" in m)
            core = ["/work/theories/Images.v", "/work/theories/Shapes.v", "/work/theories/dune"]
            self.assertEqual({u: theories(u) for u in units}, {OWN: core, SIB: core, DFLT: ["/work/theories"]})
            builds = [l for l in tl.calls().splitlines() if l.startswith("dune build")]
            mine = {u: [l for l in builds if " projects/%s/" % u in l] for u in units}
            self.assertTrue(all(mine.values()), builds)
            for u in units:
                for line in mine[u]:
                    if u == DFLT:
                        self.assertIn(" @@theories/default projects/%s/" % u, line)
                        continue
                    self.assertIn(" theories/Shapes.vo theories/Images.vo projects/%s/" % u, line)
                    self.assertNotIn("@@theories/default", line)
                    self.assertNotIn("Premises", line)
            for block, other in (("semantics", "images"), ("images", "semantics")):
                with self.subTest(block=block):
                    name_harness_model(t, blocks=(block,))
                    r, calls = self._check_units(t, tl, UNITS=" ".join(units), PROOF_UNITS='""')
                    self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                    self.assertIn("oft.unitmodel: %s: names %s and no %s" % (OWN_YAML, block, other), r.stderr)
                    self.assertIn("so none is checked", r.stderr)
                    self.assertEqual(calls, "")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_sibling_at_its_own_model_is_mounted_as_its_filtered_copy(self):
        """OSSV-775 plan, D6 (R3 of OSSV-775), on the shared fixture: every view of pub/sib holds pub/own's
        harness.yaml, which names a model, as the filtered copy unitpaths writes (--siblings-to: its text less its two
        blocks and the blank and comment lines directly above them, unitmodel.strip_model), the text keys._project
        digests, and never the tree's; pub/own's own view holds its harness.yaml whole, from the tree, in its statement
        folder; and pub/sib's harness.yaml, which names none, is mounted whole from the tree in both.  The bytes are
        those the containers were given (FAKE_DOCKER_KEEP).  python3 -m oft.unitpaths without --siblings-to refuses a
        view with such a sibling, naming the file, so that no caller mounts the tree's copy."""
        with self.prepared("ready") as t:
            text = t.read(OWN_YAML)
            pub_fixture(t)
            whole = t.read(OWN_YAML)
            self.assertNotEqual(whole, text)
            self.assertEqual(unitmodel.strip_model(whole), text)
            tl = self.tools()
            keep = os.path.join(self.d.name, "kept")
            os.makedirs(keep)
            r, calls = self._check_units(t, tl, UNITS="%s %s" % (OWN, SIB), PROOF_UNITS='""', FAKE_DOCKER_KEEP=keep)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

            def seen(unit, rel):
                """What unit's build was given at /work/rel."""
                with open(os.path.join(keep, unit.replace("/", "__") + ".statements", rel), encoding="utf-8") as f:
                    return f.read()
            work = os.path.realpath(t.root)
            own, sib = docker_mounts(calls, OWN), docker_mounts(calls, SIB)
            self.assertRegex(sib["/work/%s:ro" % OWN_YAML], r"/check-units\.\w+/siblings/%s\Z" % re.escape(OWN_YAML))
            self.assertEqual(own["/work/%s:ro" % OWN_YAML], os.path.join(work, OWN_YAML))
            for unit in (own, sib):
                self.assertEqual(unit["/work/%s:ro" % SIB_YAML], os.path.join(work, SIB_YAML))
            self.assertEqual(seen(SIB, OWN_YAML), text)
            self.assertEqual(seen(OWN, OWN_YAML), whole)
            self.assertEqual(seen(OWN, SIB_YAML), seen(SIB, SIB_YAML))
            self.assertEqual(seen(SIB, SIB_YAML), t.read(SIB_YAML))
            # the command line: without --siblings-to it refuses the view; with it, it writes the copy and lists the
            # path, whose mount is the copy
            env = dict(os.environ, PYTHONPATH=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(
                __file__)))), PYTHONDONTWRITEBYTECODE="1")
            argv = [sys.executable, "-m", "oft.unitpaths", "--root", t.root, "--part", "findings"]
            done = subprocess.run(argv + [SIB], capture_output=True, text=True, env=env)
            self.assertNotEqual(done.returncode, 0)
            self.assertIn("%s may name a model" % OWN_YAML, done.stderr)
            self.assertIn("give --siblings-to DIR", done.stderr)
            self.assertEqual(done.stdout, "")
            copies = os.path.join(self.d.name, "copies")
            done = subprocess.run(argv + ["--siblings-to", copies, SIB], capture_output=True, text=True, env=env)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn(OWN_YAML, done.stdout.splitlines())
            with open(os.path.join(copies, OWN_YAML), encoding="utf-8") as f:
                self.assertEqual(f.read(), text)
            self.assertEqual(sorted(os.path.relpath(os.path.join(dp, n), copies) for dp, _d, fs in os.walk(copies)
                                    for n in fs), [OWN_YAML])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_builds_a_per_project_proof_library_by_these_tools_rule(self):
        """The same in the per-project layout (review F2): the library is projects/<p>/<h>/proofs/lib/, and its view's
        proofs folder is a read-only mount too, so check-units.sh writes this tool's lib/dune there before the view;
        the check loads the unit's facts in its view (--facts-from) with that library (Tree.proof_libs, review F3)."""
        rel = "projects/zlib/checksum_fuzzer/proofs/lib/dune"
        with self.prepared("library") as t:
            self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertFalse(os.path.lexists(t.path("proofs/zlib/checksum_fuzzer")))
            want = t.read(rel)
            t.write(rel, want + "(rule (targets Base.vo) (action (copy x Base.vo)))\n")
            tl = self.tools()
            r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer", PROOF_UNITS='"zlib/checksum_fuzzer"')
            self.assertIn("%s: written as these tools render it, before the view is made" % rel, r.stdout,
                          r.stdout + r.stderr)
            self.assertEqual(t.read(rel), want)
            run = next(l for l in calls.splitlines() if "zlib/checksum_fuzzer --parts" in l)
            self.assertIn(":/work/projects/zlib/checksum_fuzzer/proofs:ro ", run)
            self.assertNotIn("/work/proofs/", run)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts zlib/checksum_fuzzer "
                          "--parts statements,proofs\n", calls)
            self.assertIn("dune build", tl.calls())
            self.assertIn("projects/zlib/checksum_fuzzer/proofs/plain_halts: proves zlib/checksum_fuzzer/"
                          "plain_halts", r.stdout)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_mounts_the_shared_proof_library_for_a_unit_that_opts_in(self):
        """The view of a unit whose proofs opt in to the shared proof library mounts common/, and
        check-units.sh writes the unit's lib/dune with that library's theory before the view, as the check renders
        it; the check in the view passes, its wrappers mapping the library."""
        lib = "proofs/zlib/checksum_fuzzer/lib/dune"
        with tree() as t:
            self.ready(t)
            self._two_proofs_and_a_library(t)
            self._opt_in(t)
            want = t.read(lib)
            self.assertIn(" %s " % self.COMMON_MOD, want)
            t.write(lib, want.replace(" " + self.COMMON_MOD, ""))
            tl = self.tools()
            r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer", PROOF_UNITS='"zlib/checksum_fuzzer"')
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("%s: written as these tools render it, before the view is made" % lib, r.stdout,
                          r.stdout + r.stderr)
            self.assertEqual(t.read(lib), want)
            mounts = dict(reversed(m.split(":", 1)) for m in re.findall(r"-v (\S+)", next(
                l for l in calls.splitlines() if "zlib/checksum_fuzzer --parts" in l)))
            self.assertEqual(mounts.get("/work/common:ro"), os.path.join(os.path.realpath(t.root), "common"))
            self.assertIn("proofs/zlib/checksum_fuzzer/plain_halts: proves zlib/checksum_fuzzer/plain_halts", r.stdout)

    def test_loadpath_maps_the_tree_s_core(self):
        """In a tree whose release.yaml names another namespace, the statements are loaded under it: the core as
        <namespace>.Core and the harness as harness.yaml's rocq, whether the check loads the tree or reads the unit's
        facts from --facts-to's file (which carries the release's names, as a view holds no release.yaml)."""
        unit = "zlib/checksum_fuzzer"
        want = ["-Q", "/b/theories", "OSSVerify.Core", "-Q", "/b/projects/zlib/checksum_fuzzer",
                "OSSVerify.zlib.checksum_fuzzer"]
        with tree(render=False) as t:
            rename_namespace(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual(check._loadpath("/b", facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]),
                             want)
            d = os.path.join(self.d.name, "facts")
            rc, out = run(check.run, t.root, [unit], facts_to=d)
            self.assertEqual(rc, 0, out)
            h = facts.load_unit(t.root, yamlio.load_file(check.facts_file(d, unit)), unit, ["statements", "proofs"])
            self.assertEqual(check._loadpath("/b", h), want)
            self.assertEqual((h.tree.namespace, h.tree.opam_stem), ("OSSVerify", "oss-verify"))


class CheckLibraries(CheckCase, unittest.TestCase):
    """check-units.sh on a proof library under a renamed namespace and in a read-only view, the facts of a per-project
    unit, rocqchk on the statements, the published binaries a check is asked for, and a harness library built once."""

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_checks_a_renamed_per_project_unit(self):
        """check-units.sh on a tree whose release.yaml names another namespace: step 1b writes the proof library's
        dune in the new names, the view's dune-project keeps the new packages, the facts carry the names into the
        view, and every tool call names the new namespace and never the old one."""
        rel = "projects/zlib/checksum_fuzzer/proofs/lib/dune"
        with self.prepared("ready") as t:
            rename_namespace(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self._two_proofs_and_a_library(t)
            self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
            self.assertEqual(t.generate(), 0, t.last_output)
            want = t.read(rel)
            self.assertIn("(name OSSVerify.Proofs.zlib.checksum_fuzzer.lib)", want)
            self.assertIn("(package rocq-oss-verify-zlib-proofs)", want)
            t.write(rel, want + "(rule (targets Base.vo) (action (copy x Base.vo)))\n")
            tl = self.tools()
            r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer", PROOF_UNITS='"zlib/checksum_fuzzer"')
            self.assertIn("%s: written as these tools render it, before the view is made" % rel, r.stdout,
                          r.stdout + r.stderr)
            self.assertEqual(t.read(rel), want)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("projects/zlib/checksum_fuzzer/proofs/plain_halts: proves zlib/checksum_fuzzer/"
                          "plain_halts", r.stdout)
            self.assertIn("OSSVerify.Core", tl.calls())
            self.assertNotIn("OssFuzzTheorems", tl.calls())

    def test_facts_from_loads_a_per_project_unit_with_its_proof_library(self):
        """load_unit takes the unit's layout from the view, which holds that unit alone, and its proof library from
        it (review F3): in a ported tree, the library is the per-project one, and the facts --facts-to wrote match."""
        with self.prepared("rendered") as t:
            self._two_proofs_and_a_library(t)
            self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
            self.assertEqual(t.generate(), 0, t.last_output)
            d = os.path.join(self.d.name, "facts")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], facts_to=d)
            self.assertEqual(rc, 0, out)
            data = yamlio.load_file(os.path.join(d, "zlib", "checksum_fuzzer.yaml"))
            h = facts.load_unit(t.root, data, "zlib/checksum_fuzzer", ["statements", "proofs"])
            self.assertEqual(h.tree.unit_layout("zlib/checksum_fuzzer"), "new")
            self.assertEqual(h.tree.proof_libs, {"zlib/checksum_fuzzer": "projects/zlib/checksum_fuzzer/proofs/lib"})
            self.assertEqual(sorted(h.statements[s].proof.path for s in h.statements if h.statements[s].proof),
                             ["projects/zlib/checksum_fuzzer/proofs/plain_halts",
                              "projects/zlib/checksum_fuzzer/proofs/plain_halts_may_fail"])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_check_units_builds_a_proof_library_by_these_tools_rule_in_a_read_only_view(self):
        """A tree whose lib/dune other tools rendered (a maintainer's change to the template), checked as a merge
        queue group or a push checks it, where pr.yml renders nothing first: the view mounts the unit's proofs/
        read-only, so check-units.sh writes these tools' lib/dune on the host before the view is made, and the proofs
        pass with this tool's rule.  A lib/dune that is a symbolic link is not written through: the check refuses it."""
        rel = "proofs/zlib/checksum_fuzzer/lib/dune"
        with self.prepared("library") as t:
            want = t.read(rel)
            t.write(rel, want + "(rule (targets Base.vo) (action (copy x Base.vo)))\n")
            tl = self.tools()
            r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer", PROOF_UNITS='"zlib/checksum_fuzzer"')
            self.assertIn("%s: written as these tools render it, before the view is made" % rel, r.stdout,
                          r.stdout + r.stderr)
            self.assertEqual(t.read(rel), want)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts zlib/checksum_fuzzer "
                          "--parts statements,proofs\n", calls)
            self.assertIn("dune build", tl.calls())
            self.assertNotIn("%s: written as this oft generate renders it" % rel, r.stdout)
        self.d.cleanup()
        self.d = tempfile.TemporaryDirectory()
        with self.prepared("library") as t:
            outside = os.path.join(self.d.name, "outside-dune")
            with open(outside, "w") as f:
                f.write("(rule)\n")
            os.remove(t.path(rel))
            os.symlink(outside, t.path(rel))
            tl = self.tools()
            r, calls = self._check_units(t, tl, UNITS="zlib/checksum_fuzzer", PROOF_UNITS='"zlib/checksum_fuzzer"')
            self.assertNotEqual(r.returncode, 0, r.stdout + r.stderr)
            with open(outside) as f:
                self.assertEqual(f.read(), "(rule)\n", "lib/dune written through its symbolic link")
            self.assertNotIn("written as these tools render it", r.stdout)
            self.assertIn("%s: a proof library holds no symbolic link" % rel, r.stdout, r.stdout + r.stderr)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_statements_with_rocqchk(self):
        with self.prepared("ready") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements", rocqchk=True)
            self.assertEqual(rc, 0, out)
            self.assertIn("OssFuzzTheorems.zlib.checksum_fuzzer.Characterise", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_an_axiom_outside_the_allowlist(self):
        with self.prepared("ready") as t:
            self.tools(extra_axiom="Top.cheat")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements", rocqchk=True)
            self.assertEqual(rc, 1)
            self.assertIn("axioms outside the allowlist: Top.cheat", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_unsafe_fixpoints(self):
        with self.prepared("ready") as t:
            self.tools(unsafe="Top.loop")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements", rocqchk=True)
            self.assertEqual(rc, 1)
            self.assertIn("rocqchk failed", out)

    def test_binaries_not_fetched(self):
        with self.prepared("rendered") as t:
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("run ./oft fetch zlib", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_proofs_run_refuses_a_binary_that_is_not_the_pinned_one(self):
        """OSSV-462.  `--parts proofs` with no statements part compared nothing with harness.yaml, so
        the build cluster's split per-proof jobs (`--parts proofs --statements S`) compiled the images of whatever ELF the
        staged archive held, and dune, which reads no hash, let that pass."""
        with self.prepared("proof") as t:
            tl = self.tools()
            rel = self._another_commits_binary(t)
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("%s: does not match its SHA-256 in harness.yaml\n" % rel, out)
            self.assertIn("FAIL %s: the binaries are missing or do not match (run ./oft fetch zlib)\n" % self.ZLIB,
                          out)
            self.assertNotIn("dune build", tl.calls(), "the unit compiled nothing")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_proofs_run_passes_on_the_binaries_the_tree_pins(self):
        """The same run on the archive this tree pins: the check goes through and the proof is checked."""
        with self.prepared("proof") as t:
            self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs")
            self.assertEqual(rc, 0, out)
            self.assertNotIn("does not match its SHA-256", out)
            self.assertIn("proofs/zlib/checksum_fuzzer/plain_halts: proves zlib/checksum_fuzzer/plain_halts", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_statements_and_proofs_run_refuses_it_before_the_statements_compile(self):
        """The part set that did compare them refused only in its statements step, and the proofs of the unit
        compiled after it; now the unit is refused before anything of it is built."""
        with self.prepared("proof") as t:
            tl = self.tools()
            rel = self._another_commits_binary(t)
            rc, out = run(check.run, t.root, [self.ZLIB], parts="statements,proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("%s: does not match its SHA-256 in harness.yaml\n" % rel, out)
            self.assertIn("FAIL %s: the binaries are missing or do not match (run ./oft fetch zlib)\n" % self.ZLIB,
                          out)
            self.assertNotIn("FAIL statements:", out, "the unit is refused before its statements step")
            self.assertNotIn("dune build", tl.calls(), "the unit compiled nothing")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_statements_and_proofs_run_passes_on_the_binaries_the_tree_pins(self):
        with self.prepared("proof") as t:
            self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="statements,proofs")
            self.assertEqual(rc, 0, out)
            self.assertNotIn("does not match its SHA-256", out)
            self.assertIn("projects/zlib/checksum_fuzzer: statements compiled", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_split_proof_process_refuses_it_too_with_the_facts_of_the_unit(self):
        """The build cluster's split runs each statement's proof in a process of its own, with --facts-from; the pins come
        from the harness.yaml the facts were written from, so that process refuses the wrong binary as well."""
        with self.prepared("library") as t:
            self.tools()
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB], facts_to=d)[0], 0)
            rel = self._another_commits_binary(t)
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", statements=["plain_halts"], facts_from=d)
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("%s: does not match its SHA-256 in harness.yaml\n" % rel, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_findings_run_is_not_asked_for_the_published_binaries(self):
        """findings runs the unpatched binaries and checks each against unpatched.yaml itself (check_finding); its
        view holds no projects/<p>/bin, so the published pins are not its to answer for."""
        with self.prepared("ready") as t:
            self.tools()
            self._another_commits_binary(t)
            rc, out = run(check.run, t.root, [self.ZLIB], parts="findings")
            self.assertNotIn("does not match its SHA-256 in harness.yaml", out)
            self.assertNotIn("the binaries are missing or do not match", out)
            self.assertIn("nothing to check for parts findings", out)
            self.assertEqual(rc, 1, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_harness_library_is_built_once_by_dune_and_is_on_every_load_path(self):
        with self.prepared("library") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 0, out)
            self.assertIn("proofs/zlib/checksum_fuzzer/lib: 0 of 2 library targets compiled", out)
            calls = tl.calls().splitlines()
            builds = [c for c in calls if c.startswith("dune build") and "/lib/" in c]
            self.assertEqual(len(builds), 1, "the library is built once for two proofs")
            self.assertTrue(builds[0].endswith(" proofs/zlib/checksum_fuzzer/lib/Base.vo"
                                               " proofs/zlib/checksum_fuzzer/lib/Sub/Deep.vo"), builds[0])
            self.assertFalse([c for c in calls if c.startswith("rocq compile") and "/lib/" in c.split()[-1]],
                             "no library file is compiled outside dune")
            mapping = "-Q %s %s" % (t.path("_build", "default", "proofs", "zlib", "checksum_fuzzer", "lib"),
                                    self.LIB_MOD)
            users = [c for c in calls if c.startswith("rocq compile") and c.endswith(("/Proof.v", "/Wrapper.v"))]
            self.assertEqual(len(users), 2, "two wrappers compiled; dune built the proofs")
            proofs = [c for c in calls if c.startswith("dune build") and "/plain_halts" in c]
            self.assertEqual(len(proofs), 1, "one dune build of both proof directories")
            for c in users:
                self.assertIn(mapping, c)
            self.assertNotIn("rocqchk", tl.calls(), "rocqchk runs only when asked")


class CheckProofs(CheckCase, unittest.TestCase):
    """The proofs of a unit: in processes of their own (--proof-jobs), --statements and --lib, what a proof library
    and the folders above it may hold, rocqchk over a harness's proofs, and a library that does not compile."""

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_proof_jobs_check_each_statement_in_a_process_of_its_own_after_one_library_build(self):
        with self.prepared("library") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs", proof_jobs=2)
            self.assertEqual(rc, 0, out)
            self.assertIn("zlib/checksum_fuzzer: 2 statement(s) with a proof, each in a process of its own, 2 at a "
                          "time", out)
            calls = tl.calls().splitlines()
            # dune runs four times, all in this process: the statements, the statements again before the library
            # (compile_lib; nothing to do after the first), the library, then the proof directories; a statement's
            # process runs none
            builds = [c for c in calls if c.startswith("dune build")]
            self.assertEqual(len(builds), 4, calls)
            # compile_lib's statements build is check_statements' own, width and targets alike
            self.assertEqual(builds[1].split(" short ", 1)[1], builds[0].split(" short ", 1)[1])
            self.assertEqual(len([c for c in calls if c.startswith("dune build") and "/lib/" in c]), 1, calls)
            users = [c for c in calls if c.startswith("rocq compile") and c.endswith(("/Proof.v", "/Wrapper.v"))]
            self.assertEqual(len(users), 2, "two wrappers compiled; dune built the proofs")
            for c in users:
                self.assertIn("-Q %s %s" % (self._lib_dir(t), self.LIB_MOD), c)
            lines = out.splitlines()
            for s in ("plain_halts", "plain_halts_may_fail"):
                # the statement's own line, at the start of a line of this run's output, not only inside its log
                self.assertIn("proofs/zlib/checksum_fuzzer/%s: proves zlib/checksum_fuzzer/%s; assumptions: 1 axioms, "
                              "all allowed" % (s, s), lines)
            self.assertIn("oft check: 3 step(s) passed, 0 failed", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_proof_jobs_hand_each_process_the_build_of_a_new_layout_library(self):
        with self.prepared("ported") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs", proof_jobs=2)
            self.assertEqual(rc, 0, out)
            self.assertIn("zlib/checksum_fuzzer: 2 statement(s) with a proof, each in a process of its own, 2 at a "
                          "time", out)
            calls = tl.calls().splitlines()
            # dune runs four times, all in this process: the statements, the statements again before the library
            # (compile_lib), the library, then the proof directories; a statement's process runs none
            self.assertEqual(len([c for c in calls if c.startswith("dune build")]), 4, calls)
            builds = [c for c in calls if c.startswith("dune build") and "/lib/" in c]
            self.assertEqual(len(builds), 1, calls)
            self.assertTrue(builds[0].endswith(" %s/Base.vo %s/Sub/Deep.vo" % (self.NEW_LIB, self.NEW_LIB)), builds[0])
            users = [c for c in calls if c.startswith("rocq compile") and c.endswith(("/Proof.v", "/Wrapper.v"))]
            self.assertEqual(len(users), 2, "two wrappers compiled; dune built the proofs")
            for c in users:
                self.assertIn("-Q %s %s" % (self._lib_dir(t, ported=True), self.LIB_MOD), c)
            lines = out.splitlines()
            for s in ("plain_halts", "plain_halts_may_fail"):
                self.assertIn("projects/zlib/checksum_fuzzer/proofs/%s: proves zlib/checksum_fuzzer/%s; assumptions: 1 "
                              "axioms, all allowed" % (s, s), lines)
            self.assertIn("oft check: 3 step(s) passed, 0 failed", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_proof_jobs_a_statement_whose_process_does_not_prove_it_fails(self):
        with self.prepared("library") as t:
            self.tools(wrapper_fails=True)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", proof_jobs=2)
            self.assertEqual(rc, 1, out)
            for s in ("plain_halts", "plain_halts_may_fail"):
                self.assertRegex(out, r"(?m)^FAIL proofs/zlib/checksum_fuzzer/%s: its process exited 1 \(see " % s)
            self.assertIn("oft check: 0 step(s) passed, 2 failed", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_proof_jobs_a_statement_passes_only_on_exit_0_and_its_own_line(self):
        """A statement's process stands in for `python3 -m oft.check`: it prints the statement's own line or not, then
        exits 0, exits 1 or is killed.  Only the line and exit 0 together pass it."""
        stub = os.path.join(self.d.name, "stub-python")
        with open(stub, "w") as f:
            f.write('#!/bin/sh\nunit="" s=""; prev=""\nfor a in "$@"; do\n'
                    '  case "$prev" in --statements) s="$a" ;; esac\n'
                    '  case "$a" in */*) [ -z "$unit" ] && [ "$prev" != --root ] && [ "$prev" != --lib ] && '
                    '[ "$prev" != --allowed ] && unit="$a" ;; esac; prev="$a"; done\n'
                    'line="proofs/$unit/$s: proves $unit/$s; assumptions: 1 axioms, all allowed"\n'
                    'case "$STUB_MODE" in\n'
                    '  pass) echo "$line"; exit 0 ;;\n  silent) echo "compiled"; exit 0 ;;\n'
                    '  line1) echo "$line"; exit 1 ;;\n  killed) echo "$line"; kill -9 $$ ;;\nesac\n')
        os.chmod(stub, 0o755)
        with self.prepared("library") as t:
            self.tools()
            for mode, rc_want, why in (("pass", 0, None), ("silent", 1, "its process exited 0 without check_proof's "
                                       "line for zlib/checksum_fuzzer/%s"), ("line1", 1, "its process exited 1"),
                                       ("killed", 1, "its process was ended by signal 9")):
                with self.subTest(mode=mode), mock.patch.object(check.sys, "executable", stub), \
                        mock.patch.dict(os.environ, {"STUB_MODE": mode}):
                    rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", proof_jobs=2)
                    self.assertEqual(rc, rc_want, out)
                    for s in ("plain_halts", "plain_halts_may_fail"):
                        claim = ("proofs/zlib/checksum_fuzzer/%s: proves zlib/checksum_fuzzer/%s; assumptions: 1 "
                                 "axioms, all allowed" % (s, s))
                        if why is None:
                            self.assertIn(claim, out.splitlines())
                        else:
                            self.assertNotIn(claim, out.splitlines(), "only inside the process's echoed log")
                            self.assertIn("FAIL proofs/zlib/checksum_fuzzer/%s: %s (see " % (s, why.replace(
                                "%s", s)), out)
                    self.assertIn("oft check: %s" % ("2 step(s) passed, 0 failed" if why is None else
                                                     "0 step(s) passed, 2 failed"), out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_proof_jobs_a_library_that_does_not_build_fails_each_proof_and_starts_no_process(self):
        with self.prepared("library") as t:
            tl = self.tools(dune_fails_on="/lib/")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", proof_jobs=2)
            self.assertEqual(rc, 1)
            self.assertEqual(out.count("proofs/zlib/checksum_fuzzer/lib: does not compile"), 2, out)
            self.assertNotIn("each in a process of its own", out)
            self.assertNotIn("Wrapper.v", tl.calls())

    def test_a_claim_counts_only_for_its_own_statement_and_verb(self):
        st = types.SimpleNamespace(id="p/h/plain_halts", proof=types.SimpleNamespace(path="proofs/p/h/plain_halts",
                                                                                      refutes=False))
        line = "proofs/p/h/plain_halts: proves p/h/plain_halts; assumptions: 3 axioms, all allowed"
        self.assertEqual(check.proof_claim(st, "x\n%s\nok\n" % line), line)
        self.assertEqual(check.proof_claim(st, "proofs/p/h/plain_halts: proves p/h/plain_halts (1 # 2); assumptions: "
                                               "3 axioms, all allowed"), "proofs/p/h/plain_halts: proves "
                         "p/h/plain_halts (1 # 2); assumptions: 3 axioms, all allowed")
        # lines end only at "\n": a carriage return or U+2028 cannot cut a FAIL line into a claim
        for text in (line.replace("proves", "refutes"), "  | " + line, line + " but not", line.replace(
                "plain_halts;", "plain_halts_may_fail;"), "FAIL " + line, "", "FAIL x\r" + line, "FAIL x\u2028" + line):
            with self.subTest(text=text):
                self.assertIsNone(check.proof_claim(st, text))

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_statements_names_only_statements_with_a_proof(self):
        with self.prepared("proof") as t:
            self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"])
            self.assertEqual(rc, 0, out)
            self.assertIn("oft check: 1 step(s) passed, 0 failed", out)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs",
                          statements=["plain_halts", "plain_halts_may_fail"])
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("FAIL zlib/checksum_fuzzer: --statements names plain_halts_may_fail, which has no proof "
                          "here", out)
            for kw in ({"parts": "statements,proofs"}, {"units": ["zlib/checksum_fuzzer", "zlib/api-driver"]}):
                with self.subTest(kw=kw):
                    args = dict({"parts": "proofs", "units": ["zlib/checksum_fuzzer"]}, **kw)
                    rc, out = run(check.run, t.root, args["units"], parts=args["parts"], statements=["plain_halts"])
                    self.assertEqual(rc, 1, out)
                    self.assertIn("--statements, --lib and --proofs-built check the proofs of one unit", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_lib_is_used_only_when_it_holds_the_library_s_own_sources(self):
        with self.prepared("library") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 0, out)
            libdir = self._lib_dir(t)
            open(tl.log, "w").close()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"],
                          lib=libdir, proofs_built=True)
            self.assertEqual(rc, 0, out)
            self.assertNotIn("dune build", tl.calls(), "a library given by --lib, and proofs built, are not built again")
            self.assertIn("-Q %s %s" % (libdir, self.LIB_MOD), tl.calls())
            t.write("proofs/zlib/checksum_fuzzer/lib/Sub/Deep.v", "Definition two := 3.\n")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"],
                          lib=libdir)
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("FAIL proofs/zlib/checksum_fuzzer/plain_halts: --lib names %s, whose .v files are not those "
                          "of proofs/zlib/checksum_fuzzer/lib" % libdir, out)
            # the same sources in another directory are not this checkout's build of the library
            t.write("proofs/zlib/checksum_fuzzer/lib/Sub/Deep.v", "Definition two := 2.\n")
            other = os.path.join(self.d.name, "other-lib")
            shutil.copytree(libdir, other)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"],
                          lib=other)
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("--lib names %s, which is not this checkout's build of its proof library" % other, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_lib_of_a_new_layout_harness_is_only_this_checkout_s_build_of_its_library(self):
        with self.prepared("ported") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 0, out)
            libdir = self._lib_dir(t, ported=True)
            open(tl.log, "w").close()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"],
                          lib=libdir, proofs_built=True)
            self.assertEqual(rc, 0, out)
            self.assertNotIn("dune build", tl.calls(), "a library given by --lib, and proofs built, are not built again")
            self.assertIn("-Q %s %s" % (libdir, self.LIB_MOD), tl.calls())
            # a build where the old layout kept the library (one made before the port) is not where this checkout
            # builds it
            old = self._lib_dir(t)
            shutil.copytree(libdir, old)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"],
                          lib=old)
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("FAIL projects/zlib/checksum_fuzzer/proofs/plain_halts: --lib names %s, which is not this "
                          "checkout's build of its proof library (%s)" % (old, libdir), out)
            t.write(self.NEW_LIB + "/Sub/Deep.v", "Definition two := 3.\n")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"],
                          lib=libdir)
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("FAIL projects/zlib/checksum_fuzzer/proofs/plain_halts: --lib names %s, whose .v files are "
                          "not those of %s" % (libdir, self.NEW_LIB), out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_lib_for_a_harness_with_no_library_names_where_its_layout_keeps_one(self):
        for ported, folder in ((False, "proofs/zlib/checksum_fuzzer"), (True, "projects/zlib/checksum_fuzzer/proofs")):
            self.d.cleanup()
            self.d = tempfile.TemporaryDirectory()
            with self.subTest(ported=ported), self.prepared("proof") as t:
                if ported:
                    port_layout(t)
                tl = self.tools()
                lib = os.path.join(self.d.name, "lib")
                os.makedirs(lib)
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", statements=["plain_halts"],
                              lib=lib)
                self.assert_void(rc, out, "COMPILED 0")
                self.assertIn("FAIL %s/plain_halts: --lib names %s, but projects/zlib/checksum_fuzzer has no proof "
                              "library (%s/lib)" % (folder, lib, folder), out)
                self.assertNotIn("rocq compile", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_harness_library_with_a_build_file_of_its_own_is_refused(self):
        rel = "proofs/zlib/checksum_fuzzer/lib/Sub/dune"
        out = self._refused_with(rel, "(rule (targets Deep.vo) (action (copy x Deep.vo)))\n")
        self.assertIn("%s: a proof library holds no build file but lib/dune" % rel, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_harness_library_with_a_dune_file_variant_is_refused(self):
        rel = "proofs/zlib/checksum_fuzzer/lib/dune-file"
        self.assertIn("%s: a proof library holds no build file but lib/dune" % rel, self._refused_with(rel, "(rule)\n"))

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_build_file_above_a_harness_library_is_refused(self):
        # (subdir lib ...) or (env (_ (binaries ... as rocq))) there would reach the library's rules
        for rel in ("proofs/zlib/checksum_fuzzer/dune", "proofs/zlib/dune-file", "proofs/dune", "dune"):
            with self.subTest(rel=rel):
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                out = self._refused_with(rel, "(subdir lib (rule (targets Base.vo) (action (copy x Base.vo))))\n")
                self.assertIn("%s: no directory above a proof library holds a build file" % rel, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_new_layout_library_accepts_the_barrier_and_the_statement_dune_above_it(self):
        with self.prepared("ported") as t:
            self.assertEqual(t.read("projects/zlib/checksum_fuzzer/proofs/dune"), generate.barrier_dune())
            h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
            self.assertEqual(t.read("projects/zlib/checksum_fuzzer/dune"), generate.harness_dune(h))
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 0, out)
            self.assertIn("%s: 0 of 2 library targets compiled" % self.NEW_LIB, out)
            calls = tl.calls().splitlines()
            builds = [c for c in calls if c.startswith("dune build") and "/lib/" in c]
            self.assertEqual(len(builds), 1, "the library is built once for two proofs")
            self.assertTrue(builds[0].endswith(" %s/Base.vo %s/Sub/Deep.vo" % (self.NEW_LIB, self.NEW_LIB)), builds[0])
            mapping = "-Q %s %s" % (t.path("_build", "default", self.NEW_LIB), self.LIB_MOD)
            users = [c for c in calls if c.startswith("rocq compile") and c.endswith(("/Proof.v", "/Wrapper.v"))]
            self.assertEqual(len(users), 2, "two wrappers compiled; dune built the proofs")
            for c in users:
                self.assertIn(mapping, c)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_new_layout_library_refuses_a_changed_barrier(self):
        # (subdir lib ...) added there would reach the library's rules
        rel = "projects/zlib/checksum_fuzzer/proofs/dune"
        out = self._refused_with(rel, "(subdir lib (rule (targets Base.vo) (action (copy x Base.vo))))\n", ported=True,
                                 mode="a")
        self.assertIn("%s: differs from its rendering (run ./oft generate)" % rel, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_new_layout_library_refuses_a_changed_statement_dune(self):
        rel = "projects/zlib/checksum_fuzzer/dune"
        out = self._refused_with(rel, "(subdir proofs/lib (rule (targets Base.vo) (action (copy x Base.vo))))\n",
                                 ported=True, mode="a")
        self.assertIn("%s: differs from its rendering (run ./oft generate)" % rel, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_new_layout_library_refuses_another_build_file_above_it(self):
        for rel in ("projects/zlib/checksum_fuzzer/proofs/dune-file", "projects/zlib/checksum_fuzzer/dune-project",
                    "projects/zlib/dune", "projects/dune-workspace", "dune"):
            with self.subTest(rel=rel):
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                out = self._refused_with(rel, "(subdir lib (rule (targets Base.vo) (action (copy x Base.vo))))\n",
                                         ported=True)
                self.assertIn("%s: no directory above a proof library holds a build file" % rel, out)

    COMMON_REFUSALS = {
        "a changed dune file": ("common/dune", "; changed\n", "a",
                                "common/dune: differs from its rendering (run ./oft generate)"),
        "a build file below it": ("common/Sub/dune", "(rule (targets X.vo) (action (copy x X.vo)))\n", "w",
                                  "common/Sub/dune: the shared proof library holds no build file but common/dune"),
        "a dune file variant": ("common/dune-file", "(rule)\n", "w",
                                "common/dune-file: the shared proof library holds no build file but common/dune"),
    }

    # what the scan of lint's proofs rule refuses in a .v file of common/, which oft check runs on each one for a fuzz
    # target that opts in (check._guard_common, proofrule.scan_proof): the cases of the mlmodule probe, and a file that
    # is not text.  Each refusal but the last ends with RULE_NOTE.
    RULE_NOTE = (" (the scan of oft lint's proofs rule, which oft check runs on every .v file of the shared proof "
                 "library common/)")
    COMMON_RULE_REFUSALS = {
        "a plugin": ("common/Tiny.v", 'Declare ML Module "rocq-runtime.plugins.ltac".\n', "a",
                     "common/Tiny.v:2: 'Declare ML Module' is not allowed in a proof"),
        "a Load in a folder below": ("common/Sub/L.v", 'Load "x".\n', "w",
                                     "common/Sub/L.v:1: 'Load' is not allowed in a proof"),
        "a Redirect": ("common/Tiny.v", 'Redirect "out" Print tiny.\n', "a",
                       "common/Tiny.v:2: 'Redirect' is not allowed in a proof"),
        "an Extraction to a file": ("common/Tiny.v", 'Extraction "out" tiny.\n', "a",
                                    "common/Tiny.v:2: 'Extraction' is not allowed in a proof"),
        "an Add LoadPath": ("common/Tiny.v", 'Add LoadPath "x" as X.\n', "a",
                            "common/Tiny.v:2: 'Add LoadPath' is not allowed in a proof"),
        "a ReadFileBytes": ("common/Tiny.v", 'Definition b := ReadFileBytes "x".\n', "a",
                            "common/Tiny.v:2: 'ReadFileBytes' is not allowed in a proof"),
        "a file that is not text": ("common/Bin.v", "Definition z := 0.\0\n", "w",
                                    "common/Bin.v: a Rocq file of the shared proof library that is not read as text"),
    }

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_library_build_refuses_a_shared_proof_library_with_another_build_file(self):
        for case, (rel, text, mode, want) in self.COMMON_REFUSALS.items():
            with self.subTest(case=case):
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                self.assertIn(want, self._refused_with(rel, text, mode=mode, common=True))

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_library_build_holds_each_file_of_the_shared_proof_library_to_the_proofs_rule(self):
        """No gate's proof split runs lint on common/, so oft check runs the scan of lint's proofs rule on each of its
        .v files for a fuzz target that opts in: a plugin, a file effect or a file that is not text there voids the
        library's build, as its guard's other refusals do, and nothing is built.  Every finding is named, in one
        refusal."""
        for case, (rel, text, mode, want) in self.COMMON_RULE_REFUSALS.items():
            with self.subTest(case=case):
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                out = self._refused_with(rel, text, mode=mode, common=True)
                self.assertIn(want, out)
                if case != "a file that is not text":
                    self.assertIn(want + self.RULE_NOTE, out)
        self.d.cleanup()
        self.d = tempfile.TemporaryDirectory()
        with tree() as t:
            self.ready(t)
            self._two_proofs_and_a_library(t)
            self._opt_in(t)
            for i in range(check.COMMON_FINDINGS_SHOWN + 2):
                t.write("common/Many%02d.v" % i, "Axiom a%d : False.\n" % i)
            self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("common/Many00.v:1: 'Axiom' is not allowed in a proof; common/Many01.v:1:", out)
            self.assertIn(self.RULE_NOTE + "; and 2 more finding(s)", out)
            self.assertNotIn("common/Many10.v", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_proof_directory_build_holds_each_file_of_the_shared_proof_library_to_the_proofs_rule(self):
        """With no proof library, the proofs rule's refusal in common/ is each proof's FAIL, never VOID."""
        pd = "proofs/zlib/checksum_fuzzer/plain_halts"
        rel, text, mode, want = self.COMMON_RULE_REFUSALS["a plugin"]
        with tree() as t, self.four_cpus():
            self.ready(t)
            self._proof(t)
            self._opt_in(t, where=pd + "/Helper.v")
            t.write(rel, text, mode)
            tl = self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", statements=["plain_halts"])
            self._assert_guard_fail(rc, out, tl, [(pd, want + self.RULE_NOTE)])

    def _common_changes(self):
        """(change of a tree, what check says of it) for each way common/ can be missing or linked."""
        def linked_file(t):
            os.symlink(os.path.join("..", "theories", "Shapes.v"), t.path("common", "Link.v"))

        def linked_folder(t):
            shutil.rmtree(t.path("common"))
            os.symlink("theories", t.path("common"))
        return ((lambda t: shutil.rmtree(t.path("common")), "common: missing (run ./oft generate)"),
                (lambda t: os.remove(t.path("common", "dune")), "common/dune: missing (run ./oft generate)"),
                (linked_file, "common/Link.v: the shared proof library holds no symbolic link"),
                (linked_folder, "common: a symbolic link, not the shared proof library (run ./oft generate)"),
                # oft generate renders common/dune only while common/ holds a .v file (facts.Tree.has_common)
                (lambda t: os.remove(t.path("common", "Tiny.v")),
                 "common: holds no .v file, so the shared proof library is empty and no proof can use it"))

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_library_build_refuses_a_missing_or_linked_shared_proof_library(self):
        for change, want in self._common_changes():
            with self.subTest(want=want), tree() as t:
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                self.ready(t)
                self._two_proofs_and_a_library(t)
                self._opt_in(t)
                change(t)
                tl = self.tools()
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
                self.assert_void(rc, out, "COMPILED 0")
                self.assertIn(want, out)
                self.assertNotIn("dune build", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_unit_that_does_not_opt_in_reads_nothing_of_the_shared_proof_library(self):
        """Without the marker, no check of a unit reads common/: a build file below it, a changed common/dune, a
        missing, linked or empty common/ refuse nothing, and its lib/dune and the proofs' load path name no theory of
        it.  Each case changes a library of one file, common/Tiny.v, rendered."""
        changes = [(lambda t, r=rel, x=text, m=mode: t.write(r, x, m), case)
                   for case, (rel, text, mode, _want) in list(self.COMMON_REFUSALS.items())
                   + list(self.COMMON_RULE_REFUSALS.items())]
        changes += [(change, want) for change, want in self._common_changes()]
        for change, case in changes:
            with self.subTest(case=case), tree() as t:
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                self.ready(t)
                self._two_proofs_and_a_library(t)
                t.write("common/Tiny.v", "Definition tiny := 0.\n")
                self.assertEqual(t.generate(), 0, t.last_output)
                self.assertTrue(os.path.isfile(t.path("common", "dune")))
                change(t)
                tl = self.tools()
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs")
                self.assertEqual(rc, 0, out)
                self.assertNotIn(self.COMMON_MOD, t.read("proofs/zlib/checksum_fuzzer/lib/dune"))
                self.assertEqual([c for c in tl.calls().splitlines() if self.COMMON_MOD in c], [])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_proof_directory_build_refuses_a_shared_proof_library_with_another_build_file(self):
        """With no proof library, the proof directories' build is the one that reads common/: the refusal is each
        proof's FAIL, never VOID, as the proof directory guard's is."""
        pd = "proofs/zlib/checksum_fuzzer/plain_halts"
        rel, text, mode, want = self.COMMON_REFUSALS["a build file below it"]
        with tree() as t, self.four_cpus():
            self.ready(t)
            self._proof(t)
            self._opt_in(t, where=pd + "/Helper.v")
            t.write(rel, text, mode)
            tl = self.tools()
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", statements=["plain_halts"])
            self._assert_guard_fail(rc, out, tl, [(pd, want)])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_wrapper_loads_the_shared_proof_library_when_the_unit_opts_in_and_dune_made_it(self):
        """A proof's wrapper maps the shared proof library under <namespace>.Common from root's _build when the unit's
        proofs opt in to it and dune made its folder there (a build that required a file of it; the stand-in dune
        makes none); a unit that does not opt in never maps it, and no statement's compile does."""
        for opted, made in ((False, False), (False, True), (True, False), (True, True)):
            with self.subTest(opted=opted, made=made), tree() as t:
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                self.ready(t)
                self._two_proofs_and_a_library(t)
                if opted:
                    self._opt_in(t)
                if made:
                    os.makedirs(t.path("_build", "default", "common"))
                tl = self.tools()
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs")
                self.assertEqual(rc, 0, out)
                self.assertEqual(self.COMMON_MOD in t.read("proofs/zlib/checksum_fuzzer/lib/dune"), opted)
                calls = tl.calls().splitlines()
                mapping = "-Q %s %s" % (t.path("_build", "default", "common"), self.COMMON_MOD)
                users = [c for c in calls if c.startswith("rocq compile") and c.endswith(("/Proof.v", "/Wrapper.v"))]
                self.assertEqual(len(users), 2, calls)
                for c in users:
                    self.assertEqual(mapping in c, opted and made, c)
                self.assertEqual([c for c in calls if c.startswith("rocq") and c not in users
                                  and self.COMMON_MOD in c], [])

    MARKER_REFUSALS = {
        "a marker no file needs": (
            lambda self, t: t.write(self.MARKER, ""),
            "proofs/zlib/checksum_fuzzer/uses-common: no Rocq file of proofs/zlib/checksum_fuzzer requires a module of "
            "OssFuzzTheorems.Common, the shared proof library, as `From OssFuzzTheorems.Common Require ...` or "
            "`Require OssFuzzTheorems.Common.<module>` does: delete it and run ./oft generate, or require the library "
            "in one of those forms"),
        # a From prefix above the library's theory can name the fuzz target's own lib/Common/Tiny.v, so it is no use
        "a marker whose only Require names a prefix above the library": (
            lambda self, t: self._opt_in(t, require="From OssFuzzTheorems Require Import Common.Tiny."),
            "proofs/zlib/checksum_fuzzer/uses-common: no Rocq file of proofs/zlib/checksum_fuzzer requires a module of "
            "OssFuzzTheorems.Common, the shared proof library, as `From OssFuzzTheorems.Common Require ...`"),
        "a Require with no marker": (
            lambda self, t: (self._opt_in(t), os.remove(t.path(self.MARKER))),
            "%s:1 requires OssFuzzTheorems.Common.Tiny, a module of OssFuzzTheorems.Common, the shared proof "
            "library: add the empty file proofs/zlib/checksum_fuzzer/uses-common and run ./oft generate"),
        "a marker that is a link": (
            lambda self, t: (self._opt_in(t), os.remove(t.path(self.MARKER)),
                             os.symlink(os.path.join("plain_halts", "proof.yaml"), t.path(self.MARKER))),
            "proofs/zlib/checksum_fuzzer/uses-common: not a regular file (the marker of a fuzz target whose proofs "
            "use OssFuzzTheorems.Common)"),
    }

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_library_build_holds_the_marker_to_a_require_of_the_shared_proof_library(self):
        """The marker decides the keys from a path alone, so oft check holds it to the proofs: a marker that no Rocq
        file of the proofs folder needs, and a Require of the library with no marker, void the library's build as
        its guard's refusals do; nothing is built."""
        for case, (change, want) in self.MARKER_REFUSALS.items():
            with self.subTest(case=case), tree() as t:
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                self.ready(t)
                self._two_proofs_and_a_library(t)
                change(self, t)
                tl = self.tools()
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
                self.assert_void(rc, out, "COMPILED 0")
                self.assertIn(want.replace("%s", self.USES), out)
                self.assertNotIn("dune build", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_proof_directory_build_holds_the_marker_to_a_require_of_the_shared_proof_library(self):
        """With no proof library, the same refusals are each proof's FAIL, never VOID."""
        pd = "proofs/zlib/checksum_fuzzer/plain_halts"
        for case, (change, want) in self.MARKER_REFUSALS.items():
            with self.subTest(case=case), tree() as t, self.four_cpus():
                self.d.cleanup()
                self.d = tempfile.TemporaryDirectory()
                self.ready(t)
                self._proof(t)
                with mock.patch.object(self, "USES", pd + "/Helper.v"):
                    change(self, t)
                    tl = self.tools()
                    rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs", statements=["plain_halts"])
                    self._assert_guard_fail(rc, out, tl, [(pd, want.replace("%s", self.USES))])

    def test_a_require_of_the_shared_proof_library_is_read_in_each_form(self):
        """proofrule.requires_in, which oft check reads a proofs folder with, counts only the two forms that can name
        nothing but the shared proof library: a From prefix that is its theory or under it, and a full name under it
        with no From prefix.  A From prefix above it (`From OSSVerify Require Common.X.`, which a fuzz target's own
        lib/Common/X.v can answer), a comment, a string, a partial name with no prefix, the theory's own name, another
        library named Common, a file of the build record and a path of skip are no Require of it."""
        theory = "OSSVerify.Common"
        named = {"From OSSVerify.Common Require Import X.": ("OSSVerify.Common.X", 1),
                 "Require OSSVerify.Common.X.": ("OSSVerify.Common.X", 1),
                 "From OSSVerify.Common.Sub Require X.": ("OSSVerify.Common.Sub.X", 1),
                 "From OSSVerify.Common Require Import (notations) X Y.": ("OSSVerify.Common.X", 1),
                 "Definition a := 0.\nRequire Import\n  OSSVerify.Common.X.": ("OSSVerify.Common.X", 2)}
        unnamed = ("(* From OSSVerify.Common Require Import X. *)", 'Definition s := "Require OSSVerify.Common.X.".',
                   "Require Import Common.X.", "From LinuxProcessSemantics.Common Require Import X.",
                   "From OSSVerify.CommonX Require Import X.", "Require OSSVerify.Core.Common.",
                   "From OSSVerify Require Import Common.", "Require OSSVerify.Common.",
                   "From OSSVerify Require Export Common.Sub.X.", "From OSSVerify Require Import Common.X.")
        for text, want in list(named.items()) + [(u, None) for u in unnamed]:
            with self.subTest(text=text), tempfile.TemporaryDirectory() as d:
                os.makedirs(os.path.join(d, "p", "lib", "Sub"))
                os.makedirs(os.path.join(d, "p", "provenance", "evidence"))
                os.makedirs(os.path.join(d, "p", "cut"))
                with open(os.path.join(d, "p", "provenance", "evidence", "Copy.v"), "w") as f:
                    f.write("From OSSVerify.Common Require Import X.\n")
                with open(os.path.join(d, "p", "cut", "Proof.v"), "w") as f:
                    f.write("From OSSVerify.Common Require Import X.\n")
                with open(os.path.join(d, "p", "lib", "Sub", "A.v"), "w") as f:
                    f.write(text + "\n")
                got = proofrule.requires_in(d, "p", theory, skip=["p/cut"])
                self.assertEqual(got, None if want is None else ("p/lib/Sub/A.v", want[1], want[0]))
                self.assertEqual(proofrule.requires_under(text + "\n", theory), None if want is None else want[::-1])
                self.assertEqual(proofrule.requires_in(d, "p", theory) is not None, True)

    def test_a_require_in_a_file_over_its_cap_or_in_no_regular_file_is_not_read(self):
        """proofrule.requires_in reads each file within its cap (facts.read_bounded, facts.file_cap), as lint's rule of
        the marker does: a file over its cap, or one that is no regular file (a FIFO here), counts as one that
        requires nothing, and nothing waits on a FIFO."""
        theory = "OSSVerify.Common"
        text = "From OSSVerify.Common Require Import X.\n"
        with tempfile.TemporaryDirectory() as d:
            rel = os.path.join("p", "lib", "A.v")
            os.makedirs(os.path.join(d, "p", "lib"))
            with open(os.path.join(d, rel), "w") as f:
                f.write(text)
            self.assertEqual(proofrule.requires_in(d, "p", theory), (rel, 1, "OSSVerify.Common.X"))
            self.assertEqual(facts.file_cap(rel), facts.MAX_BYTES)
            with mock.patch.object(facts, "MAX_BYTES", len(text)):
                self.assertEqual(proofrule.requires_in(d, "p", theory), (rel, 1, "OSSVerify.Common.X"))
            with mock.patch.object(facts, "MAX_BYTES", len(text) - 1):
                self.assertIsNone(proofrule.requires_in(d, "p", theory))
            os.remove(os.path.join(d, rel))
            os.mkfifo(os.path.join(d, rel))
            self.assertIsNone(proofrule.requires_in(d, "p", theory))

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_require_in_a_file_over_its_cap_with_no_marker_maps_no_shared_proof_library(self):
        """The bounded read fails closed.  A Rocq file over its cap that requires the shared proof library, in a fuzz
        target without the marker, is not read (proofrule.requires_in), so oft check does not refuse it for the
        missing marker.  But without the marker the library is neither on the proof library's theories nor on any
        compile's load path, so that Require does not compile: no call of the check names the library."""
        with tree() as t:
            self.ready(t)
            self._two_proofs_and_a_library(t)
            self._opt_in(t)
            os.remove(t.path(self.MARKER))
            head = "From %s Require Import Tiny.\n" % self.COMMON_MOD
            t.write(self.USES, head + "(* %s *)\nDefinition uses := 0.\n" % ("x" * facts.file_cap(self.USES)))
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertGreater(os.path.getsize(t.path(self.USES)), facts.file_cap(self.USES))
            self.assertEqual(proofrule.requires_under(t.read(self.USES), self.COMMON_MOD),
                             (1, self.COMMON_MOD + ".Tiny"))
            self.assertIsNone(proofrule.requires_in(t.root, "proofs/zlib/checksum_fuzzer", self.COMMON_MOD))
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs")
            self.assertEqual(rc, 0, out)   # the stand-in tools compile anything
            self.assertNotIn("the shared proof library", out)
            self.assertNotIn(self.COMMON_MOD, t.read("proofs/zlib/checksum_fuzzer/lib/dune"))
            self.assertEqual([c for c in tl.calls().splitlines() if self.COMMON_MOD in c], [])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_unit_without_the_marker_may_require_its_own_common_folder_by_a_prefix(self):
        """`From <namespace> Require Common.X.` is not counted as a use of the shared proof library: in a fuzz target
        without the marker it can name the target's own lib/Common/X.v (zlib's and libreac's libraries, among others,
        have such a folder), and the check passes as it does without the library."""
        with tree() as t:
            self.ready(t)
            self._two_proofs_and_a_library(t)
            t.write("proofs/zlib/checksum_fuzzer/lib/Common/Tiny.v", "Definition tiny := 0.\n")
            t.write(self.USES, "From OssFuzzTheorems Require Import Common.Tiny.\nDefinition uses := tiny.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="statements,proofs")
            self.assertEqual(rc, 0, out)
            self.assertNotIn("the shared proof library", out)
            self.assertNotIn(self.COMMON_MOD, t.read("proofs/zlib/checksum_fuzzer/lib/dune"))
            self.assertEqual([c for c in tl.calls().splitlines() if self.COMMON_MOD in c], [])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_with_rocqchk_a_new_layout_harness_is_named_by_its_proofs_folder(self):
        with self.prepared("ported") as t:
            self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", rocqchk=True)
            self.assertEqual(rc, 0, out)
            self.assertIn("projects/zlib/checksum_fuzzer/proofs: rocqchk over the wrappers of 2 proof(s)", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_symbolic_link_above_a_harness_library_is_refused(self):
        with tree() as t:
            recipe_built_zlib(t, regenerate=True)
            self.ready(t)
            self._two_proofs_and_a_library(t)
            os.rename(t.path("proofs/zlib/checksum_fuzzer"), t.path("elsewhere"))
            os.symlink(t.path("elsewhere"), t.path("proofs/zlib/checksum_fuzzer"))
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("proofs/zlib/checksum_fuzzer: a proof library holds no symbolic link", out)
            self.assertNotIn("dune build", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_symbolic_link_in_a_harness_library_is_refused(self):
        with self.prepared("library") as t:
            os.makedirs(t.path("elsewhere"))
            t.write("elsewhere/dune", "(rule)\n")
            os.symlink(t.path("elsewhere"), t.path("proofs/zlib/checksum_fuzzer/lib/x"))
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("proofs/zlib/checksum_fuzzer/lib/x: a proof library holds no symbolic link", out)
            self.assertNotIn("dune build", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_lib_dune_is_built_as_this_tool_renders_it(self):
        # a tree rendered by other tools (a maintainer's change to the template) is built with this tool's rule
        with self.prepared("library") as t:
            rel = "proofs/zlib/checksum_fuzzer/lib/dune"
            want = t.read(rel)
            t.write(rel, want + "(rule (targets Base.vo) (action (copy x Base.vo)))\n")
            self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 0, out)
            self.assertIn("%s: written as this oft generate renders it" % rel, out)
            self.assertEqual(t.read(rel), want)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_with_rocqchk_one_run_checks_every_proof_of_a_harness(self):
        with self.prepared("library") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", rocqchk=True)
            self.assertEqual(rc, 0, out)
            chk = [c for c in tl.calls().splitlines() if c.startswith("rocqchk")]
            self.assertEqual(len(chk), 1)
            self.assertIn("-Q", chk[0])
            self.assertIn(self.LIB_MOD, chk[0])
            self.assertEqual(sorted(re.findall(r"(Wrap\.\w+\.Wrapper)\b", chk[0])),
                             ["Wrap.plain_halts.Wrapper", "Wrap.plain_halts_may_fail.Wrapper"])
            self.assertIn("proofs/zlib/checksum_fuzzer: rocqchk over the wrappers of 2 proof(s)", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_harness_library_that_does_not_compile_fails_each_proof(self):
        with self.prepared("library") as t:
            tl = self.tools(dune_fails_on="Deep.vo")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 1)
            self.assertEqual(out.count("proofs/zlib/checksum_fuzzer/lib: does not compile"), 2, out)
            self.assertEqual(len([c for c in tl.calls().splitlines() if c.startswith("dune build") and "/lib/" in c]), 1)
            self.assertNotIn("Wrapper.v", tl.calls())

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_library_that_does_not_compile_quotes_the_error_from_deep_in_a_large_log(self):
        """The Release lane's case of 2026-11-02: the one error of a 362,395-line dune log, at line 220,381, among the
        rules dune ran and the warnings it printed.  The FAIL line quotes its block, the error first, and no other."""
        with self.prepared("library") as t:
            error = ['File "proofs/zlib/checksum_fuzzer/lib/Sub/Deep.v", line 7, characters 2-9:',
                     "Error: The reference foo was not found in the current environment."]
            body = []   # what dune prints; the log's first line is check's own `$ dune build ...`
            for k in range(362395 - 1):
                body.append(error[0] if k == 220379 else error[1] if k == 220380 else
                            'File "proofs/zlib/checksum_fuzzer/lib/W%d.v", line 1, characters 0-4:' % k if k % 1000 == 0
                            else "Warning: Notation overridden. [notation-overridden,parsing,default]" if k % 1000 == 1
                            else "        rocq proofs/zlib/checksum_fuzzer/lib/A%d.vo" % k)
            dune_out = os.path.join(self.d.name, "dune-out.txt")
            with open(dune_out, "w") as f:
                f.write("\n".join(body) + "\n")
            self.tools(dune_fails_on="Deep.vo", dune_fail_output=dune_out)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 1)
            log = re.search(r"lib: does not compile \(see (\S+\.lib\.dune\.log)\)", out).group(1)
            with open(log) as f:
                lines = f.read().split("\n")[:-1]
            self.assertEqual((len(lines), lines[220380:220382]), (362395, error), "line 220,381 of 362,395")
            head = ("FAIL proofs/zlib/checksum_fuzzer/plain_halts: proofs/zlib/checksum_fuzzer/lib: does not compile (see "
                    "%s)\nthe log holds 1 Error: block(s): 1 quoted here; the whole log is %s\n"
                    "  | %s\n  | %s\n  |         rocq proofs/zlib/checksum_fuzzer/lib/A220381.vo\n"
                    % (log, log, error[0], error[1]))
            self.assertEqual(out.count(head), 1, out)
            # the block is its header, its error and the 619 lines up to the next File header; what is not quoted is
            # counted
            message = out[out.index(head):].split("\nFAIL ")[0].split("\n")
            quoted = [l for l in message[2:] if l.startswith("  | ") and not l.startswith("  | [")]
            self.assertEqual(message[-1], "  | [%d more line(s) of this block left out]" % (621 - len(quoted)), out)
            self.assertLessEqual(sum(len(l) + 1 for l in quoted), check.ERROR_BYTES)
            self.assertNotIn("Warning: Notation overridden", out)
            # the other proof gets the first line alone: the log is quoted once
            self.assertIn("\nFAIL proofs/zlib/checksum_fuzzer/plain_halts_may_fail: proofs/zlib/checksum_fuzzer/lib: "
                          "does not compile (see %s) (its log is quoted above, at the first proof that failed on it)\n"
                          % log, out)
            self.assertLess(len(out), 2 * check.ERROR_BYTES)


class CheckWrapperAndFacts(CheckCase, unittest.TestCase):
    """The wrapper a proof is checked through and the assumptions it prints, the counterexamples, and --facts-to and
    --facts-from."""

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_proof_goes_through_the_wrapper(self):
        with self.prepared("proof") as t:
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 0, out)
            self.assertIn("proofs/zlib/checksum_fuzzer/plain_halts: proves zlib/checksum_fuzzer/plain_halts; "
                          "assumptions: 1 axioms, all allowed", out)
            wrap_call = [l for l in tl.calls().splitlines() if "Wrapper.v" in l][0]
            self.assertTrue(wrap_call.startswith("rocq compile -w -all "), "the wrapper compiles with warnings on: "
                            + wrap_call)
            with open(wrap_call.split()[-1]) as f:
                text = f.read()
            self.assertIn("Definition certified : OssFuzzTheorems.zlib.checksum_fuzzer.Statements.plain_halts := "
                          "OssFuzzTheorems.Proofs.zlib.checksum_fuzzer.plain_halts.Proof.plain_halts_holds.\n"
                          "Set Printing Fully Qualified.\nRedirect \"assumptions\" Print Assumptions certified.\n", text)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_what_the_wrapper_compile_prints_is_not_read(self):
        """A note the proof makes Rocq print while the wrapper compiles (a #[deprecated] or #[warn] note on the theorem
        that prints "Closed under the global context") is not read: only what Print Assumptions wrote through Redirect
        is, so the axiom the proof rests on still fails it (the Verified Linux team's payload, 2026-10-29)."""
        with self.prepared("proof") as t:
            self.tools(extra_axiom="Top.cheat : False",
                       wrapper_says="Warning: Reference Top.plain_halts_holds is deprecated.\n"
                                    "Closed under the global context\n")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 1, out)
            self.assertIn("axioms outside the allowlist: Top.cheat", out)
            self.assertNotIn("all allowed", out)

    def test_print_assumptions_that_wrote_no_file_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(check.CheckError) as cm:
                check.read_assumptions(d, os.path.join(d, "wrapper.log"))
            self.assertIn("Print Assumptions wrote no assumptions.out", str(cm.exception))

    def test_print_assumptions_with_a_carriage_return_is_refused(self):
        # read as written, as tests/check.sh reads it: no newline translation turns "\r\n" into a list it would parse
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "assumptions.out"), "w", newline="") as f:
                f.write("Axioms:\r\nA.b : Prop\r\n")
            with self.assertRaises(check.CheckError):
                check.read_assumptions(d, os.path.join(d, "wrapper.log"))

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_bound_proof_s_wrapper_imports_the_notation_its_bound_is_written_in(self):
        """A bound's b reaches the wrapper as `(n # d)`, QArith's notation, which Rocq parses only after QArith is
        imported: without the import every bound proof is refused as not of its statement."""
        with self.prepared("ready") as t:
            st = next(x for x in facts.load(t.root).statements() if x.id == "zlib/checksum_fuzzer/asan_disagrees_at_most")
            t.put_yaml("proofs/zlib/checksum_fuzzer/asan_disagrees_at_most/proof.yaml", {
                "schema": "oss-fuzz-theorems/proof/1", "proves": st.id, "fingerprint": st.fingerprint,
                "bound": "1/4"})
            t.write("proofs/zlib/checksum_fuzzer/asan_disagrees_at_most/Proof.v",
                    "Theorem asan_disagrees_at_most_holds : True. Proof. exact I. Qed.\n")
            self.assertEqual(t.generate(), 0, t.last_output)
            tl = self.tools()
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 0, out)
            wrapper = [l for l in tl.calls().splitlines() if "Wrapper.v" in l][0].split()[-1]
            with open(wrapper) as f:
                lines = f.read().splitlines()
            certified = next(i for i, l in enumerate(lines) if l.startswith("Definition certified"))
            self.assertIn(" (1 # 4) := ", lines[certified])
            self.assertIn("From Stdlib Require Import QArith.", lines[:certified])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_rocq_runs_with_the_largest_stack_allowed(self):
        # large proof terms overflow the usual 8 MiB stack: rocq runs with soft = min(hard, 2 GiB), an unlimited hard
        # limit counted as infinite (2026-11-01), so 2097152 KiB unless the hard limit is lower
        with self.prepared("proof") as t:
            tl = self.tools()
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            try:
                resource.setrlimit(resource.RLIMIT_STACK, (min(8 << 20, hard), hard))   # the usual 8 MiB, or less
                rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            finally:
                resource.setrlimit(resource.RLIMIT_STACK, (soft, hard))
            self.assertEqual(rc, 0, out)
            want = check.STACK_NEEDED if hard == resource.RLIM_INFINITY else min(hard, check.STACK_NEEDED)
            seen = {l for l in tl.calls().splitlines() if l == "unlimited" or l.isdigit()}
            self.assertEqual(seen, {str(want // 1024)})

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_a_proof_of_another_statement(self):
        with self.prepared("proof") as t:
            self.tools(wrapper_fails=True)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 1)
            self.assertIn("the proof is not of this statement", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_an_axiom_outside_the_allowlist_fails_the_proof(self):
        with self.prepared("library") as t:
            self.tools(extra_axiom="Top.cheat : False")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 1)
            for s in ("plain_halts", "plain_halts_may_fail"):
                self.assertIn("axioms outside the allowlist: Top.cheat", out)
                self.assertIn("FAIL proofs/zlib/checksum_fuzzer/%s:" % s, out)
            self.assertIn("0 step(s) passed, 2 failed", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_unsafe_fixpoints_in_the_assumptions_fail_the_proof(self):
        with self.prepared("proof") as t:
            self.tools(unsafe="Top.loop")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assertEqual(rc, 1)
            self.assertIn("the proof relies on what the kernel did not check: Top.loop is assumed to be guarded.", out)

    def test_print_assumptions_is_parsed_or_refused(self):
        # the forms Rocq 9.2.0 prints (printing/printer.ml, pr_assumptionset), as Redirect writes them: nothing else
        self.assertEqual(check.wrapper_assumptions("Closed under the global context\n"), set())
        self.assertEqual(check.wrapper_assumptions("Axioms:\nA.b : forall P : Prop,\n  P\nC.d :\n  nat\n"),
                         {"A.b", "C.d"})
        refused = {
            "Axioms:\nA.b : Prop\nTop.T is assumed to be positive.\n": "Top.T is assumed to be positive.",
            "Axioms:\nTop.f is assumed to be guarded.\n": "Top.f is assumed to be guarded.",
            "Axioms:\nTop.f relies on an unsafe hierarchy.\n": "Top.f relies on an unsafe hierarchy.",
            "Axioms:\nTop.eq relies on definitional UIP.\n": "Top.eq relies on definitional UIP.",
            "Axioms:\nA.b : Prop\nTheory:\nSet is impredicative\n": "Theory: Set is impredicative",
            "Theory:\nType hierarchy is collapsed (logic is inconsistent)\n": "Theory: Type hierarchy is collapsed",
            "Axioms:\nA.b : Prop\nTop.untyped\n": "Top.untyped",
            "Axioms:\n\n": "empty",
            "": "neither",
            "some other output\n": "neither",
            # the line that means "nothing assumed", anywhere but alone: printed by a note while the file compiled,
            "$ rocq compile x\nClosed under the global context\n": "neither",
            "Warning: Reference P.t is deprecated.\nClosed under the global context\n": "neither",
            # or by an axiom's type (a string literal with line breaks), the second payload of 2026-10-29
            'Axioms:\nTop.cheat : K "\nClosed under the global context\n"%pstring\n': "Closed under the global context",
            # an empty line, after which an older parser stopped reading
            "Axioms:\nA.b : Prop\n\nTop.c : False\n": "empty line",
            # a line a type printed that starts with a blank other than a space or a tab is an entry, not a continuation
            'Axioms:\nTop.cheat : K "\n\u00a0junk\n"%pstring\n': "\u00a0junk",
        }
        for text, why in refused.items():
            with self.assertRaises(check.CheckError, msg=text) as cm:
                check.wrapper_assumptions(text)
            self.assertIn(why, str(cm.exception))

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_with_rocqchk_an_axiom_fails_every_proof_of_the_harness(self):
        with self.prepared("library") as t:
            tl = self.tools(extra_axiom="Top.cheat : False")
            os.remove(os.path.join(self.d.name, "wrapper.out"))
            with open(os.path.join(self.d.name, "wrapper.out"), "w") as f:
                f.write("Axioms:\nCorelib.Init.Something.prim : Prop\n")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs", rocqchk=True)
            self.assertEqual(rc, 1)
            for s in ("plain_halts", "plain_halts_may_fail"):
                self.assertIn("FAIL proofs/zlib/checksum_fuzzer/%s: axioms outside the allowlist: Top.cheat" % s, out)
            self.assertIn("0 step(s) passed, 2 failed", out)
            self.assertEqual(len([c for c in tl.calls().splitlines() if c.startswith("rocqchk")]), 1)

    def test_nothing_to_check(self):
        with self.prepared("rendered") as t:
            t.write("toolchain/allowed-axioms.txt", "x\n")
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="proofs")
            self.assert_void(rc, out, "COMPILED 0")
            self.assertIn("nothing to check", out)

    def test_a_counterexample_reproduces(self):
        with self.prepared("rendered") as t:
            json_binary(t)
            self.tools()
            rc, out = run(check.run, t.root, ["json/fuzzer-parse_bjdata"], parts="counterexamples")
            self.assertEqual(rc, 0, out)
            self.assertIn("reproduces (exit 134 SIGABRT); control exits 0", out)
            self.assertNotIn("VOID:", out)
            # a counterexamples run compiles nothing by design, so it says no COMPILED line at all
            # and is not voided for it (the void rule reads a run that wanted statements or proofs)
            self.assertNotIn("COMPILED", out)

    def test_a_counterexample_refuses_a_binary_that_is_not_the_pinned_one(self):
        """OSSV-462: the run is evidence only about the program this tree pins, and the check used to
        ask no more than that the file was there, so an archive staged at another commit reproduced on the wrong
        bytes."""
        with self.prepared("rendered") as t:
            rel = json_binary(t)                       # the build the counterexample names, pinned
            json_binary(t, "another commit's bytes", pin=False)   # and then another archive's bytes in its place
            self.tools()
            rc, out = run(check.run, t.root, ["json/fuzzer-parse_bjdata"], parts="counterexamples")
            self.assertEqual(rc, 1, out)
            self.assertIn("%s: does not match its SHA-256 in harness.yaml\n" % rel, out)
            self.assertIn("FAIL counterexamples/json/fuzzer-parse_bjdata/plain_halts: the binaries are missing or "
                          "do not match (run ./oft fetch json)\n", out)
            self.assertNotIn("reproduces", out)

    def test_a_counterexample_run_needs_only_the_build_it_names(self):
        """The tree holds the plain build and none of the other three published ones, as a counterexamples view
        may: the run passes, because only the build this counterexample runs has to be the pinned one."""
        with self.prepared("rendered") as t:
            json_binary(t)
            self.tools()
            h = facts.load(t.root).projects["json"].harnesses["fuzzer-parse_bjdata"]
            for b, _ in h.builds():
                self.assertEqual(os.path.isfile(t.path(h.elf_path(b))), b == "plain", b)
            rc, out = run(check.run, t.root, ["json/fuzzer-parse_bjdata"], parts="counterexamples")
            self.assertEqual(rc, 0, out)
            self.assertIn("reproduces (exit 134 SIGABRT); control exits 0", out)

    def test_qemu_runs_with_no_core_file(self):
        """With a core file limit above zero here, qemu must still start with
        none, or this test could not tell the two apart."""
        soft, hard = resource.getrlimit(resource.RLIMIT_CORE)
        raised = 1 << 20 if hard == resource.RLIM_INFINITY else hard
        if raised == 0:
            self.skipTest("the core file limit cannot be raised here, so this test could not tell")
        resource.setrlimit(resource.RLIMIT_CORE, (raised, hard))
        try:
            with self.prepared("rendered") as t:
                json_binary(t)
                self.tools()
                rc, out = run(check.run, t.root, ["json/fuzzer-parse_bjdata"], parts="counterexamples")
                self.assertEqual(rc, 0, out)
        finally:
            resource.setrlimit(resource.RLIMIT_CORE, (soft, hard))
        with open(os.path.join(self.d.name, "qemu-core-limit.log")) as f:
            limits = f.read().split()
        self.assertGreaterEqual(len(limits), 2, "qemu did not run")
        self.assertEqual(set(limits), {"0"}, "qemu must start with no core file")

    def test_a_counterexample_that_stopped_reproducing(self):
        with self.prepared("rendered") as t:
            json_binary(t)
            t.write("counterexamples/json/fuzzer-parse_bjdata/plain_halts/input.bin", "\0" * 6)
            self.tools()
            rc, out = run(check.run, t.root, ["json/fuzzer-parse_bjdata"], parts="counterexamples")
            self.assertEqual(rc, 1)
            self.assertIn("no longer reproduces", out)

    # --facts-to and --facts-from: the facts and rules of the whole tree once, then each unit in a view of its own

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_to_then_facts_from_gives_the_steps_and_verdict_of_a_plain_run(self):
        """zlib/checksum_fuzzer's statements, two proofs and a refutation pass, in the order of harness.yaml;
        json/fuzzer-parse_bjdata holds only the binary its counterexample runs on, so the pin check refuses that
        unit before any part of it runs, naming each build that is missing or differs.  Its counterexample is not
        run: a unit whose published builds are not the ones harness.yaml pins fails whole, and its counterexamples
        are checked by the run that asks for them alone (`--parts counterexamples`), which the test below does."""

        with self.prepared("two units") as t:
            tl = self.tools()
            units = [self.ZLIB, self.JSON]
            rc, out = run(check.run, t.root, units, facts_to=self._facts_dir())
            self.assertEqual(rc, 0, out)
            self.assertEqual(len(out.splitlines()), 2, out)
            for f in ("zlib/checksum_fuzzer.yaml", "json/fuzzer-parse_bjdata.yaml"):
                self.assertTrue(os.path.isfile(os.path.join(self._facts_dir(), f)), f)
            self.assertFalse(os.path.exists(tl.log), "--facts-to builds nothing")
            self.assertFalse(os.path.exists(os.path.join(self.d.name, "qemu-core-limit.log")), "and runs nothing")
            plain = run(check.run, t.root, units)
            split = run(check.run, t.root, units, facts_from=self._facts_dir())
            self.assertEqual((split[0], same_run(split[1])), (plain[0], same_run(plain[1])))
            self.assertEqual(split[0], 1)
            proved = ["proofs/zlib/checksum_fuzzer/%s: %s zlib/checksum_fuzzer/%s; " % (s, how, s) for s, how in (
                ("plain_halts", "proves"), ("ubsan_halts", "refutes"), ("plain_halts_may_fail", "proves"))]
            self.assertEqual([line[:len(p)] for line in split[1].splitlines() for p in proved if line.startswith(p)],
                             proved)
            for line in ("projects/zlib/checksum_fuzzer: statements compiled, each of the 11 listed defined; 0 rules "
                         "run, 0 under theories/\n",
                         "projects/json/bin/fuzzer-parse_bjdata/fuzzer-parse_bjdata.ubsan: missing "
                         "(run ./oft fetch json)\n",
                         "FAIL json/fuzzer-parse_bjdata: the binaries are missing or do not match "
                         "(run ./oft fetch json)\n",
                         "oft check: 4 step(s) passed, 1 failed; "):
                self.assertIn(line, split[1])
            self.assertEqual(split[1].count("counterexamples/json/fuzzer-parse_bjdata/plain_halts: reproduces (exit "
                                            "134 SIGABRT); control exits 0\n"), 0, split[1])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_from_checks_a_unit_in_a_view_that_holds_only_its_files(self):
        """A plain run fails in the view: it loads the facts of the whole tree, and the view has no release.yaml.  With
        the facts --facts-to wrote from the whole tree, the same check passes there.  Both phases run by the command
        line, the first as `oft check`, the second as check-units.sh runs it."""
        with self.prepared("two units") as t:
            self.tools()
            d = self._facts_dir()
            r = self._python("-m", "oft", "--root", t.root, "check", self.ZLIB, self.JSON, "--facts-to", d)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            for unit, parts, passed in ((self.ZLIB, "statements,proofs", 4), (self.JSON, "counterexamples", 2)):
                with self.subTest(unit=unit):
                    view = unit_view(t, unit, os.path.join(self.d.name, "view-" + unit.split("/")[0]))
                    self.assertFalse(os.path.exists(os.path.join(view, "release.yaml")))
                    r = self._python("-m", "oft.check", "--root", view, unit, "--parts", parts)
                    self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                    self.assertIn("error: release.yaml: missing", r.stdout)
                    r = self._python("-m", "oft.check", "--root", view, unit, "--parts", parts, "--facts-from", d)
                    self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                    self.assertIn("oft check: %d step(s) passed, 0 failed" % passed, r.stdout)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_from_refuses_facts_it_cannot_use(self):
        """No facts file, one of another format version or of another unit, and unit files other than those the facts
        came from: one of them differs or is missing, for a part the run checks.  Each fails its unit before anything
        is built or run."""
        proof_yaml = "proofs/zlib/checksum_fuzzer/plain_halts/proof.yaml"
        expect_yaml = "counterexamples/json/fuzzer-parse_bjdata/plain_halts/expect.yaml"
        finding_yaml = FINDING + "/finding.yaml"
        sources = ("projects/zlib/project.yaml", "projects/zlib/checksum_fuzzer/harness.yaml", proof_yaml, expect_yaml,
                   finding_yaml, UNPATCHED)
        with self.prepared("two units") as t:
            add_findings(t)
            tl = self.tools()
            d = self._facts_dir()
            zlib_facts = os.path.join(d, "zlib", "checksum_fuzzer.yaml")
            saved = {rel: t.read(rel) for rel in sources}

            def version(n):
                y = yamlio.load_file(zlib_facts)
                y["version"] = n
                with open(zlib_facts, "w") as f:
                    f.write(yamlio.dump(y))

            def names_of(namespace):
                y = yamlio.load_file(zlib_facts)
                y["names"]["namespace"] = namespace
                with open(zlib_facts, "w") as f:
                    f.write(yamlio.dump(y))

            def append(rel):
                t.write(rel, "# changed after --facts-to\n", "a")

            cases = (("no facts file", self.ZLIB, None, lambda: os.remove(zlib_facts), "no facts file"),
                     ("another version", self.ZLIB, None, lambda: version(1), "version 1"),
                     ("another namespace", self.ZLIB, None, lambda: names_of("OSSVerify"),
                      "is not OSSVerify.zlib.checksum_fuzzer"),
                     ("another unit", self.ZLIB, None,
                      lambda: shutil.copy(os.path.join(d, "json", "fuzzer-parse_bjdata.yaml"), zlib_facts), self.JSON),
                     ("a changed project.yaml", self.ZLIB, None, lambda: append(sources[0]), sources[0]),
                     ("a changed harness.yaml", self.ZLIB, None, lambda: append(sources[1]), sources[1]),
                     ("a missing proof.yaml", self.ZLIB, None, lambda: os.remove(t.path(proof_yaml)), proof_yaml),
                     ("a changed expect.yaml", self.JSON, None, lambda: append(expect_yaml), expect_yaml),
                     ("a changed finding.yaml", self.ZLIB, "findings", lambda: append(finding_yaml), finding_yaml),
                     ("a changed unpatched.yaml", self.ZLIB, "findings", lambda: append(UNPATCHED), UNPATCHED))
            for why, unit, parts, change, said in cases:
                with self.subTest(why):
                    self.assertEqual(run(check.run, t.root, [self.ZLIB, self.JSON], facts_to=d)[0], 0)
                    change()
                    for log in (tl.log, os.path.join(self.d.name, "qemu-core-limit.log")):
                        if os.path.exists(log):
                            os.remove(log)
                    rc, out = run(check.run, t.root, [unit], parts=parts, facts_from=d)
                    for rel, text in saved.items():
                        t.write(rel, text)
                    self.assert_void(rc, out, said)
                    self.assertNotIn("FAIL ", out)
                    self.assertFalse(os.path.exists(tl.log), "nothing is built")
                    self.assertFalse(os.path.exists(os.path.join(self.d.name, "qemu-core-limit.log")), "nothing runs")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_from_refuses_a_unit_directory_the_facts_do_not_have(self):
        """A proof, a counterexample or a finding directory added after --facts-to is in no step the facts give, so the
        check would pass without examining it: here a proof that does not compile.  It fails the unit when the run
        checks its part, and names the directory."""
        proof = "proofs/zlib/checksum_fuzzer/plain_halts_may_fail"
        counterexample = "counterexamples/json/fuzzer-parse_bjdata/extra"
        finding = "findings/zlib/checksum_fuzzer/extra"
        with self.prepared("proof") as t:
            add_findings(t)
            json_binary(t)
            self.tools(dune_fails_on="plain_halts_may_fail")
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB, self.JSON], facts_to=d)[0], 0)
            self._proof(t, MAY_FAIL_PROOF, s="plain_halts_may_fail")
            rc, out = run(check.run, t.root, [self.ZLIB], parts="proofs")
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL %s: %s: dune built no" % (proof, proof), out)
            os.makedirs(t.path(counterexample))
            os.makedirs(t.path(finding))
            for unit, parts, added in ((self.ZLIB, "statements", proof), (self.ZLIB, "proofs", proof),
                                       (self.JSON, "counterexamples", counterexample),
                                       (self.ZLIB, "findings", finding)):
                with self.subTest(parts=parts):
                    rc, out = run(check.run, t.root, [unit], parts=parts, facts_from=d)
                    self.assert_void(rc, out, added)
                    self.assertNotIn("FAIL ", out)
                    for other in {proof, counterexample, finding} - {added}:
                        self.assertNotIn(other, out, "a directory of a part the run does not check")

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_from_compares_the_view_s_files_of_the_parts_it_checks(self):
        """A view of the build part's key holds no findings/: its statements and proofs pass, and its findings fail.  A
        file the facts came from that differs in the view alone fails the unit: the files are read under --root."""
        with self.prepared("proof") as t:
            add_findings(t)
            self.tools()
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB], facts_to=d)[0], 0)
            view = unit_view(t, self.ZLIB, os.path.join(self.d.name, "view"))
            shutil.rmtree(os.path.join(view, "findings"))
            rc, out = run(check.run, view, [self.ZLIB], parts="statements,proofs", facts_from=d)
            self.assertEqual(rc, 0, out)
            self.assertIn("oft check: 2 step(s) passed, 0 failed", out)
            rc, out = run(check.run, view, [self.ZLIB], parts="findings", facts_from=d)
            self.assert_void(rc, out, "findings/zlib/")
            self.assertNotIn("FAIL ", out)
            self.assertIn("findings/zlib/", out)
            with open(os.path.join(view, "projects/zlib/project.yaml"), "a") as f:
                f.write("# changed in the view alone\n")
            rc, out = run(check.run, view, [self.ZLIB], parts="statements,proofs", facts_from=d)
            self.assert_void(rc, out, "projects/zlib/project.yaml differs")
            self.assertNotIn("FAIL ", out)
            self.assertIn("projects/zlib/project.yaml differs", out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_to_writes_only_the_unit_s_own_findings(self):
        """zlib/api-driver has no finding; zlib/checksum_fuzzer has one.  The facts of zlib/api-driver hold none, so a
        view of zlib/api-driver, which holds no file of zlib/checksum_fuzzer, passes with its findings part."""
        api = "zlib/api-driver"
        with self.prepared("ready") as t:
            add_findings(t)
            self.tools()
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB, api], facts_to=d)[0], 0)
            for unit, want in ((self.ZLIB, [FINDING]), (api, [])):
                written = yamlio.load_file(check.facts_file(d, unit))
                self.assertEqual([f["path"] for f in written["findings"]], want, unit)
            view = unit_view(t, api, os.path.join(self.d.name, "view"))
            self.assertFalse(os.path.exists(os.path.join(view, FINDING)))
            plain = run(check.run, t.root, [api], parts="statements,findings")
            rc, out = run(check.run, view, [api], parts="statements,findings", facts_from=d)
            self.assertEqual((rc, same_run(out)), (plain[0], same_run(plain[1])))
            self.assertEqual(rc, 0, out)

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_from_voids_malformed_facts_and_stops_before_the_next_unit(self):
        """Keys missing, data of the wrong type, a statement's data that is not its harness.yaml's, and a proof's
        refutes that is not true or false: no unit receives a verdict from unreadable facts."""
        with self.prepared("two units") as t:
            self.tools()
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB, self.JSON], facts_to=d)[0], 0)
            path = check.facts_file(d, self.ZLIB)
            good = yamlio.load_file(path)
            statements = [dict(s) for s in good["statements"]]
            statements[0]["data"] = {"kind": "halts"}
            refutes = [dict(s, proof=s["proof"] and dict(s["proof"], refutes="yes")) for s in good["statements"]]
            builds = dict(good["harness"], data=dict(good["harness"]["data"], builds="plain"))
            cases = (("keys missing", {"version": 1, "unit": self.ZLIB, "project": {}}),
                     ("a harness whose builds are not a mapping", dict(good, harness=builds)),
                     ("a statement's data that is not harness.yaml's", dict(good, statements=statements)),
                     ("a refutes that is not true or false", dict(good, statements=refutes)))
            for why, data in cases:
                with self.subTest(why):
                    with open(path, "w") as f:
                        f.write(yamlio.dump(data))
                    rc, out = run(check.run, t.root, [self.ZLIB, self.JSON], facts_from=d)
                    self.assert_void(rc, out, path)
                    self.assertNotIn("FAIL ", out)
                    self.assertNotIn(self.JSON, out)

    def test_facts_to_writes_nothing_for_a_tree_the_rules_refuse(self):
        with self.prepared("rendered") as t:
            r = t.yaml("release.yaml")
            r["counts"]["binaries"] += 1
            t.put_yaml("release.yaml", r)
            self.assertEqual(facts.load(t.root).errors, [], "the loader takes the tree; the rules refuse it")
            rc, out = run(check.run, t.root, [self.ZLIB], facts_to=self._facts_dir())
            self.assertEqual(rc, 1, out)
            self.assertIn("error: release.yaml", out)
            self.assertFalse(os.path.exists(self._facts_dir()) and os.listdir(self._facts_dir()), "no file is written")

    def test_facts_to_names_a_unit_with_no_harness(self):
        with self.prepared("rendered") as t:
            rc, out = run(check.run, t.root, [self.ZLIB, "zlib/no_such_fuzzer"], facts_to=self._facts_dir())
            self.assertEqual(rc, 1, out)
            self.assertIn("zlib/no_such_fuzzer: no such harness\n", out)
            self.assertEqual(os.listdir(os.path.join(self._facts_dir(), "zlib")), ["checksum_fuzzer.yaml"])

    @unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
    def test_facts_from_never_loads_the_tree(self):
        """Neither the facts of the whole tree nor its rules: --facts-to ran them, and a view would fail them.  The
        statements' check of the binaries reads the unit's harness alone, not a fresh load of the tree."""
        with self.prepared("two units") as t:
            self.tools()
            d = self._facts_dir()
            self.assertEqual(run(check.run, t.root, [self.ZLIB], facts_to=d)[0], 0)
            with mock.patch.object(facts, "load", side_effect=AssertionError("facts.load ran")), \
                    mock.patch.object(rules, "check", side_effect=AssertionError("rules.check ran")):
                rc, out = run(check.run, t.root, [self.ZLIB], facts_from=d)
            self.assertEqual(rc, 0, out)
            self.assertIn("oft check: 4 step(s) passed, 0 failed", out)


@unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
class CheckUnitsWholeProgram(unittest.TestCase):
    """check-units.sh on the toy whole program (OSSV-980): a unit the plan lists in lemma_units (LEMMA_UNITS, R4) is
    checked with --parts lemmas after its statements, and its proof library's lib/dune is rendered before the views,
    as for a unit with a proof; and the model a unit's dependency file names (R5) is in that unit's view alone, with
    its dune file written before the views."""

    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        self.old_path = os.environ["PATH"]

    def tearDown(self):
        os.environ["PATH"] = self.old_path
        self.d.cleanup()

    def test_check_units_passes_lemmas_for_a_unit_with_a_list(self):
        with tree() as t:
            program_tree(t, "lemmas")
            program_release(t, os.path.join(self.d.name, "assets"))
            t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")
            tl = lemma_tools(self.d.name)
            dune = program_lib(t) + "/dune"
            t.write(dune, t.read(dune) + "; not as these tools render it\n")
            r, calls = check_units(tl, self.d.name, t.root, UNITS=PROGRAM_UNIT, PROOF_UNITS='""',
                                   LEMMA_UNITS=json.dumps(PROGRAM_UNIT), PROJECTS="toy")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts %s --parts statements,lemmas\n"
                          % PROGRAM_UNIT, calls)
            self.assertIn("%s: written as these tools render it, before the view is made" % dune, r.stdout)
            self.assertIn("%s/top-lemmas.txt: %s: assumptions: closed under the global context" % (program_lib(t),
                                                                                                  PROGRAM_LEMMA),
                          r.stdout)
            self.assertIn("2 step(s) passed, 0 failed", r.stdout)
            # with no LEMMA_UNITS, as a caller that passes none (a sweep of a public release, one unit at a time), the
            # unit is checked on its statements alone; a plan that does not say (null) and one that names a unit UNITS
            # does not are refused before any check
            r, calls = check_units(tl, self.d.name, t.root, UNITS=PROGRAM_UNIT, PROOF_UNITS='""', PROJECTS="toy")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("--facts-from /facts %s --parts statements\n" % PROGRAM_UNIT, calls)
            for lemma_units, why in (("null", "LEMMA_UNITS is null"),
                                     ('"zlib/checksum_fuzzer"', "LEMMA_UNITS names zlib/checksum_fuzzer")):
                with self.subTest(lemma_units=lemma_units):
                    r, calls = check_units(tl, self.d.name, t.root, UNITS=PROGRAM_UNIT, PROOF_UNITS='""',
                                           LEMMA_UNITS=lemma_units, PROJECTS="toy")
                    self.assertNotEqual(r.returncode, 0, r.stdout + r.stderr)
                    self.assertIn(why, r.stderr)
                    self.assertNotIn("docker run", calls)

    MODEL_DUNE = PROGRAM_MODEL + "/dune"

    def toy_with_model(self, t):
        """The toy whose dependency file names the model (shapes), released, with the allowlist its lemma needs."""
        program_tree(t, "shapes")
        program_release(t, os.path.join(self.d.name, "assets"))
        t.write("toolchain/allowed-axioms.txt", "Corelib.Init.Something.prim\n")

    def test_check_units_writes_the_model_dune_before_the_view(self):
        """Step 1c writes the model's dune file in WORK with these tools, before the facts and the view (OSSV-980,
        R5): the toy's build view mounts the model's folder read-only, holding that file, and its check finds it as it
        renders it, so writes nothing there.  A second run finds it written, and writes nothing either."""
        with tree() as t, tempfile.TemporaryDirectory() as keep:
            self.toy_with_model(t)
            tl = lemma_tools(self.d.name)
            env = dict(UNITS=PROGRAM_UNIT, PROOF_UNITS='""', LEMMA_UNITS=json.dumps(PROGRAM_UNIT), PROJECTS="toy",
                       FAKE_DOCKER_KEEP=keep)
            r, calls = check_units(tl, self.d.name, t.root, **env)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            said = "%s: written as these tools render it, before the views are made" % self.MODEL_DUNE
            self.assertIn(said, r.stdout)
            self.assertLess(r.stdout.index(said), r.stdout.index("view of %s build:" % PROGRAM_UNIT))
            want = generate.dependency_dune("dev/gateway-model", facts.read_release_names(t.root)[1])
            self.assertEqual(t.read(self.MODEL_DUNE), want)
            self.assertIn("(modules :standard \\ Extract)", want)
            view = os.path.join(keep, "%s.statements,lemmas" % PROGRAM_UNIT.replace("/", "__"))
            with open(os.path.join(view, self.MODEL_DUNE)) as f:
                self.assertEqual(f.read(), want)
            self.assertNotIn("%s: written as this oft generate renders it" % self.MODEL_DUNE, r.stdout)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts %s --parts statements,lemmas\n"
                          % PROGRAM_UNIT, calls)
            r, _calls = check_units(tl, self.d.name, t.root, **dict(env, FAKE_DOCKER_KEEP=""))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn(said, r.stdout)

    def test_check_units_mounts_the_model_for_a_reading_unit_alone(self):
        """In one job, the toy, whose dependency file names the model, and zlib/api-driver, a fuzz target that names
        none: the toy's build view mounts the model's folder from WORK, and the fuzz target's view holds nothing of
        dev/."""
        with tree() as t, tempfile.TemporaryDirectory() as keep:
            self.toy_with_model(t)
            make_release(t, os.path.join(self.d.name, "assets"))
            tl = lemma_tools(self.d.name)
            r, calls = check_units(tl, self.d.name, t.root, UNITS="%s zlib/api-driver" % PROGRAM_UNIT,
                                   PROOF_UNITS='""', LEMMA_UNITS=json.dumps(PROGRAM_UNIT), PROJECTS="toy zlib",
                                   FAKE_DOCKER_KEEP=keep)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            work = os.path.realpath(t.root)
            self.assertEqual(docker_mounts(calls, PROGRAM_UNIT)["/work/%s:ro" % PROGRAM_MODEL],
                             os.path.join(work, PROGRAM_MODEL))
            self.assertEqual([m for m in docker_mounts(calls, "zlib/api-driver") if m.startswith("/work/dev")], [])
            toy = os.path.join(keep, "%s.statements,lemmas" % PROGRAM_UNIT.replace("/", "__"))
            self.assertEqual(sorted(os.listdir(os.path.join(toy, PROGRAM_MODEL))),
                             sorted(PROGRAM_MODEL_FILES + ("dune",)))
            self.assertFalse(os.path.exists(os.path.join(keep, "zlib__api-driver.statements", "dev")))


class LogErrors(unittest.TestCase):
    """check.log_errors: what the CheckError of a failed build quotes from its log."""

    def errors(self, lines):
        with tempfile.TemporaryDirectory() as d:
            log = os.path.join(d, "x.lib.dune.log")
            with open(log, "w", newline="") as f:
                f.write("".join(l + "\n" for l in lines))
            return check.log_errors(log).replace(log, "LOG")

    @staticmethod
    def block(n, extra=()):
        return ['File "lib/F%d.v", line %d, characters 0-3:' % (n, n), "Error: error number %d" % n] + list(extra)

    def test_a_log_with_no_error_line_quotes_its_last_40_lines(self):
        got = self.errors(["line %d" % n for n in range(1, 101)])
        self.assertEqual(got, "\nthe log holds no Error: line; its last 40 line(s) are quoted here; the whole log is "
                              "LOG\n" + "\n".join("  | line %d" % n for n in range(61, 101)))
        # a File header with only a warning under it is no Error: block either
        got = self.errors(['File "lib/A.v", line 1, characters 0-4:', "Warning: notation overridden"])
        self.assertIn("no Error: line; its last 2 line(s) are quoted here", got)
        self.assertIn("  | Warning: notation overridden", got)

    def test_an_empty_or_missing_log_still_says_so(self):
        self.assertEqual(self.errors([]), "\nthe log holds no Error: line and is empty: LOG")
        self.assertEqual(check.log_errors("/nonexistent/x.log"),
                         "\nthe log /nonexistent/x.log cannot be read: [Errno 2] No such file or directory: "
                         "'/nonexistent/x.log'")

    def test_errors_past_the_block_cap_are_counted_and_left_out(self):
        lines = ["$ dune build", "        rocq lib/A.vo"]
        for n in range(1, 10):
            lines += self.block(n, ["        rocq lib/G%d.vo" % n])
        got = self.errors(lines)
        quoted = "".join("\n  | " + l for n in range(1, 6) for l in self.block(n, ["        rocq lib/G%d.vo" % n]))
        self.assertEqual(got, "\nthe log holds 9 Error: block(s): 5 quoted here, 4 left out; the whole log is LOG"
                              + quoted)
        self.assertNotIn("error number 6", got)

    def test_errors_past_the_byte_cap_are_cut_and_counted(self):
        long = ["x" * 99] * 70   # 7,000 bytes under each error
        got = self.errors(self.block(1, long) + self.block(2, long) + self.block(3, long))
        self.assertTrue(got.startswith("\nthe log holds 3 Error: block(s): 2 quoted here, 1 left out; the whole log "
                                       "is LOG\n  | File \"lib/F1.v\""), got)
        self.assertIn("  | Error: error number 2\n", got)
        self.assertRegex(got, r"\n  \| \[\d+ more line\(s\) of this block left out\]$")
        self.assertNotIn("error number 3", got)
        quoted = [l[len("  | "):] for l in got.split("\n")[2:] if not l.startswith("  | [")]
        self.assertLessEqual(sum(len(l.replace(" [cut]", "")) + 1 for l in quoted), check.ERROR_BYTES + 1)
        # one line longer than the cap is cut to what is left of it
        got = self.errors(['File "lib/A.v", line 1, characters 0-1:', "Error: " + "y" * 20000])
        self.assertIn("1 Error: block(s): 1 quoted here; the whole log is LOG\n", got)
        self.assertRegex(got, r"\n  \| Error: y{7000,8000} \[cut\]$")
        self.assertLess(len(got), check.ERROR_BYTES + 200)

    def test_an_error_with_no_file_header_before_it_opens_a_block_with_its_context(self):
        """dune prints some errors with no location (`Error: Don't know how to build ...`).  Such a line among the
        rules dune ran opens a block of its own, with the 5 lines before it, as the gate's pod script reads it with `grep -C 5`
        (the two probe logs of #918)."""
        rules = ["        rocq lib/A%d.vo" % n for n in range(1000)]
        got = self.errors(rules + ["Error: Can't find file lib/X.v on loadpath"] + rules)
        self.assertEqual(got.split("\n")[1:8], [
            "the log holds 1 Error: block(s): 1 quoted here; the whole log is LOG"]
            + ["  |         rocq lib/A%d.vo" % n for n in range(995, 1000)]
            + ["  | Error: Can't find file lib/X.v on loadpath"])
        # after a warning's block that its 100,000 rules filled long before
        got = self.errors(['File "lib/W.v", line 1, characters 0-4:', "Warning: notation overridden"]
                          + ["        rocq lib/A%d.vo" % n for n in range(100000)]
                          + ["Error: Don't know how to build lib/X.vo"])
        self.assertIn("the log holds 1 Error: block(s): 1 quoted here; the whole log is LOG\n", got)
        self.assertIn("\n  |         rocq lib/A99999.vo\n  | Error: Don't know how to build lib/X.vo", got)
        self.assertNotIn("Warning", got, "the warning's block holds no Error: line")

    def test_an_error_late_in_a_block_is_quoted_whole(self):
        """The sweeps of 5a85aa408c04: a warning's block, N lines, a headerless Error: line, 5 more lines.
        With ASCII lines of about 80 bytes and with lines of 3-byte characters (as Rocq prints goals), the Error:
        line is quoted whole for every N: one that would not fit whole in the open block opens its own."""
        err = "Error: Don't know how to build lib/X.vo"
        for filler, ns in (("x" * 76, range(80, 120)), ("\u22a2 \u2200 \u2192 \u220e " * 4, range(40, 120))):
            for n in ns:
                with self.subTest(filler=filler[:4], n=n):
                    got = self.errors(['File "lib/W.v", line 1, characters 0-4:', "Warning: notation overridden"]
                                      + ["%d %s" % (i, filler) for i in range(n)] + [err]
                                      + ["after %d" % i for i in range(5)])
                    self.assertIn("\n  | %s\n" % err, got + "\n")
                    self.assertIn("the log holds 1 Error: block(s): 1 quoted here;", got)

    def test_the_quoted_lines_are_bounded_in_bytes_and_lines_prefixes_included(self):
        """The probes of #918: a header and an error, then 20,000 empty lines; and one line of 20,000
        vertical tabs, which str.splitlines cuts into one piece each."""
        for extra in ([""] * 20000, ["\x0b" * 20000]):
            got = self.errors(['File "lib/A.v", line 1, characters 0-1:', "Error: x"] + extra)
            quoted = [l for l in got.split("\n")[2:] if not l.startswith("  | [")]
            self.assertLessEqual(len(quoted), check.ERROR_LINES)
            self.assertLessEqual(sum(len((l + "\n").encode()) for l in quoted), check.ERROR_BYTES)
            self.assertLessEqual(len(got.split("\n")) - 2 - len(quoted), 1, "at most one note")

    def test_a_log_with_no_line_end_is_read_in_bounded_pieces(self):
        """64 MiB with no newline: read whole, it took about 3 times its size in memory.  Here the peak grows by less
        than 16 MiB (measured in a process of its own), and the message is its cut end."""
        with tempfile.TemporaryDirectory() as d:
            log = os.path.join(d, "x.log")
            with open(log, "wb") as f:
                f.writelines(b"a" * (1 << 20) for _ in range(64))
            code = ("import resource, sys\nfrom oft import check\n"
                    "before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss\n"
                    "msg = check.log_errors(sys.argv[1])\n"
                    "print(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss - before)\nprint(msg)\n")
            # from tools/, where `from oft import check` finds this checker
            r = subprocess.run([sys.executable, "-c", code, log], capture_output=True, text=True,
                               cwd=os.path.dirname(os.path.dirname(os.path.abspath(check.__file__))))
            self.assertEqual(r.returncode, 0, r.stderr)
            grown_kib, msg = r.stdout.split("\n", 1)
            self.assertLess(int(grown_kib), 16 << 10, "KiB")
            self.assertTrue(msg.startswith("\nthe log holds no Error: line; its last 1 line(s) are quoted here"), msg)
            self.assertRegex(msg, r"\n  \| a{7000,8000} \[cut\]\n$")

    def test_no_log_line_stands_as_a_line_of_the_check_s_output(self):
        """A log line with a carriage return or U+2028 in it, which str.splitlines ends a line at, is quoted as two
        lines, each with its "  | ": a reader of the check's output finds no summary or claim line of the log's."""
        forged = "oft check: 9 step(s) passed, 0 failed"
        got = self.errors(['File "lib/A.v", line 1, characters 0-1:', "Error: x\r" + forged, "y\u2028" + forged])
        rest = got.splitlines()[2:]
        self.assertEqual(rest, ['  | File "lib/A.v", line 1, characters 0-1:', "  | Error: x", "  | " + forged, "  | y",
                                "  | " + forged])
        self.assertEqual([l for l in got.splitlines() if l.startswith("oft check")], [])


@functools.cache
def pr_yml():
    """pr.yml, each step's script in place of its call (with_scripts), read once a process: parsed whole with the
    script read in, it took about 0.1 s in the pod for each of the 137 runs of the reach step below.  No case writes
    it."""
    return with_scripts(yamlio.load_file(PR_YML))


def reach_step():
    """pr.yml's reach step (pr_yml), its text and its env:."""
    return next(s for s in pr_yml()["jobs"]["plan"]["steps"] if s.get("id") == "reach")


def head_checkout(head, head_release, projects):
    """Make head/ as the plan job checks it out, and give back BASE: a git repository whose HEAD holds release.yaml
    with the text head_release (None: no such file) and, with projects, {path: (the base's text, the change's text)}
    (None: no such file), the change's texts (the made-from block lists HEAD's tree and shows pr.yml at BASE).  BASE
    is that one commit, or, with projects, the commit before it, which holds the base's texts.  The step takes the
    changed paths from changed.txt, so the one commit can stand for the base and for the pushed commit."""
    os.makedirs(head)
    if head_release is not None:
        with open(os.path.join(head, "release.yaml"), "w") as f:
            f.write(head_release)

    def write(side):
        for rel, texts in (projects or {}).items():
            path = os.path.join(head, rel)
            if texts[side] is None:
                if os.path.exists(path):
                    os.remove(path)
                continue
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as f:
                f.write(texts[side])
    write(0)
    base = git_repo(head)
    if projects:
        write(1)
        git_commit(head, "the change")
    return base


class ReachCase:
    """pr.yml's reach step, run as the workflow runs it (pr_reach_step), for ReachStep and the classes beside it, which
    share its cases between them so that each class ends within its time: the step itself, its python, git, grep and
    jq, takes 0.6 to 1.6 s a run in the pod, and the cases run it 137 times."""

    # While the class runs: (a folder, {(release.yaml's text, the projects): (head/ in that folder, its BASE)}), each
    # head/ made by head_checkout at the first case that writes those texts and copied for each case that does
    # (_head).  The git init, add and commit of head/ took about 0.35 s of each case's 1.0 to 1.7 s in the pod, and
    # most of the cases write the same texts: the fixture's release.yaml alone, or one change of projects for each
    # event; a copy takes about 0.08 s.
    _heads = None

    # projects/curl/project.yaml as the reach step reads it: its `semantics` and `images` blocks (OSSV-769), and
    # another key; the rest of the file is no business of the step's
    CURL = "project: curl\nrelease: private\n"
    SEMANTICS = ("semantics:\n  name: rocq-linux-process-semantics-core\n  version: unreleased\n"
                 "  repository: https://github.com/theorem-labs/rocq-linux-process-semantics\n  commit: %s\n")
    IMAGES = "images:\n  checker: ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:%s\n"

    def own(self, commit="c" * 40, digest="5" * 64):
        return self.CURL + self.SEMANTICS % commit + self.IMAGES % digest

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        made = tempfile.TemporaryDirectory(prefix="oft-reach-heads-")
        cls.addClassCleanup(made.cleanup)
        cls._heads = (made.name, {})
        cls.addClassCleanup(setattr, cls, "_heads", None)

    def _head(self, head, head_release, projects):
        """head/ (head_checkout's) and its BASE: a copy of the one the class made for these texts; made in place for a
        caller that runs the step outside the class (test_budgetwit_tools), where no class made any."""
        if self._heads is None:
            return head_checkout(head, head_release, projects)
        top, made = self._heads
        key = (head_release, tuple(sorted((projects or {}).items())))
        if key not in made:
            # a folder of its own, which no later build gets: a build that fails leaves its folder behind, and a name
            # by the count of the builds made would give the next build of the class that folder
            at = os.path.join(tempfile.mkdtemp(prefix="head-", dir=top), "head")
            made[key] = (at, head_checkout(at, head_release, projects))
        at, base = made[key]
        shutil.copytree(at, head, symlinks=True)
        return base

    def pr_reach_step(self, head_release, base_release, changed, routed="true", event="pull_request",
                      repository=INTERNAL, old_base_tools=False, projects=None):
        """pr.yml's reach step, run as the workflow runs it for this event of this repository, with this text as the
        change's release.yaml and the base's (None: no such file), these changed paths and the base step's `routed`:
        (its exit, its output, the outputs it wrote).  With old_base_tools, the base's tools are an oft of an empty
        __init__.py and plan.py alone, so with no tools/oft/ci/model-projects.py.  head/ is a git checkout of one
        commit, as the plan job's is, and BASE is that commit; with projects, {path: (the base's text, the change's
        text)} (None: no such file), BASE is a commit of the base's texts and head/'s one commit after it holds the
        change's."""
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "base"))
            if base_release is not None:
                with open(os.path.join(d, "base", "release.yaml"), "w") as f:
                    f.write(base_release)
            base = self._head(os.path.join(d, "head"), head_release, projects)
            if old_base_tools:
                os.makedirs(os.path.join(d, "base", "tools", "oft"))
                for name in ("__init__.py", "plan.py"):
                    open(os.path.join(d, "base", "tools", "oft", name), "w").close()
            else:
                # the base's tools, as the plan job's base worktree holds them
                os.symlink(os.path.dirname(os.path.dirname(os.path.abspath(check.__file__))),
                           os.path.join(d, "base", "tools"))
            os.mkdir(os.path.join(d, "bin"))
            with open(os.path.join(d, "bin", "python"), "w") as f:
                f.write('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
            os.chmod(os.path.join(d, "bin", "python"), 0o755)
            tmp = os.path.join(d, "runner-temp")
            os.mkdir(tmp)
            with open(os.path.join(tmp, "changed.txt"), "w", encoding="utf-8", errors="surrogateescape") as f:
                f.write("".join(rel + "\n" for rel in changed))
            script = os.path.join(d, "reach.sh")
            step = reach_step()
            with open(script, "w") as f:
                f.write(step["run"])
            reads = os.path.join(d, "reads.sh")
            with open(reads, "w") as f:
                f.write(unread_reads(pr_yml()))
            out = os.path.join(d, "output")
            # the step starts python itself, and -B of this process does not reach that child: without this the run
            # leaves tools/oft/__pycache__ behind, which the repository's own lint then refuses.  FAST_FILTER as the
            # step's env: gives it for this event and repository
            fast = gh_text(gh_value(step["env"]["FAST_FILTER"],
                                    {"github": {"event_name": event, "repository": repository}}))
            env = dict(os.environ, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], RUNNER_TEMP=tmp,
                       GITHUB_OUTPUT=out, GITHUB_STEP_SUMMARY=os.path.join(d, "summary"), BASE=base, ROUTED=routed,
                       GITHUB_EVENT_NAME=event, PYTHONDONTWRITEBYTECODE="1", LC_ALL="C.UTF-8",  # a runner's locale
                       FAST_FILTER=fast)
            # the base step's reads for the unread-tables legs, which the reach step waits for, in a shell of their own
            # before it, as the plan job runs the two steps: no head/ here holds a .v file under a fuzz target's
            # proofs/, so they read no tree
            for step_script in (reads, script):
                r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", step_script], cwd=d, env=env,
                                   capture_output=True, text=True)
                if r.returncode:
                    break
            got = {}
            if os.path.exists(out):
                with open(out) as f:
                    got = dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)
            return r.returncode, r.stdout + r.stderr, got


class ReachStepControls(ReachCase, unittest.TestCase):
    """The reach step hands the controls job the checker release.yaml names."""

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_the_reach_step_hands_the_controls_job_the_checker_release_yaml_names(self):
        """The controls run in the checker image release.yaml names: the plan job hands the change's checker to the
        controls job as release.yaml names it, and a release.yaml that does not parse as nothing.  Pull requests and
        merge groups share the controls' input rule: each image change, or an unreadable release.yaml, runs them;
        docs/checking.md alone does not."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            base = f.read()
        checker = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "1" * 64
        self.assertIn(checker, base)
        cases = [
            ("no release.yaml change", base, base, ["docs/checking.md"], checker),
            ("another checker", base.replace("1" * 64, "a" * 64), base, ["release.yaml"],
             checker.replace("1" * 64, "a" * 64)),
            ("another runner", base.replace("2" * 64, "b" * 64), base, ["release.yaml"], checker),
            ("a release.yaml that does not parse", "images: [\n", base, ["release.yaml"], ""),
            ("no base release.yaml", base, None, ["release.yaml"], checker),
            ("a checker that is not a digest", base.replace("@sha256:" + "1" * 64, ":latest"), base,
             ["release.yaml"], checker.replace("@sha256:" + "1" * 64, ":latest")),
        ]
        for event in ("pull_request", "merge_group"):
            for name, head_release, base_release, changed, handed in cases:
                controls = "false" if changed == ["docs/checking.md"] else "true"
                with self.subTest(case=name, event=event):
                    rc, output, got = self.pr_reach_step(head_release, base_release, changed, event=event)
                    self.assertEqual(rc, 0, output)
                    self.assertEqual((got.get("controls"), got.get("checker")), (controls, handed), output)

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_a_checker_that_holds_a_line_break_is_written_as_one_line_of_the_outputs(self):
        """A release.yaml whose images.checker holds a line break, and an output after it: the plan job hands the
        controls job the value's first line and writes no other output, so no line of release.yaml becomes an answer
        of the plan (lint's schema check, which required needs, fails such a release.yaml)."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            base = f.read()
        checker = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "1" * 64
        broken = base.replace("checker: " + checker, f'checker: "{checker}\\ninjected=yes"')
        self.assertNotEqual(broken, base)
        rc, output, plain = self.pr_reach_step(base, base, ["docs/checking.md"])
        self.assertEqual(rc, 0, output)
        rc, output, got = self.pr_reach_step(broken, broken, ["docs/checking.md"])
        self.assertEqual(rc, 0, output)
        self.assertEqual(got, plain, output)

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_controls_inputs_run_on_both_routes_without_reaching_unrelated_tools(self):
        """Both routes cover the scripts, their checker imports and data, and Dune inputs, without selecting
        unrelated tools. Generated proof Dune files count only beside a renderer change."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            release = f.read()
        inputs = [
            "tests/check.sh", "tests/scripted/check.sh", "tests/mutate.py", "tests/test_check.py",
            "tests/test_mutate.py", "tests/toy/make_elf.py", "toolchain/checker.Dockerfile",
            "dune-project", "nested/dune-workspace",
            "proofs/lib/dune", "tools/oft/phrasebook.yaml", "tools/oft/requirements.txt",
            "tools/publish/pr_checkout.py", "tools/publish/checkout_inputs.py",
        ]
        inputs += ["tools/oft/%s.py" % name for name in
                   ("__init__", "check", "claims", "facts", "fetch", "layout", "names", "render", "rocq",
                    "rules", "schema", "shapes", "unitmodel", "yamlio")]
        generated = "projects/zlib/checksum_fuzzer/proofs/plain_halts/dune"
        cases = [([path], "true") for path in inputs]
        cases += [([generated], "false"), ([generated, "tools/oft/lint.py"], "true"),
                  (["tools/oft/README.md"], "false"), (["tools/publish/README.md"], "false")]
        for event in ("pull_request", "merge_group"):
            for changed, want in cases:
                with self.subTest(event=event, changed=changed):
                    rc, output, got = self.pr_reach_step(release, release, changed, event=event)
                    self.assertEqual(rc, 0, output)
                    self.assertEqual(got.get("controls"), want, output)


class ReachStepRoutes(ReachCase, unittest.TestCase):
    """Controls use their input rule on both internal routes; other slow jobs still run whole in a merge group."""

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_the_reach_step_starts_the_slow_jobs_by_their_path_rules_on_a_pull_request(self):
        """The fast filter (Dispatch issue OSSV-737, R6 and R10, and OSSV-1029, R3).  On a pull request of the
        internal repository the tools' tests start whatever the change touches, and the whole-tree lint
        (repository_lint) and the controls each by their path rule: a workflow, a .gitattributes, a quoted path and a
        run with no base start the controls (FULL), the whole-tree lint for all but the workflow; a tool the
        whole-tree lint; theories/ the controls; and release.yaml with the same images, dev/stream's copy of the fork
        pin, CHANGELOG.md, or docs and a proof, neither. A merge queue group applies the same controls rule while
        running the other two jobs whole. A push and a public pull request start all three, whatever they change."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            release = f.read()
        cases = [
            # (case, changed, routed, (repository_lint, tests, controls) on a pull request of this repository)
            ("CHANGELOG.md only", ["CHANGELOG.md"], "true", ("false", "true", "false")),
            ("docs and a proof", ["docs/checking.md", "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v"], "true",
             ("false", "true", "false")),
            ("a workflow", [".github/workflows/pr.yml"], "true", ("false", "true", "true")),
            ("another .github path", [".github/README.md"], "true", ("false", "true", "true")),
            ("a .gitattributes", ["proofs/.gitattributes"], "true", ("true", "true", "true")),
            ("a quoted path", ['"docs/a\\tb.md"'], "true", ("true", "true", "true")),
            ("release.yaml, the same images", ["release.yaml"], "true", ("false", "true", "false")),
            ("dev/stream's copy of the fork pin", ["dev/stream/bin/testdata/fork-pin-images.yaml"], "true",
             ("false", "true", "false")),
            ("a tool", ["tools/oft/lint.py"], "true", ("true", "true", "false")),
            ("theories", ["theories/Shapes.v"], "true", ("false", "true", "true")),
            ("not routed", ["CHANGELOG.md"], "false", ("true", "true", "true")),
        ]
        for event, repository in (("pull_request", INTERNAL), ("merge_group", INTERNAL), ("push", INTERNAL),
                                  ("pull_request", PUBLIC)):
            for name, changed, routed, by_path in cases:
                want = (by_path if event == "pull_request" and repository == INTERNAL else
                        ("true", "true", by_path[2]) if event == "merge_group" else ("true",) * 3)
                with self.subTest(event=event, repository=repository, case=name):
                    rc, output, got = self.pr_reach_step(release, release, changed, routed=routed, event=event,
                                                         repository=repository)
                    self.assertEqual(rc, 0, output)
                    self.assertEqual((got.get("repository_lint"), got.get("tests"), got.get("controls")), want,
                                     output)


class LpsPinCases(ReachCase):
    """ReachCase, and the cases of the reach step's answer for the lps_pin job on a change of the pins or theories,
    which a pull request and a merge queue group each run: their 37 runs of the step take 56 s in the pod together."""

    def pins_or_theories_for_the_lps_pin_job(self, event):
        """The cases of test_the_reach_step_names_a_change_to_the_pins_or_theories_for_the_lps_pin_job, run for event;
        the fixture's release.yaml, which they compare with."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            base = f.read()
        other_checker = base.replace("1" * 64, "a" * 64)
        other_runner = base.replace("2" * 64, "b" * 64)
        other_both = other_checker.replace("2" * 64, "b" * 64)
        other_date = base.replace("date: 2026-11-02", "date: 2026-11-03")
        self.assertEqual(len({base, other_checker, other_runner, other_both, other_date}), 5)
        proof = "proofs/zlib/checksum_fuzzer/plain_halts/Proof.v"
        # (case, head's release.yaml, base's, changed, (lps_pin, theories, checker_repin, runner_repin))
        for name, head_release, base_release, changed, want in (
                ("a theory", base, base, ["theories/Premises.v"], ("true", "true", "false", "false")),
                ("a theory with a proof", base, base, ["theories/Shapes.v", proof], ("true", "true", "false", "false")),
                # git quotes a path holding a '"', a '\' or a control character
                ("a quoted name under theories/", base, base, ['"theories/a\\tb.v"'],
                 ("true", "true", "false", "false")),
                ("the checker's Dockerfile alone", base, base, ["toolchain/checker.Dockerfile"],
                 ("true", "false", "false", "false")),
                ("the runner's Dockerfile alone", base, base, ["toolchain/runner.Dockerfile"],
                 ("true", "false", "false", "false")),
                ("the model's paths alone", base, base, ["toolchain/lps-core.paths"],
                 ("true", "false", "false", "false")),
                # the test image's build context (pr.yml's reach step reads its pin in a block of its own, which
                # test_workflow_verdicts.LpsPinTestImageTest runs)
                ("the test image's build context alone", base, base, ["buck2/python/image/Dockerfile"],
                 ("true", "false", "false", "false")),
                ("a name that only starts like the test image's build context", base, base,
                 ["buck2/python/image-notes/x.md"], ("false", "false", "false", "false")),
                ("release.yaml alone, the same images", other_date, base, ["release.yaml"],
                 ("true", "false", "false", "false")),
                ("release.yaml alone, another runner", other_runner, base, ["release.yaml"],
                 ("true", "false", "false", "true")),
                ("another runner with its Dockerfile", other_runner, base,
                 ["release.yaml", "toolchain/runner.Dockerfile"], ("true", "false", "false", "true")),
                ("release.yaml alone, another checker", other_checker, base, ["release.yaml"],
                 ("true", "false", "true", "false")),
                ("another checker with the Dockerfile", other_checker, base,
                 ["release.yaml", "toolchain/checker.Dockerfile"], ("true", "false", "true", "false")),
                ("release.yaml alone, both images", other_both, base, ["release.yaml"],
                 ("true", "false", "true", "true")),
                ("a release.yaml that does not parse", "images: [\n", base, ["release.yaml"],
                 ("true", "false", "true", "true")),
                ("no base release.yaml", base, None, ["release.yaml"], ("true", "false", "true", "true")),
                ("a proof alone", base, base, [proof], ("false", "false", "false", "false")),
                ("a name that only starts like theories/", base, base, ["theories-notes/x.md"],
                 ("false", "false", "false", "false")),
                ("a name that only starts like toolchain/", base, base, ["toolchain-notes/x.md"],
                 ("false", "false", "false", "false")),
                ("a file named release.yaml elsewhere", base, base, ["docs/release.yaml"],
                 ("false", "false", "false", "false"))):
            with self.subTest(case=name, event=event):
                rc, output, got = self.pr_reach_step(head_release, base_release, changed, event=event)
                self.assertEqual(rc, 0, output)
                self.assertEqual((got.get("lps_pin"), got.get("theories"), got.get("checker_repin"),
                                  got.get("runner_repin")), want, output)
        return base


class ReachStepLpsPin(LpsPinCases, unittest.TestCase):
    """The reach step's answer for the lps_pin job on a pull request, for a run with no base to compare with, and for a
    change of release.yaml's record of a fork build or of rocq.version."""

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_the_reach_step_names_a_change_to_the_pins_or_theories_for_the_lps_pin_job(self):
        """A path under theories/, toolchain/ or buck2/python/image/, a quoted one too, and release.yaml run that job;
        of these cases nothing else does (Buck2's local configuration does too: test_workflow_verdicts'
        LpsPinTestImageTest).  theories/ alone has it compile theories/.  A release.yaml whose images.checker is not
        the base's is a checker repin, one whose images.runner is not the base's a runner repin, and one either side
        the step cannot read is both; another key is neither, and each image's move is its own.  Every change that
        moves either image runs
        the job, on a pull request and in a merge queue group alike.  A run with no base to compare with (routed
        false) reads every path of the tree as changed, theories/ among them, and each image as a repin.  This test
        runs the cases (LpsPinCases) on a pull request, and ReachStepLpsPinMergeGroup's runs them in a merge queue
        group."""
        base = self.pins_or_theories_for_the_lps_pin_job("pull_request")
        rc, output, got = self.pr_reach_step(base, base, ["theories/Shapes.v"], routed="false", event="push")
        self.assertEqual((rc, got.get("lps_pin"), got.get("theories"), got.get("checker_repin"),
                          got.get("runner_repin")), (0, "true", "true", "true", "true"), output)

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_a_change_of_the_checker_s_record_or_of_rocq_version_is_a_checker_repin(self):
        """release.yaml's record of a fork build (images.checker_build) names the packages and the labels the lps_pin
        job holds the checker image to, and rocq.version the Rocq that image holds: a change that adds, changes or
        removes the record, or changes rocq.version, with images.checker left as the base's, is a checker repin and
        no runner repin.  The same record and version are none, whatever else changes.  The record is the one
        images.yml wrote (fixtures/fork-build.json), put in release.yaml as text, which no schema reads here."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            base = f.read()
        record, moved = fork_build(), fork_build()
        moved["rocq"]["commit"] = "08" * 20
        stock = "rocq:\n  package: rocq-core\n  version: 9.2.0\n"
        self.assertIn(stock, base)
        fork = base.replace(stock, stock.replace("9.2.0", record["rocq"]["opam_version"]))
        for name, head_release, base_release, want in (
                ("a record added", with_record(fork, record), base, "true"),
                ("the record's rocq.commit alone", with_record(fork, moved), with_record(fork, record), "true"),
                ("the record removed", fork, with_record(fork, record), "true"),
                ("rocq.version alone", fork, base, "true"),
                ("the same record and version, another date",
                 with_record(fork, record).replace("date: 2026-11-02", "date: 2026-11-03"), with_record(fork, record),
                 "false")):
            with self.subTest(case=name):
                rc, output, got = self.pr_reach_step(head_release, base_release, ["release.yaml"])
                self.assertEqual(rc, 0, output)
                self.assertEqual((got.get("lps_pin"), got.get("checker_repin"), got.get("runner_repin")),
                                 ("true", want, "false"), output)


class ReachStepLpsPinMergeGroup(LpsPinCases, unittest.TestCase):
    """The reach step's answer for the lps_pin job in a merge queue group."""

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_a_merge_queue_group_names_a_change_to_the_pins_or_theories_for_the_lps_pin_job(self):
        """The cases of test_the_reach_step_names_a_change_to_the_pins_or_theories_for_the_lps_pin_job, in a merge queue
        group."""
        self.pins_or_theories_for_the_lps_pin_job("merge_group")


class ReachStepProjectModel(ReachCase, unittest.TestCase):
    """The reach step runs the lps_pin job for a project's own model and for model.yaml."""

    def project_models_for_the_lps_pin_job(self, event, once):
        """The cases of test_the_reach_step_runs_the_lps_pin_job_for_a_project_s_own_model_and_for_model_yaml, run for
        event; with once, also its checks that are of no event of a case: the resolver's answer each case covers, and
        the runs for a push with no base and for several project.yaml files.  Its 24 runs of the step take 25 to 45 s
        in the pod together."""
        import yaml
        from oft import unitmodel
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            release = f.read()
        rel = "projects/curl/project.yaml"
        a, b = "a" * 40, "b" * 40
        # (case, (the base's project.yaml, the change's), changed, (lps_pin, model_yaml, model_projects,
        # checker_projects))
        for name, texts, changed, want in (
                ("model.yaml alone", None, ["tools/oft/model.yaml"], ("true", "true", "[]", "[]")),
                ("a new project naming its own model", (None, self.own()), [rel],
                 ("true", "false", '["curl"]', '["curl"]')),
                ("a project's semantics alone moves", (self.own(a), self.own(b)), [rel],
                 ("true", "false", '["curl"]', "[]")),
                ("a project's checker moves", (self.own(), self.own(digest="6" * 64)), [rel],
                 ("true", "false", '["curl"]', '["curl"]')),
                ("its published flag alone",
                 (self.own(), self.own().replace("  commit:", "  published: true\n  commit:")), [rel],
                 ("true", "false", '["curl"]', "[]")),
                ("the blocks removed", (self.own(), self.CURL), [rel], ("true", "false", '["curl"]', '["curl"]')),
                ("one block added alone", (self.CURL, self.CURL + self.SEMANTICS % a), [rel],
                 ("true", "false", '["curl"]', "[]")),
                ("a project.yaml that does not parse", (self.own(), "semantics: [\n"), [rel],
                 ("true", "false", '["curl"]', '["curl"]')),
                ("another key of project.yaml", (self.own(), self.own() + "homepage: https://curl.se\n"), [rel],
                 ("false", "false", "[]", "[]")),
                ("a new project naming neither", (None, self.CURL), [rel], ("false", "false", "[]", "[]")),
                ("a project.yaml the change does not touch", (self.own(a), self.own(b)), ["docs/checking.md"],
                 ("false", "false", "[]", "[]"))):
            with self.subTest(case=name, event=event):
                rc, output, got = self.pr_reach_step(release, release, changed, event=event,
                                                     projects={rel: texts} if texts else None)
                self.assertEqual(rc, 0, output)
                self.assertEqual((got.get("lps_pin"), got.get("model_yaml"), got.get("model_projects"),
                                  got.get("checker_projects")), want, output)
            if not once or texts is None or rel not in changed:
                continue

            # the resolver's answer, which the lps_pin job reads the head's models with
            def resolved(text):
                try:
                    return unitmodel.resolve(yaml.safe_load(release), None if text is None else yaml.safe_load(text),
                                             where=rel)
                except (unitmodel.UnitModelError, yaml.YAMLError):
                    return "refused"
            there, here = resolved(texts[0]), resolved(texts[1])
            with self.subTest(case=name, held="to the resolver's answer"):
                if there != here or "refused" in (there, here):
                    self.assertEqual(want[2], '["curl"]')
                if "refused" not in (there, here) and there.checker != here.checker:
                    self.assertEqual(want[3], '["curl"]')
        if not once:
            return
        zlib = "projects/zlib/project.yaml"
        rc, output, got = self.pr_reach_step(release, release, [rel, zlib], routed="false", event="push",
                                             projects={rel: (None, self.own()), zlib: (None, "project: zlib\n")})
        self.assertEqual((rc, got.get("lps_pin"), got.get("model_projects"), got.get("checker_projects")),
                         (0, "true", '["curl"]', '["curl"]'), output)
        # several project.yaml files of one change, read from the base by one git ls-tree and one git cat-file --batch:
        # one the base has, one it lacks, one that does not parse there, and one that is a directory there
        nghttp2, libpng = "projects/nghttp2/project.yaml", "projects/libpng/project.yaml"
        rc, output, got = self.pr_reach_step(release, release, [rel, nghttp2, libpng, zlib], projects={
            rel: (self.own(a), self.own(b)), zlib: (None, "project: zlib\n"), nghttp2: ("semantics: [\n", self.own()),
            libpng + "/x": ("x\n", None)})
        self.assertEqual((rc, got.get("model_projects"), got.get("checker_projects")),
                         (0, '["curl", "libpng", "nghttp2"]', '["libpng", "nghttp2"]'), output)
        self.assertIn("%s: not compared (a tree at " % libpng, output)

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_the_reach_step_runs_the_lps_pin_job_for_a_project_s_own_model_and_for_model_yaml(self):
        """A change of tools/oft/model.yaml runs the job (model_yaml), and so does a project.yaml whose `semantics`
        or `images` differs from the base's, a new project's among them, read with the base's PyYAML: it lists those
        projects (model_projects) and, of them, those whose images.checker moved (checker_projects), a change of
        `semantics` alone among the first.  A project.yaml either side that does not parse counts as moved, both
        blocks.  Another key of project.yaml, or a new project that names neither block, runs nothing.  With no base
        to compare with, every project that names a block is new.  Its answer covers the resolver's: whenever
        unitmodel.resolve gives the project another model or checker than the base's, or refuses either side, the
        project is listed, and whenever it gives another checker on both sides, it is listed as such.  This test runs
        the cases on a pull request, and the next one in a merge queue group."""
        self.project_models_for_the_lps_pin_job("pull_request", once=True)

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_a_merge_queue_group_runs_the_lps_pin_job_for_a_project_s_own_model_and_for_model_yaml(self):
        """The cases of test_the_reach_step_runs_the_lps_pin_job_for_a_project_s_own_model_and_for_model_yaml, in a
        merge queue group."""
        self.project_models_for_the_lps_pin_job("merge_group", once=False)


class ReachStep(ReachCase, unittest.TestCase):
    """The reach step runs the lps_pin job for a harness's own model (OSSV-775), the case test_unitmodel.READERS names
    in this class.  test_budgetwit_tools runs the step through this class's pr_reach_step (ReachCase's)."""

    @unittest.skipUnless(HAVE_PR_YML, "no .github/workflows/pr.yml beside tools/oft")
    def test_the_reach_step_runs_the_lps_pin_job_for_a_harness_s_own_model(self):
        """OSSV-775 (R1: pr.yml's plan job): a harness.yaml whose `semantics` or `images` differs from the base's, a new
        harness's among them, runs the lps_pin job as a project.yaml's does: tools/oft/ci/model-projects.py lists it by
        its unit, <project>/<harness>, in model_projects, and in checker_projects when its images.checker moved, beside
        the projects whose project.yaml moved.  Another key of a harness.yaml, a folder of the project's own
        (layout.NOT_A_HARNESS) and a harness.yaml the change does not list run nothing.  A base without the script
        counts each listed harness.yaml as moved, both lists, as it counts a project.yaml."""
        with open(os.path.join(REPO, "tools", "oft", "tests", "fixtures", "tree", "release.yaml")) as f:
            release = f.read()
        rel, project = "projects/curl/h1/harness.yaml", "projects/curl/project.yaml"
        bare, a, b = "project: curl\nharness: h1\nsummary: A fuzz target of curl.\n", "a" * 40, "b" * 40

        def own(commit="c" * 40, digest="5" * 64):
            return bare + "\n# its own model\n" + self.SEMANTICS % commit + self.IMAGES % digest

        # (case, {path: (the base's text, the change's)}, changed, (lps_pin, model_projects, checker_projects))
        for name, files, changed, want in (
                ("a new harness naming its own model", {rel: (None, own())}, [rel],
                 ("true", '["curl/h1"]', '["curl/h1"]')),
                ("a harness takes its own model", {rel: (bare, own())}, [rel], ("true", '["curl/h1"]', '["curl/h1"]')),
                ("a harness's semantics alone moves", {rel: (own(a), own(b))}, [rel], ("true", '["curl/h1"]', "[]")),
                ("a harness's checker moves", {rel: (own(), own(digest="6" * 64))}, [rel],
                 ("true", '["curl/h1"]', '["curl/h1"]')),
                ("the blocks removed", {rel: (own(), bare)}, [rel], ("true", '["curl/h1"]', '["curl/h1"]')),
                ("its project's and its own move", {rel: (own(a), own(b)), project: (self.own(a), self.own(b))},
                 [project, rel], ("true", '["curl", "curl/h1"]', "[]")),
                ("another key of harness.yaml", {rel: (own(), own().replace("A fuzz target", "The fuzz target"))},
                 [rel], ("false", "[]", "[]")),
                ("a folder of the project's own", {"projects/curl/bin/harness.yaml": (None, own())},
                 ["projects/curl/bin/harness.yaml"], ("false", "[]", "[]")),
                ("a harness.yaml the change does not list", {rel: (own(a), own(b))}, ["docs/checking.md"],
                 ("false", "[]", "[]"))):
            for event in ("pull_request", "merge_group"):
                with self.subTest(case=name, event=event):
                    rc, output, got = self.pr_reach_step(release, release, changed, event=event, projects=files)
                    self.assertEqual(rc, 0, output)
                    self.assertEqual((got.get("lps_pin"), got.get("model_projects"), got.get("checker_projects")),
                                     want, output)
        with self.subTest(case="a base without the script"):
            rc, output, got = self.pr_reach_step(release, release, [rel], old_base_tools=True,
                                                 projects={rel: (own(a), own(b))})
            self.assertEqual(rc, 0, output)
            self.assertEqual((got.get("lps_pin"), got.get("model_projects"), got.get("checker_projects")),
                             ("true", '["curl/h1"]', '["curl/h1"]'), output)


class ImagesDailyRun(unittest.TestCase):
    PUBLIC_TREE = "e" * 40
    OLD_TREE = "d" * 40
    PINNED = "ghcr.io/theorem-labs/oss-fuzz-theorems-runner@sha256:" + "0" * 64

    def plan_step(self, versions, attested, labels):
        """images.yml's plan step on a daily run, as the workflow runs it, with stand-ins for gh and docker: the runner
        package's build- versions `versions` (digests, newest first), `attested` {digest: attestations this
        repository holds} (a digest not in it: the call fails), and `labels` {digest: its tools/oft tree label}.
        (its exit, its output, the outputs it wrote)."""
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "release.yaml"), "w") as f:
                f.write("images:\n  runner: %s\n" % self.PINNED)
            data = {"versions": versions, "attested": attested, "labels": labels,
                    "commit": "c" * 40, "tree": self.PUBLIC_TREE}
            with open(os.path.join(d, "data.json"), "w") as f:
                json.dump(data, f)
            os.mkdir(os.path.join(d, "bin"))
            stand_in = (
                "#!%s\nimport json, os, sys\n"
                "data = json.load(open(os.path.join(os.environ['STAND_IN_DATA'])))\n"
                "a = sys.argv[1:]\n" % sys.executable)
            gh = stand_in + (
                "path = a[1]\n"
                "if path.endswith('/commits/main'): print(data['commit'])\n"
                "elif '/contents/tools?' in path: print(data['tree'])\n"
                "elif '/versions?' in path: print('\\n'.join(data['versions']))\n"
                "elif '/attestations/' in path:\n"
                "    d = path.rsplit('/', 1)[1]\n"
                "    if d not in data['attested']: sys.exit('gh: Not Found (HTTP 404)')\n"
                "    print(data['attested'][d])\n"
                "else: sys.exit('gh stand-in: %r' % a)\n")
            docker = stand_in + (
                "ref = a[3]\n"
                "d = ref.rsplit('@', 1)[1]\n"
                "tree = data['labels'].get(d)\n"
                "print(json.dumps({'oss-fuzz-theorems.tools.tree': tree} if tree else {}))\n")
            for name, text in (("gh", gh), ("docker", docker)):
                with open(os.path.join(d, "bin", name), "w") as f:
                    f.write(text)
                os.chmod(os.path.join(d, "bin", name), 0o755)
            step = next(s for s in yamlio.load_file(IMAGES_YML)["jobs"]["plan"]["steps"] if s.get("id") == "plan")
            script = os.path.join(d, "plan.sh")
            with open(script, "w") as f:
                f.write(step["run"])
            tmp = os.path.join(d, "runner-temp")
            os.mkdir(tmp)
            out = os.path.join(d, "output")
            env = dict(os.environ, PATH=os.path.join(d, "bin") + os.pathsep + os.environ["PATH"], RUNNER_TEMP=tmp,
                       GITHUB_OUTPUT=out, GITHUB_STEP_SUMMARY=os.path.join(d, "summary"), EVENT="schedule",
                       CHOICE="", BEFORE="", GH_TOKEN="x", GITHUB_REF="refs/heads/main",
                       GITHUB_REPOSITORY_OWNER="theorem-labs", GITHUB_REPOSITORY="theorem-labs/oss-verify-proofs",
                       STAND_IN_DATA=os.path.join(d, "data.json"))
            r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", script], cwd=d, env=env,
                               capture_output=True, text=True)
            got = {}
            if os.path.exists(out):
                with open(out) as f:
                    got = dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line)
            return r.returncode, r.stdout + r.stderr, got

    @unittest.skipUnless(os.path.exists(IMAGES_YML) and shutil.which("jq"), "no images.yml beside tools/oft, or no jq")
    def test_the_daily_run_compares_the_newest_attested_runner(self):
        """A push that failed after `docker push` leaves a newest version with no attestation, labelled with the
        public tools tree; the attestations call answers it with an empty list.  The daily run passes over it and
        compares the newest runner this workflow finished, so a tree no attested runner carries is built again."""
        failed, finished = "sha256:" + "a" * 64, "sha256:" + "b" * 64
        labels = {failed: self.PUBLIC_TREE, finished: self.OLD_TREE}
        for name, attested in (("an empty list", {failed: 0, finished: 1}), ("a refused call", {finished: 2})):
            with self.subTest(newest_unattested=name):
                rc, output, got = self.plan_step([failed, finished], attested, labels)
                self.assertEqual(rc, 0, output)
                self.assertIn("runner ghcr.io/theorem-labs/oss-fuzz-theorems-runner@%s" % finished, output)
                # one leg per image (the checker has one per model, OSSV-769, and two builds of release.yaml's,
                # OSSV-582): the runner's stock build
                self.assertEqual(got.get("images"), '[{"image":"runner","build":"stock"}]', output)
        rc, output, got = self.plan_step([finished], {finished: 1}, {finished: self.PUBLIC_TREE})
        self.assertEqual((rc, got.get("images")), (0, "[]"), output)

    @unittest.skipUnless(os.path.exists(IMAGES_YML) and shutil.which("jq"), "no images.yml beside tools/oft, or no jq")
    def test_the_daily_run_says_why_it_compares_the_pinned_runner(self):
        """With no attested runner, the run compares the runner release.yaml pins, and its log says why."""
        rc, output, got = self.plan_step(["sha256:" + "a" * 64], {}, {"sha256:" + "0" * 64: self.PUBLIC_TREE})
        self.assertEqual((rc, got.get("images")), (0, "[]"), output)
        self.assertIn("::warning::no pushed runner has an attestation of this repository", output)
        self.assertIn("runner %s" % self.PINNED, output)



FINDING = "findings/zlib/checksum_fuzzer/stand-in-abort"
UNPATCHED = "findings/zlib/unpatched.yaml"


def prune(t):
    """Mark the fixture finding pruned, its record showing no statement false, and drop its patch from the series."""
    y = t.yaml(FINDING + "/finding.yaml")
    y["state"] = "pruned"
    y["input"] = {b: dict(y["control"][b]) for b in y["control"]}
    t.put_yaml(FINDING + "/finding.yaml", y)
    t.write("findings/zlib/checksum_fuzzer/series", "")


def withhold_checksum_fuzzer(t):
    """Withhold every published checksum_fuzzer build and statement, but leave its findings and unpatched pins: the
    planner must still rerun the finding on the latter."""
    y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
    n = 0
    for build in y["builds"].values():
        build["withheld"] = "not-yet-published"
        for key in ("bytes", "sha256", "segments"):
            build.pop(key, None)
        n += 1
    for statement in y["statements"].values():
        for key in ("witness", "binds_checks"):
            statement.pop(key, None)
        statement["status"], statement["withheld"] = "withheld", "not-yet-published"
    t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
    release = t.yaml("release.yaml")
    release["counts"]["binaries"] -= n
    t.put_yaml("release.yaml", release)


def unpatched_release(t, assets, tamper=None):
    """Give the unpatched builds that the fixture's unpatched.yaml pins stand-in bytes, pack them as
    zlib-unpatched-bin.tar.zst in `assets`, and pin both levels of SHA-256 in unpatched.yaml."""
    y = t.yaml(UNPATCHED)
    files = {}
    for h, builds in y["harnesses"].items():
        for b, rec in builds.items():
            data = b"\x7fELF unpatched stand-in for " + rec["file"].encode()
            files["%s/%s" % (h, rec["file"])] = data
            rec["bytes"], rec["sha256"] = len(data), hashlib.sha256(data).hexdigest()
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w") as tf:
        for name, data in (tamper(files) if tamper else files).items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))
    tar = os.path.join(assets, "zlib-unpatched-bin.tar")
    with open(tar, "wb") as f:
        f.write(raw.getvalue())
    subprocess.run(["zstd", "-q", "-f", "--rm", tar], check=True)
    y["asset"]["bytes"] = os.path.getsize(tar + ".zst")
    y["asset"]["sha256"] = facts.sha256_file(tar + ".zst")
    t.put_yaml(UNPATCHED, y)
    return files


# The unpatched binaries, run under qemu: a build aborts on an input that has the line "<build>: abort", prints
# "differs" first on one that has "<build>: differs", and otherwise prints "ran" and exits 0.
QEMU_BY_BUILD = ('b="${1##*.}"\n'
                 'if grep -qax "$b: abort" "$2"; then kill -ABRT $$; fi\n'
                 'if grep -qax "$b: differs" "$2"; then echo differs; fi\n'
                 'echo ran\nexit 0\n')


@unittest.skipUnless(HAVE_ZSTD, "zstd is not installed")
class Findings(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        self.assets = os.path.join(self.d.name, "assets")
        os.makedirs(self.assets)
        self.old_path = os.environ["PATH"]
        self.tl = Tools(self.d.name)
        self.tl.put("qemu-riscv64", QEMU_BY_BUILD)
        os.environ["PATH"] = self.tl.bin + os.pathsep + self.old_path

    def tearDown(self):
        os.environ["PATH"] = self.old_path
        self.d.cleanup()

    def ready(self, t, ported=False):
        """Fetch the unpatched binaries of t's findings; with ported, after moving the findings and unpatched.yaml to
        the per-project layout, as `oft port-layout` moves them."""
        add_findings(t)
        unpatched_release(t, self.assets)
        if ported:
            self.ported(t)
        rc, out = run(fetch.fetch, t.root, ["zlib"], source=self.assets, findings=True)
        self.assertEqual(rc, 0, out)

    def ported(self, t):
        """Move t to the per-project layout, as `oft port-layout` does, and render it again."""
        self.assertEqual(port.port_worktree(t.root, out=io.StringIO()), 0)
        self.assertEqual(t.generate(), 0, t.last_output)

    def check(self, t, **kw):
        return run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="findings", **kw)

    def test_old_layout_findings_unpack_into_unpatched_bin(self):
        with tree() as t:
            add_findings(t)
            files = unpatched_release(t, self.assets)
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=self.assets, findings=True)
            self.assertEqual(rc, 0, out)
            self.assertIn("zlib: zlib-unpatched-bin.tar.zst", out)
            self.assertIn("8 binaries, each SHA-256 checked", out)
            for name, data in files.items():
                with open(t.path("projects/zlib/unpatched-bin", name), "rb") as f:
                    self.assertEqual(f.read(), data)
            self.assertFalse(os.path.exists(t.path("projects/zlib/bin")), "the published binaries are not fetched")
            self.assertEqual([str(f) for f in t.lint()], [], "the fetched binaries are never tracked")

    def test_findings_unpack_into_unpatched_bin(self):
        with tree() as t:
            add_findings(t)
            files = unpatched_release(t, self.assets)
            self.ported(t)
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=self.assets, findings=True)
            self.assertEqual(rc, 0, out)
            for name, data in files.items():
                p = t.path("projects/zlib/unpatched-bin", name)
                self.assertTrue(os.path.isfile(p), p)
                with open(p, "rb") as f:
                    self.assertEqual(f.read(), data)
            self.assertFalse(os.path.exists(t.path("findings")))

    def test_fetch_unpacks_the_licence_files_beside_the_unpatched_binaries(self):
        """The unpatched archive may carry the licence files of the components compiled into its binaries, as a
        published one does; they go to projects/<p>/unpatched-bin/LICENSES/."""
        lic = {"LICENSES/zlib/LICENSE": b"zlib licence\n"}
        with tree() as t:
            add_findings(t)
            unpatched_release(t, self.assets, tamper=lambda f: dict(f, **lic))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=self.assets, findings=True)
            self.assertEqual(rc, 0, out)
            self.assertIn("8 binaries, each SHA-256 checked; 1 licence files", out)
            with open(t.path("projects/zlib/unpatched-bin/LICENSES/zlib/LICENSE"), "rb") as f:
                self.assertEqual(f.read(), lic["LICENSES/zlib/LICENSE"])
            self.assertEqual([str(f) for f in t.lint()], [], "the fetched licence files are never tracked")

    def test_fetch_lists_the_unpatched_asset(self):
        with tree() as t:
            add_findings(t)
            rc, out = run(fetch.fetch, t.root, ["zlib"], findings=True, listing=True)
            self.assertEqual(rc, 0, out)
            self.assertEqual(out, "findings-zlib zlib-unpatched-bin.tar.zst %s\n" % t.yaml(UNPATCHED)["asset"]["sha256"])

    def test_fetch_refuses_a_member_whose_sha256_differs_from_unpatched_yaml(self):
        with tree() as t:
            add_findings(t)
            unpatched_release(t, self.assets, tamper=lambda f: dict(
                f, **{"checksum_fuzzer/checksum_fuzzer.asan": b"\x7fELF other"}))
            rc, out = run(fetch.fetch, t.root, ["zlib"], source=self.assets, findings=True)
            self.assertEqual(rc, 1)
            self.assertIn("checksum_fuzzer/checksum_fuzzer.asan does not match its unpatched.yaml SHA-256", out)
            plain = "projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.plain"
            self.assertFalse(os.path.exists(t.path(plain)), plain)

    def test_fetch_refuses_a_project_without_unpatched_binaries(self):
        with tree() as t:
            add_findings(t)
            rc, out = run(fetch.fetch, t.root, ["json"], source=self.assets, findings=True)
            self.assertEqual(rc, 1)
            self.assertIn("json: no findings/json/unpatched.yaml", out)

    def test_fetch_names_the_unpatched_yaml_a_new_layout_project_lacks(self):
        with tree() as t:
            add_findings(t)
            self.ported(t)
            rc, out = run(fetch.fetch, t.root, ["json"], source=self.assets, findings=True)
            self.assertEqual(rc, 1)
            self.assertIn("json: no projects/json/unpatched.yaml", out)

    def test_a_finding_whose_runs_match_its_record(self):
        with tree() as t:
            self.ready(t)
            rc, out = self.check(t)
            self.assertEqual(rc, 0, out)
            self.assertIn(FINDING + ": 6 runs match the record; the input shows asan_agrees and asan_ubsan_agrees "
                          "false\n", out)
            self.assertIn("oft check: 1 step(s) passed, 0 failed", out)

    def test_a_recorded_stdout_that_differs_names_the_build_the_input_and_both_values(self):
        with tree() as t:
            self.ready(t)
            y = t.yaml(FINDING + "/finding.yaml")
            y["input"]["plain"]["stdout_sha256"] = "0" * 63 + "1"
            t.put_yaml(FINDING + "/finding.yaml", y)
            rc, out = self.check(t)
            self.assertEqual(rc, 1)
            self.assertIn("FAIL %s: input.bin on plain: stdout_sha256 is %s, recorded %s" % (
                FINDING, y["control"]["plain"]["stdout_sha256"], "0" * 63 + "1"), out)

    def test_an_unpatched_binary_that_is_not_the_pinned_one(self):
        with tree() as t:
            self.ready(t)
            with open(t.path("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.asan"), "ab") as f:
                f.write(b"!")
            rc, out = self.check(t)
            self.assertEqual(rc, 1)
            self.assertIn("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.asan does not match its SHA-256 "
                          "in findings/zlib/unpatched.yaml (run ./oft fetch --findings zlib)", out)

    def test_a_control_of_the_other_half_of_a_split_statement_is_refused(self):
        """check_finding reads the first bytes of control.bin (facts.in_half): a control of the other half of a split
        halts statement (test_scripted_split) would show it nothing whatever it did, so it is refused before the runs
        are compared; a control of its half is compared as any other.  Lint refuses that control too
        (rules._finding), so check_finding is called here on the loaded facts, as `oft check --parts findings` calls
        it on each finding."""
        from oft.tests.test_scripted_split import COUNTING, DSL, ORDINARY, SPLIT_FINDING, with_split
        ran = {"exit": 0, "stdout_sha256": hashlib.sha256(b"ran\n").hexdigest(),
               "stderr_sha256": hashlib.sha256(b"").hexdigest()}
        with tree() as t:
            self.ready(t)
            y = t.yaml(DSL)
            with_split(y)
            t.put_yaml(DSL, y)
            t.put_yaml(SPLIT_FINDING + "/finding.yaml", {
                "schema": "oss-fuzz-theorems/finding/1", "statements": ["plain_halts"], "state": "open",
                "summary": "A stand-in finding for these tests; it describes no bug in zlib.", "calls": 1,
                "input": {"plain": ran}, "control": {"plain": ran}})
            t.write(SPLIT_FINDING + "/input.bin", ORDINARY, mode="wb")
            for control, refused in ((ORDINARY + b"c", False), (COUNTING, True)):
                t.write(SPLIT_FINDING + "/control.bin", control, mode="wb")
                loaded = facts.load(t.root)
                h = loaded.projects["zlib"].harnesses["api-driver"]
                f = loaded.findings["zlib/api-driver/split-stand-in"]
                out = io.StringIO()
                with tempfile.TemporaryDirectory(dir=self.d.name) as work:
                    if refused:
                        with self.assertRaisesRegex(check.CheckError, "the control is not of plain_halts's half: "
                                                                      "control.bin asks for counting mode"):
                            check.check_finding(t.root, h, f, "qemu-riscv64", 30, work, out)
                    else:
                        check.check_finding(t.root, h, f, "qemu-riscv64", 30, work, out)
                        self.assertIn("2 runs match the record", out.getvalue())

    def test_a_new_layout_finding_is_checked_against_its_unpatched_yaml(self):
        with tree() as t:
            self.ready(t, ported=True)
            rc, out = self.check(t)
            self.assertEqual(rc, 0, out)
            self.assertIn("projects/zlib/checksum_fuzzer/findings/stand-in-abort: 6 runs match the record", out)
            with open(t.path("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.asan"), "ab") as f:
                f.write(b"!")
            rc, out = self.check(t)
            self.assertEqual(rc, 1)
            self.assertIn("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.asan does not match its SHA-256 "
                          "in projects/zlib/unpatched.yaml (run ./oft fetch --findings zlib)", out)

    def test_a_pruned_finding_that_still_reproduces(self):
        with tree() as t:
            self.ready(t)
            prune(t)
            rc, out = self.check(t)
            self.assertEqual(rc, 1)
            self.assertIn("FAIL %s: pruned, but still reproduces: on the unpatched binaries the input shows "
                          "asan_agrees and asan_ubsan_agrees false" % FINDING, out)

    def test_a_pruned_finding_whose_input_agrees(self):
        with tree() as t:
            self.ready(t)
            prune(t)
            t.write(FINDING + "/input.bin", b"\0\0\0\0\0\0\nno longer aborts\n", "wb")
            rc, out = self.check(t)
            self.assertEqual(rc, 0, out)
            self.assertIn(FINDING + ": 6 runs match the record; pruned: the input shows no statement false\n", out)

    def record_split_finding(self, statement, input_bytes, control_bytes, state="open"):
        from oft.tests.test_scripted_split import DSL, SPLIT_FINDING, with_split

        self.tl.put("qemu-riscv64", 'if grep -qax "exit 17" "$2"; then exit 17; fi\n' + QEMU_BY_BUILD)
        with tree() as t:
            self.ready(t)
            harness = t.yaml(DSL)
            with_split(harness)
            t.put_yaml(DSL, harness)
            finding = {"schema": "oss-fuzz-theorems/finding/1", "statements": [statement], "state": state,
                       "summary": "A stand-in for the scripted driver record tests.", "calls": 1}
            if state == "pruned":
                finding["patch"] = "0002-split-stand-in.patch"
                fixture_patch = t.yaml(FINDING + "/finding.yaml")["patch"]
                t.write(SPLIT_FINDING + "/" + finding["patch"], t.read(FINDING + "/" + fixture_patch))
            t.put_yaml(SPLIT_FINDING + "/finding.yaml", finding)
            t.write(SPLIT_FINDING + "/input.bin", input_bytes, mode="wb")
            t.write(SPLIT_FINDING + "/control.bin", control_bytes, mode="wb")
            return run(check.run, t.root, ["zlib/api-driver"], parts="findings", record=True)

    def test_record_counts_a_signal_on_a_counting_input(self):
        from oft.tests.test_scripted_split import COUNTING, SPLIT_FINDING

        rc, out = self.record_split_finding("plain_halts_counting", COUNTING + b"\nplain: abort\n", COUNTING)
        self.assertEqual(rc, 0, out)
        start = "# %s/finding.yaml: add these runs\n" % SPLIT_FINDING
        self.assertIn(start, out)
        recorded = yamlio.load(out.split(start, 1)[1].split("\noft check:", 1)[0])
        self.assertEqual(recorded["input"]["plain"]["signal"], "SIGABRT")
        self.assertEqual(recorded["input"]["plain"]["exit"], 134)
        self.assertEqual(recorded["control"]["plain"]["exit"], 0)

    def test_record_refuses_a_counting_input_for_an_open_ordinary_halts(self):
        from oft.tests.test_scripted_split import COUNTING, ORDINARY

        rc, out = self.record_split_finding("plain_halts", COUNTING + b"\nexit 17\n", ORDINARY)
        self.assertEqual(rc, 1, out)
        self.assertIn("the input does not show plain_halts false", out)
        self.assertNotIn("add these runs", out)

    def test_record_accepts_a_pruned_ordinary_halts_finding_with_a_counting_input(self):
        from oft.tests.test_scripted_split import COUNTING, ORDINARY, SPLIT_FINDING

        rc, out = self.record_split_finding("plain_halts", COUNTING + b"\nexit 17\n", ORDINARY, state="pruned")
        self.assertEqual(rc, 0, out)
        self.assertIn("# %s/finding.yaml: add these runs" % SPLIT_FINDING, out)
        self.assertIn("exit: 17", out)

    def test_record_refuses_a_signal_on_a_counting_control(self):
        from oft.tests.test_scripted_split import COUNTING

        aborts = COUNTING + b"\nplain: abort\n"
        rc, out = self.record_split_finding("plain_halts_counting", aborts, aborts + b"control\n")
        self.assertEqual(rc, 1, out)
        self.assertIn("the control does not behave normally", out)
        self.assertNotIn("add these runs", out)

    def test_record_prints_the_runs_to_commit(self):
        with tree() as t:
            self.ready(t)
            y = t.yaml(FINDING + "/finding.yaml")
            recorded = {"input": y.pop("input"), "control": y.pop("control")}
            t.put_yaml(FINDING + "/finding.yaml", y)
            rc, out = self.check(t)
            self.assertEqual(rc, 1, "without --record, a finding with no runs is a tree error")
            self.assertIn("no runs recorded", out)
            rc, out = self.check(t, record=True)
            self.assertEqual(rc, 0, out)
            head = "# %s/finding.yaml: add these runs\n" % FINDING
            self.assertIn(head, out)
            printed = out.split(head, 1)[1].split("\noft check:", 1)[0]
            self.assertEqual(yamlio.load(printed), recorded)
            t.put_yaml(FINDING + "/finding.yaml", dict(y, **yamlio.load(printed)))
            self.assertEqual(self.check(t)[0], 0)

    def test_record_prints_no_runs_unless_the_input_shows_each_statement_false(self):
        """The final gate's case: the record names asan_agrees and plain_halts, and its input aborts asan but exits 0
        on plain.  Runs printed for it would anchor a record lint refuses, whose statements never shrink."""
        with tree() as t:
            self.ready(t)
            y = t.yaml(FINDING + "/finding.yaml")
            del y["input"], y["control"]
            y["statements"] = ["asan_agrees", "plain_halts"]
            t.put_yaml(FINDING + "/finding.yaml", y)
            rc, out = self.check(t, record=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL %s: on the unpatched binaries the input does not show plain_halts false, so there are "
                          "no runs to record" % FINDING, out)
            self.assertNotIn("add these runs", out)

    def test_record_prints_no_runs_when_the_control_shows_a_statement_false(self):
        with tree() as t:
            self.ready(t)
            y = t.yaml(FINDING + "/finding.yaml")
            del y["input"], y["control"]
            t.put_yaml(FINDING + "/finding.yaml", y)
            t.write(FINDING + "/control.bin", b"\0\0\0\0\0\0\nasan: abort\n", "wb")
            rc, out = self.check(t, record=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL %s: the control does not behave normally: on the unpatched binaries it shows asan_agrees "
                          "false, so there are no runs to record" % FINDING, out)
            self.assertNotIn("add these runs", out)

    def test_record_of_a_pruned_finding_prints_runs_only_when_the_input_shows_none_false(self):
        with tree() as t:
            self.ready(t)
            prune(t)
            y = t.yaml(FINDING + "/finding.yaml")
            del y["input"], y["control"]
            t.put_yaml(FINDING + "/finding.yaml", y)
            rc, out = self.check(t, record=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("pruned, but still reproduces", out)
            self.assertNotIn("add these runs", out)
            t.write(FINDING + "/input.bin", b"\0\0\0\0\0\0\nno longer aborts\n", "wb")
            rc, out = self.check(t, record=True)
            self.assertEqual(rc, 0, out)
            self.assertIn("add these runs", out)

    def test_record_prints_no_runs_when_a_build_times_out(self):
        """A timeout is not a fixed outcome: a slower or faster machine gives another.  The input runs past the limit
        on its first build, so --record fails, prints nothing, and the record stays a draft; the same timeout in a
        re-run fails that run."""
        self.tl.put("qemu-riscv64", 'if grep -qax "slow" "$2"; then exec sleep 30; fi\n' + QEMU_BY_BUILD)
        with tree() as t:
            self.ready(t)
            t.write(FINDING + "/input.bin", b"\0\0\0\0\0\0\nasan: abort\nslow\n", "wb")
            y = t.yaml(FINDING + "/finding.yaml")
            del y["input"], y["control"]
            t.put_yaml(FINDING + "/finding.yaml", y)
            rc, out = self.check(t, record=True, timeout=1)
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL %s: input.bin on plain ran past the 1 s limit: a timeout is not a fixed outcome, so "
                          "there are no runs to record" % FINDING, out)
            self.assertNotIn("add these runs", out)
        with tree() as t:
            self.ready(t)
            t.write(FINDING + "/input.bin", b"\0\0\0\0\0\0\nasan: abort\nslow\n", "wb")
            rc, out = self.check(t, timeout=1)
            self.assertEqual(rc, 1, out)
            self.assertIn("ran past the 1 s limit: a timeout is not a fixed outcome, so the record is not reproduced",
                          out)

    def test_record_prints_no_runs_ended_by_a_signal_no_finding_records(self):
        """The cross-model review's case: the input's asan runs die of SIGKILL, which the finding schema and the
        ledger refuse, so --record fails and prints nothing."""
        self.tl.put("qemu-riscv64", 'b="${1##*.}"\ncase "$b" in asan|asan-ubsan) '
                    'if grep -qax "$b: abort" "$2"; then kill -KILL $$; fi ;; esac\n' + QEMU_BY_BUILD)
        with tree() as t:
            self.ready(t)
            y = t.yaml(FINDING + "/finding.yaml")
            del y["input"], y["control"]
            t.put_yaml(FINDING + "/finding.yaml", y)
            rc, out = self.check(t, record=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("FAIL %s: input.bin on asan ended by SIGKILL, which a finding's run does not record (only "
                          "SIGABRT, SIGILL, SIGSEGV, SIGBUS, SIGFPE, SIGTRAP), so there are no runs to record" % FINDING,
                          out)
            self.assertNotIn("add these runs", out)

    def test_the_run_shape_matches_the_finding_schema(self):
        """rules.run_ok, which --record and the ledger share, allows the signals the finding schema allows."""
        self.assertEqual(tuple(schema.load_schema("finding")["defs"]["run"]["fields"]["signal"]["values"]),
                         rules.RUN_SIGNALS)

    def test_record_without_the_findings_part(self):
        with tree() as t:
            self.ready(t)
            rc, out = run(check.run, t.root, ["zlib/checksum_fuzzer"], parts="counterexamples", record=True)
            self.assertEqual(rc, 1)
            self.assertIn("--record records findings: add findings to --parts", out)

    def test_a_unit_without_findings_has_nothing_to_check(self):
        with tree() as t:
            self.ready(t)
            rc, out = run(check.run, t.root, ["json/fuzzer-parse_bjdata"], parts="findings")
            self.assertEqual(rc, 1)
            self.assertIn("json/fuzzer-parse_bjdata: nothing to check for parts findings", out)

    def test_the_counterexample_check_is_unchanged_by_the_shared_run(self):
        with tree() as t:
            json_binary(t)
            t.write("counterexamples/json/fuzzer-parse_bjdata/plain_halts/input.bin",
                    "\0\0\0\0\0\0\nplain: abort\n")
            rc, out = run(check.run, t.root, ["json/fuzzer-parse_bjdata"], parts="counterexamples")
            self.assertEqual(rc, 0, out)
            self.assertIn("reproduces (exit 134 SIGABRT); control exits 0", out)

    def test_check_units_runs_a_withheld_finding_without_published_units(self):
        with tree() as t:
            add_findings(t)
            withhold_checksum_fuzzer(t)
            unpatched_release(t, self.assets)
            log = os.path.join(self.d.name, "check-units.log")
            tl = self.tl
            tl.put("qemu-riscv64", QEMU_BY_BUILD)
            tl.put("gh", """echo "gh $*" >> "$CHECK_UNITS_LOG"
for arg; do
  case "$arg" in *-unpatched-bin.tar.zst) cp "$CHECK_UNITS_SOURCE/$arg" "$CHECK_UNITS_DEST/$arg"; exit 0 ;; esac
done
exit 2
""")
            fake_docker(tl, self.d.name)
            assets = os.path.join(self.d.name, "ci-assets")
            os.makedirs(assets)
            tools = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
            script = os.path.join(tools, "ci", "check-units.sh")
            env = dict(os.environ, PATH=tl.bin + os.pathsep + self.old_path, WORK=t.root, TOOLS=os.path.dirname(tools),
                       UNITS="", PROOF_UNITS='""', PROJECTS="", CX_UNITS="", FINDINGS="zlib/checksum_fuzzer",
                       ASSETS=assets,
                       PYDEPS=self.d.name, GITHUB_REPOSITORY="example/proofs",
                       CHECK_UNITS_LOG=log, CHECK_UNITS_SOURCE=self.assets, CHECK_UNITS_DEST=assets,
                       PYTHONDONTWRITEBYTECODE="1")
            r = subprocess.run(["bash", script], env=env, capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("oft check: 1 step(s) passed, 0 failed", r.stdout)
            with open(log) as f:
                calls = f.read()
            self.assertIn("gh release download findings-zlib", calls)
            self.assertIn("python3 -m oft.check --root /work --facts-from /facts zlib/checksum_fuzzer --parts findings",
                          calls)
            self.assertNotIn("statements,proofs", calls)
            # in the runner image, the facts too, since no build is checked; the finding's view holds its unpatched
            # binaries and its records, and no proof
            self.assertNotIn("oss-fuzz-theorems-checker", calls)
            run = next(l for l in calls.splitlines() if "--parts findings" in l)
            for rel in ("projects/zlib/unpatched-bin/checksum_fuzzer", "findings/zlib/checksum_fuzzer",
                        "findings/zlib/unpatched.yaml", "projects/zlib/checksum_fuzzer/harness.yaml",
                        "projects/zlib/project.yaml"):
                self.assertIn(":/work/%s:ro " % rel, run)
            self.assertNotIn("/work/proofs", run)
            self.assertNotIn("/work/projects/zlib/bin", run)
            self.assertNotIn("/work/dune-project", run)

    def test_facts_from_checks_a_finding_in_a_view_of_its_unit(self):
        """The finding's record and its project's unpatched.yaml come from the facts --facts-to wrote from the whole
        tree.  In a view of the unit, where a plain run fails (no release.yaml), the finding is checked as a plain run
        on the whole tree checks it."""
        with tree() as t:
            self.ready(t)
            d = os.path.join(self.d.name, "facts")
            plain = self.check(t)
            self.assertEqual(self.check(t, facts_to=d)[0], 0)
            view = unit_view(t, "zlib/checksum_fuzzer", os.path.join(self.d.name, "view"))
            self.assertEqual(run(check.run, view, ["zlib/checksum_fuzzer"], parts="findings")[0], 1)
            rc, out = run(check.run, view, ["zlib/checksum_fuzzer"], parts="findings", facts_from=d)
            self.assertEqual((rc, same_run(out)), (plain[0], same_run(plain[1])))
            self.assertEqual(rc, 0, out)
            self.assertIn(FINDING + ": 6 runs match the record; the input shows asan_agrees and asan_ubsan_agrees "
                          "false\n", out)

    def test_record_goes_with_neither_facts_to_nor_facts_from(self):
        """--record loads a tree whose findings may have no runs yet, so that it can record them: --facts-to writes the
        facts of a tree the rules pass, and --facts-from loads no tree."""
        with tree() as t:
            self.ready(t)
            d = os.path.join(self.d.name, "facts")
            rc, out = self.check(t, record=True, facts_to=d)
            self.assertEqual(rc, 1, out)
            self.assertTrue(out.startswith("FAIL --record"), out)
            self.assertFalse(os.path.exists(d), "no facts are written")
            self.assertEqual(self.check(t, facts_to=d)[0], 0)
            rc, out = self.check(t, record=True, facts_from=d)
            self.assertEqual(rc, 1, out)
            self.assertTrue(out.startswith("FAIL --record"), out)
            self.assertNotIn("runs match", out)


if __name__ == "__main__":
    unittest.main()
