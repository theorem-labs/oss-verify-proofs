"""The unit check's driver: `oft check`'s steps, unchanged, over a view of one part of one unit and what Buck2 built
for it.

usage: python3 -P -B unit_check.py --root VIEW --tools DIR --pydeps DIR --facts DIR --unit P/H
           --part build|counterexamples|findings [--lemmas | --proof-gib G] [--rocqchk] [--declared-flags F]
           [--programs F] --vo-map F --flags-map F --bin-map F --out LOG

It puts --tools and --pydeps on sys.path and imports oft.check as it is. VIEW holds the part's files at their tree
paths (each `.v` in its normal form, the code action's output); DIR/<p>/<h>.yaml is the unit's facts, which
`oft check --facts-to` wrote over the whole tree. Each map is JSON whose paths are read from the map's own folder: the
vo map gives each `.vo`'s tree path its file, the flags map each `.v`'s tree path the flags output of its compile (the
JSON list of the compile's arguments after `compile`), and the bin map is a list of archive trees, whose members are
named <h>/<file> as `oft fetch` unpacks them. F of --declared-flags is the JSON list of the flags that the compiles'
toolchain entry declares, and F of --programs, which the build part takes, the JSON of the programs that the check's
wrappers run, whose paths are read from its own folder too (lay_programs). G of --proof-gib is the GiB that one proof
of the build part may take (memory_classes.proof_gib); it does not go with --lemmas, since check.run checks the lemmas
after the proofs one at a time and before them at more, so that the record would differ with the count.

Before the steps, for the build part: each flags output, less the declared flags where none of them is one of
check.UNSOUND_FLAGS, must hold no flag that check.bad_proof_flags refuses, and, declared or not, no form of the option
that skips the kernel's check of Qed bodies (skips_qed), or the run fails with `FAIL <file>: Buck2 compiled it with
<flags>` and nothing else runs, as it does where a `.vo` has no flags output, so that no compile goes unread; each `.vo`
is linked to VIEW/_build/default/<tree path>; each flags output, its source named by its tree path, is an entry of
VIEW/_build/trace.csexp, where the proofs step reads the flags of each proof folder's compiles as it reads dune's; and
the proof library's lib/dune and each dependency's dune file that differ from their rendering are unlinked and written
new, as tools/oft/ci/check-units.sh writes them, so that no write reaches an input file that the worker linked into
VIEW; and the programs are laid in a folder of their own under TMPDIR, which is first on PATH while the steps run. With
G, the check runs as many proofs at once as proof_jobs reads from this process's own cgroup limits and the CPUs that it
may run on, and says how many, and what it read, on stderr; where that is more than one, each `.v` of the unit's proof
library is linked beside its `.vo` (place_library_sources), and, for each statement's process, sys.executable is the
laid bin/python3 and --pydeps is first on PYTHONPATH, with PYTHONSAFEPATH and PYTHONNOUSERSITE set, while the steps run.
For every part, the unit's binaries folder (oft.unitpaths.binaries) is the <h>/ folder of the bin map's archive tree.
For the counterexamples and findings parts, this process's core-dump filter is 0, which each qemu inherits.

Then check.Compilation is a class that compiles nothing: for each dune target it resolves the `.vo` files that Buck2
built, a line `rocq <tree path>` in the build's log for each, and status 1 with `Error: Buck2 built no <target>` for a
target of none; and check.run checks the unit with --facts-from DIR, that many proofs at once with G and one at a time
without. The class is restored after the run, whatever ends it, so every step of run() runs as it is, a step that a
later `oft check` adds included.

Its stdout is run()'s lines as run() prints them, and its status run()'s: 0 pass, 1 fail, 7 VOID; 2 is its own usage
error. Only on 0 does it write LOG, a record of the pass that holds no path that differs between two builds and is the
same bytes for any number of proofs at once: the unit, the part, the status and run()'s lines, less the stack line, the
work folder of the last line, VIEW's path, every other absolute path and the lines that only a run of more than one
proof at once prints, its proofs' claims in statement order (record).
"""
import argparse
import json
import os
import re
import shutil
import sys
import tempfile

PARTS = ("build", "counterexamples", "findings")
# An absolute path in a line of run(): a `/` at the start of the line or after a blank, a bracket, a quote, `=`, `:`
# or `,`, up to the next blank, closing bracket, quote, `,` or `;`.
ABSOLUTE = re.compile(r"(^|[\s(\[\"'=:,])/[^\s)\]\"',;]*")
WORK_FILES = re.compile(r"; work files in .*$")
# What check.proofs_apart prints of a run whose proofs are checked each in a process of its own: the line that says so,
# each line of each process behind check.QUOTE, and a proof's claim when its process ends.
APART = re.compile(r"\S+: \d+ statement\(s\) with a proof, each in a process of its own, \d+ at a time")
QUOTE = "  | "
CLAIM = re.compile(r"(\S+): (?:proves|refutes) ")
SKIP_QED_FLAG = "-skip-qed-typecheck"
SKIP_QED_OPTION = ["Skip", "Qed", "Typecheck"]
# rocq-runtime's META in the shim's findlib folder (lay_programs).
SHIM_META = 'description = "the image\'s rocqworker, through its loader"\n'
# Where proof_jobs finds this process's cgroup (cgroup_folders); a test plants files of its own.
MOUNTINFO = "/proc/self/mountinfo"
PROC_CGROUP = "/proc/self/cgroup"
# The digits of a number of cpu.max and memory.max: str.isdigit also takes `²`, which int() refuses.
NUMBER = re.compile(r"[0-9]+")
# What a limit file that reads `max` sets, more than any count or size.
NO_LIMIT = float("inf")


def write_trace(path, argvs):
    """Write each argv as a `rocq compile` start in the trace that dune writes (_build/trace.csexp), which
    check.traced_compiles reads."""
    def atom(s):
        b = s.encode("utf-8")
        return b"%d:%s" % (len(b), b)

    def form(items):
        return b"(" + b"".join(form(i) if isinstance(i, list) else atom(i) for i in items) + b")"

    with open(path, "wb") as f:
        for n, argv in enumerate(argvs):
            f.write(form(["process", "start", str(n), ["prog", "rocq"], ["process_args", ["compile"] + list(argv)]]))


def no_core_dumps():
    """Write 0 to this process's core-dump filter, which each process that it starts inherits: a core of qemu, which
    reserves the guest's whole address space, then holds no mapping, whatever the worker's kernel does with a core
    that RLIMIT_CORE (check._no_core_file) does not stop."""
    with open("/proc/self/coredump_filter", "w") as f:
        f.write("0")


def read_json(path):
    """The JSON at path and a function that reads one of its paths from path's own folder. Buck2's write_json writes
    each path as the command line of one argument, a list that holds it."""
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    base = os.path.dirname(os.path.abspath(path))

    def resolve(value):
        if not (isinstance(value, list) and len(value) == 1 and isinstance(value[0], str)):
            raise ValueError("%s: %r is not a list of one path" % (path, value))
        return os.path.join(base, value[0])
    return data, resolve


def read_map(path):
    """The JSON at path, each path in it read from path's own folder."""
    data, resolve = read_json(path)
    if isinstance(data, list):
        return [resolve(v) for v in data]
    return {k: resolve(v) for k, v in data.items()}


def launched(launcher, at, lines):
    """A copy of launcher at `at`, and beside it at.launch, the options that the copy reads (launch.c): lines, each an
    option, a value, `--` or the program. The copy is a file, never a link: started by its name from PATH, the launcher
    reads the options beside /proc/self/exe, which names a link's target."""
    shutil.copy(launcher, at)
    with open(at + ".launch", "w", encoding="utf-8") as f:
        f.write("".join(line + "\n" for line in lines))


def lay_programs(path, top):
    """Lay in top the programs of the JSON at path (check.bzl, _programs), and return top/bin, which holds python3, the
    image's Python, rocq for the check's wrappers and, but for a stub toolchain, rocqchk.

    bin/python3 is a copy of the launcher, which runs the image's Python through the image's loader with the image's
    environment, as image_command runs this driver, so that a process of the image's Python can start another. The
    launcher hands the program the copy's own path as its argv[0], from which Python would look for its library beside
    the copy, where there is none: so it runs with PYTHONHOME the folder above the image Python's bin/, where Python
    finds its library when it starts by its own path.

    A stub toolchain's `compile`, its stand-in compiler, is copied as bin/rocq. Otherwise bin/rocq and bin/rocqchk are
    copies of the launcher, which run the image's program through the image's loader, with its libraries and the
    toolchain's stack, each path absolute, since the wrappers start Rocq in folders of their own. rocq reads its
    standard library in ROCQLIB, and starts its worker from the first findlib folder that holds rocq-runtime, searching
    ROCQLIB's ../rocq-runtime first; the image's own rocqworker starts only through the image's loader. So bin/rocq
    runs with ROCQLIB on shim/coq and OCAMLPATH on shim. shim/coq is a folder whose entries link to those of the
    image's ROCQLIB, never a link itself, since Rocq reads its ../ through the file system; shim/rocq-runtime holds a
    link to the image's plugins and the launcher as rocqworker, which starts the image's rocqworker through the loader
    with the image's ROCQLIB, ROCQRUNTIMELIB and findlib folder, where the worker finds its plugins' findlib packages."""
    spec, resolve = read_json(path)
    bin_dir = os.path.join(top, "bin")
    os.makedirs(bin_dir)
    launcher, loader, python = resolve(spec["launcher"]), resolve(spec["loader"]), resolve(spec["python"])
    env = []
    for name in sorted(spec["env"]):
        env += ["--env", "%s=%s" % (name, ":".join(resolve(p) for p in spec["env"][name]))]
    launched(launcher, os.path.join(bin_dir, "python3"), ["--loader", loader] + env + [
        "--env", "PYTHONHOME=" + os.path.dirname(os.path.dirname(python)), "--", python])
    if "compile" in spec:
        shutil.copy(resolve(spec["compile"]), os.path.join(bin_dir, "rocq"))
        return bin_dir
    coqlib, worker = resolve(spec["coqlib"]), resolve(spec["rocqworker"])
    shim = os.path.join(top, "shim")
    coq, runtime = os.path.join(shim, "coq"), os.path.join(shim, "rocq-runtime")
    os.makedirs(coq)
    for name in sorted(os.listdir(coqlib)):
        os.symlink(os.path.join(coqlib, name), os.path.join(coq, name))
    os.makedirs(runtime)
    with open(os.path.join(runtime, "META"), "w", encoding="utf-8") as f:
        f.write(SHIM_META)
    os.symlink(os.path.join(os.path.dirname(worker), "plugins"), os.path.join(runtime, "plugins"))
    launched(launcher, os.path.join(runtime, "rocqworker"), [
        "--loader", loader, "--env", "OCAMLPATH=" + resolve(spec["findlib"]), "--env", "ROCQLIB=" + coqlib,
        "--env", "ROCQRUNTIMELIB=" + os.path.dirname(worker), "--", worker])
    head = ["--stack", str(spec["stack"]), "--loader", loader,
            "--env", "LD_LIBRARY_PATH=" + ":".join(resolve(p) for p in spec["libraries"])]
    launched(launcher, os.path.join(bin_dir, "rocq"), head + [
        "--env", "ROCQLIB=" + coq, "--env", "OCAMLFIND_CONF=" + resolve(spec["findlib_conf"]),
        "--env", "OCAMLPATH=" + shim, "--", resolve(spec["rocq"])])
    launched(launcher, os.path.join(bin_dir, "rocqchk"), head + [
        "--env", "ROCQLIB=" + coqlib, "--", resolve(spec["rocqchk"])])
    return bin_dir


def without_declared(argv, declared, unsound):
    """argv less the first run of the declared flags, where none of them is unsound; argv as it is otherwise, so that
    bad_proof_flags refuses each unsound one."""
    if not declared or any(f in unsound for f in declared):
        return list(argv)
    n = len(declared)
    for i in range(len(argv) - n + 1):
        if argv[i:i + n] == declared:
            return argv[:i] + argv[i + n:]
    return list(argv)


def option_words(arg):
    """The option that a -set argument names, as Rocq reads it: the text up to the first `=`, in words split at runs
    of spaces."""
    return [w for w in arg.split("=", 1)[0].split(" ") if w]


def skips_qed(argv):
    """The arguments of argv that turn off the kernel's check of Qed bodies, which check.UNSOUND_FLAGS does not hold:
    -skip-qed-typecheck, and -set with its argument where that names the option Skip Qed Typecheck, whatever value it
    gives; Rocq matches an option's words case by case. Every position is read, whatever option it may be the argument
    of, so that a value can only add a refusal."""
    out = []
    for i, a in enumerate(argv):
        if a == SKIP_QED_FLAG:
            out.append(a)
        elif a == "-set" and i + 1 < len(argv) and option_words(argv[i + 1]) == SKIP_QED_OPTION:
            out += [a, argv[i + 1]]
    return out


def guard_flags(check, vos, flags, declared):
    """(the argv of each compile, its source named by its tree path, for the trace; the FAIL lines of the compiles
    that the flag guard refuses, a .vo of vos with no flags output among them). A form of skips_qed is refused even
    where the toolchain declares it."""
    argvs = []
    refused = ["FAIL %s: Buck2 gave no flags output of its compile" % v
               for v in sorted({vo.removesuffix("o") for vo in vos} - set(flags))]
    for v in sorted(flags):
        with open(flags[v], encoding="utf-8") as f:
            whole = json.load(f)
        argv = without_declared(whole, declared, check.UNSOUND_FLAGS)
        if not argv or not argv[-1].endswith(".v"):
            refused.append("FAIL %s: its flags output does not end with the file that Buck2 compiled" % v)
            continue
        skips, rest = skips_qed(whole), check.bad_proof_flags(argv)
        for s in skips:
            if s in rest:
                rest.remove(s)
        bad = skips + rest
        if bad:
            refused.append("FAIL %s: Buck2 compiled it with %s" % (v, " ".join(bad)))
        argvs.append(argv[:-1] + [v])
    return argvs, refused


def place(root, rel, target):
    """Make root/rel a hard link to target, or a copy of it where the link fails."""
    dst = os.path.join(root, rel)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    try:
        os.link(target, dst)
    except OSError:
        shutil.copyfile(target, dst)


def place_library_sources(root, unit):
    """Link each `.v` of unit's proof library, in either layout, to root/_build/default/<tree path>, beside the `.vo`
    files, where check.given_lib compares the library's sources with root's before a statement's process takes the
    library built there (--lib)."""
    from oft import layout
    p, _, hn = unit.partition("/")
    for lay in (layout.NEW, layout.OLD):
        for dp, _dn, fn in os.walk(os.path.join(root, layout.proof_lib_dir(p, hn, lay))):
            for f in fn:
                if f.endswith(".v"):
                    rel = os.path.relpath(os.path.join(dp, f), root)
                    place(os.path.join(root, "_build", "default"), rel, os.path.join(root, rel))


def unescaped(path):
    """A path of /proc/self/mountinfo, in which the kernel writes each blank, tab, newline and backslash as \\ooo."""
    return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m[1], 8)), path)


def malformed(path, line):
    """The ValueError of a line of path, a file of /proc, that is not of the kernel's form."""
    return ValueError("%s holds %r, not a line of the kernel's form" % (path, line.rstrip("\n")))


def cgroup_folders():
    """The folder of this process's cgroup v2, then that of each cgroup above it up to its cgroup2 mount's point, or []
    where it sees none, from MOUNTINFO and PROC_CGROUP: the folder of PATH of PROC_CGROUP's line 0::PATH is PATH, taken
    from the root of a cgroup2 mount of MOUNTINFO, under that mount's point, each with its escapes decoded. A root or a
    PATH with a `..` part, and a PATH outside a mount's root, name no folder that this process sees: relpath and
    normpath would fold the `..` away into another cgroup's folder. ValueError for a line of PROC_CGROUP that is not of
    the kernel's form, and for a line of MOUNTINFO with no type after its `-` or of a cgroup2 mount whose root or point
    is not a path; another type's root need not be one, as the kernel shows a namespace file's mount's root as
    `net:[4026532280]` (fs/nsfs.c, nsfs_show_path)."""
    mounts = []
    with open(MOUNTINFO, encoding="utf-8") as f:
        for line in f:
            fields = line.split()
            # ID PARENT MAJOR:MINOR ROOT POINT OPTIONS [OPTIONAL...] - TYPE SOURCE SUPER-OPTIONS
            sep = fields.index("-", 6) if "-" in fields[6:] else len(fields)
            if sep + 1 >= len(fields):
                raise malformed(MOUNTINFO, line)
            if fields[sep + 1] != "cgroup2":
                continue
            if not (fields[3].startswith("/") and fields[4].startswith("/")):
                raise malformed(MOUNTINFO, line)
            root, point = unescaped(fields[3]), unescaped(fields[4])
            if ".." not in root.split("/"):
                mounts.append((root, os.path.normpath(point)))
    paths = []
    with open(PROC_CGROUP, encoding="utf-8") as f:
        for line in f:
            parts = line.rstrip("\n").split(":", 2)
            if len(parts) != 3 or not parts[2].startswith("/"):
                raise malformed(PROC_CGROUP, line)
            if parts[:2] == ["0", ""] and ".." not in parts[2].split("/"):
                paths.append(parts[2])
    for path in paths:
        for root, point in mounts:
            rel = os.path.relpath(path, root)
            if rel.split("/")[0] != "..":
                names = [name for name in rel.split("/") if name != "."]
                return [os.path.join(point, *names[:n]) for n in range(len(names), -1, -1)]
    return []


def cpus_of(text):
    """The CPUs that cpu.max's `QUOTA PERIOD`, a CPU quota in each period of µs, allows, rounded up as
    check._cpu_quota rounds them; NO_LIMIT where the quota is `max`; None where it does not read as either."""
    words = text.split()
    if len(words) == 2 and NUMBER.fullmatch(words[1]) and int(words[1]) > 0:
        if words[0] == "max":
            return NO_LIMIT
        if NUMBER.fullmatch(words[0]) and int(words[0]) > 0:
            return -(-int(words[0]) // int(words[1]))
    return None


def own_cpus(quota):
    """(the CPUs that this process can use at once under quota, cpus_of's, else NO_LIMIT, what it read): the smaller of
    quota and the CPUs that it may run on. A container that Kubernetes gives whole CPUs of its own is held to them by
    its CPU set alone and has no quota, so with none those CPUs count where they are fewer than the node's. They can be
    more than its share: a container with no CPU limit, on a node where others have whole CPUs, may run on all the
    rest, and this function cannot tell it from one that has those CPUs to itself. The memory limit still holds the
    count there, so the proofs take longer and no more memory."""
    own, node = len(os.sched_getaffinity(0)), os.cpu_count()
    limited = quota != NO_LIMIT or node and own < node
    return (min(quota, own) if limited else NO_LIMIT), "this process may run on %d of %s CPUs" % (own, node)


def bytes_of(text):
    """The memory limit, in bytes, that memory.max reads; NO_LIMIT where it reads `max`; None where it does not read as
    either."""
    return NO_LIMIT if text == "max" else int(text) if NUMBER.fullmatch(text) else None


def own_limit(folders, name, parse):
    """(the least limit that the files name of folders, cgroup_folders', set, the files read and what each reads):
    parse gives the limit that a file's text sets, NO_LIMIT for none, and a folder without the file sets none, as its
    controller is not on there; a cgroup's limit holds every cgroup under it, so the least of them is this process's,
    NO_LIMIT where no file sets one. (None, why) where folders is empty or a file cannot be read, among them one whose
    path holds a NUL, whose bytes are not UTF-8 or whose text parse does not read (None)."""
    if not folders:
        return None, "this process sees no cgroup2 folder of its own"
    limits, read = [], []
    for folder in folders:
        path = os.path.join(folder, name)
        try:
            with open(path, encoding="utf-8") as f:
                text = " ".join(f.read().split())
        except FileNotFoundError:
            continue
        except OSError as e:
            return None, str(e)
        except ValueError as e:
            return None, "%r cannot be read: %s" % (path, e)
        read.append("%s reads %s" % (path, text))
        limits.append(parse(text))
    least = None if None in limits else min(limits, default=NO_LIMIT)
    return least, " and ".join(read) or "no %s in %s" % (name, " or ".join(folders))


def proof_jobs(gib, err):
    """How many statements' proofs the check runs at once, each in a process of its own that may take gib GiB
    (check.proofs_apart): the CPUs that this process can use, by its own CPU quota and the CPUs that it may run on
    (own_cpus), no more than its own memory limit holds at gib GiB a proof, and at least 1. The quota and the memory
    limit are each the least of cpu.max or memory.max in the cgroup2 folders from its own up to its mount's point
    (cgroup_folders, own_limit). 1 where one of those files cannot be read, where the process sees no cgroup2 folder,
    as on a host of cgroup v1 alone, and where nothing limits its memory or its CPUs: no total of the node, its CPUs or
    its memory, sizes the count, as this process may hold a small part of them. The count and what it is read from go
    to err."""
    try:
        folders = cgroup_folders()
    except (OSError, ValueError) as e:
        cpus = memory = (None, "no cgroup of this process is readable: %s" % e)
    else:
        cpus, memory = own_limit(folders, "cpu.max", cpus_of), own_limit(folders, "memory.max", bytes_of)
    (n, cpus_read), (size, memory_read) = cpus, memory
    if n is not None:
        n, own_read = own_cpus(n)
        cpus_read += " and " + own_read
    cpus_set, memory_set = n not in (None, NO_LIMIT), size not in (None, NO_LIMIT)
    said = "%s, %s; %s, %s" % ("%d CPU(s)" % n if cpus_set else "no CPU limit", cpus_read,
                               "%d bytes of memory" % size if memory_set else "no memory limit", memory_read)
    if cpus_set and memory_set:
        jobs = max(1, min(n, size // (gib << 30)))
        print("%d proof(s) at once at %d GiB a proof, from this process's own limits: %s" % (jobs, gib, said), file=err)
    else:
        jobs = 1
        print("1 proof(s) at once at %d GiB a proof, as this process cannot read both limits of its own: %s"
              % (gib, said), file=err)
    return jobs


def write_new(root, rel, text, err):
    """Where root/rel is not a plain file that holds text, unlink it and write text there as a new file."""
    path = os.path.join(root, rel)
    data = text.encode("utf-8")
    if os.path.isfile(path) and not os.path.islink(path):
        with open(path, "rb") as f:
            if f.read() == data:
                return
    if os.path.lexists(path):
        os.unlink(path)
    with open(path, "wb") as f:
        f.write(data)
    print("%s: written as these tools render it, before the check" % rel, file=err)


def render_dune_files(root, unit, names, err):
    """lib/dune of the unit's proof library and the dune file of each dependency that it names, as these tools
    render them (tools/oft/ci/check-units.sh, steps 1b and 1c). A file that does not read is left to the check, which
    refuses it."""
    from oft import dependencies, generate, layout
    p, _, hn = unit.partition("/")
    for lay in (layout.NEW, layout.OLD):
        rel = layout.proof_lib_dir(p, hn, lay)
        lib = os.path.join(root, rel)
        if os.path.realpath(lib) != lib or not os.path.isdir(lib):
            continue
        try:
            deps = dependencies.of_lib(root, rel)
        except ValueError:
            continue
        write_new(root, os.path.join(rel, "dune"),
                  generate.proof_lib_dune(names["namespace"], names["opam_stem"], p, hn, deps), err)
    try:
        deps = dependencies.of_unit(root, unit)
    except ValueError:
        return
    for dep in deps:
        if os.path.isdir(os.path.join(root, dependencies.root(dep))):
            write_new(root, dependencies.dune_path(dep), generate.dependency_dune(dep, names["opam_stem"]), err)


def built_compilation(check, vos):
    """check.Compilation, made to compile nothing and to resolve each dune target to the `.vo` files of vos (tree
    paths) that it names: the file itself, or each one under the folder of a `@@<folder>/default` alias."""
    class Built(check.Compilation):
        def dune(self, root, targets, log, env=None, watch=None):
            self.files += len(targets)
            lines, missing = [], []
            for target in targets:
                if target.startswith("@@") and target.endswith("/default"):
                    folder = target[2:-len("/default")] + "/"
                    got = sorted(vo for vo in vos if vo.startswith(folder))
                else:
                    rel = target[len("_build/default/"):] if target.startswith("_build/default/") else target
                    got = [rel] if rel in vos else []
                lines += ["        rocq %s" % vo for vo in got]
                missing += [] if got else [target]
            with open(log, "a", encoding="utf-8") as f:
                f.write("$ the .vo files that Buck2 built, of %s\n" % " ".join(targets))
                f.write("".join(line + "\n" for line in lines + ["Error: Buck2 built no %s" % t for t in missing]))
            return 1 if missing else 0
    return Built


def by_name(proofs_apart):
    """check.proofs_apart, made to start the proofs in the order of their statements' names."""
    def run(root, unit, h, sts, *rest):
        # A unit's ASan proofs are its long ones, and a long proof that starts last adds its whole time to the check.
        return proofs_apart(root, unit, h, sorted(sts, key=lambda st: st.name), *rest)
    return run


class Tee:
    """What run() prints, written through to this process's stdout and kept."""

    def __init__(self):
        self.parts = []

    def write(self, s):
        self.parts.append(s)
        sys.stdout.write(s)

    def flush(self):
        sys.stdout.flush()

    def text(self):
        return "".join(self.parts)


def record(unit, part, status, text, root, proofs):
    """The --out record of a pass: run()'s lines less the stack line, the work folder, root's path and every other
    absolute path, and less what a run whose proofs are checked each in a process of its own adds (APART, QUOTE), with
    the claims of proofs, the proof folders in statement order, in that order, as one process prints them: so the
    record is the same bytes for any number of processes, which end in any order."""
    lines = []
    for line in text.splitlines():
        if line.startswith(("stack: ", QUOTE)) or APART.fullmatch(line):
            continue
        line = WORK_FILES.sub("", line).replace(root + os.sep, "").replace(root, ".")
        lines.append(ABSOLUTE.sub(r"\1", line))
    rank = {proof: n for n, proof in enumerate(proofs)}
    claims = {}
    for n, line in enumerate(lines):
        claim = CLAIM.match(line)
        if claim and claim.group(1) in rank:
            claims[n] = rank[claim.group(1)]
    ordered = [lines[n] for n in sorted(claims, key=claims.get)]
    for n, line in zip(claims, ordered):
        lines[n] = line
    return "unit: %s\npart: %s\nstatus: %d\n%s" % (unit, part, status, "".join(line + "\n" for line in lines))


def main(argv=None):
    a = argparse.ArgumentParser(prog="unit_check.py", description=__doc__.split("\n\n")[0])
    for opt in ("--root", "--tools", "--pydeps", "--facts", "--unit", "--vo-map", "--flags-map", "--bin-map", "--out"):
        a.add_argument(opt, required=True)
    a.add_argument("--part", required=True, choices=PARTS)
    a.add_argument("--lemmas", action="store_true")
    a.add_argument("--rocqchk", action="store_true")
    a.add_argument("--declared-flags")
    a.add_argument("--programs")
    a.add_argument("--proof-gib", type=int)
    args = a.parse_args(argv)
    if args.part != "build" and (args.lemmas or args.rocqchk or args.declared_flags or args.programs
                                 or args.proof_gib is not None):
        a.error("--lemmas, --rocqchk, --declared-flags, --programs and --proof-gib go with --part build")
    if args.part == "build" and not args.programs:
        a.error("--part build takes --programs")
    if args.proof_gib is not None and args.proof_gib < 1:
        a.error("--proof-gib %d is not a positive number of GiB" % args.proof_gib)
    if args.lemmas and args.proof_gib is not None:
        a.error("--lemmas and --proof-gib do not go together: check.run checks the lemmas after the proofs one at a "
                "time and before them at more, so that the record would differ with the count")
    if not re.fullmatch(r"[^./\s][^/\s]*/[^./\s][^/\s]*", args.unit):
        a.error("%r is not PROJECT/HARNESS" % args.unit)
    pydeps = os.path.abspath(args.pydeps)
    sys.path[:0] = [os.path.abspath(args.tools), pydeps]
    from oft import check, unitpaths, yamlio

    root, facts = os.path.abspath(args.root), os.path.abspath(args.facts)
    vos, flags, archives = read_map(args.vo_map), read_map(args.flags_map), read_map(args.bin_map)
    declared = []
    if args.declared_flags:
        with open(args.declared_flags, encoding="utf-8") as f:
            declared = json.load(f)
    p, _, h = args.unit.partition("/")

    parts, jobs, proofs = args.part, 1, []
    if args.part == "build":
        argvs, refused = guard_flags(check, vos, flags, declared)
        if refused:
            print("\n".join(refused))
            return 1
        try:
            data = yamlio.load_file(check.facts_file(facts, args.unit))
            proofs = [s["proof"]["path"] for s in data["statements"] if s.get("proof")]
            names = data["names"]
        except (OSError, yamlio.YamlError, KeyError, TypeError, AttributeError):
            # run() voids a unit whose facts do not read, naming why
            proofs, names = [], None
        parts = "statements" + (",proofs" if proofs else "") + (",lemmas" if args.lemmas else "")
        for vo in sorted(vos):
            place(os.path.join(root, "_build", "default"), vo, vos[vo])
        os.makedirs(os.path.join(root, "_build"), exist_ok=True)
        write_trace(os.path.join(root, "_build", "trace.csexp"), argvs)
        if names:
            render_dune_files(root, args.unit, names, sys.stderr)
        if args.proof_gib:
            jobs = proof_jobs(args.proof_gib, sys.stderr)
        if jobs > 1:
            place_library_sources(root, args.unit)
    bins = os.path.join(root, unitpaths.binaries(args.unit, args.part))
    for archive in archives:
        folder = os.path.join(archive, h)
        if os.path.isdir(folder):
            if os.path.lexists(bins):
                a.error("two archive trees of --bin-map hold %s/" % h)
            os.makedirs(os.path.dirname(bins), exist_ok=True)
            os.symlink(folder, bins)
    if args.part != "build":
        no_core_dumps()

    out = Tee()
    original, apart, executable = check.Compilation, check.proofs_apart, sys.executable
    saved = {name: os.environ.get(name) for name in ("PATH", "PYTHONPATH", "PYTHONSAFEPATH", "PYTHONNOUSERSITE")}
    laid = tempfile.mkdtemp() if args.programs else None
    try:
        if laid:
            programs = lay_programs(args.programs, laid)
            os.environ["PATH"] = programs + os.pathsep + saved["PATH"] if saved["PATH"] else programs
        if jobs > 1:
            # Each statement's process, `sys.executable -m oft.check` (check.proofs_apart), starts the image's Python
            # as it can start, through the launcher and the image's loader (bin/python3), and finds the packages of
            # --pydeps, which the image's own Python may lack, as this one does: nothing of its working folder, as -P
            # keeps from this one, and nothing of a user's site-packages.
            sys.executable = os.path.join(programs, "python3")
            os.environ["PYTHONPATH"] = pydeps + os.pathsep + saved["PYTHONPATH"] if saved["PYTHONPATH"] else pydeps
            os.environ["PYTHONSAFEPATH"] = "1"
            os.environ["PYTHONNOUSERSITE"] = "1"
            check.proofs_apart = by_name(apart)
        check.Compilation = built_compilation(check, set(vos))
        status = check.run(root, [args.unit], parts=parts, facts_from=facts, rocqchk=args.rocqchk, proof_jobs=jobs,
                           out=out)
    finally:
        check.Compilation, check.proofs_apart, sys.executable = original, apart, executable
        if laid:
            shutil.rmtree(laid)
        for name, value in saved.items():
            if value is None:
                os.environ.pop(name, None)
            else:
                os.environ[name] = value
    if status == 0:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(record(args.unit, args.part, status, out.text(), root, proofs))
    return status


if __name__ == "__main__":
    sys.exit(main())
