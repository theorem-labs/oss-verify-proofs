"""A unit's check on the build service: the whole tree's facts action, and each part's check, which runs `oft check`'s
steps, unchanged, through unit_check.py over the outputs of the Rocq rules (defs.bzl).

`oft_unit_facts` runs `oft check` through unit_facts.py once, over the whole tree's facts files: --facts-to loads the
whole tree and checks its rules before it writes a unit's facts, and facts.unit_facts works only on a tree loaded
whole that the rules passed. It writes one output for each unit, so that a unit's check runs again only when its own
facts' bytes move. Each file whose existence alone it reads is an empty file that the rule writes, so that a proof edit
runs it again nowhere. Its tree is a copy, never links, since the tools refuse a symbolic link.

`rocq_unit_check` runs one part of one unit, category `rocq_unit_check` and identifier `projects/<p>/<h>:<part>`, over
a view of the part's files, a copy too, in which each `.v` is a code action's output (rocq_code,
rocq_statement_code), so that a comment edit moves no check's key, and over the `.vo` and flags outputs of the theories
that it names, which the driver reads from vo.json and flags.json, whose paths are written from their own folder, so
that neither holds Buck2's isolation dir. The build part runs in the unit's checker, whose wrappers find `rocq` on PATH:
copies of the launcher that the driver lays at run time from programs.json, whose paths are written from its own
folder too; given the GiB that one proof of the unit may take (proof_gib, part of its key), it runs as many proofs at
once as the driver reads from its cgroup at run time, a count that is no part of its key. The counterexamples and
findings parts run in the runner, with that image's own Python packages.
"""

load("@toolchains//rocq:defs.bzl", "RocqToolchainInfo")
load(":defs.bzl", "COMPILE_TIMEOUT_SECONDS", "PydepsInfo", "RocqTheoryInfo", "image_command", "same_image")

PARTS = ["build", "counterexamples", "findings"]

# check.RUN_TIMEOUT_SECONDS, the seconds of one run of a binary under qemu, and the builds that a finding runs on at
# most (schema.BUILDS: plain, asan, ubsan and asan-ubsan).
RUN_SECONDS = 1620
FINDING_BUILDS = 4

# What a run part does beside its runs: the driver, the facts' read and the check's own steps, with room to spare
# over the small case's measure.
RUN_PART_MARGIN_SECONDS = 600

FACTS_TIMEOUT_SECONDS = 3600

UnitFactsInfo = provider(fields = {
    "files": provider_field(dict[str, Artifact]),
})

# A project's facts files, by their paths from the root, the paths whose existence alone the facts read, and its units
# ("<p>/<h>"), which oft_unit_facts takes through its `projects`.
ProjectFactsInfo = provider(fields = {
    "srcs": provider_field(dict[str, Artifact]),
    "stand_ins": provider_field(list[str]),
    "units": provider_field(list[str]),
})

UnitCheckInfo = provider(fields = {
    "log": provider_field(Artifact),
    "part": provider_field(str),
    "unit": provider_field(str),
})

def _tools(ctx: AnalysisContext) -> Artifact:
    """tools/oft's files, laid as the folder that holds the `oft` package: tools_dir where a target gives that folder."""
    if ctx.attrs.tools_dir:
        return ctx.attrs.tools_dir
    return ctx.actions.copied_dir("tools", {"oft/" + f.short_path.split("tools/oft/", 1)[1]: f for f in ctx.attrs.tools})

def _absolute(artifact, path: str = "") -> cmd_args:
    """The path of artifact, or of path under it, from the root, where a Rocq action's input root lies: a program that
    the check starts in a working folder of its own still finds it."""
    return cmd_args(artifact, format = "/{}" + ("/" + path if path else ""))

def _from(json: Artifact, artifact: Artifact, path: str = "") -> cmd_args:
    """The path of artifact, or of path under it, from json's own folder."""
    return cmd_args(artifact, format = "{}/" + path if path else "{}", relative_to = (json, 1))

def programs_json(ctx: AnalysisContext, tc: RocqToolchainInfo):
    """programs.json, from which the driver lays bin/python3, bin/rocq for the check's wrappers and bin/rocqchk at run
    time (unit_check.py, lay_programs), with what it names as inputs: the launcher, the image's loader, Python and
    environment (image_command's), from which bin/python3 starts each statement's process of a check of more than one
    proof at once, and the stub toolchain's stand-in compiler, else the paths of the image that the copies of the
    launcher for Rocq run with. A launcher's options name absolute paths, since the wrappers start Rocq in folders of
    their own, and an absolute path holds the isolation dir: so this file writes each path from its own folder, and the
    driver lays the options files."""
    out = ctx.actions.declare_output("programs.json")
    programs = {
        "env": {name: [_from(out, tc.tree, p) for p in paths] for name, paths in tc.env.items()},
        "launcher": _from(out, tc.launcher),
        "loader": _from(out, tc.tree, tc.loader),
        "python": _from(out, tc.tree, tc.python),
    }
    if tc.compile:
        programs["compile"] = _from(out, tc.compile)
    else:
        programs.update({
            "coqlib": _from(out, tc.tree, tc.coqlib),
            "findlib": _from(out, tc.tree, tc.env["OCAMLPATH"][0]),
            "findlib_conf": _from(out, tc.tree, tc.env["OCAMLFIND_CONF"][0]),
            "libraries": [_from(out, tc.tree, p) for p in tc.env["LD_LIBRARY_PATH"]],
            "rocq": _from(out, tc.tree, tc.rocq),
            "rocqchk": _from(out, tc.tree, tc.programs["rocqchk"]),
            "rocqworker": _from(out, tc.tree, tc.programs["rocqworker"]),
            "stack": tc.stack_bytes,
        })
    return ctx.actions.write_json(out, programs, with_inputs = True)

def _facts_action(ctx: AnalysisContext, projects: list) -> tuple:
    """(the toolchain, the folder of the facts files, {unit: its facts file} and the PYTHONPATH) of an action that writes
    facts, over the ProjectFactsInfo of each target of projects, given as (its label, the info)."""
    tc = ctx.attrs.image[RocqToolchainInfo]
    pydeps = ctx.attrs.pydeps[PydepsInfo]
    if pydeps.python != tc.python_version:
        fail("{}: the image runs CPython {} and the pydeps are for {}".format(ctx.label, tc.python_version, pydeps.python))
    files, stand_ins, units = dict(ctx.attrs.srcs), list(ctx.attrs.stand_ins), list(ctx.attrs.units)
    for label, info in projects:
        for path, src in info.srcs.items():
            if path in files:
                fail("{}: {} is a facts file of {} and of another target".format(ctx.label, path, label))
            files[path] = src
        stand_ins += info.stand_ins
        units += info.units
    for path in stand_ins:
        if path in files:
            fail("{}: {} is both a file whose bytes the facts read and a stand-in".format(ctx.label, path))
        files[path] = ctx.actions.write("stand-ins/" + path, "")
    tree = ctx.actions.copied_dir("tree", files)
    outs = {unit: ctx.actions.declare_output("facts/" + unit + ".yaml") for unit in units}
    return tc, tree, outs, cmd_args(_tools(ctx), pydeps.dir, delimiter = ":")

def _facts_args(outs: dict[str, Artifact]) -> cmd_args:
    """The folder that the files of outs are written under, and their units."""
    first = outs[sorted(outs)[0]]
    return cmd_args(cmd_args(first.as_output(), parent = 2), sorted(outs), hidden = [out.as_output() for out in outs.values()])

def _oft_unit_facts_impl(ctx: AnalysisContext) -> list[Provider]:
    tc, tree, outs, path = _facts_action(ctx, [(dep.label, dep[ProjectFactsInfo]) for dep in ctx.attrs.projects])
    ctx.actions.run(
        image_command(tc, tc.python, cmd_args(
            "-B",
            ctx.attrs._driver,
            "--root",
            tree,
            "--facts-to",
            _facts_args(outs),
        )),
        env = {"HOME": "/tmp", "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": path, "PYTHONSAFEPATH": "1"},
        category = "oft_unit_facts",
        timeout_seconds = FACTS_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(default_outputs = outs.values()), UnitFactsInfo(files = outs)]

_FACTS_ATTRS = {
    "image": attrs.dep(providers = [RocqToolchainInfo]),
    "projects": attrs.list(attrs.dep(providers = [ProjectFactsInfo]), default = [], doc = "Targets whose units, facts files and stand-ins join the others."),
    "pydeps": attrs.dep(providers = [PydepsInfo]),
    "srcs": attrs.dict(attrs.string(), attrs.source()),
    "stand_ins": attrs.list(attrs.string(), default = []),
    "tools": attrs.list(attrs.source()),
    "tools_dir": attrs.option(attrs.source(allow_directory = True), default = None),
    "units": attrs.list(attrs.string()),
}

_oft_unit_facts = rule(
    impl = _oft_unit_facts_impl,
    attrs = _FACTS_ATTRS | {"_driver": attrs.source(default = "root//buck2/rules/rocq:unit_facts.py")},
)

def of_no_project(info: ProjectFactsInfo) -> ProjectFactsInfo:
    """info, the facts files of no project (root//:facts_root), less those of the head's projects that have no build file,
    which it holds too: a held project may be one of them, and its own files are public main's."""
    return ProjectFactsInfo(
        srcs = {path: src for path, src in info.srcs.items() if not path.startswith("projects/")},
        stand_ins = info.stand_ins,
        units = info.units,
    )

def _retained_unit_facts_impl(ctx: AnalysisContext) -> list[Provider]:
    infos = [(dep.label, dep[ProjectFactsInfo]) for dep in ctx.attrs.projects]
    tc, tree, outs, path = _facts_action(ctx, [(label, info if info.units else of_no_project(info)) for label, info in infos])
    ctx.actions.run(
        image_command(tc, tc.python, cmd_args("-B", ctx.attrs._script, "--root", tree, "--out", _facts_args(outs))),
        env = {"HOME": "/tmp", "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": path, "PYTHONSAFEPATH": "1"},
        category = "retained_unit_facts",
        timeout_seconds = FACTS_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(default_outputs = outs.values()), UnitFactsInfo(files = outs)]

_retained_unit_facts = rule(
    impl = _retained_unit_facts_impl,
    attrs = _FACTS_ATTRS | {"_script": attrs.source(default = "root//buck2/rules/rocq:retained_facts.py")},
)

def retained_unit_facts(name, projects, tools_dir, pydeps, image, visibility = ["PUBLIC"]):
    """The facts of each unit of projects, targets of project_facts under HELD_ROOT and those of the files of no project,
    as oft_unit_facts gives them of the whole tree: `oft check --facts-to` refuses a tree of some projects alone
    (retained_facts.py)."""
    _retained_unit_facts(
        name = name,
        units = [],
        srcs = {},
        tools = [],
        tools_dir = tools_dir,
        projects = projects,
        pydeps = pydeps,
        image = image,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:std"],
        visibility = visibility,
    )

def oft_unit_facts(name, units, srcs, stand_ins, tools, pydeps, image, projects = [], tools_dir = None, visibility = ["PUBLIC"]):
    """The facts of each unit of units ("<p>/<h>"), from srcs ({tree path: file}, the files whose bytes the facts
    read) and stand_ins (the tree paths whose existence alone they read), and of each unit of the targets of projects
    (ProjectFactsInfo) from theirs, by tools (tools/oft's files), or tools_dir (the folder that holds the `oft`
    package), in the image (a toolchain of images.bzl) with pydeps (rocq_pydeps)."""
    _oft_unit_facts(
        name = name,
        units = units,
        srcs = srcs,
        stand_ins = stand_ins,
        tools = tools,
        tools_dir = tools_dir,
        projects = projects,
        pydeps = pydeps,
        image = image,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:std"],
        visibility = visibility,
    )

def _theories(deps) -> list[typing.Any]:
    """The RocqTheoryInfo of each theory of deps and of each that they require, once each."""
    out = {}
    for dep in deps:
        info = dep[RocqTheoryInfo]
        for t in [info] + info.requires.values():
            out[t.root + ":" + t.logical] = t
    return [out[k] for k in sorted(out)]

def _run_part_timeout(part: str, view_srcs: dict[str, typing.Any]) -> int:
    """Two runs (the input and the control) of each counterexample, or of each build of each finding, and the
    margin, at most the service's ceiling."""
    record = "/expect.yaml" if part == "counterexamples" else "/finding.yaml"
    runs = len([p for p in view_srcs if p.endswith(record)]) * (1 if part == "counterexamples" else FINDING_BUILDS)
    return min(2 * RUN_SECONDS * runs + RUN_PART_MARGIN_SECONDS, COMPILE_TIMEOUT_SECONDS)

def _rocq_unit_check_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.image[RocqToolchainInfo]
    unit, part = ctx.attrs.unit, ctx.attrs.part
    build = part == "build"
    for path, src in ctx.attrs.view_srcs.items():
        if path.endswith(".v") and src.is_source:
            fail("{}: {} is the tree's .v file; a view takes its normal form, a code action's output".format(ctx.label, path))
    if build:
        if ctx.attrs.lemmas and ctx.attrs.proof_gib != None:
            fail("{}: lemmas and proof_gib do not go together: oft check checks the lemmas after the proofs one at a time and before them at more, so that the record would differ with the count".format(ctx.label))
        if not ctx.attrs.pydeps:
            fail("{}: the build part takes pydeps for the checker's Python".format(ctx.label))
        pydeps = ctx.attrs.pydeps[PydepsInfo]
        if pydeps.python != tc.python_version:
            fail("{}: the checker runs CPython {} and the pydeps are for {}".format(ctx.label, tc.python_version, pydeps.python))
        same_image(ctx.label, tc, _theories(ctx.attrs.theories))
        pydeps_dir = pydeps.dir
    else:
        if ctx.attrs.pydeps or ctx.attrs.theories or ctx.attrs.lemmas or ctx.attrs.rocqchk or ctx.attrs.proof_gib != None:
            fail("{}: the {} part takes no pydeps, theories, lemmas, rocqchk or proof_gib: it runs in the runner with that image's own packages".format(ctx.label, part))
        if not tc.pydeps:
            fail("{}: the image of the {} part holds no Python packages of its own".format(ctx.label, part))
        pydeps_dir = cmd_args(tc.tree, format = "{}/" + tc.pydeps)

    facts = ctx.attrs.facts[UnitFactsInfo].files
    if unit not in facts:
        fail("{}: {} writes no facts of {}".format(ctx.label, ctx.attrs.facts.label, unit))
    facts_dir = ctx.actions.copied_dir("facts", {unit + ".yaml": facts[unit]})
    view = ctx.actions.copied_dir("view", ctx.attrs.view_srcs)

    vos, flags = {}, {}
    for t in _theories(ctx.attrs.theories):
        for rel, vo in t.vos.items():
            vos[t.root + "/" + rel + ".vo"] = vo
        for rel, f in t.flags.items():
            flags[t.root + "/" + rel + ".v"] = f
    vo_json = ctx.actions.declare_output("vo.json")
    flags_json = ctx.actions.declare_output("flags.json")
    bin_json = ctx.actions.declare_output("bin.json")
    vo_map = ctx.actions.write_json(vo_json, {k: cmd_args(v, relative_to = (vo_json, 1)) for k, v in vos.items()}, with_inputs = True)
    flags_map = ctx.actions.write_json(flags_json, {k: cmd_args(v, relative_to = (flags_json, 1)) for k, v in flags.items()}, with_inputs = True)
    # Of each archive tree, the unit's own folder alone, at its member path <h>/: an action takes the whole tree of
    # an input folder, and a project's archive holds every harness of it.
    harness = unit.split("/")[1]
    trees = [
        ctx.actions.copied_dir("binaries-{}".format(i), {harness: dep[DefaultInfo].default_outputs[0].project(harness)})
        for i, dep in enumerate(ctx.attrs.binaries)
    ]
    bin_map = ctx.actions.write_json(bin_json, [cmd_args(t, relative_to = (bin_json, 1)) for t in trees], with_inputs = True)

    log = ctx.actions.declare_output(part + ".out")
    args = cmd_args(
        "-P",
        "-B",
        ctx.attrs._driver,
        "--root",
        view,
        "--tools",
        _tools(ctx),
        "--pydeps",
        pydeps_dir,
        "--facts",
        facts_dir,
        "--unit",
        unit,
        "--part",
        part,
        "--vo-map",
        vo_map,
        "--flags-map",
        flags_map,
        "--bin-map",
        bin_map,
        "--out",
        log.as_output(),
    )
    # oft check's wrapper compiles run `rocq compile` with no -q, so Rocq loads the first of
    # $XDG_CONFIG_HOME/coq/coqrc.<version>, $XDG_CONFIG_HOME/coq/coqrc, $HOME/.coqrc.<version> and $HOME/.coqrc that
    # it can read (toplevel/coqrc.ml), XDG_CONFIG_HOME being $HOME/.config where it is unset: both name an empty folder
    # of the action's own. Neither may be the empty string, which Rocq reads as /coq/ and the compile's own folder.
    home = _absolute(ctx.actions.copied_dir("home", {}))
    env = {"DUNE_CACHE": "disabled", "HOME": home, "PYTHONDONTWRITEBYTECODE": "1", "XDG_CONFIG_HOME": home}
    if build:
        args.add("--declared-flags", ctx.actions.write_json("declared.json", tc.declared_flags))
        if ctx.attrs.lemmas:
            args.add("--lemmas")
        if ctx.attrs.rocqchk:
            args.add("--rocqchk")
        if ctx.attrs.proof_gib != None:
            args.add("--proof-gib", str(ctx.attrs.proof_gib))
        args.add("--programs", programs_json(ctx, tc))
        timeout = COMPILE_TIMEOUT_SECONDS
    else:
        env["PATH"] = _absolute(tc.tree, tc.programs["qemu-riscv64"].rsplit("/", 1)[0])
        timeout = _run_part_timeout(part, ctx.attrs.view_srcs)
    ctx.actions.run(
        image_command(tc, tc.python, args),
        env = env,
        category = "rocq_unit_check",
        identifier = "projects/{}:{}".format(unit, part),
        timeout_seconds = timeout,
    )
    return [DefaultInfo(default_output = log), UnitCheckInfo(log = log, part = part, unit = unit)]

_rocq_unit_check = rule(
    impl = _rocq_unit_check_impl,
    attrs = {
        "binaries": attrs.list(attrs.dep(), default = []),
        "facts": attrs.dep(providers = [UnitFactsInfo]),
        "image": attrs.dep(providers = [RocqToolchainInfo]),
        "lemmas": attrs.bool(default = False),
        "part": attrs.enum(PARTS),
        "proof_gib": attrs.option(attrs.int(), default = None),
        "pydeps": attrs.option(attrs.dep(providers = [PydepsInfo]), default = None),
        "rocqchk": attrs.bool(default = False),
        "theories": attrs.list(attrs.dep(providers = [RocqTheoryInfo]), default = []),
        "tools": attrs.list(attrs.source()),
        "tools_dir": attrs.option(attrs.source(allow_directory = True), default = None),
        "unit": attrs.string(),
        "view_srcs": attrs.dict(attrs.string(), attrs.source()),
        # What a build of the target must hold, as `<category>:<count of its actions>`, which CI asks Buck2 for.
        "_must_hold": attrs.default_only(attrs.string(default = "rocq_unit_check:1")),
        "_driver": attrs.source(default = "root//buck2/rules/rocq:unit_check.py"),
    },
)

def rocq_unit_check(name, unit, part, view_srcs, facts, tools, image, pydeps = None, theories = [], binaries = [], rocqchk = False, lemmas = False, tools_dir = None, memory = "std", proof_gib = None, visibility = ["PUBLIC"]):
    """The check of one part of unit ("<p>/<h>"): build, counterexamples or findings. view_srcs ({tree path: file or
    folder}) is the part's view, each .v of it a code action's output; facts is an oft_unit_facts target that writes
    the unit's facts; theories are the rocq_theory targets whose .vo files the build part reads, those they require
    included, and binaries the ossv_archive targets of the binaries that the part reads. image is the toolchain whose
    image runs the part: the unit's checker for build, with pydeps (rocq_pydeps), and the runner for the others. lemmas
    adds the lemmas part to the build part of a whole program with a list of top lemmas; rocqchk runs rocqchk. tools
    are tools/oft's files, or tools_dir the folder that holds the `oft` package; memory is the class of the action's
    Rocq pool; proof_gib, of the build part alone and not with lemmas, the GiB that one of its proofs may take, without
    which it runs its proofs one at a time."""
    _rocq_unit_check(
        name = name,
        unit = unit,
        part = part,
        view_srcs = view_srcs,
        facts = facts,
        tools = tools,
        tools_dir = tools_dir,
        image = image,
        pydeps = pydeps,
        theories = theories,
        binaries = binaries,
        rocqchk = rocqchk,
        lemmas = lemmas,
        proof_gib = proof_gib,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:" + memory],
        visibility = visibility,
    )
