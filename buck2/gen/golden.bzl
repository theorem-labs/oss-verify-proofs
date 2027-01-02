"""The golden check of the projects' build files, which buck2/gen/projects.py writes from the facts.

`golden(name, common)`, in each project's build file where SPLIT holds, is one check action on the shared pool:
`projects.py --check --project <p>` over a tree of the project's facts files with an empty file for each stand-in
(its `facts` target), the facts files that no project's build file takes (root//:facts_root), with `common` an empty
file for each .v file of the shared proof library common/ (root//:facts_common), and the project's build file, by the
generator from a folder of its code alone (root//:generator_code), which `generators_audit` holds to what it loads. So a
change of one project's facts runs that project's golden check alone, and a .v file added to or removed from common/
runs only those of the projects whose build files the generator writes with `common`, those that hold the marker of a
unit whose proofs use the library, as no other project's text reads whether common/ holds one.

`golden_projects`, //buck2/gen:projects, reads no project's facts where SPLIT holds. It takes each project package of
buck2/gen/BUCK's list, which the generator writes there, since an attribute takes labels alone and never the pattern
//projects/...: its analysis fails, naming the package, for each that has a project_facts target and no golden check,
since a project's build file is no checker file and an edit could drop its own golden call, or put a target of another
rule, which checks nothing, under the name `golden`: `goldens` takes only a target that gives GoldenCheckInfo, which
golden_check alone gives. Its action runs `projects.py --check` over the files of facts_root, among them every facts
file of a project without a build file, so such a project whose files give a unit that builds fails it, named. Where
SPLIT is false, the project's build files hold no golden call, and //buck2/gen:projects is one action over every
project's facts files and build file and the library's stand-ins (`common`).

`dune_check`, //buck2/gen:dune_check, runs `dune.py` over a tree of every file that the filegroup dune_files of the
root and of each project of buck2/gen/BUCK's list takes (DUNE_FILE_GLOBS), at its path from the root, so that every
build fails, naming each file, where a dune or dune-project file leaves dune.py's allowlist or a file is named
dune-file or dune-workspace; no other action takes those files, so an edit of one moves no compile's key. A project of
the list with no dune_files target fails its analysis, so a project's files cannot leave the scan.

`generators_audit` runs buck2/gen/audit.py over a registered generator's `--check` of the whole tree, and the BUCK file
beside each generator of the form "whole" (generators.bzl) has such a target. Its tree holds the head's tracked files
that the render reads: every project's facts files, their stand-ins and its build file, the files of facts_root, the
library's stand-ins and the target's own srcs and groups, with an empty buck2/gen/BUCK, which makes the check of
projects.py the whole tree's. So every build fails where the generator loads or runs a file that its registration's
entries of buck2/checker_files.bzl do not give (generator_code), as the audit's rules have it, and where a file that it
writes is not its render, among them the lists that no golden check takes, such as buck2/gen/projects.bzl: in a change
of the generator's own code, which renders here, CI's comparison of the generated files renders nothing by it.

`tree_files` lays files of several packages at their paths from the root, for the generator's code.

`retained_texts` runs `projects.py --retained` over the projects that a run laid as public main has them, for the texts
that the run then lays in place of public main's: the targets of such a project come from
its build file, which no action's output can give within one build.
"""

load("@prelude//:artifacts.bzl", "ArtifactGroupInfo")
load("@root//buck2:checker_files.bzl", "CHECKER_EXTRA", "GENERATOR_CODE")
load("@root//buck2/gen:generators.bzl", "REGISTERED")
load("@root//buck2/platforms:defs.bzl", "IN_IMAGE", "shared_env")
load("@root//buck2/rules:check.bzl", "CHECK_ATTRS", "run_check")
load("@root//buck2/rules/rocq:check.bzl", "ProjectFactsInfo", "of_no_project")
load("@root//buck2/rules/rocq:defs.bzl", "PydepsInfo", "RocqTheoryInfo")
load("@root//buck2/rules/rocq:unit.bzl", "FACTS_TOOLCHAIN", "LEFT_BY_RUNS", "ProjectBuildInfo", "UnitOutputsInfo")

# Whether each project's build file holds its own golden check (True), or //buck2/gen:projects is the one check of
# every project's build file (False). projects.py reads it from this file's syntax tree, so it stays a literal.
SPLIT = True

# The command, from the root of a checkout, that writes every project's build file and the lists of buck2/gen again,
# which ends the message of each check that a stale one fails. projects.py reads it as it reads SPLIT.
WRITE_AGAIN = "python3 buck2/gen/projects.py --root ."

# The CPython of the shared pool's image (shared_image of the section ossv_platforms), whose packages the golden
# checks take from PYDEPS; its python3 is the image's /usr/local/bin/python3.
SHARED_PYTHON = "3.12"
PYTHON = "/usr/local/bin/python3"
PYDEPS = "root//:pydeps-" + FACTS_TOOLCHAIN

# The folder of each cell from the root, by the cells of .buckconfig.
CELL_FOLDERS = {"root": "", "toolchains": "buck2/toolchains"}

TreeFilesInfo = provider(fields = {
    "files": provider_field(dict[str, Artifact]),
})

def _outputs_impl(ctx: AnalysisContext) -> list[Provider]:
    vos = sorted([v for unit in ctx.attrs.units for v in unit[UnitOutputsInfo].vos])
    return [DefaultInfo(default_output = ctx.actions.write("vos.txt", "".join([v + "\n" for v in vos])))]

project_outputs = rule(impl = _outputs_impl, attrs = {"units": attrs.list(attrs.dep(providers = [UnitOutputsInfo]))})

def _theory_outputs_impl(ctx: AnalysisContext) -> list[Provider]:
    vos = sorted([theory[RocqTheoryInfo].root + "/" + rel + ".vo"
                  for theory in ctx.attrs.theories for rel in theory[RocqTheoryInfo].vos])
    return [DefaultInfo(default_output = ctx.actions.write("core.txt", "".join([v + "\n" for v in vos])))]

theory_outputs = rule(impl = _theory_outputs_impl, attrs = {
    "theories": attrs.list(attrs.dep(providers = [RocqTheoryInfo])),
})

def _prefix(label) -> str:
    """The folder of label's package from the root, with a trailing /, or "" for the root's own package."""
    if label.cell not in CELL_FOLDERS:
        fail("{} is in the cell {}, which no folder of the tree holds".format(label, label.cell))
    parts = [p for p in [CELL_FOLDERS[label.cell], label.package] if p]
    return "/".join(parts) + "/" if parts else ""

def _tree_files_impl(ctx: AnalysisContext) -> list[Provider]:
    files = {}
    for f in ctx.attrs.srcs:
        files[_prefix(ctx.label) + f.short_path] = f
    for dep in ctx.attrs.packages:
        for f in dep[ArtifactGroupInfo].artifacts:
            files[_prefix(dep.label) + f.short_path] = f
    return [DefaultInfo(default_output = ctx.actions.copied_dir(ctx.label.name, files)), TreeFilesInfo(files = files)]

tree_files = rule(
    impl = _tree_files_impl,
    attrs = {
        "packages": attrs.list(
            attrs.dep(providers = [ArtifactGroupInfo]),
            default = [],
            doc = "Each a filegroup of its package's files.",
        ),
        "srcs": attrs.list(attrs.source(), default = []),
    },
)

def _facts_tree(ctx: AnalysisContext, infos: list, more: dict) -> Artifact:
    """The facts files of infos (ProjectFactsInfo) and more at their paths from the root, with an empty file for each
    stand-in."""
    files = {}
    for info in infos:
        files.update(info.srcs)
    for info in infos:
        for path in info.stand_ins:
            if path in files:
                fail("{}: {} is both a facts file and a stand-in".format(ctx.label, path))
            files[path] = ctx.actions.write("stand-ins/" + path, "")
    files.update(more)
    return ctx.actions.copied_dir("tree", files)

def shared_python(ctx: AnalysisContext, program: cmd_args, args: list) -> cmd_args:
    """program, run by the shared pool's CPython with the packages of the target's pydeps."""
    pydeps = ctx.attrs.pydeps[PydepsInfo]
    if pydeps.python != SHARED_PYTHON:
        fail("{}: the shared pool's image runs CPython {} and the pydeps are for {}".format(
            ctx.label,
            SHARED_PYTHON,
            pydeps.python,
        ))
    return cmd_args(
        "/usr/bin/env",
        cmd_args("PYTHONPATH=", pydeps.dir, delimiter = ""),
        "PYTHONSAFEPATH=1",
        "PYTHONDONTWRITEBYTECODE=1",
        "HOME=/tmp",
        PYTHON,
        "-B",
        program,
        args,
    )

def _command(ctx: AnalysisContext, tree: Artifact, args: list) -> cmd_args:
    generator = ctx.attrs.code[DefaultInfo].default_outputs[0]
    return shared_python(ctx, cmd_args(generator, format = "{}/buck2/gen/projects.py"), [
        "--root",
        tree,
        "--tools",
        cmd_args(generator, format = "{}/tools"),
        args,
    ])

_TOOLS_ATTRS = {
    "code": attrs.dep(
        providers = [TreeFilesInfo],
        doc = "The generator's code, from generator_code, whose folder the golden checks share.",
    ),
    "common": attrs.option(
        attrs.dep(providers = [ProjectFactsInfo]),
        default = None,
        doc = "root//:facts_common, the stand-ins of common/'s .v files, which a golden check takes where its call " +
              "sets common and //buck2/gen:projects where SPLIT is false, when it renders every project's text.",
    ),
    "pydeps": attrs.dep(providers = [PydepsInfo]),
    "root": attrs.dep(providers = [ProjectFactsInfo]),
}

def _common(ctx: AnalysisContext) -> list:
    return [ctx.attrs.common[ProjectFactsInfo]] if ctx.attrs.common else []

# The provider of a golden check, which golden_check alone gives, so that golden_projects' `goldens` refuses a target of
# another rule that a project's build file names `golden`.
GoldenCheckInfo = provider(fields = [])

def _golden_check_impl(ctx: AnalysisContext) -> list[Provider]:
    package = ctx.label.package
    facts = ctx.attrs.facts
    tree = _facts_tree(ctx, [facts[ProjectFactsInfo], ctx.attrs.root[ProjectFactsInfo]] + _common(ctx), {
        package + "/BUCK": facts[ProjectBuildInfo].build_file,
    })
    command = _command(ctx, tree, ["--check", "--project", package.removeprefix("projects/")])
    return run_check(ctx, command) + [GoldenCheckInfo()]

golden_check = rule(
    impl = _golden_check_impl,
    attrs = {"facts": attrs.dep(providers = [ProjectFactsInfo, ProjectBuildInfo])} | _TOOLS_ATTRS | CHECK_ATTRS,
)

def golden(name, common = False):
    """The golden check of this project's build file; with common, of a project that holds the marker of a unit whose
    proofs use the shared proof library."""
    golden_check(
        name = name,
        facts = ":facts",
        root = "root//:facts_root",
        common = "root//:facts_common" if common else None,
        code = "root//:generator_code",
        pydeps = PYDEPS,
        exec_compatible_with = IN_IMAGE,
        visibility = ["PUBLIC"],
    )
    project_outputs(name = "vos", units = [":" + p.removesuffix("/harness.yaml") for p in native.glob(["*/harness.yaml"])],
                    visibility = ["PUBLIC"])

def _golden_projects_impl(ctx: AnalysisContext) -> list[Provider]:
    root = ctx.attrs.root[ProjectFactsInfo]
    if SPLIT:
        goldens = {dep.label.package: True for dep in ctx.attrs.goldens}
        lacking = sorted([dep.label.package for dep in ctx.attrs.facts if dep.label.package not in goldens])
        if lacking:
            fail("{}: {} has a project_facts target and no golden check. To write it again, run: {}".format(
                ctx.label,
                ", ".join(lacking),
                WRITE_AGAIN,
            ))
        tree = _facts_tree(ctx, [root], {})
    else:
        infos, builds = [root] + _common(ctx), {}
        for dep in ctx.attrs.facts:
            infos.append(dep[ProjectFactsInfo])
            builds[dep.label.package + "/BUCK"] = dep[ProjectBuildInfo].build_file
        tree = _facts_tree(ctx, infos, builds)
    return run_check(ctx, _command(ctx, tree, ["--check"]))

golden_projects = rule(
    impl = _golden_projects_impl,
    attrs = {
        "facts": attrs.list(attrs.dep(providers = [ProjectFactsInfo, ProjectBuildInfo])),
        "goldens": attrs.list(attrs.dep(providers = [GoldenCheckInfo]), default = []),
    } | _TOOLS_ATTRS | CHECK_ATTRS,
)

def _retained_texts_impl(ctx: AnalysisContext) -> list[Provider]:
    files = {f.short_path: f for f in ctx.attrs.srcs}
    for f in ctx.attrs.images[ArtifactGroupInfo].artifacts:
        files[_prefix(ctx.attrs.images.label) + f.short_path] = f
    tree = _facts_tree(ctx, [of_no_project(ctx.attrs.root[ProjectFactsInfo])] + _common(ctx), files)
    out = ctx.actions.declare_output("texts.json")
    ctx.actions.run(
        _command(ctx, tree, ["--out", out.as_output(), "--retained", ctx.attrs.units] +
                            (["--rebuilds", ctx.attrs.rebuilds] if ctx.attrs.rebuilds else [])),
        env = shared_env(),
        category = "retained_texts",
        timeout_seconds = 300,
    )
    return [DefaultInfo(default_output = out)]

_retained_texts = rule(
    impl = _retained_texts_impl,
    attrs = {
        "images": attrs.dep(providers = [ArtifactGroupInfo], doc = "toolchains//rocq:image_list."),
        "rebuilds": attrs.list(attrs.string()),
        "srcs": attrs.list(attrs.source(), doc = "The projects' facts, at their paths from the root of public main."),
        "units": attrs.list(attrs.string()),
    } | _TOOLS_ATTRS,
)

def retained_texts(name):
    """The generated files, as JSON, of each project of the run's lists, whose facts the calling package holds under
    projects/, with the tables of the release's sources that a rebuild reads under tools/."""
    listed = {
        key: [u for u in (read_root_config("ossv_retained", key) or "").split(" ") if u]
        for key in ["units", "rebuilds"]
    }
    _retained_texts(
        name = name,
        units = listed["units"],
        rebuilds = listed["rebuilds"],
        srcs = native.glob(["projects/**", "tools/**"]),
        root = "root//:facts_root",
        common = "root//:facts_common",
        images = "toolchains//rocq:image_list",
        code = "root//:generator_code",
        pydeps = PYDEPS,
        exec_compatible_with = IN_IMAGE,
        visibility = ["PUBLIC"],
    )

# The globs of the files that dune.py's scan reads, its FILES: the filegroup dune_files of the root and of each project
# takes them for dune_check, since a glob reaches no file of another package.
DUNE_FILE_GLOBS = ["**/dune", "**/dune-project", "**/dune-file", "**/dune-workspace"]

def _dune_check_impl(ctx: AnalysisContext) -> list[Provider]:
    files = {}
    for dep in ctx.attrs.packages:
        for f in dep[ArtifactGroupInfo].artifacts:
            files[_prefix(dep.label) + f.short_path] = f
    tree = ctx.actions.copied_dir("dune", files)
    return run_check(ctx, cmd_args(PYTHON, "-I", "-B", ctx.attrs.scanner, "--root", tree))

dune_check = rule(
    impl = _dune_check_impl,
    attrs = {
        "packages": attrs.list(
            attrs.dep(providers = [ArtifactGroupInfo]),
            doc = "The filegroup dune_files of the root and of each project.",
        ),
        "scanner": attrs.source(doc = "buck2/gen/dune.py."),
    } | CHECK_ATTRS,
)

# The lists of buck2/checker_files.bzl that a row of generators.bzl may name entries of for its code, as
# checker_files.py's CODE_LISTS.
_CODE_LISTS = {"CHECKER_EXTRA": CHECKER_EXTRA, "GENERATOR_CODE": GENERATOR_CODE}

# Each name of a list of buck2/checker_files.bzl, which an item of a row's code never is as an entry of its own.
_LIST_NAMES = ["CHECKER_GLOBS", "NOT_CHECKER_GLOBS", "CHECKER_EXTRA", "GENERATOR_CODE"]

def _in_package(globs: list[str], prefix: str) -> list[str]:
    """The globs of globs, from the root, that reach the package of prefix, its folder with a trailing /, from it."""
    return [g.removeprefix(prefix) for g in globs if g.startswith(prefix)] if prefix else globs

def generator_code(generator: str) -> list[str]:
    """The files of the calling package that are generator's code, as REGISTERED names it, the files that CI's
    checker_files.code gives: each that an entry of its own matches, each that an entry of a list of _CODE_LISTS that
    it names matches, and none that a registered generator writes. A glob reaches no file of
    another package, so each package of the code gives its own."""
    rows = [row for row in REGISTERED if row["generator"] == generator]
    if len(rows) != 1:
        fail("generators.bzl registers {} {} times".format(generator, len(rows)))
    globs = []
    for item in rows[0]["code"]:
        if type(item) == "string" and item not in _LIST_NAMES:
            globs.append(item)
            continue
        name, entries = (item, None) if type(item) == "string" else item
        if name not in _CODE_LISTS:
            fail("generators.bzl: {} names the list {}, which no code may name".format(generator, name))
        held = _CODE_LISTS[name]
        if entries != None and entries not in held:
            fail("generators.bzl: {} names {} of {}, which buck2/checker_files.bzl does not hold".format(
                generator,
                entries,
                name,
            ))
        globs += held if entries == None else [entries]
    package = native.package_name()
    prefix = package + "/" if package else ""
    written = [glob for row in REGISTERED for glob in row["writes"]]
    return native.glob(_in_package(globs, prefix), exclude = _in_package(written, prefix) + LEFT_BY_RUNS)

def _generators_audit_impl(ctx: AnalysisContext) -> list[Provider]:
    code = ctx.attrs.code[TreeFilesInfo].files
    if ctx.attrs.generator not in code:
        fail("{}: {} is not in its own code".format(ctx.label, ctx.attrs.generator))
    root = ctx.actions.copied_dir("code", code | {"buck2/gen/audit.py": ctx.attrs.audit})
    infos = [ctx.attrs.root[ProjectFactsInfo], ctx.attrs.common[ProjectFactsInfo]]
    more = dict(ctx.attrs.srcs)
    more["buck2/gen/BUCK"] = ctx.actions.write("whole/BUCK", "")
    for dep in ctx.attrs.facts:
        infos.append(dep[ProjectFactsInfo])
        more[dep.label.package + "/BUCK"] = dep[ProjectBuildInfo].build_file
    for dep in ctx.attrs.groups:
        for f in dep[ArtifactGroupInfo].artifacts:
            more[_prefix(dep.label) + f.short_path] = f
    tree = _facts_tree(ctx, infos, more)
    return run_check(ctx, shared_python(ctx, cmd_args(root, format = "{}/buck2/gen/audit.py"), [
        "--root",
        root,
        "--generator",
        ctx.attrs.generator,
        "--code",
        ctx.actions.write("code.txt", "".join([p + "\n" for p in sorted(code)])),
        "--data",
        tree,
        "--wheels",
        ctx.attrs.pydeps[PydepsInfo].dir,
        "--",
        "--check",
        "--root",
        tree,
        "--tools",
        cmd_args(root, format = "{}/tools"),
    ]))

generators_audit = rule(
    impl = _generators_audit_impl,
    attrs = {
        "audit": attrs.source(doc = "buck2/gen/audit.py, which runs the generator under the audit."),
        "code": attrs.dep(providers = [TreeFilesInfo], doc = "The generator's code, from generator_code."),
        "common": attrs.dep(providers = [ProjectFactsInfo], doc = "root//:facts_common."),
        "facts": attrs.list(
            attrs.dep(providers = [ProjectFactsInfo, ProjectBuildInfo]),
            doc = "Each project's facts target, of buck2/gen/BUCK's list.",
        ),
        "generator": attrs.string(doc = "The generator's path from the root, as generators.bzl registers it."),
        "groups": attrs.list(
            attrs.dep(providers = [ArtifactGroupInfo]),
            default = [],
            doc = "Filegroups of files that it reads, at their paths, such as toolchains//rocq:image_list.",
        ),
        "pydeps": attrs.dep(providers = [PydepsInfo]),
        "root": attrs.dep(providers = [ProjectFactsInfo], doc = "root//:facts_root."),
        "srcs": attrs.dict(attrs.string(), attrs.source(), doc = "Each other file that the render reads, by its path."),
    } | CHECK_ATTRS,
)
