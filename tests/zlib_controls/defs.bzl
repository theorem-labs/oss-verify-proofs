"""Two kinds of target over tests/zlib/check.sh's checks of a proof library.

controls_sources: the sources of a theory of check.sh's templates, each template instantiated with the library's
namespace, as check.sh's sed writes it, one action for each, in the toolchain image's Python on a Rocq pool. The
namespace is the library theory's logical name. A theory that loads the library names it again in its own logical
name and load path, which a build file gives before any provider exists, so analysis fails where `namespace` is not
the library's. The toolchain must be the checker that the library's fuzz target pins, since the theory loads the
library's compiled files; one action (checker_pin.py) holds the toolchain's image to the harness.yaml's
images.checker, and each template action takes its fixed marker, so that no source exists while they differ and an
edit of harness.yaml alone moves no template action's key.

contracts_check: check.sh's run of tests/zlib/check_contracts.py as a check action (buck2/rules/check.bzl), over a
tree that holds what the script reads at the paths where it reads them: itself and shared.py, which it imports, and
the library's .v files that it walks, each at its path from the root and its .glob where dune writes it. The script
skips a folder that is not there and passes, so the folders and files that it walks are named in the target, each
one required to hold a file of the library."""

load("@prelude//:artifacts.bzl", "ArtifactGroupInfo")
load("@root//buck2/gen:golden.bzl", "PYTHON")
load("@root//buck2/platforms:defs.bzl", "IN_IMAGE")
load("@root//buck2/rules:check.bzl", "CHECK_ATTRS", "run_check")
load("@root//buck2/rules/rocq:check.bzl", "ProjectFactsInfo")
load("@root//buck2/rules/rocq:defs.bzl", "RocqTheoryInfo", "image_command")
load("@toolchains//rocq:defs.bzl", "RocqToolchainInfo")

# Where dune writes a theory's outputs, from the root.
DUNE_BUILD = "_build/default/"
CONTRACTS_SCRIPTS = ["check_contracts.py", "shared.py"]

TEMPLATE_TIMEOUT_SECONDS = 300

def _controls_sources_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    namespace = ctx.attrs.library[RocqTheoryInfo].logical
    if namespace != ctx.attrs.namespace:
        fail("{} is the theory {}, and namespace is {}".format(ctx.attrs.library.label, namespace, ctx.attrs.namespace))
    harness = ctx.attrs.facts[ProjectFactsInfo].srcs.get(ctx.attrs.harness)
    if harness == None:
        fail("{} gives no {}".format(ctx.attrs.facts.label, ctx.attrs.harness))
    pinned = ctx.actions.declare_output("checker.pinned")
    ctx.actions.run(
        image_command(tc, tc.python, cmd_args("-I", "-B", ctx.attrs.pin_script, harness, tc.image, pinned.as_output())),
        category = "rocq_checker_pin",
        identifier = ctx.attrs.harness,
        timeout_seconds = TEMPLATE_TIMEOUT_SECONDS,
    )
    exported = {a.short_path: a for a in ctx.attrs.templates[ArtifactGroupInfo].artifacts}
    outs = {}
    for name in ctx.attrs.names:
        template = exported.get(name + ".v.tmpl")
        if template == None:
            fail("{} gives no {}.v.tmpl".format(ctx.attrs.templates.label, name))
        out = ctx.actions.declare_output(name + ".v", has_content_based_path = False)
        ctx.actions.run(
            image_command(tc, tc.python, cmd_args("-I", "-B", ctx.attrs.script, namespace, template, out.as_output(), hidden = pinned)),
            category = "rocq_template",
            identifier = ctx.label.package + "/" + name + ".v",
            timeout_seconds = TEMPLATE_TIMEOUT_SECONDS,
        )
        outs[name + ".v"] = out
    return [DefaultInfo(
        default_outputs = outs.values(),
        sub_targets = {path: [DefaultInfo(default_output = out)] for path, out in outs.items()},
    )]

_controls_sources = rule(
    impl = _controls_sources_impl,
    attrs = {
        "facts": attrs.dep(providers = [ProjectFactsInfo]),
        "harness": attrs.string(),
        "library": attrs.dep(providers = [RocqTheoryInfo]),
        "names": attrs.list(attrs.string()),
        "namespace": attrs.string(),
        "pin_script": attrs.source(),
        "script": attrs.source(),
        "templates": attrs.dep(providers = [ArtifactGroupInfo]),
        "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
    },
)

def controls_sources(name, templates, names, library, namespace, facts, harness, toolchain, visibility = ["PUBLIC"]):
    """`<template>.v` of each of names, `:<name>[<template>.v]`, from `<template>.v.tmpl` of templates (a filegroup,
    each file by its path in it) with each @LIBRARY@ replaced by the logical name of library (a rocq_theory), which
    must be namespace; harness is the path from the root of the harness.yaml, a file of facts (project_facts), whose
    images.checker must be toolchain's image."""
    _controls_sources(
        name = name,
        templates = templates,
        names = names,
        library = library,
        namespace = namespace,
        facts = facts,
        harness = harness,
        pin_script = "checker_pin.py",
        script = "instantiate.py",
        toolchain = toolchain,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:small"],
        visibility = visibility,
    )

def _contracts_check_impl(ctx: AnalysisContext) -> list[Provider]:
    info = ctx.attrs.library[RocqTheoryInfo]
    outputs = {f.short_path: f for f in ctx.attrs.library[DefaultInfo].other_outputs}
    scripts = {a.short_path: a for a in ctx.attrs.scripts[ArtifactGroupInfo].artifacts}
    package = ctx.attrs.scripts.label.package
    tree = {}
    for name in CONTRACTS_SCRIPTS:
        if name not in scripts:
            fail("{} gives no {}".format(ctx.attrs.scripts.label, name))
        tree[package + "/" + name] = scripts[name]
    held = {}
    for rel in info.vos:
        path = rel + ".v"
        names = [f for f in ctx.attrs.folders if path.startswith(f + "/")] + [f for f in ctx.attrs.files if f == path]
        if not names:
            continue
        for f in names:
            held[f] = True
        glob = outputs.get("vo/" + rel + ".glob")
        if glob == None:
            fail("{} declares no .glob of {}".format(ctx.attrs.library.label, path))
        tree[info.root + "/" + path] = info.tree.project(path)
        tree[DUNE_BUILD + info.root + "/" + rel + ".glob"] = glob
    empty = [f for f in ctx.attrs.folders + ctx.attrs.files if f not in held]
    if empty:
        fail("{} holds no file at or under {}".format(ctx.attrs.library.label, ", ".join(empty)))
    laid = ctx.actions.copied_dir("contracts", tree)
    return run_check(ctx, cmd_args(
        "/bin/sh",
        "-c",
        'cd "$1" && exec "$2" -B "$3"',
        "check_contracts",
        laid,
        PYTHON,
        package + "/check_contracts.py",
    ))

_contracts_check = rule(
    impl = _contracts_check_impl,
    attrs = {
        "files": attrs.list(attrs.string()),
        "folders": attrs.list(attrs.string()),
        "library": attrs.dep(providers = [RocqTheoryInfo]),
        "scripts": attrs.dep(providers = [ArtifactGroupInfo]),
    } | CHECK_ATTRS,
)

def contracts_check(name, library, scripts, folders, files, visibility = ["PUBLIC"]):
    """check_contracts.py of scripts (a filegroup of its package, which holds shared.py too), run from the root of a
    tree of the .v files of library (a rocq_theory) under each of folders and at each of files, paths in the library,
    and their .glob outputs, on the shared pool's CPython, whose standard library is all that the two scripts import."""
    _contracts_check(
        name = name,
        library = library,
        scripts = scripts,
        folders = folders,
        files = files,
        exec_compatible_with = IN_IMAGE,
        visibility = visibility,
    )
