"""Rocq theories, compiled one file for each action on the build service's Rocq pools, and the actions beside them.

From linux-process-semantics' rules/rocq/defs.bzl and rocq_dep.py at 0c296a02. `rocq_theory` runs one dependency
action, `rocq dep` over the theory (rocq_dep.py), which writes each file's direct imports, and then, inside a dynamic
output, one compile for each `.v` file, category `rocq_compile`, identifier the file's path from the repository's root.
A compile runs `rocq c` of the toolchain's image, which writes the file's `.vo` and, where the image's Rocq writes
one, its interface. Its inputs are the file, its extra dependencies, what it loads of each file that it imports
transitively, the closure node of each such file and the toolchain: a file's `load` is its interface where the
toolchain writes interfaces and else its `.vo`; its node (closure/F.json, at a fixed path) holds its own pair of a
compile's view, `src/<theory>/F.vo` and its `load`, and the paths of its direct imports' nodes; and its `closure` is
the transitive set of its `load` and node and of its direct imports' closures, built in post-order as the prelude's
lean/library.bzl builds its sets. A compile takes the `load` and the node projections of each direct import's
closure, never of one set of them all, so that the action graph names each direct import as the producer of a set
that it lists, and its key follows the files that it loads.

The compile runs through the static launcher (launch/launch.c), which lays the file, what it loads, the image's tree
and the outputs under a fixed folder of the action's working folder, from V.json, whose paths are written from its
own folder, as a node's are from the node's. So no argument of `rocq c`, which writes the source's path into a `.vo`,
holds Buck2's isolation dir or an absolute path, and a build under another isolation dir writes the same outputs.
V.json holds the pairs of the file, its extra dependencies and the toolchain, and the nodes of its direct imports
(`closure`), from which the launcher reaches each node of the closure once: each file's pair is written once, in its
own node, so that the bytes that a build writes grow with the files' direct imports, not with the depth of their
imports. The launcher also raises the stack to the toolchain's stack_bytes and writes F.flags, the arguments of
`rocq c` after `compile` as it runs them, which the unit check's flag guard reads. Before Rocq starts, it refuses
arguments of any other shape than the rule's, `compile -q SHAPE* NATIVE -boot PAIR+ SOURCE`, each SHAPE `-w V` or a
bare `-write-interface`.

Beside the theories: `rocq_statement_code` and `rocq_code` write the normal form of a Statements.v and of a folder's
`.v` files (statement_code.py), `rocq_pydeps` unpacks the wheels of tools/oft/requirements.txt for an image's Python,
`ossv_archive` takes a pinned archive from the build service's store by its digest and unpacks it, and
`rocq_elf_snapshot` writes an image module from an ELF of an archive.

Each rule gives an action a source file of the tree under a folder over which the service's sandbox mounts its own
(SANDBOX_MOUNTS) as a copy in buck-out, since the action would not find it at its own path.
"""

load("@root//buck2/platforms:defs.bzl", "IN_IMAGE", "shared_env")
load("@root//buck2/rules/rocq/launch:command.bzl", "LAUNCH_CC", "LAUNCH_FLAGS", "LAUNCH_PATH")
load(
    "@toolchains//rocq:defs.bzl",
    "RocqToolchainInfo",
    "VIEW_SHIM",
    "VIEW_TREE",
    "stored_blob",
    "toolchain_name",
)
load("@toolchains//rocq:wheels.bzl", "WHEELS")
load("@toolchains//rocq:images.bzl", "IMAGES")

# The service's ceiling: a timeout is in every compile's key, so it is set once.
COMPILE_TIMEOUT_SECONDS = 21600
DEP_TIMEOUT_SECONDS = 1800
CODE_TIMEOUT_SECONDS = 300
PYDEPS_TIMEOUT_SECONDS = 600
UNPACK_TIMEOUT_SECONDS = 1800
ELF_SNAPSHOT_TIMEOUT_SECONDS = 600
STATIC_PROGRAM_TIMEOUT_SECONDS = 600

# What dune passes after a stanza's flags for a switch with no native compiler, as the checker's is (agent-infra
# build-service/build-remote/docs/rules.md, "What dune prints").
DUNE_NATIVE_FLAGS = ["-w", "-deprecated-native-compiler-option", "-w", "-native-compiler-disabled", "-native-compiler", "ondemand"]

# The folders at the top of an action's root over which the build service's sandbox mounts its own /dev, /proc and
# /tmp (agent-infra build-service/cmd/actionns/root.go: mountActionDev, mountActionProc, mountActionTmp), so that the
# action finds no input under them: an action takes a source file of the tree there as a copy in buck-out (reachable).
SANDBOX_MOUNTS = ["dev", "proc", "tmp"]

# Where a compile's view lays each theory's files, by its logical name, and a stub toolchain's stand-in compiler.
VIEW_SRC = "src"
VIEW_COMPILER = "bin/rocq"

# The execution group of each memory class, which a compile takes from `memory`; each group's platform takes that
# class's constraint (_GROUP_ATTRS), inside a dynamic output too.
RocqSmall = exec_group()
RocqStd = exec_group()
RocqLarge = exec_group()
EXEC_GROUPS = {"large": RocqLarge, "small": RocqSmall, "std": RocqStd}

_GROUP_ATTRS = {
    "_exec_" + memory: attrs.exec_compatible_with(exec_group = group, default = ["root//buck2/platforms:" + memory])
    for memory, group in EXEC_GROUPS.items()
}

def _load_args(value):
    return value.loaded

def _node_args(value):
    return value.node

# A file's closure: its value, struct(loaded = what an importer loads of it, node = its closure node), and its direct
# imports' closures.
LoadSet = transitive_set(args_projections = {"load": _load_args, "node": _node_args})

# loaded: what an importer loads of the file, its interface's copy where the toolchain writes interfaces, else its
# .vo. (`load` is a keyword of Starlark, so the field takes another name.) node: its closure node, the JSON file that
# holds its own pair of a compile's view (its view path and loaded) and the paths of its direct imports' nodes, so
# that the launcher reaches the pair of each file that a compile imports transitively from that compile's view.
RocqFile = record(
    theory = str,
    rel = str,
    vo = Artifact,
    glob = Artifact,
    flags = Artifact,
    interface = Artifact | None,
    loaded = Artifact,
    node = Artifact,
    closure = LoadSet,
)

# The dynamic value of a theory: each RocqFile by its path in the theory without `.v`, and each file that is not a
# `.v` by its path in the theory, which an Extra Dependency of another theory's file may read.
RocqFilesValue = provider(fields = {
    "extras": provider_field(dict[str, Artifact]),
    "files": provider_field(dict[str, RocqFile]),
})

# vos and flags: each file's `.vo` and flags output, by its path in the theory without `.v`; interfaces: its interface,
# where the toolchain writes one; files: the dynamic value of RocqFilesValue. image: the image that compiled it, which
# is that of each theory and unit check that takes it (same_image). requires: the RocqTheoryInfo of each
# theory that it may import, transitively, by logical name; tree: its files, at their paths in the theory, which the
# dependency action of a theory that requires it reads.
RocqTheoryInfo = provider(fields = {
    "files": provider_field(typing.Any),
    "flags": provider_field(dict[str, Artifact]),
    "image": provider_field(str),
    "interfaces": provider_field(dict[str, Artifact]),
    "logical": provider_field(str),
    "requires": provider_field(dict[str, typing.Any]),
    "root": provider_field(str),
    "tree": provider_field(Artifact),
    "vos": provider_field(dict[str, Artifact]),
})

# The dependency action's output, each file's direct imports (rocq_dep.py), and the theory's files at their paths in
# the theory, which it reads.
RocqDepInfo = provider(fields = {
    "deps_json": provider_field(Artifact),
    "tree": provider_field(Artifact),
})

PydepsInfo = provider(fields = {
    "dir": provider_field(Artifact),
    "python": provider_field(str),
})

def _in_tree(tc: RocqToolchainInfo, path: str) -> cmd_args:
    """A path of the image, from the action's working folder."""
    return cmd_args(tc.tree, format = "{}/" + path)

def image_command(tc: RocqToolchainInfo, program: str, args: cmd_args) -> cmd_args:
    """The command that runs the image's program, a path in its tree, through the launcher and the image's loader,
    with the image's environment."""
    command = cmd_args(tc.launcher, "--loader", _in_tree(tc, tc.loader))
    for name in sorted(tc.env):
        command.add("--env", cmd_args(name + "=", cmd_args([_in_tree(tc, p) for p in tc.env[name]], delimiter = ":"), delimiter = ""))
    command.add("--", _in_tree(tc, program), args)
    return command

def _python(tc: RocqToolchainInfo, script, args: cmd_args) -> cmd_args:
    return image_command(tc, tc.python, cmd_args("-I", "-B", script, args))

def reachable(ctx: AnalysisContext, src: Artifact) -> Artifact:
    """src, a file of the target's package, as an action takes it: where it is a source file under a folder of
    SANDBOX_MOUNTS, its copy in buck-out."""
    if not src.is_source:
        return src
    path = (ctx.label.package + "/" if ctx.label.package else "") + src.short_path
    if path.split("/", 1)[0] not in SANDBOX_MOUNTS:
        return src
    return ctx.actions.copy_file("src/" + src.short_path, src)

def _exec_group(memory: dict[str, str], path: str) -> ExecGroup:
    """The group of the class that memory gives the file at path: its own entry, else that of the longest folder of
    it that memory names (a unit), else `std`."""
    if path in memory:
        return EXEC_GROUPS[memory[path]]
    best = ""
    for key in memory:
        if path.startswith(key + "/") and len(key) > len(best):
            best = key
    return EXEC_GROUPS[memory[best]] if best else RocqStd

def _post_order(imports: dict[str, list[str]], logical: str) -> list[str]:
    """Each file after the files of its own theory that it imports; a cycle fails."""
    order, done, on_path = [], {}, {}
    for start in sorted(imports):
        stack = [(start, False)]

        # Starlark has no while loop: each file is pushed at most twice for each file that imports it.
        for _ in range(2 * (len(imports) + 1) * (len(imports) + 1)):
            if not stack:
                break
            rel, expanded = stack.pop()
            if rel in done:
                continue
            if expanded:
                on_path.pop(rel)
                done[rel] = True
                order.append(rel)
                continue
            if rel in on_path:
                fail("{}.{} requires itself".format(logical, rel))
            on_path[rel] = True
            stack.append((rel, True))
            for dep in imports[rel]:
                if dep in on_path:
                    fail("{}.{} requires itself, through {}".format(logical, dep, rel))
                if dep not in done:
                    stack.append((dep, False))
    return order

def _compile_impl(
        actions: AnalysisActions,
        deps_json: ArtifactValue,
        dep_names: list[str],
        dep_values: list[ResolvedDynamicValue],
        spec: typing.Any,
        outputs: dict[str, OutputArtifact]) -> list[Provider]:
    tc = spec.toolchain
    logical = spec.logical
    imports = deps_json.read_json()
    if sorted(imports) != sorted(spec.vs):
        fail("rocq dep's files of {} are not the theory's: {} and {}".format(logical, sorted(imports), sorted(spec.vs)))
    others = {name: value.providers[RocqFilesValue] for name, value in zip(dep_names, dep_values)}
    own = {rel: [path for theory, path in need["imports"] if theory == logical] for rel, need in imports.items()}
    for rel, need in imports.items():
        for theory, path in need["imports"]:
            if theory == logical and path not in spec.vs:
                fail("{}.{} requires {}, which is not a file of {}".format(logical, rel, path, logical))
            if theory != logical and (theory not in others or path not in others[theory].files):
                fail("{}.{} requires {}.{}, which no theory that {} requires holds".format(logical, rel, theory, path, logical))

    own_dir = VIEW_SRC + "/" + logical
    program = VIEW_COMPILER if tc.compile else VIEW_TREE + "/" + tc.rocq
    toolchain_links = [VIEW_TREE, tc.tree]
    for path in sorted(tc.shim):
        toolchain_links += [path, tc.shim[path]]
    if tc.compile:
        toolchain_links += [VIEW_COMPILER, tc.compile]
    paths = cmd_args("-boot", "-R", VIEW_TREE + "/" + tc.coqlib + "/theories", "Corelib")
    folders = [own_dir]
    for name in spec.loadpath:
        if name in others:
            paths.add("-Q", VIEW_SRC + "/" + name, name)
            folders.append(VIEW_SRC + "/" + name)
        else:
            paths.add("-Q", VIEW_TREE + "/" + tc.coqlib + "/user-contrib/" + name.replace(".", "/"), name)
    launch_env = cmd_args()
    for name in sorted(tc.env):
        value = VIEW_SHIM if name == "OCAMLPATH" else ":".join([VIEW_TREE + "/" + p for p in tc.env[name]])
        launch_env.add("--env", name + "=" + value)

    files = {}
    for rel in _post_order(own, logical):
        need = imports[rel]
        imported = [
            files[path] if theory == logical else others[theory].files[path]
            for theory, path in need["imports"]
        ]
        direct = [f.closure for f in imported]
        nodes = {(f.theory, f.rel): f.node for f in imported}.values()
        extras = []
        for theory, path in need["extra"]:
            extra = spec.extras.get(path) if theory == logical else others[theory].extras.get(path)
            if extra == None:
                fail("{}.{} reads {} of {}, which is not a file of it".format(logical, rel, path, theory))
            extras.append((VIEW_SRC + "/" + theory + "/" + path, extra))
        view = actions.declare_output("view/" + rel + ".json")
        stem = own_dir + "/" + rel
        source = spec.root + "/" + rel + ".v"
        produced = [stem + ".vo", spec.vos[rel], stem + ".glob", spec.globs[rel]]
        if tc.interface:
            produced += [stem + ".vos", spec.interfaces[rel]]
        actions.write_json(view, {
            "closure": cmd_args(nodes, relative_to = (view, 1)),
            "folders": folders,
            "links": cmd_args(
                toolchain_links,
                stem + ".v",
                spec.vs[rel],
                [x for pair in extras for x in pair],
                relative_to = (view, 1),
            ),
            "outputs": cmd_args(produced, relative_to = (view, 1)),
        })
        actions.run(
            cmd_args(
                tc.launcher,
                "--stack",
                str(tc.stack_bytes),
                "--flags-out",
                outputs["flags/" + rel],
                "--view",
                view,
                "--compile-args",
                source,
                [] if tc.compile else ["--loader", VIEW_TREE + "/" + tc.loader],
                launch_env,
                "--",
                program,
                "compile",
                spec.flags,
                tc.declared_flags,
                DUNE_NATIVE_FLAGS,
                paths,
                "-R",
                own_dir,
                logical,
                stem + ".v",
                hidden = [spec.vs[rel], tc.tree] + tc.shim.values() + ([tc.compile] if tc.compile else []) +
                         [x for _, x in extras] + [c.project_as_args("load") for c in direct] +
                         [c.project_as_args("node") for c in direct] +
                         [outputs[k + "/" + rel] for k in (["vo", "glob", "interface"] if tc.interface else ["vo", "glob"])],
            ),
            category = "rocq_compile",
            identifier = spec.root + "/" + rel + ".v",
            timeout_seconds = COMPILE_TIMEOUT_SECONDS,
            exec_group = _exec_group(spec.memory, spec.root + "/" + rel + ".v"),
        )
        loaded = spec.loads[rel]

        # A fixed path, not a content-based one: a write waits for the producer of each content-based path that it
        # names, so each view and node would wait for the writes of the nodes that it names.
        node = actions.declare_output("closure/" + rel + ".json", has_content_based_path = False)
        actions.write_json(node, {
            "closure": cmd_args(nodes, relative_to = (node, 1)),
            "links": cmd_args(stem + ".vo", loaded, relative_to = (node, 1)),
        })
        files[rel] = RocqFile(
            theory = logical,
            rel = rel,
            vo = spec.vos[rel],
            glob = spec.globs[rel],
            flags = spec.flags_outputs[rel],
            interface = spec.interfaces.get(rel),
            loaded = loaded,
            node = node,
            closure = actions.tset(LoadSet, value = struct(loaded = loaded, node = node), children = direct),
        )
    return [RocqFilesValue(extras = spec.extras, files = files)]

_compile = dynamic_actions(
    impl = _compile_impl,
    attrs = {
        "dep_names": dynattrs.value(list[str]),
        "dep_values": dynattrs.list(dynattrs.dynamic_value()),
        "deps_json": dynattrs.artifact_value(),
        "outputs": dynattrs.dict(str, dynattrs.output()),
        "spec": dynattrs.value(typing.Any),
    },
)

def _requires(deps) -> dict[str, typing.Any]:
    """The RocqTheoryInfo of each theory that deps require, theirs included, by logical name."""
    requires = {}
    for dep in deps:
        info = dep[RocqTheoryInfo]
        requires.update(info.requires)
        requires[info.logical] = info
    return requires

def same_image(label, tc: RocqToolchainInfo, theories: list):
    """Fails where a theory of theories (RocqTheoryInfo) was compiled in another image than tc's."""
    for info in theories:
        if info.image != tc.image:
            fail("{}: the theory {} of {} is compiled in {}, not in {}".format(label, info.logical, info.root, info.image, tc.image))

# What rocq_dep.py writes where a file requires a library that no folder of the load path holds.
REQUIRES_NOT_FOUND = "rocq dep found no file of what a file requires"

def _names_theories(root: str, logical: str, loadpath: list[str]):
    """The error handler of a theory's dependency action: where a file of it requires a library that was not found, it
    adds the theories that the file may require. Buck2 runs it after a failure alone, and no action's key holds it."""

    def handler(ctx: ActionErrorCtx) -> list[ActionSubError]:
        if REQUIRES_NOT_FOUND not in ctx.stderr:
            return []
        return [ctx.new_sub_error(
            category = "requires_unnamed_theory",
            message = "{}: a file of the theory {} requires a library that was not found: it may require that theory's own files and those of {}".format(root, logical, ", ".join(["Corelib"] + loadpath)),
            show_in_stderr = True,
        )]

    return handler

def _rocq_dep_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    logical = ctx.attrs.logical
    requires = _requires(ctx.attrs.deps)
    tree = ctx.actions.copied_dir("tree", ctx.attrs.srcs)
    listed = ctx.actions.write("deps.list", sorted([path for path in ctx.attrs.srcs if path.endswith(".v")]))
    deps_json = ctx.actions.declare_output("deps.json")
    args = cmd_args(deps_json.as_output(), "--list", listed, "--toolchain", tc.tree, "--theory", logical, tree)
    for name in sorted(requires):
        args.add("--dep", name, requires[name].tree)
    loadpath = cmd_args()
    for name in ctx.attrs.loadpath:
        if name in requires:
            loadpath.add("-Q", requires[name].tree, name)
        else:
            loadpath.add("-Q", _in_tree(tc, tc.coqlib + "/user-contrib/" + name.replace(".", "/")), name)
    args.add("--", image_command(tc, tc.rocq, cmd_args("dep", "-boot", "-R", _in_tree(tc, tc.coqlib + "/theories"), "Corelib", loadpath, "-R", tree, logical)))
    ctx.actions.run(
        _python(tc, ctx.attrs._rocq_dep, args),
        category = "rocq_dep",
        identifier = ctx.attrs.root,
        timeout_seconds = DEP_TIMEOUT_SECONDS,
        error_handler = _names_theories(ctx.attrs.root, logical, ctx.attrs.loadpath),
    )
    return [DefaultInfo(default_output = deps_json), RocqDepInfo(deps_json = deps_json, tree = tree)]

_rocq_dep = rule(
    impl = _rocq_dep_impl,
    attrs = {
        "deps": attrs.list(attrs.dep(providers = [RocqTheoryInfo]), default = []),
        "loadpath": attrs.list(attrs.string()),
        "logical": attrs.string(),
        "root": attrs.string(),
        "srcs": attrs.dict(attrs.string(), attrs.source()),
        "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
        "_rocq_dep": attrs.source(default = "root//buck2/rules/rocq:rocq_dep.py"),
    },
)

def _rocq_theory_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    logical = ctx.attrs.logical
    requires = _requires(ctx.attrs.deps)
    same_image(ctx.label, tc, requires.values())
    if ctx.attrs.requires_only != None:
        for info in requires.values():
            if info.root not in ctx.attrs.requires_only:
                fail("{}: the theory {} of {}/ requires {} of {}/, itself or through another theory: it may require the image's theories, and of the tree's those of {} alone".format(
                    ctx.label,
                    logical,
                    ctx.attrs.root,
                    info.logical,
                    info.root,
                    " and ".join([root + "/" for root in ctx.attrs.requires_only]),
                ))
    deps_json = ctx.attrs.dep[RocqDepInfo].deps_json

    vs, extras, vos, globs, flags, interfaces, loads = {}, {}, {}, {}, {}, {}, {}
    for path, src in ctx.attrs.srcs.items():
        src = reachable(ctx, src)
        if not path.endswith(".v"):
            extras[path] = src
            continue
        rel = path.removesuffix(".v")
        vs[rel] = src
        vos[rel] = ctx.actions.declare_output("vo/" + rel + ".vo", has_content_based_path = False)
        globs[rel] = ctx.actions.declare_output("vo/" + rel + ".glob", has_content_based_path = False)
        flags[rel] = ctx.actions.declare_output("flags/" + rel + ".flags", has_content_based_path = False)
        if tc.interface:
            # The fork writes the interface beside the .vo; an importer loads it from a .vo path of its own, so that
            # Rocq loads it with no flag.
            interfaces[rel] = ctx.actions.declare_output("vo/" + rel + ".vos", has_content_based_path = False)
            loads[rel] = ctx.actions.declare_output("ifc/" + rel + ".vo", has_content_based_path = False)
        else:
            loads[rel] = vos[rel]

    outputs = {}
    for rel in vs:
        outputs["vo/" + rel] = vos[rel].as_output()
        outputs["glob/" + rel] = globs[rel].as_output()
        outputs["flags/" + rel] = flags[rel].as_output()
        if tc.interface:
            outputs["interface/" + rel] = interfaces[rel].as_output()
    names = sorted(requires)
    files = ctx.actions.dynamic_output_new(_compile(
        deps_json = deps_json,
        dep_names = names,
        dep_values = [requires[name].files for name in names],
        spec = struct(
            extras = extras,
            flags = ctx.attrs.flags,
            flags_outputs = flags,
            globs = globs,
            interfaces = interfaces,
            loadpath = ctx.attrs.loadpath,
            loads = loads,
            logical = logical,
            memory = ctx.attrs.memory,
            root = ctx.attrs.root,
            toolchain = tc,
            vos = vos,
            vs = vs,
        ),
        outputs = outputs,
    ))
    for rel in interfaces:
        ctx.actions.copy_file(loads[rel].as_output(), interfaces[rel])
    return [
        DefaultInfo(
            default_outputs = vos.values(),
            other_outputs = globs.values() + flags.values() + interfaces.values(),
            sub_targets = {rel.replace("/", "."): [DefaultInfo(default_output = vo)] for rel, vo in vos.items()},
        ),
        RocqTheoryInfo(
            files = files,
            flags = flags,
            image = tc.image,
            interfaces = interfaces,
            logical = logical,
            requires = requires,
            root = ctx.attrs.root,
            tree = ctx.attrs.dep[RocqDepInfo].tree,
            vos = vos,
        ),
    ]

def _compiles(srcs) -> str:
    """What a build of the theory of srcs must hold (_must_hold): one compile of each .v file."""
    return "rocq_compile:{}".format(len([path for path in srcs if path.endswith(".v")]))

_rocq_theory = rule(
    impl = _rocq_theory_impl,
    attrs = {
        "dep": attrs.dep(providers = [RocqDepInfo]),
        "deps": attrs.list(attrs.dep(providers = [RocqTheoryInfo]), default = []),
        "flags": attrs.list(attrs.string()),
        "loadpath": attrs.list(attrs.string()),
        "logical": attrs.string(),
        "memory": attrs.dict(attrs.string(), attrs.enum(EXEC_GROUPS.keys()), default = {}),
        "requires_only": attrs.option(attrs.list(attrs.string()), default = None),
        "root": attrs.string(),
        "srcs": attrs.dict(attrs.string(), attrs.source()),
        "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
        # What a build of the target must hold, as `<category>:<count of its actions>`, which CI asks Buck2 for: a
        # count, as the `srcs` of every theory would be an answer of hundreds of thousands of files.
        "_must_hold": attrs.string(),
    } | _GROUP_ATTRS,
    exec_groups = [DefaultExecGroup] + EXEC_GROUPS.values(),
)

def rocq_theory(name, logical, srcs, loadpath, toolchain, flags = ["-q"], deps = [], memory = {}, root = None, requires_only = None, visibility = ["PUBLIC"]):
    """The theory `logical` of srcs ({path in the theory: file}), whose folder is root (the package's by default):
    `<name>-dep`, the dependency action, on a `std` Rocq pool, and `<name>`, one compile of each .v file. It requires
    the local theories deps and, in the order of loadpath (the stanza's theories), each name of it that no dep is,
    from the toolchain's image. memory maps a path from the repository's root, a file's or a folder's such as a
    unit's, to the memory class of each compile of a file at or under it, `std` where it names none. requires_only,
    where given, is the folders of the only local theories that it may require, each the root of its own rocq_theory:
    the analysis of `<name>` fails for any other that deps require, transitively."""
    root = root if root != None else native.package_name()
    _rocq_dep(
        name = name + "-dep",
        deps = deps,
        loadpath = loadpath,
        logical = logical,
        root = root,
        srcs = srcs,
        toolchain = toolchain,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:std"],
        visibility = visibility,
    )
    _rocq_theory(
        name = name,
        dep = ":" + name + "-dep",
        deps = deps,
        flags = flags,
        loadpath = loadpath,
        logical = logical,
        memory = memory,
        requires_only = requires_only,
        root = root,
        srcs = srcs,
        toolchain = toolchain,
        exec_compatible_with = ["root//buck2/platforms:inputs"],
        visibility = visibility,
        _must_hold = _compiles(srcs),
    )

def _tools_dir(ctx: AnalysisContext) -> Artifact:
    """tools/oft's files, laid as the folder that holds the `oft` package: tools_dir where a target gives that folder."""
    if ctx.attrs.tools_dir:
        return ctx.attrs.tools_dir
    return ctx.actions.copied_dir("tools", {"oft/" + f.short_path.split("tools/oft/", 1)[1]: f for f in ctx.attrs.tools})

def _rocq_statement_code_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    out = ctx.actions.declare_output("code/" + ctx.attrs.src.basename, has_content_based_path = False)
    pydeps = ctx.attrs.pydeps[PydepsInfo].dir
    ctx.actions.run(
        _python(tc, ctx.attrs._script, cmd_args("--tools", _tools_dir(ctx), "--pydeps", pydeps, reachable(ctx, ctx.attrs.src), out.as_output())),
        category = "rocq_statement_code",
        identifier = (ctx.label.package + "/" if ctx.label.package else "") + ctx.attrs.src.short_path,
        timeout_seconds = CODE_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(default_output = out)]

_CODE_ATTRS = {
    "pydeps": attrs.dep(providers = [PydepsInfo]),
    "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
    "tools": attrs.list(attrs.source()),
    "tools_dir": attrs.option(attrs.source(allow_directory = True), default = None),
    "_script": attrs.source(default = "root//buck2/rules/rocq:statement_code.py"),
}

_rocq_statement_code = rule(impl = _rocq_statement_code_impl, attrs = {"src": attrs.source()} | _CODE_ATTRS)

def rocq_statement_code(name, src, tools, pydeps, toolchain, tools_dir = None, visibility = ["PUBLIC"]):
    """src (a Statements.v) without its comments and layout, as a unit's key reads it, from tools (tools/oft's files),
    or tools_dir (the folder that holds the `oft` package), in the toolchain image's Python with pydeps (rocq_pydeps)."""
    _rocq_statement_code(
        name = name,
        src = src,
        tools = tools,
        tools_dir = tools_dir,
        pydeps = pydeps,
        toolchain = toolchain,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:small"],
        visibility = visibility,
    )

def _rocq_code_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    out = ctx.actions.declare_output("code", dir = True, has_content_based_path = False)
    listed = ctx.actions.declare_output("code.json")
    srcs = {path: reachable(ctx, src) for path, src in ctx.attrs.srcs.items()}
    ctx.actions.write_json(listed, {path: cmd_args(src, relative_to = (listed, 1)) for path, src in srcs.items()})
    pydeps = ctx.attrs.pydeps[PydepsInfo].dir
    ctx.actions.run(
        _python(tc, ctx.attrs._script, cmd_args(
            "--tools",
            _tools_dir(ctx),
            "--pydeps",
            pydeps,
            "--map",
            listed,
            "--out",
            out.as_output(),
            hidden = srcs.values(),
        )),
        category = "rocq_code",
        identifier = ctx.label.package,
        timeout_seconds = CODE_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(
        default_output = out,
        sub_targets = {path: [DefaultInfo(default_output = out.project(path))] for path in ctx.attrs.srcs},
    )]

_rocq_code = rule(impl = _rocq_code_impl, attrs = {"srcs": attrs.dict(attrs.string(), attrs.source())} | _CODE_ATTRS)

def rocq_code(name, srcs, tools, pydeps, toolchain, tools_dir = None, visibility = ["PUBLIC"]):
    """The normal form of each .v of srcs ({path in the folder: file}), at its path in one folder, as
    rocq_statement_code writes one; `:<name>[<path>]` names the normal form of the file at path alone. tools_dir, the
    folder that holds the `oft` package, takes the place of tools."""
    _rocq_code(
        name = name,
        srcs = srcs,
        tools = tools,
        tools_dir = tools_dir,
        pydeps = pydeps,
        toolchain = toolchain,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:small"],
        visibility = visibility,
    )

def _rocq_pydeps_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    out = ctx.actions.declare_output("pydeps", dir = True, has_content_based_path = False)
    wheels = [stored_blob(ctx.actions, "wheels/" + w["file"], w["sha256"], w["size"]) for w in WHEELS]
    ctx.actions.run(
        _python(tc, ctx.attrs._script, cmd_args("--requirements", reachable(ctx, ctx.attrs.requirements), "--python", tc.python_version, "--out", out.as_output(), wheels)),
        category = "rocq_pydeps",
        timeout_seconds = PYDEPS_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(default_output = out), PydepsInfo(dir = out, python = tc.python_version)]

_rocq_pydeps = rule(
    impl = _rocq_pydeps_impl,
    attrs = {
        "requirements": attrs.source(),
        "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
        "_script": attrs.source(default = "root//buck2/rules/rocq:pydeps.py"),
    },
)

def rocq_pydeps(name, requirements, toolchain, visibility = ["PUBLIC"]):
    """The wheels of wheels.bzl, unpacked for the toolchain image's Python and checked against requirements
    (tools/oft/requirements.txt)."""
    _rocq_pydeps(
        name = name,
        requirements = requirements,
        toolchain = toolchain,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:small"],
        visibility = visibility,
    )

def _ossv_archive_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    archive = stored_blob(ctx.actions, "archive/" + ctx.attrs.file, ctx.attrs.sha256, ctx.attrs.size)
    out = ctx.actions.declare_output("tree", dir = True, has_content_based_path = False)
    zstd = image_command(tc, tc.programs["zstd"], cmd_args())
    ctx.actions.run(
        _python(tc, ctx.attrs._script, cmd_args("--archive", archive, "--out", out.as_output(), "--", zstd)),
        category = "unpack_archive",
        identifier = ctx.attrs.file,
        timeout_seconds = UNPACK_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(default_output = out, sub_targets = {"archive": [DefaultInfo(default_output = archive)]})]

_ossv_archive = rule(
    impl = _ossv_archive_impl,
    attrs = {
        "file": attrs.string(),
        "sha256": attrs.string(),
        "size": attrs.int(),
        "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
        "_script": attrs.source(default = "root//buck2/rules/rocq:unpack.py"),
    },
)

def _runner_toolchain() -> str:
    runners = [image for image in IMAGES if IMAGES[image]["role"] == "runner"]
    if len(runners) != 1:
        fail("images.bzl holds {} runner images, not one".format(len(runners)))
    return "toolchains//rocq:" + toolchain_name(runners[0])

def ossv_archive(name, sha256, size, file = None, visibility = ["PUBLIC"]):
    """A pinned binary archive (a .tar.zst) by its SHA-256 and size, from the build service's store, unpacked into a
    folder by one action in the runner image. Its subtarget `archive` is the file itself."""
    _ossv_archive(
        name = name,
        file = file if file != None else name + ".tar.zst",
        sha256 = sha256,
        size = size,
        toolchain = _runner_toolchain(),
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:std"],
        visibility = visibility,
    )

def hex_files(module: str, segments: list[int]) -> list[str]:
    """The .hex files that elf-snapshot writes for module, from the number of chunks of each segment (oft's
    claims.hex_targets)."""
    out = []
    for i, chunks in enumerate(segments):
        index = ("00" + str(i))[-3:]
        if chunks == 1:
            out.append("{}_seg_{}.hex".format(module, index))
        else:
            out.extend(["{}_seg_{}_chunk_{}.hex".format(module, index, ("00" + str(j))[-3:]) for j in range(chunks)])
    return out

def _rocq_elf_snapshot_impl(ctx: AnalysisContext) -> list[Provider]:
    tc = ctx.attrs.toolchain[RocqToolchainInfo]
    elf = ctx.attrs.archive[DefaultInfo].default_outputs[0].project(ctx.attrs.elf)
    module = ctx.attrs.module
    v = ctx.actions.declare_output(module + "/" + module + ".v", has_content_based_path = False)
    hexes = [ctx.actions.declare_output(module + "/" + f, has_content_based_path = False) for f in hex_files(module, ctx.attrs.segments)]
    ctx.actions.run(
        _python(tc, _in_tree(tc, tc.programs["elf-snapshot"]), cmd_args(elf, v.as_output(), ctx.attrs.args, hidden = [h.as_output() for h in hexes])),
        category = "rocq_elf_snapshot",
        identifier = ctx.attrs.elf,
        timeout_seconds = ELF_SNAPSHOT_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(
        default_output = v,
        other_outputs = hexes,
        sub_targets = {f.basename: [DefaultInfo(default_output = f)] for f in [v] + hexes},
    )]

_rocq_elf_snapshot = rule(
    impl = _rocq_elf_snapshot_impl,
    attrs = {
        "archive": attrs.dep(),
        "args": attrs.list(attrs.string()),
        "elf": attrs.string(),
        "module": attrs.string(),
        "segments": attrs.list(attrs.int()),
        "toolchain": attrs.dep(providers = [RocqToolchainInfo]),
    },
)

def rocq_elf_snapshot(name, archive, elf, module, args, segments, toolchain, visibility = ["PUBLIC"]):
    """The image module `module`.v and its .hex files, which the checker image's elf-snapshot writes from the ELF at
    elf in archive's folder (ossv_archive) with args, as a unit's images/dune rule does; segments gives the number of
    chunks of each of the ELF's segments, as its harness.yaml does."""
    _rocq_elf_snapshot(
        name = name,
        archive = archive,
        elf = elf,
        module = module,
        args = args,
        segments = segments,
        toolchain = toolchain,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:small"],
        visibility = visibility,
    )

def _rocq_static_program_impl(ctx: AnalysisContext) -> list[Provider]:
    out = ctx.actions.declare_output(ctx.label.name)
    ctx.actions.run(
        cmd_args(LAUNCH_CC, LAUNCH_FLAGS, "-o", out.as_output(), reachable(ctx, ctx.attrs.src)),
        env = shared_env() | {"PATH": LAUNCH_PATH},
        category = "rocq_static_program",
        identifier = ctx.attrs.src.short_path,
        timeout_seconds = STATIC_PROGRAM_TIMEOUT_SECONDS,
    )
    return [DefaultInfo(default_output = out)]

_rocq_static_program = rule(impl = _rocq_static_program_impl, attrs = {"src": attrs.source()})

def rocq_static_program(name, src, visibility = ["PUBLIC"]):
    """A static program built from its C source by the launcher's command (launch/command.bzl) on the shared pool, whose
    image holds a C compiler and a static C library: it runs in a Rocq action's input root, which holds no library."""
    _rocq_static_program(name = name, src = src, exec_compatible_with = IN_IMAGE, visibility = visibility)
