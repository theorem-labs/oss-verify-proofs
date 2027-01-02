"""The toolchain of the Rocq rules: an image of images.bzl as an input tree, and where its programs lie in it.

A Rocq action's input root holds its inputs alone and no system (buck2/platforms, `inputs`). So the image's file
system comes as a tree under buck-out/, the output of `rocq_image_tree`, which makes it as build-remote's link action
does: the image as an OCI layout of its stored blobs, and build-remote's static `image-tree` over it on a `large`
action. The tree holds no loader at the path that its programs' ELF headers name, so each program starts through the
static launcher (buck2/rules/rocq/launch/launch.c) and the image's own loader, and the launcher raises the stack.

`rocq compile` starts its compiler as a second program, the rocqworker of the findlib package rocq-runtime, which it
finds on OCAMLPATH. The toolchain's `shim` is a findlib folder whose rocq-runtime holds a copy of the launcher as
rocqworker, beside the options that start the image's rocqworker through the loader with the image's OCAMLPATH. Its
paths are those of a compile's view (VIEW_TREE, VIEW_SHIM), so that no compile reads a path from the project root,
which holds Buck2's isolation dir.
"""

load(":flags.bzl", "DECLARED_FLAGS")
load(":images.bzl", "IMAGES", "IMAGE_TREE_PROGRAM")

# check.STACK_NEEDED, the stack that today's unit check gives Rocq: 2 GiB.
STACK_BYTES = 2 << 30

# A stored blob is taken by its digest, and Buck2 requires a time after which its time to live in the store may end,
# which the service's REv2 API does not report: a time already past.
CAS_EXPIRES_AFTER = 1767225600
CAS_USE_CASE = "buck2-default"

# Where a compile's view lays the image's tree and the shim.
VIEW_TREE = "tree"
VIEW_SHIM = "shim"

# Where each role's image holds its loader, its libraries and its programs, as paths in its tree with no symbolic
# link on the way: the checker on Ubuntu 24.04 with its opam switch, the runner on Debian trixie.
_LOADER = "usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2"
_SWITCH = "home/opam/.opam/4.14"
PATHS = {
    "checker": {
        "coqlib": _SWITCH + "/lib/coq",
        "libs": ["usr/lib/x86_64-linux-gnu", "usr/local/lib"],
        "loader": _LOADER,
        "ocamlpath": _SWITCH + "/lib",
        "programs": {
            "elf-snapshot": _SWITCH + "/bin/elf-snapshot",
            "rocqchk": _SWITCH + "/bin/rocqchk",
            "rocqworker": _SWITCH + "/lib/rocq-runtime/rocqworker",
        },
        "pydeps": "",
        "python": "usr/bin/python3",
        "rocq": _SWITCH + "/bin/rocq",
    },
    "runner": {
        "libs": ["usr/lib/x86_64-linux-gnu"],
        "loader": _LOADER,
        # The runner's qemu-riscv64 is static (toolchain/runner.Dockerfile), so it starts with no loader.
        "programs": {"qemu-riscv64": "usr/bin/qemu-riscv64", "zstd": "usr/bin/zstd"},
        "pydeps": "opt/oss-fuzz-theorems/pydeps",
        "python": "usr/bin/python3",
    },
}

# tree: the image's tree. rocq, python, loader, coqlib and pydeps (the image's own Python packages, where it has
# them): paths in it. env: each variable that a program of the image needs, as the paths in the tree that its value
# joins with `:`. shim: the files of the findlib folder above, by their paths in a compile's view. compile: the program
# that a compile runs in place of the tree's `rocq` through the loader, set by a stub toolchain alone. declared_flags:
# the toolchain's entry of flags.bzl, which each compile adds.
RocqToolchainInfo = provider(fields = {
    "compile": provider_field(Artifact | None, default = None),
    "coqlib": provider_field(str),
    "declared_flags": provider_field(list[str]),
    "env": provider_field(dict[str, list[str]]),
    "image": provider_field(str),
    "interface": provider_field(bool),
    "launcher": provider_field(Artifact),
    "loader": provider_field(str),
    "programs": provider_field(dict[str, str]),
    "pydeps": provider_field(str),
    "python": provider_field(str),
    "python_version": provider_field(str),
    "rocq": provider_field(str),
    "shim": provider_field(dict[str, Artifact]),
    "stack_bytes": provider_field(int),
    "tree": provider_field(Artifact),
})

ImageTreeInfo = provider(fields = {
    "image": provider_field(str),
    "tree": provider_field(Artifact),
})

def toolchain_name(image: str) -> str:
    """The name of the toolchain target of an image of images.bzl, by its role and digest."""
    return "{}-{}".format(IMAGES[image]["role"], image.split("@sha256:")[1][:8])

def stored_blob(actions, path: str, digest: str, size: int, is_executable = False) -> Artifact:
    """The blob of the build service's store of digest and size, as an artifact at path."""
    out = actions.declare_output(path)
    actions.cas_artifact(out, "{}:{}".format(digest, size), CAS_USE_CASE, expires_after_timestamp = CAS_EXPIRES_AFTER,
                         is_executable = is_executable)
    return out

def _rocq_image_tree_impl(ctx: AnalysisContext) -> list[Provider]:
    entry = IMAGES[ctx.attrs.image]
    manifest = entry["manifest"]
    layout = {
        "index.json": ctx.actions.write_json("index.json", {
            "manifests": [{"digest": "sha256:" + manifest["digest"], "mediaType": manifest["media_type"],
                           "size": manifest["size"]}],
            "mediaType": "application/vnd.oci.image.index.v1+json",
            "schemaVersion": 2,
        }),
        "oci-layout": ctx.actions.write("oci-layout", '{"imageLayoutVersion":"1.0.0"}'),
    }
    for blob in [manifest, entry["config"]] + entry["layers"]:
        path = "blobs/sha256/" + blob["digest"]
        if path not in layout:
            layout[path] = stored_blob(ctx.actions, path, blob["digest"], blob["size"])
    image = ctx.actions.copied_dir("image", layout)
    program = stored_blob(ctx.actions, "image-tree/build-remote", IMAGE_TREE_PROGRAM["sha256"],
                          IMAGE_TREE_PROGRAM["size"], is_executable = True)
    tree = ctx.actions.declare_output("tree", dir = True, has_content_based_path = False)
    symlinks = ctx.actions.declare_output("symlinks.json", has_content_based_path = False)
    ctx.actions.run(
        cmd_args(program, "image-tree", "--layout", image, "--out", tree.as_output(), "--symlinks",
                 symlinks.as_output()),
        category = "rocq_image_tree",
        identifier = ctx.attrs.image,
        timeout_seconds = 3600,
    )
    return [
        DefaultInfo(default_outputs = [symlinks], other_outputs = [tree]),
        ImageTreeInfo(image = ctx.attrs.image, tree = tree),
    ]

rocq_image_tree = rule(
    impl = _rocq_image_tree_impl,
    attrs = {"image": attrs.enum(IMAGES.keys())},
)

def _rocq_toolchain_impl(ctx: AnalysisContext) -> list[Provider]:
    image = ctx.attrs.tree[ImageTreeInfo].image
    entry = IMAGES[image]
    paths = PATHS[entry["role"]]
    launcher = ctx.attrs.launcher[DefaultInfo].default_outputs[0]
    compile = ctx.attrs.compile[DefaultInfo].default_outputs[0] if ctx.attrs.compile else None
    if compile == None and ctx.attrs.interface != None:
        fail("{}: only a toolchain whose compile is a stand-in sets interface apart from its image".format(ctx.label))
    env = {"LD_LIBRARY_PATH": paths["libs"]}
    shim = {}
    if entry["role"] == "checker":
        env["OCAMLPATH"] = [paths["ocamlpath"]]
        env["OCAMLFIND_CONF"] = [paths["ocamlpath"] + "/findlib.conf"]
        runtime = VIEW_SHIM + "/rocq-runtime/"
        shim[runtime + "META"] = ctx.actions.write(
            "shim/rocq-runtime/META",
            'description = "the image\'s rocqworker, through its loader"\n',
        )
        shim[runtime + "rocqworker"] = ctx.actions.copy_file("shim/rocq-runtime/rocqworker", launcher)
        shim[runtime + "rocqworker.launch"] = ctx.actions.write("shim/rocq-runtime/rocqworker.launch", [
            "--loader",
            VIEW_TREE + "/" + paths["loader"],
            "--env",
            "OCAMLPATH=" + VIEW_TREE + "/" + paths["ocamlpath"],
            "--",
            VIEW_TREE + "/" + paths["programs"]["rocqworker"],
        ])
    return [
        DefaultInfo(),
        RocqToolchainInfo(
            compile = compile,
            coqlib = paths.get("coqlib", ""),
            declared_flags = DECLARED_FLAGS.get(str(ctx.label.raw_target()), []),
            env = env,
            image = image,
            interface = entry["interface"] if ctx.attrs.interface == None else ctx.attrs.interface,
            launcher = launcher,
            loader = paths["loader"],
            programs = paths["programs"],
            pydeps = paths["pydeps"],
            python = paths["python"],
            python_version = entry["python"],
            rocq = paths.get("rocq", ""),
            shim = shim,
            stack_bytes = STACK_BYTES,
            tree = ctx.attrs.tree[ImageTreeInfo].tree,
        ),
    ]

rocq_toolchain = rule(
    impl = _rocq_toolchain_impl,
    attrs = {
        "compile": attrs.option(attrs.dep(), default = None, doc = "A stand-in for the image's rocq, run without the loader."),
        "interface": attrs.option(attrs.bool(), default = None),
        "launcher": attrs.dep(default = "root//buck2/rules/rocq:launch"),
        "tree": attrs.dep(providers = [ImageTreeInfo]),
    },
)

def rocq_image(image: str, visibility = ["PUBLIC"]):
    """The tree of an image of images.bzl, on a `large` Rocq action, and its toolchain, named by toolchain_name."""
    name = toolchain_name(image)
    rocq_image_tree(
        name = name + "-tree",
        image = image,
        exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:large"],
        visibility = visibility,
    )
    rocq_toolchain(
        name = name,
        tree = ":" + name + "-tree",
        visibility = visibility,
    )
