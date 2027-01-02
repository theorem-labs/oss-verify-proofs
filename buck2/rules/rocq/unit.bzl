"""OSS Verify's unit macros, which each project's build file calls as buck2/gen/projects.py writes it, over the rules
of defs.bzl and check.bzl: `ossv_unit`, one unit's theories, image modules, code actions and part checks, and
`project_facts`, a project's facts files. Only these load buck2/memory_classes.bzl, a file of OSS Verify's that
linux-process-semantics' copy of the rules does not have.

`ossv_unit(name, image, theories, parts, proofs, requires, dune_project, siblings)` makes, for the unit at the folder
`name` of its project:

  <name>-statements, <name>-lib and <name>-<s>   the theories of its statement folder, of its proof library where that
                                                 holds a .v file, and of each proof folder <s> that holds a proof.yaml
                                                 (rocq_theory, with <target>-dep), compiled with the toolchain of image,
                                                 its checker
  <name>-image-<module>                          each image module (rocq_elf_snapshot), a source of the statement theory
  <name>-statements-code, <name>-code            the normal form of its Statements.v and of each other .v of its views
  <name>-<part>                                  the check of each part that it holds (rocq_unit_check)
  <name>                                         every part's check

theories is {folder from the project's folder: facts} in the shape of linux-process-semantics' DUNE_THEORIES ({name,
package, theories, flags, subdirs, exclude, generated}), with None for a folder that its dune file shuts out of the
theory above, and one key `<name>/proofs/*` whose facts stand for each proof folder, its theory named with the folder's
name for the `*`. proofs is more of the same, for the folders that a change brings, as the units of a project share it:
UNIT stands for the unit's name in a folder and for the last part of the statement theory's name in a theory's, as it
stands for the unit's name in parts. The build file names each such folder before it holds a file, so a new proof, a
unit's first one included, changes no build file. generated is {path in the theory: the image module's snapshot}
({archive, elf, args, segments}). A theory takes the .v files of its folder, and of its subfolders where subdirs holds
but those that dune skips (DUNE_SKIPPED), less those of every other key and the modules that exclude names; a name of
its theories that is a theory of the unit is a dep, one of requires ({logical name: the stem of a root target}) the
root's target of the stem and the image's toolchain, and any other comes from the image; it loads no proof library
where the unit has none.
The statement theory says what is proved, so it rests on nothing of a proof: ossv_unit fails where it names a theory of
the unit's proofs, whether its folder holds a file or not, or takes a file of the proofs folder, and the analysis of
<name>-statements fails where it requires, itself or through another theory, a theory of the tree but those of
STATEMENT_REQUIRES, such as common/'s.
parts is {part: {view, binaries, root, record, lemmas}}: view is {glob from the project's folder: its excludes},
unitpaths' view of the part's files there, each .v in its normal form; root is {path from the root: the stem of a root
target} of the view's files elsewhere; binaries the archives that the part reads; record a glob without a file of which
the unit has no such part; and lemmas the path of a list of top lemmas, which the part checks where the unit holds it.
The build part's view holds dune_project as its dune-project, and every view holds each harness.yaml of siblings ({path
from the project's folder: text}) but the unit's own as that text. Each compile's class and each check's are
memory_classes.memory_class's, and the build check takes memory_classes.proof_gib's G.
"""

load("@root//buck2:memory_classes.bzl", "DEFAULT_CLASS", "memory_class", "proof_gib")
load("@root//buck2/gen:checker.bzl", "RELEASE_CHECKER")
load("@toolchains//rocq:defs.bzl", "toolchain_name")
load("@toolchains//rocq:images.bzl", "IMAGES")
load(":check.bzl", "ProjectFactsInfo", "UnitCheckInfo", "rocq_unit_check")
load(":defs.bzl", "RocqTheoryInfo", "hex_files", "rocq_code", "rocq_elf_snapshot", "rocq_statement_code", "rocq_theory")

# What stands for a unit's name in what the units of a project share, as buck2/gen/projects.py writes it: no folder of a
# unit and no theory has such a name.
UNIT = "<h>"

# What a run leaves in a checkout and no commit holds, which no glob of a unit takes, so that an agent's actions read
# the files that CI's read.
LEFT_BY_RUNS = [
    "**/__pycache__/**",
    "**/*.pyc",
    "**/*.vo",
    "**/*.vok",
    "**/*.vos",
    "**/*.glob",
    "**/.*.aux",
    "**/.lia.cache",
    "**/.nia.cache",
]

# The folders that dune's (dirs :standard) leaves out of a theory's tree, those whose name starts with `_` or `.`, which
# no theory takes a file of, as dune compiles none: a unit whose files need one fails as it fails under dune.
DUNE_SKIPPED = ["/**/_*/**", "/**/.*/**"]

# The toolchain of the facts action and the golden checks, which run oft's Python alone: the release's checker, so that
# they run on the image that a release checks in.
FACTS_TOOLCHAIN = toolchain_name(RELEASE_CHECKER)

# The folders of the tree's theories that a unit's statement theory may require.
STATEMENT_REQUIRES = [
    "theories",
]

def _runner() -> str:
    runners = [image for image in IMAGES if IMAGES[image]["role"] == "runner"]
    if len(runners) != 1:
        fail("images.bzl holds {} runner images, not one".format(len(runners)))
    return "toolchains//rocq:" + toolchain_name(runners[0])

# The folder that holds tools/oft's checker files, and the facts action.
TOOLS_DIR = "root//:checker_oft"
FACTS = "root//buck2/gen:facts"

# The folder under which a run lays the projects that a release keeps as public main has them, and those projects'
# facts action.
HELD_ROOT = "public-held/"
HELD_FACTS = "root//public-held:facts"

def tree_path(package: str) -> str:
    """The folder of package as the published tree has it: a compile's flags, a view, the facts and memory_classes.bzl
    name a file by it."""
    return package.removeprefix(HELD_ROOT)

def _tools_folder_impl(ctx: AnalysisContext) -> list[Provider]:
    files = {}
    for f in ctx.attrs.srcs:
        if not f.short_path.startswith("tools/"):
            fail("{}: {} is no file of tools/".format(ctx.label, f.short_path))
        files[f.short_path.removeprefix("tools/")] = f
    return [DefaultInfo(default_output = ctx.actions.copied_dir(ctx.label.name, files))]

# The folder that holds the `oft` package, of files of tools/ in the root's package (TOOLS_DIR).
tools_folder = rule(impl = _tools_folder_impl, attrs = {"srcs": attrs.list(attrs.source())})

ProjectBuildInfo = provider(fields = {
    "build_file": provider_field(Artifact),
})

def _project_facts_impl(ctx: AnalysisContext) -> list[Provider]:
    prefix = tree_path(ctx.label.package) + "/" if ctx.label.package else ""
    srcs = {prefix + f.short_path: f for f in ctx.attrs.srcs}
    out = [
        DefaultInfo(default_outputs = srcs.values()),
        ProjectFactsInfo(srcs = srcs, stand_ins = [prefix + p for p in ctx.attrs.stand_ins], units = ctx.attrs.units),
    ]
    if ctx.attrs.build_file:
        out.append(ProjectBuildInfo(build_file = ctx.attrs.build_file))
    return out

# A project's facts files (srcs), the paths whose existence alone the facts read (stand_ins), from the package's
# folder, its units ("<p>/<h>") and its build file; the root's two, of the files that the facts read and that no
# project's build file takes and of the shared proof library's .v files, have neither.
project_facts = rule(
    impl = _project_facts_impl,
    attrs = {
        "build_file": attrs.option(attrs.source(), default = None),
        "srcs": attrs.list(attrs.source(), default = []),
        "stand_ins": attrs.list(attrs.string(), default = []),
        "units": attrs.list(attrs.string(), default = []),
    },
)

def _written_impl(ctx: AnalysisContext) -> list[Provider]:
    return [DefaultInfo(default_output = ctx.actions.write(ctx.attrs.out, ctx.attrs.content))]

_written = rule(impl = _written_impl, attrs = {"content": attrs.string(), "out": attrs.string()})

UnitOutputsInfo = provider(fields = {"vos": provider_field(list[str])})

def _unit_impl(ctx: AnalysisContext) -> list[Provider]:
    vos = [dep[RocqTheoryInfo].root + "/" + rel + ".vo" for dep in ctx.attrs.theories for rel in dep[RocqTheoryInfo].vos]
    return [
        DefaultInfo(default_outputs = [dep[UnitCheckInfo].log for dep in ctx.attrs.checks]),
        UnitOutputsInfo(vos = sorted(vos)),
    ]

_unit = rule(impl = _unit_impl, attrs = {
    "checks": attrs.list(attrs.dep(providers = [UnitCheckInfo])),
    "theories": attrs.list(attrs.dep(providers = [RocqTheoryInfo])),
})

def _unit_proofs(proofs: dict, name: str, own: str) -> dict:
    """proofs, the theories that the units of a project share, as those of the unit name, whose statement theory is
    own."""
    last = own.split(".")[-1]
    return {
        folder.replace(UNIT, name): None if facts == None else facts | {
            "name": facts["name"].replace(UNIT, last),
            "theories": [t.replace(UNIT, last) for t in facts["theories"]],
        }
        for folder, facts in proofs.items()
    }

def _unit_parts(parts: dict, name: str) -> dict:
    """parts, which the units of a project share, as those of the unit name."""
    return {
        part: spec | {key: spec[key].replace(UNIT, name) for key in ["lemmas", "record"] if key in spec} | {
            "view": {g.replace(UNIT, name): [x.replace(UNIT, name) for x in xs] for g, xs in spec["view"].items()},
        }
        for part, spec in parts.items()
    }

def _folders(name: str, theories: dict, held: list) -> tuple:
    """({folder: facts or None} with each proof folder of the pattern whose proof.yaml held names, {folder: its
    theory's target})."""
    folders, targets = {}, {}
    for folder, facts in theories.items():
        if folder == name + "/proofs/*":
            base = folder.removesuffix("/*")
            for marker in [f for f in held if f.startswith(base + "/") and f.endswith("/proof.yaml")]:
                s = marker.removeprefix(base + "/").removesuffix("/proof.yaml")
                folders[base + "/" + s] = dict(facts, name = facts["name"].removesuffix("*") + s)
                targets[base + "/" + s] = name + "-" + s
        elif facts == None:
            folders[folder] = None
        elif folder == name:
            folders[folder] = facts
            targets[folder] = name + "-statements"
        elif folder == name + "/proofs/lib":
            folders[folder] = facts
            targets[folder] = name + "-lib"
        else:
            fail("{}: the theory folder {} is no statement folder, proof library or proof folder of the unit".format(name, folder))
    return folders, targets

def _refuse_statements(name: str, logical: str, why: str):
    fail("{}/{}: the statement theory {} {}: it may require the image's theories, and of the tree's those of {} alone".format(
        native.package_name(),
        name,
        logical,
        why,
        " and ".join([root + "/" for root in STATEMENT_REQUIRES]),
    ))

def _refuse_named_proofs(name: str, theories: dict):
    """Refuses a statement theory that names a theory of the unit's proofs. The names decide it and no file does, so that
    a wrong build file fails now and not at the unit's first proof. Buck2 itself would refuse such a dep only where the
    proofs require the statements, as a cycle, before any analysis and in words that name no theory."""
    own = theories[name]
    for folder, facts in theories.items():
        if folder == name or facts == None:
            continue
        for t in own["theories"]:
            if t == facts["name"] or (folder.endswith("/*") and t.startswith(facts["name"].removesuffix("*"))):
                _refuse_statements(name, own["name"], "names {}, a theory of {}/{}".format(t, native.package_name(), folder))

def _theory_srcs(name: str, folder: str, facts: dict, folders: dict, checker: str, visibility: list) -> dict:
    """{path in the theory: file or target} of the theory of folder, with its image modules' snapshots made."""
    inner = [o + "/**" for o in folders if o.startswith(folder + "/")]
    srcs = {}
    for f in native.glob([folder + ("/**/*.v" if facts["subdirs"] else "/*.v")], exclude = inner + LEFT_BY_RUNS + [folder + d for d in DUNE_SKIPPED]):
        rel = f.removeprefix(folder + "/")
        if rel.removesuffix(".v").replace("/", ".") not in facts["exclude"]:
            srcs[rel] = f
    if folder == name:
        for rel in srcs:
            if rel.startswith("proofs/"):
                _refuse_statements(name, facts["name"], "takes {}/{}/{}, a file of the unit's proofs folder".format(native.package_name(), name, rel))
        if "Statements.v" in srcs:
            srcs["Statements.v"] = ":" + name + "-statements-code"
    for path, image in facts["generated"].items():
        module = path.split("/")[-1].removesuffix(".v")
        where = path.removesuffix(module + ".v")
        target = name + "-image-" + module
        rocq_elf_snapshot(
            name = target,
            archive = image["archive"],
            elf = image["elf"],
            module = module,
            args = image["args"],
            segments = image["segments"],
            toolchain = checker,
            visibility = visibility,
        )
        for f in [module + ".v"] + hex_files(module, image["segments"]):
            if where + f in srcs:
                fail("{}: {} is a file of the tree and an image module's".format(name, where + f))
            srcs[where + f] = ":{}[{}]".format(target, f)
    return srcs

def ossv_unit(name, image, theories, parts, proofs = {}, requires = {}, dune_project = "", siblings = {}, visibility = ["PUBLIC"]):
    """The targets of the unit at the folder `name` of this project, as the docstring of this file says."""
    package = tree_path(native.package_name())
    facts_target = FACTS if package == native.package_name() else HELD_FACTS
    unit_dir = package + "/" + name
    unit = unit_dir.removeprefix("projects/")
    tc = toolchain_name(image)
    checker = "toolchains//rocq:" + tc
    pydeps = "root//:pydeps-" + tc
    required = {logical: "root//:{}-{}".format(stem, tc) for logical, stem in requires.items()}

    statements = name + "/Statements.v"
    theories = theories | _unit_proofs(proofs, name, theories[name]["name"])
    _refuse_named_proofs(name, theories)
    parts = _unit_parts(parts, name)

    # The files whose presence alone decides whether the unit has a target or a flag.
    held = native.glob([statements, name + "/proofs/*/proof.yaml"] + [spec[key] for spec in parts.values() for key in ["lemmas", "record"] if key in spec])
    parts = {
        part: spec
        for part, spec in parts.items()
        if "record" not in spec or any([f.startswith(spec["record"].split("*")[0]) for f in held])
    }
    folders, targets = _folders(name, theories, held)
    theory_srcs = {folder: _theory_srcs(name, folder, folders[folder], folders, checker, visibility) for folder in sorted(targets)}

    # A proof's dune file names the library only once the library is there: until then nothing gives that name.
    lib, absent = name + "/proofs/lib", None
    if lib in targets and not theory_srcs[lib]:
        targets.pop(lib)
        absent = folders[lib]["name"]
    logical = {folders[f]["name"]: ":" + t for f, t in targets.items()}
    for folder in sorted(targets):
        facts, srcs = folders[folder], theory_srcs[folder]
        loadpath = [t for t in facts["theories"] if t != absent]
        root = package + "/" + folder
        memory = {}
        for rel in srcs:
            if rel.endswith(".v"):
                cls = memory_class(unit_dir, root + "/" + rel)
                if cls != DEFAULT_CLASS:
                    memory[root + "/" + rel] = cls
        deps = []
        for t in loadpath:
            if t in logical and logical[t] != ":" + targets[folder]:
                deps.append(logical[t])
            elif t in required:
                deps.append(required[t])
        rocq_theory(
            name = targets[folder],
            logical = facts["name"],
            srcs = srcs,
            loadpath = loadpath,
            toolchain = checker,
            flags = facts["flags"],
            deps = deps,
            memory = memory,
            root = root,
            requires_only = STATEMENT_REQUIRES if folder == name else None,
            visibility = visibility,
        )

    views, code = {}, {}
    for part, spec in parts.items():
        files = {}
        for pattern, exclude in spec["view"].items():
            for f in native.glob([pattern], exclude = exclude + LEFT_BY_RUNS):
                files[f] = True
        views[part] = sorted(files)
        for f in views[part]:
            if f.endswith(".v") and f != statements:
                code[f] = f
    if statements in held:
        rocq_statement_code(name = name + "-statements-code", src = statements, tools = [], tools_dir = TOOLS_DIR, pydeps = pydeps, toolchain = checker, visibility = visibility)
    if code:
        rocq_code(name = name + "-code", srcs = code, tools = [], tools_dir = TOOLS_DIR, pydeps = pydeps, toolchain = checker, visibility = visibility)
    written = {}
    for path, text in siblings.items():
        if path != name + "/harness.yaml":
            target = name + "-sibling-" + path.split("/")[0]
            _written(name = target, out = "harness.yaml", content = text, visibility = visibility)
            written[path] = ":" + target
    if "build" in parts:
        _written(name = name + "-dune-project", out = "dune-project", content = dune_project, visibility = visibility)

    theory_targets = [":" + targets[f] for f in sorted(targets)] + [required[t] for t in sorted(required)]
    cls, gib = memory_class(unit_dir), proof_gib(unit_dir)
    for part, spec in parts.items():
        build = part == "build"
        view = {}
        for f in views[part]:
            if f == statements:
                view[package + "/" + f] = ":" + name + "-statements-code"
            elif f.endswith(".v"):
                view[package + "/" + f] = ":{}-code[{}]".format(name, f)
            else:
                view[package + "/" + f] = written.get(f, f)
        for path, stem in spec.get("root", {}).items():
            view[path] = "root//:{}-{}".format(stem, tc)
        if build:
            view["dune-project"] = ":" + name + "-dune-project"
        rocq_unit_check(
            name = name + "-" + part,
            unit = unit,
            part = part,
            view_srcs = view,
            facts = facts_target,
            tools = [],
            tools_dir = TOOLS_DIR,
            image = checker if build else _runner(),
            pydeps = pydeps if build else None,
            theories = theory_targets if build else [],
            binaries = spec["binaries"],
            lemmas = spec.get("lemmas") in held,
            memory = cls,
            proof_gib = gib if build else None,
            visibility = visibility,
        )
    _unit(name = name, checks = [":{}-{}".format(name, part) for part in parts],
          theories = [":" + targets[f] for f in sorted(targets)], visibility = visibility)
