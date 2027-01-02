# The targets of the tree's root: the theory of theories/ in release.yaml's checker image and that of its files of every
# model in each checker image, the theory of the shared proof library common/ under the checker and model of each unit
# whose proofs use it, oft's files and the generator's code, the files that the facts read and that no project's build
# file takes, the paths of common/ whose existence alone the facts read, and this package's dune files. Each project's
# own targets are in its build file, projects/<project>/BUCK, which buck2/gen/projects.py writes from the facts.

load("@toolchains//rocq:defs.bzl", "toolchain_name")
load("@toolchains//rocq:images.bzl", "IMAGES")
load("//buck2:checker_files.bzl", "NOT_CHECKER_GLOBS")
load("//buck2/gen:checker.bzl", "RELEASE_CHECKER")
load("//buck2/gen:common_units.bzl", "COMMON_UNITS")
load("//buck2/gen:golden.bzl", "DUNE_FILE_GLOBS", "generator_code", "theory_outputs", "tree_files")
load("//buck2/rules/rocq:defs.bzl", "rocq_code", "rocq_elf_snapshot", "rocq_pydeps", "rocq_theory")
load("//buck2/rules/rocq:unit.bzl", "DUNE_SKIPPED", "FACTS_TOOLCHAIN", "LEFT_BY_RUNS", "TOOLS_DIR", "project_facts", "tools_folder")



# The toolchain of each checker image: the runner holds no rocq.
CHECKERS = [toolchain_name(image) for image in sorted(IMAGES) if IMAGES[image]["role"] == "checker"]

# theories/dune's stanza, which theories/ compiles with.
CORE = "OSSVerify.Core"
CORE_THEORIES = ["Stdlib", "stdpp", "Flocq", "ReadFile", "LinuxProcessSemantics"]

# The files of theories/ that compile at every model (tools/oft/unitmodel.py, CORE_AT_EVERY_MODEL): a unit at another
# model than release.yaml's builds, keys and views these alone.
EVERY_MODEL = ["Shapes.v", "Images.v", "Driver.v", "ClassifierShapes.v"]

THEORIES = [f.removeprefix("theories/") for f in glob(["theories/*.v"])]

# Each theory of theories/ that the root compiles, as (its checker's toolchain, the infix of its targets' names, its
# files): that of all of theories/ in release.yaml's checker alone, since every unit not at another model is at that
# checker and all of theories/ compiles in no other (tools/oft/unitmodel.py, at_another_model); and that of the files
# of every model in each checker.
CORE_TARGETS = [(toolchain_name(RELEASE_CHECKER), "", THEORIES)] + [
    (tc, "-every-model", EVERY_MODEL)
    for tc in CHECKERS
]

# tools/oft's checker files, as the folder that holds the `oft` package, which the unit's actions run, and three
# templates that NOT_CHECKER_GLOBS leaves out and those actions render: oft check and its driver hold a unit's dune
# files to proof-dune.tmpl and harness-dune.tmpl, and a scripted statement's fingerprint hashes ScriptedShapes.v.tmpl.
# A template that no such action renders stays out, since an edit of any file here runs each of them again.
tools_folder(
    name = "checker_oft",
    srcs = glob(["tools/oft/**"], exclude = NOT_CHECKER_GLOBS + LEFT_BY_RUNS) + [
        "tools/oft/templates/ScriptedShapes.v.tmpl",
        "tools/oft/templates/harness-dune.tmpl",
        "tools/oft/templates/proof-dune.tmpl",
    ],
    visibility = ["PUBLIC"],
)

# The projects' generator's code, as buck2/gen/generators.bzl names it (golden.bzl's generator_code): this package's
# files of it and its other packages', at their paths from the root, which each golden check and
# //buck2/gen:generators_audit run.
tree_files(
    name = "generator_code",
    srcs = generator_code("buck2/gen/projects.py"),
    packages = [
        "//buck2/gen:generator_code",
    ],
    visibility = ["PUBLIC"],
)


# The files that the facts read and that no project's build file takes, those of each project without a build file among
# them. The facts action and each golden check take them.
project_facts(
    name = "facts_root",
    srcs = glob([
        "release.yaml",
        "theories/**",
        # A public tree needs these two as well: the facts count every project against release.yaml's counts.
        "projects/*/project.yaml",
        "projects/*/unpatched.yaml",
        "projects/*/patches/**",
        "projects/*/*/harness.yaml",
        "projects/*/*/Distribution.v",
        "projects/*/*/source/**",
        "projects/*/*/symbols/**",
        "projects/*/*/shape/*.v",
        "projects/*/*/proofs/*/proof.yaml",
        "projects/*/*/proofs/provenance/PROVENANCE.yaml",
        "projects/*/*/proofs/provenance/recipe/**",
        "projects/*/*/proofs/provenance/port/**",
        "projects/*/*/proofs/provenance/evidence/instances/**",
        "projects/*/*/proofs/lib/top-lemmas.txt",
        "projects/*/*/proofs/lib/dependencies.yaml",
        "projects/*/*/counterexamples/*/expect.yaml",
        "projects/*/*/counterexamples/*/input.bin",
        "projects/*/*/counterexamples/*/control.bin",
        "projects/*/*/findings/**",
    ]),
    visibility = ["PUBLIC"],
)

# The shared proof library's .v files, whose existence alone the facts read (buck2/gen/facts_inputs.py,
# ROOT_STAND_IN_GLOBS): the facts action takes them, and of the golden checks only those of the projects that hold the
# marker of a unit whose proofs use the library (buck2/gen/golden.bzl), as no other project's build file reads them, so
# that a .v file added to or removed from common/ runs no other project's golden check.
project_facts(
    name = "facts_common",
    stand_ins = glob(["common/**/*.v"]),
    visibility = ["PUBLIC"],
)

# The files of this package that dune.py's scan reads: theories/, tests/, the root's dune-project and each project
# folder that holds no build file, which //buck2/gen:dune_check takes beside each project's own dune_files.
filegroup(
    name = "dune_files",
    srcs = glob(DUNE_FILE_GLOBS),
    visibility = ["PUBLIC"],
)

[
    rocq_pydeps(
        name = "pydeps-" + tc,
        requirements = "tools/oft/requirements.txt",
        toolchain = "toolchains//rocq:" + tc,
    )
    for tc in CHECKERS
]

[
    export_file(
        name = "allowed-axioms-" + tc,
        src = "toolchain/allowed-axioms.txt",
        mode = "reference",
        visibility = ["PUBLIC"],
    )
    for tc in CHECKERS
]

[
    rocq_theory(
        name = "theories" + kind + "-" + tc,
        logical = CORE,
        srcs = {f: "theories/" + f for f in files},
        loadpath = CORE_THEORIES,
        toolchain = "toolchains//rocq:" + tc,
        root = "theories",
    )
    for tc, kind, files in CORE_TARGETS
]

[
    rocq_code(
        name = "theories" + kind + "-code-" + tc,
        srcs = {f: "theories/" + f for f in files},
        tools = [],
        tools_dir = TOOLS_DIR,
        pydeps = ":pydeps-" + tc,
        toolchain = "toolchains//rocq:" + tc,
    )
    for tc, kind, files in CORE_TARGETS
]

# The theories folder of a build part's view: the normal form of each .v and the stanza.
[
    filegroup(
        name = "theories" + kind + "-view-" + tc,
        srcs = {"dune": "theories/dune"} | {f: ":theories{}-code-{}[{}]".format(kind, tc, f) for f in files},
        copy = True,
        visibility = ["PUBLIC"],
    )
    for tc, kind, files in CORE_TARGETS
]

# common/dune's stanza (tools/oft/generate.py, common_dune), which common/ compiles with.
COMMON = "OSSVerify.Common"
COMMON_THEORIES = ["Stdlib", "stdpp", "ReadFile", "Flocq", "LinuxProcessSemantics", "OSSVerify.Core", "Ltac2"]

# Each theory of common/ that the root compiles, as (its checker's toolchain, the infix of its targets' names): one for
# each checker and model of a unit whose proofs use it (buck2/gen/common_units.bzl), on that infix's theory of
# theories/, so that common/ compiles under no image where no such unit's view would compile it.
COMMON_TARGETS = sorted({(toolchain_name(image), kind): True for image, kind in COMMON_UNITS.values()})
COMMON_TOOLCHAINS = sorted({tc: True for tc, _kind in COMMON_TARGETS})

# Every file of common/ but those that a run leaves, as a unit's key and its view hold it. The theory takes each of them
# but those of the folders that dune's (dirs :standard) leaves out, of which it compiles no module and no compile reads
# a file.
COMMON_FILES = [f.removeprefix("common/") for f in glob(["common/**"], exclude = LEFT_BY_RUNS)]
COMMON_SOURCES = [
    f.removeprefix("common/")
    for f in glob(["common/**"], exclude = LEFT_BY_RUNS + ["common" + d for d in DUNE_SKIPPED])
]

[
    rocq_theory(
        name = "common" + kind + "-" + tc,
        logical = COMMON,
        srcs = {f: "common/" + f for f in COMMON_SOURCES},
        loadpath = COMMON_THEORIES,
        deps = [":theories" + kind + "-" + tc],
        toolchain = "toolchains//rocq:" + tc,
        root = "common",
    )
    for tc, kind in COMMON_TARGETS
]

[
    rocq_code(
        name = "common-code-" + tc,
        srcs = {f: "common/" + f for f in COMMON_FILES if f.endswith(".v")},
        tools = [],
        tools_dir = TOOLS_DIR,
        pydeps = ":pydeps-" + tc,
        toolchain = "toolchains//rocq:" + tc,
    )
    for tc in COMMON_TOOLCHAINS
]

# The common/ folder of a build part's view: all of it, each .v in its normal form.
[
    filegroup(
        name = "common-view-" + tc,
        srcs = {f: ":common-code-{}[{}]".format(tc, f) if f.endswith(".v") else "common/" + f for f in COMMON_FILES},
        copy = True,
        visibility = ["PUBLIC"],
    )
    for tc in COMMON_TOOLCHAINS
]


# Begin: written by buck2/python/gen.py
filegroup(
    name = "py_root",
    srcs = glob(
        ["**", "**/.*", "**/.*/**"],
        exclude = [
            "**/*.pyc",
            "**/.git/**",
            "**/.pytest_cache/**",
            "**/.ruff_cache/**",
            "**/.venv/**",
            "**/__pycache__/**",
            "**/_build/**",
            ".watchman*",
            "buck-out",
            "buck-out/**",
            "findings/*/bin/**",
            "projects/*/bin/**",
            "projects/*/unpatched-bin/**",
            "public-held/**",
        ],
    ),
    visibility = ["PUBLIC"],
)
# End: written by buck2/python/gen.py

