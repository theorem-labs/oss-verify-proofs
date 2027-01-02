"""Declarations of test files that the files' own module-level literals do not hold, by path from the root, in rows of
two kinds. A row of the first kind holds all of the declarations of a test file with none of its own: a kept record's
neighbour or a file of a unit's key, which no edit may change, or a test file of stage 1. A row of the second kind
holds, for a shipped test file with literals of its own, the entries that name a path that the release cut removes or a
project's path, which no shipped file may name in its literals, each inside a marked block; buck2/python/gen.py joins
them to the file's own literals. gen.py reads DECLARATIONS from this file's syntax tree, so it stays one dict literal.

Each row holds `reason`, why the file takes its declarations here, and any of the fields of a test file's literals by
their lower-case names (`data`, `folders`, `patterns`, `scans`, `lists`, `exists`, `paths`, `outside`, `fixed_commits`,
`image_cases`, `skip_reasons`, `cut_skip_reasons`, `no_action_skip_reasons`, `named`, `facts`, `container_cases`,
`inner`); a row of the second kind holds only gen.py's JOINABLE fields, of `image_cases` only more inputs of an entry
that the file declares, and of `scans` a root of the file's own only with more that the scan leaves out. A row may hold
instead, beside the file's own literals, `group`, `cwd`, `pythonpath` and `options`, which take the place of its
folder's row of gen.py's FOLDERS where a folder's files run in two jobs. `script` runs the file as its own script with
those arguments, as one pytest case, and takes no `part`, `cases`, `image` or `script_case`; SCRIPT_SHA256 holds
the file's SHA-256, since no list of cases shows that such a file still tests something. `script_case`, (script,
argument...), gives the file's action one more case, which runs that script, a path as a declaration's, as `script`
runs a file; it sits in a marked block where the row names what a build file holds only in one.

The row of an internal test file sits inside a marked block whole, so that the release cut takes it out."""

DECLARATIONS = {
    "buck2/gen/tests/test_dune.py": {
        "reason": "a checker file of stage 1 in buck2/gen/tests, which no edit of this stage may change",
        "data": (
            "../dune.py",
        ),
        "named": (
            ".",
            "/dune-project",
            "/tests/dune",
            "/tests/toy/exit0/dune",
            "/tests/toy/exit0/images/dune",
            "/theories",
            "/theories/dune",
        ),
    },
    "buck2/gen/tests/test_audit.py": {
        "reason": "a checker file of stage 1 in buck2/gen/tests, which no edit of this stage may change",
        "data": (
            "../audit.py",
        ),
    },
    "buck2/gen/tests/test_facts_inputs.py": {
        "reason": "a test file of stage 1 in buck2/gen/tests, which holds no declarations of its own",
        "data": (
            "../facts_inputs.py",
            "/tools/oft/phrasebook.yaml",
        ),
        "folders": (
            "/tools/oft/schemas",
            "/tools/oft/templates",
            "/tools/oft/tests/fixtures/program",
            "/tools/oft/tests/fixtures/tree",
        ),
        "named": (
            ".",
            "/dev",
            "/projects",
            "/release.yaml",
            "/tools",
        ),
    },
    "buck2/gen/tests/test_flags.py": {
        "reason": "a checker file of stage 1 in buck2/gen/tests, which no edit of this stage may change",
        "data": (
            "/BUCK",
            "../golden.bzl",
            "/buck2/rules/rocq/defs.bzl",
            "/buck2/rules/rocq/unit.bzl",
            "/buck2/rules/rocq/unit_check.py",
            "/buck2/toolchains/rocq/flags.bzl",
            "/tools/oft/phrasebook.yaml",
            "/buck2/rules/rocq/unit.bzl",
        ),
        "folders": (
            "/tools/oft/tests/fixtures/tree",
        ),
        "scans": {
            "/tools/oft": {"except": {"/tools/oft/tests": "tests, which each copy leaves out"}},
        },
        "named": (
            "/buck2",
            "/oft",
            "/projects",
            "/tests",
            "/tools",
        ),
    },
    "buck2/gen/tests/test_generators.py": {
        "reason": "a checker file of stage 1 in buck2/gen/tests, of which this stage changes what a release's cut needs alone",
        "data": (
            "/.buckconfig",
            "/BUCK",
            "/buck2/checker_files.bzl",
            "../BUCK",
            "../audit.py",
            "../dune.py",
            "../facts_inputs.py",
            "../generators.bzl",
            "../golden.bzl",
            "../projects.py",
            "/tools/oft/phrasebook.yaml",
            "../rendered.py",
        ),
        "folders": (
            "/tools/oft/schemas",
            "/tools/oft/templates",
            "/tools/oft/tests/fixtures/findings",
            "/tools/oft/tests/fixtures/program",
            "/tools/oft/tests/fixtures/tree",
        ),
        "patterns": (
            "/tools/oft/*",
        ),
        "exists": (
            "/buck2/python/gen.py",
        ),
        "no_action_skip_reasons": (
            "the facts loader starts no pool on one CPU",
        ),
        "cut_skip_reasons": (
            "no module checker_files: a release's tree, whose cut removes the CI commands",
        ),
        "named": (
            "/buck2",
            "../checker.bzl",
            "../common_units.bzl",
            "../projects.bzl",
            "../release_files.bzl",
            "/oft",
            "/tools",
            "/tools/oft/elf.py",
            "/tools/oft/generate.py",
            "/buck2/python/BUCK",
            "/buck2/python/gen.py",
            "/tests/zlib/BUCK",
            "/tests/zlib_controls/BUCK",
            "/tools/oft/tests/BUCK",
        ),
    },
    "buck2/gen/tests/test_projects.py": {
        "reason": "a checker file of stage 1 in buck2/gen/tests, of which this stage changes what a release's cut needs alone",
        "data": (
            "/.buckconfig",
            "/BUCK",
            "../BUCK",
            "../checker.bzl",
            "../dune.py",
            "../facts_inputs.py",
            "../generators.bzl",
            "../golden.bzl",
            "../projects.py",
            "/buck2/checker_files.bzl",
            "/buck2/rules/rocq/unit.bzl",
            "/buck2/toolchains/rocq/defs.bzl",
            "/buck2/toolchains/rocq/images.bzl",
            "/release.yaml",
            "/theories/ClassifierShapes.v",
            "/theories/Images.v",
            "/theories/Shapes.v",
            "/theories/dune",
            "/tools/oft/phrasebook.yaml",
            "/.gitignore",
        ),
        "folders": (
            "/tools/oft/tests/fixtures/findings",
            "/tools/oft/tests/fixtures/program",
            "/tools/oft/tests/fixtures/tree",
        ),
        "scans": {
            "/tools/oft": {"except": {"/tools/oft/tests": "tests, which each copy leaves out"}},
        },
        "exists": (
            "../common_units.bzl",
        ),
        "cut_skip_reasons": (
            "no module checker_files: a release's tree, whose cut removes the CI commands",
        ),
        "named": (
            ".",
            "..",
            "/buck2",
            "/buck2/gen/tests/test_projects.py",
            "/common",
            "/common/dune",
            "/oft",
            "/projects",
            "/tests",
            "/theories",
            "/toolchain",
            "/tools",
            "records",
            "/buck2/python",
        ),
    },
    "buck2/rules/rocq/tests/test_launch.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "/BUCK",
            "/buck2/gen/dune.py",
            "../defs.bzl",
            "../launch/launch.c",
            "make_rule_records.py",
            "/buck2/toolchains/rocq/flags.bzl",
        ),
        "named": (
            "/buck2",
        ),
    },
    "buck2/rules/rocq/tests/test_launch_command.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "/buck2/platforms/defs.bzl",
            "../BUCK",
            "../defs.bzl",
            "../launch/command.bzl",
            "/buck2/toolchains/rocq/defs.bzl",
            "/buck2/toolchains/rocq/flags.bzl",
            "/buck2/toolchains/rocq/images.bzl",
            "/buck2/toolchains/rocq/wheels.bzl",
        ),
        "named": (
            ".",
            "/BUCK",
            "/buck2/rules/rocq",
        ),
    },
    "buck2/rules/rocq/tests/test_pydeps.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "../pydeps.py",
            "/buck2/toolchains/rocq/wheels.bzl",
            "/tools/oft/requirements.txt",
        ),
        "named": (
            "/buck2",
            "/oft",
            "/tools",
        ),
    },
    "buck2/rules/rocq/tests/test_rocq_dep.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "../rocq_dep.py",
        ),
        "image_cases": {
            "checker": {
                "cases": (
                    "RealRocqDep::test_a_library_of_a_theory_above_this_one_is_found_as_rocq_dep_alone_finds_it",
                    "RealRocqDep::test_alone_it_misses_the_image",
                    "RealRocqDep::test_parts_of_one_file_give_what_one_run_over_all_gives",
                    "RealRocqDep::test_several_files_that_match_give_what_rocq_dep_alone_gives",
                    "RealRocqDep::test_through_rocq_dep_py_it_names_the_image",
                ),
                "inputs": {
                    "data": (
                    ),
                },
            },
        },
        "named": (
            ".",
            "..",
            "/theories",
            "/tools",
        ),
    },
    "buck2/rules/rocq/tests/test_rule_inputs.py": {
        "reason": "a test file of stage 1 in buck2/rules/rocq/tests, which holds no declarations of its own",
        "data": (
            "/buck2/gen/checker.bzl",
            "/buck2/memory_classes.bzl",
            "/buck2/platforms/defs.bzl",
            "/buck2/rules/check.bzl",
            "/buck2/rules/run_inputs.bzl",
            "../check.bzl",
            "../defs.bzl",
            "../launch/command.bzl",
            "../unit.bzl",
            "/buck2/toolchains/rocq/defs.bzl",
            "/buck2/toolchains/rocq/flags.bzl",
            "/buck2/toolchains/rocq/images.bzl",
            "/buck2/toolchains/rocq/wheels.bzl",
        ),
        "named": (
            ".",
            "/buck2",
            "/buck2/gen",
            "/buck2/rules/rocq",
            "/buck2/rules/rocq/retained_facts.py",
            "/buck2/rules/rocq/tests",
            "/dev",
            "/dune-project",
            "/theories",
            "/theories/Shapes.v",
            "/tools/oft/check.py",
        ),
    },
    "buck2/rules/rocq/tests/test_rule_theory_srcs.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "/buck2/gen/checker.bzl",
            "/buck2/memory_classes.bzl",
            "/buck2/platforms/defs.bzl",
            "../check.bzl",
            "../defs.bzl",
            "../launch/command.bzl",
            "../unit.bzl",
            "/buck2/toolchains/rocq/defs.bzl",
            "/buck2/toolchains/rocq/flags.bzl",
            "/buck2/toolchains/rocq/images.bzl",
            "/buck2/toolchains/rocq/wheels.bzl",
        ),
        "named": (
            ".",
        ),
    },
    "buck2/rules/rocq/tests/test_rule_unit.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "/buck2/gen/checker.bzl",
            "/buck2/memory_classes.bzl",
            "/buck2/platforms/defs.bzl",
            "/buck2/rules/rocq/check.bzl",
            "/buck2/rules/rocq/defs.bzl",
            "/buck2/rules/rocq/launch/command.bzl",
            "/buck2/rules/rocq/unit.bzl",
            "/buck2/toolchains/rocq/defs.bzl",
            "/buck2/toolchains/rocq/flags.bzl",
            "/buck2/toolchains/rocq/images.bzl",
            "/buck2/toolchains/rocq/wheels.bzl",
        ),
        "named": (
            "/dune-project",
            "/theories",
        ),
    },
    "buck2/rules/rocq/tests/test_sandbox_mounts.py": {
        "reason": "a test file of stage 1 in buck2/rules/rocq/tests, which holds no declarations of its own",
        "data": (
            "/BUCK",
        ),
        "patterns": (
            "/projects/*/BUCK",
        ),
        # the files that rule_graph.py's RULE_GLOBS and BUILD_GLOBS name, but the projects' build files
        "scans": {
            "/buck2": {"kinds": ("*.bzl", "BUCK")},
            "/tests": {"kinds": ("*.bzl", "BUCK")},
        },
        "named": (
            ".",
            "/dev",
        ),
    },
    "buck2/rules/rocq/tests/test_shared_epoch.py": {
        "reason": "a test file of stage 1 in buck2/rules/rocq/tests, which holds no declarations of its own",
        "data": (
            "/BUCK",
        ),
        "folders": (
            "/buck2/platforms",
        ),
        "patterns": (
            "/projects/*/BUCK",
        ),
        "scans": {
            "/buck2": {"kinds": ("*.bzl", "BUCK")},
            "/tests": {"kinds": ("*.bzl", "BUCK")},
        },
        "named": (
            "/buck2",
            "/dev",
            "/projects",
        ),
    },
    "buck2/rules/rocq/tests/test_statement_code.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "../statement_code.py",
            "standin.c",
            "/tools/oft/__init__.py",
            "/tools/oft/facts.py",
            "/tools/oft/keys.py",
            "/tools/oft/phrasebook.yaml",
        ),
        "named": (
            "/projects",
            "/tools",
        ),
    },
    "buck2/rules/rocq/tests/test_statement_requires.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "/buck2/gen/checker.bzl",
            "/buck2/memory_classes.bzl",
            "/buck2/platforms/defs.bzl",
            "/buck2/rules/rocq/check.bzl",
            "/buck2/rules/rocq/defs.bzl",
            "/buck2/rules/rocq/launch/command.bzl",
            "/buck2/rules/rocq/unit.bzl",
            "/buck2/toolchains/rocq/defs.bzl",
            "/buck2/toolchains/rocq/flags.bzl",
            "/buck2/toolchains/rocq/images.bzl",
            "/buck2/toolchains/rocq/wheels.bzl",
        ),
        "cut_skip_reasons": (
            "a release's statement theory may require no model",
        ),
        "named": (
            ".",
            "/common",
            "/theories",
        ),
    },
    "buck2/rules/rocq/tests/test_trace.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "../unit_check.py",
            "/tools/oft/__init__.py",
            "/tools/oft/check.py",
            "/tools/oft/phrasebook.yaml",
        ),
        "named": (
            "/tools",
        ),
    },
    "buck2/rules/rocq/tests/test_unit_check.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "/BUCK",
            "/buck2/checker_files.bzl",
            "/buck2/gen/checker.bzl",
            "/buck2/memory_classes.bzl",
            "/buck2/platforms/defs.bzl",
            "../check.bzl",
            "../defs.bzl",
            "../launch/command.bzl",
            "../unit.bzl",
            "/buck2/toolchains/rocq/defs.bzl",
            "/buck2/toolchains/rocq/flags.bzl",
            "/buck2/toolchains/rocq/images.bzl",
            "/buck2/toolchains/rocq/wheels.bzl",
            "../unit_check.py",
            "../unit_facts.py",
            "../launch/launch.c",
            "records/cold.flags.json",
            "/tools/oft/__init__.py",
            "/tools/oft/check.py",
            "/tools/oft/facts.py",
            "/tools/oft/generate.py",
            "/tools/oft/layout.py",
            "/tools/oft/unitpaths.py",
            "/tools/oft/tests/__init__.py",
            "/tools/oft/tests/helpers.py",
            "/tools/oft/tests/test_fetch_check.py",
            "/tools/oft/tests/test_binary_code.py",
            "/tools/oft/tests/tmpdir.py",
            "/tools/oft/keys.py",
            "/tools/oft/plan.py",
            "/tools/oft/port.py",
            "/tools/oft/stackprobe.c",
            "/tools/oft/phrasebook.yaml",
            "/tools/oft/deviation.py",
            "/tools/oft/disclosure.py",
            "/tools/oft/generate.py",
            "/tools/oft/lint.py",
            "/tools/oft/model.py",
            "/tools/oft/nsrename.py",
            "/tools/oft/pack.py",
            "/tools/oft/release_tree.py",
            "/tools/oft/rules.py",
            "/tools/oft/urls.py",
        ),
        "folders": (
            "/tools/oft/schemas",
            "/tools/oft/templates",
            "/tools/oft/tests/fixtures/findings",
            "/tools/oft/tests/fixtures/program",
            "/tools/oft/tests/fixtures/tree",
        ),
        # a case reads which files of tools/oft the root BUCK's target checker_oft takes
        "scans": {
            "/tools/oft": {"except": {"/tools/oft/tests": "tests, which checker_oft leaves out"}},
        },
        "lists": {
            "/tools/oft/tests": "the walk of tools/oft goes through it, and checker_oft takes nothing in it",
            "/tools/oft/tests/fixtures": "the walk of tools/oft goes through it, and checker_oft takes nothing in it",
        },
        "no_action_skip_reasons": (
            "zstd is not installed",
        ),
        "named": (
            ".",
            "/buck2",
            "/dune-project",
            "/oft",
            "/projects",
            "/toolchain/allowed-axioms.txt",
            "/tools",
            "records",
        ),
    },
    "buck2/rules/rocq/tests/test_unit_jobs.py": {
        "reason": "a checker file of stage 1 in buck2/rules/rocq/tests, which no edit of this stage may change",
        "data": (
            "../unit_check.py",
        ),
        "named": (
            ".",
            "/dev",
        ),
    },
}

# The SHA-256 of each file whose row holds `script`, which gen.py compares: that file's exit status is its action's whole
# verdict, so a change of it is read before its new hash is written here.
SCRIPT_SHA256 = {
}
