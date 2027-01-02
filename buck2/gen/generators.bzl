# The generators that CI's comparison of the generated files (compare.py) registers, each with its code and the files
# that it writes, read as data by the CI commands from the base's tree and loaded by golden.bzl for its audits, so
# the file holds the one assignment of a list of literals alone.
#
# code names the generator's code, each file that it loads or opens from its own checkout when it renders: each item
# is an entry of its own, a glob from the root, a file's own path being one, which the list of the checker's files
# counts as the checker's (checker_files.load) whatever buck2/checker_files.bzl's globs hold, or a pair of a name of
# CHECKER_EXTRA or GENERATOR_CODE of buck2/checker_files.bzl and one of its entries, as the list holds it, or such a
# name alone for each of its entries. The code is each file of the generator's checkout that those give, but a file
# that a generator here writes (checker_files.code). That is what the audit lets the generator load (audit.py): a
# render that loads another file fails it, and a test holds the items to those that give a file that a render loads
# (buck2/gen/tests/test_generators.py). reads names each registered generator whose files it reads: the comparison
# takes its results only where those generators' files pass their own check, and second_render.py writes those first.
# wheels is the file that pins its wheels by hash. form is how the comparison
# checks it: "whole", its own --check over the whole tree, or "packages", one --check --package for each package that
# --packages names (compare.py). writes maps each file that it writes, as a glob from the root, to the checks that hold
# it to its render in a change that touches no checker file. Each such file
# is no checker file, as checker_files.py reads the list: a checker change's second build has it as the base's generator
# renders it from the change's data, or, of the form "packages", empty (second_render.py).
REGISTERED = [
    {
        "generator": "buck2/gen/projects.py",
        "code": [
            "BUCK",
            "buck2/gen/dune.py",
            "buck2/gen/facts_inputs.py",
            "buck2/gen/golden.bzl",
            "buck2/gen/projects.py",
            "buck2/gen/rendered.py",
            "tools/oft/__init__.py",
            "tools/oft/binary_code.py",
            "tools/oft/claims.py",
            "tools/oft/dependencies.py",
            "tools/oft/facts.py",
            "tools/oft/generate.py",
            "tools/oft/layout.py",
            "tools/oft/lemmas.py",
            "tools/oft/names.py",
            "tools/oft/paths.py",
            "tools/oft/phrasebook.yaml",
            "tools/oft/render.py",
            "tools/oft/rocq.py",
            "tools/oft/rules.py",
            "tools/oft/schema.py",
            "tools/oft/schemas/approvals.yaml",
            "tools/oft/schemas/counterexample.yaml",
            "tools/oft/schemas/finding.yaml",
            "tools/oft/schemas/harness.yaml",
            "tools/oft/schemas/project.yaml",
            "tools/oft/schemas/proof.yaml",
            "tools/oft/schemas/release.yaml",
            "tools/oft/schemas/unpatched.yaml",
            "tools/oft/shapes.py",
            "tools/oft/unitmodel.py",
            "tools/oft/unitpaths.py",
            "tools/oft/yamlio.py",
            ("CHECKER_EXTRA", "tools/oft/elf.py"),
            ("CHECKER_EXTRA", "tools/oft/symbols.py"),
            ("CHECKER_EXTRA", "tools/oft/templates/Characterise.v.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/Distribution-header.v.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/Images.v.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/README.md.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/STATUS.md.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/ScriptedShapes.v.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/Statements.v.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/Symbols.v.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/dune-project.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/harness-README.md.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/harness-dune.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/images-dune.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/project-README.md.tmpl"),
            ("CHECKER_EXTRA", "tools/oft/templates/proof-dune.tmpl"),
        ],
        "reads": [],
        "wheels": "tools/oft/requirements.txt",
        "form": "whole",
        "writes": {
            "buck2/gen/common_units.bzl": ["compare.py", "second_render.py"],
            "buck2/gen/projects.bzl": ["compare.py", "second_render.py"],
            "buck2/gen/release_files.bzl": ["compare.py", "second_render.py"],
            "projects/*/BUCK": ["compare.py", "second_render.py"],
        },
    },
    {
        "generator": "buck2/python/gen.py",
        "code": [
            "GENERATOR_CODE",
            "tools/oft/paths.py",
        ],
        "reads": ["buck2/gen/projects.py"],
        "wheels": "tools/oft/requirements.txt",
        "form": "packages",
        "writes": {
            "buck2/python/BUCK": ["compare.py", "second_render.py"],
            "buck2/python/checker_tests/BUCK": ["compare.py", "second_render.py"],
            "buck2/python/proofgen/BUCK": ["compare.py", "second_render.py"],
            "buck2/python/root_tests/BUCK": ["compare.py", "second_render.py"],
            "buck2/python/tests/BUCK": ["compare.py", "second_render.py"],
            "dev/licence/BUCK": ["compare.py", "second_render.py"],
            "tests/zlib/BUCK": ["compare.py", "second_render.py"],
            "tools/budgetwit/BUCK": ["compare.py", "second_render.py"],
            "tools/budgetwit/lean/BUCK": ["compare.py", "second_render.py"],
            "tools/oft/tests/BUCK": ["compare.py", "second_render.py"],
            "workflow_steps/tests/BUCK": ["compare.py", "second_render.py"],
        },
    },
]
