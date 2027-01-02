# The checker's files: the files of the tree that decide how a unit is checked, which a change checks with the base's
# copy of them as well as its own, so a change of the checker never judges itself. A path is the checker's where a glob
# of CHECKER_GLOBS matches it and none of NOT_CHECKER_GLOBS does, where CHECKER_EXTRA names it, or where a glob of
# GENERATOR_CODE matches it. A glob reads as Buck2's: `**` any number of folders, `*` and `?` inside one part of a path.
#
# The configuration files, the first five globs, hold Buck2's client's settings, which no action reads; `.buckconfig*`
# also matches the configuration of the checkout's own. NOT_CHECKER_GLOBS are the files of tools/ that a check never
# opens (tools/oft/keys.py's NOT_THE_CHECKER, which this list takes the place of once the checks are Buck2's) and, in a
# marked block, the Python programs and tests of the rules that check no proof, whose .bzl files stay the checker's. The
# CI commands also count each build file outside projects/ as the checker's, and no file that a registered generator
# writes (checker_files.py). Buck2 loads NOT_CHECKER_GLOBS for the tools that a unit's actions run (the root BUCK's
# checker_oft) and the last two lists for the projects' generator's code (golden.bzl's generator_code), and the CI
# commands read the four lists from this file's syntax tree, so it holds their assignments of lists of strings alone.

CHECKER_GLOBS = [
    ".buckconfig*",
    ".buckconfig.d/**",
    ".buckroot",
    ".bucksettings.toml",
    ".bucksettings.local.toml",
    "BUCK",
    "buck2/rules/**",
    "buck2/toolchains/**",
    "buck2/platforms/**",
    "buck2/gen/**",
    "buck2/checker_files.bzl",
    "none/**",
    "**/PACKAGE",
    "**/BUCK_TREE",
    "tools/**",
]

NOT_CHECKER_GLOBS = [
    "tools/oft/__main__.py",
    "tools/oft/lint.py",
    "tools/oft/lint-exceptions.yaml",
    "tools/oft/third-party-proofs.yaml",
    "tools/oft/schemas/third-party-proofs.yaml",
    "tools/oft/urls.py",
    "tools/oft/ledger.py",
    "tools/oft/approvals.py",
    "tools/oft/lps_impact.py",
    "tools/oft/release_tree.py",
    "tools/oft/revisions.py",
    "tools/oft/plan.py",
    "tools/oft/pack.py",
    "tools/oft/proof-times.tsv",
    "tools/oft/port.py",
    "tools/oft/nsrename.py",
    "tools/oft/disclosure.py",
    "tools/oft/model.py",
    "tools/oft/model.yaml",
    "tools/oft/migration-pin.yaml",
    "tools/oft/README.md",
    "tools/oft/symbols.py",
    "tools/oft/elf.py",
    "tools/oft/classify.py",
    "tools/oft/contracts.py",
    "tools/oft/prove.py",
    "tools/oft/check_run.py",
    "tools/oft/change_ledger.py",
    "tools/oft/deviation.py",
    "tools/oft/ci/project-models/**",
    "tools/oft/ci/model-projects.py",
    "tools/oft/ci/model-cut.sh",
    "tools/oft/templates/**",
    "tools/oft/tests/**",
    "tools/oft/ci/facts-review-*",
    "tools/oft/ci/facts-review-*/**",
    "tools/oft/ci/port-check.sh",
    "tools/budgetwit/**",
    "tools/oft/ci/pr-steps.sh",
    "tools/oft/ci/pin-digests.sh",
]

CHECKER_EXTRA = [
    # The release's pin file, a checker file before a tree holds one.
    ".github/theorem-release.yaml",
    # The code of buck2/gen/projects.py under tools/ that NOT_CHECKER_GLOBS leaves out: elf.py and symbols.py, which
    # oft generate imports to render a unit's symbols for each unit that builds, and each template that oft generate
    # renders there, of which the generator reads the dune texts.
    "tools/oft/elf.py",
    "tools/oft/symbols.py",
    "tools/oft/templates/Characterise.v.tmpl",
    "tools/oft/templates/Distribution-header.v.tmpl",
    "tools/oft/templates/Images.v.tmpl",
    "tools/oft/templates/README.md.tmpl",
    "tools/oft/templates/STATUS.md.tmpl",
    "tools/oft/templates/ScriptedShapes.v.tmpl",
    "tools/oft/templates/Statements.v.tmpl",
    "tools/oft/templates/Symbols.v.tmpl",
    "tools/oft/templates/dune-project.tmpl",
    "tools/oft/templates/harness-README.md.tmpl",
    "tools/oft/templates/harness-dune.tmpl",
    "tools/oft/templates/images-dune.tmpl",
    "tools/oft/templates/project-README.md.tmpl",
    "tools/oft/templates/proof-dune.tmpl",
    # The axioms that a proof may use, which each unit's check reads (the root BUCK's allowed-axioms): a change that adds
    # one is judged by the base's list.
    "toolchain/allowed-axioms.txt",
    # The code under tools/ of the checks of the pinned images and models and of the archives, which NOT_CHECKER_GLOBS
    # leaves out: the base's copy judges a change of it too.
    "tools/oft/ci/model-projects.py",
    "tools/oft/ci/project-models/listed.py",
    "tools/oft/ci/project-models/lps_pin.py",
    "tools/oft/ci/project-models/moves.py",
    "tools/oft/ci/project-models/tests-image.py",
    "tools/oft/model.py",
]

# Generator code used by no projects-generator action: CI counts these paths as checker files, and its row names none
# of them, so changing one re-keys no golden check. Shared code stays among the projects generator's inputs.
GENERATOR_CODE = [
    # Child 2's generator, a checker file before a tree holds it: CI reads this list from the base, so the pull request
    # that adds it is a checker change only where the base's list names it already.
    "buck2/python/gen.py",
    "buck2/python/case_key.py",
]
