"""oft release-tree: turn a checkout into the files of a release.

A release carries each proof of the checkout that nothing holds back.  This keeps the proof
directory of each statement whose fuzz target private_harnesses does not hold, whose project
facts.hold does not hold whole, that facts.hold does not hold back itself, and whose proof does
not refute (a Refutation.v), with its fuzz target's whole lib/ and build record (so a kept
statement carries everything in that lib/), and removes every other proof (a fuzz target's
whole proofs folder when it keeps none of its proofs, but for part of its provenance/: when it
holds the fuzz target's build record, PROVENANCE.yaml, and nothing else but its generated dune
file (no statement folder), that file with PROVENANCE.md, port/, LICENSES/ and recipe/
(RECORD_KEEP), which get the edits for a held fuzz target as every kept record does, and, when
its harness.yaml names a deviation, the TLS scans of evidence/deviation/ that lint reads; with no
record, the provenance/recipe/ of one whose provenance/recipe/targets/ holds a folder of a
recipe target (one that holds a file), whose pin and harness patches the release gates rebuild
its published binaries from; that part stays, and everything else of the proofs folder goes; a
fuzz target held whole keeps none).  From each proofs folder that it keeps whole or in part, it also removes the
process records under provenance/ that PROVENANCE_INTERNAL names (an assignment of the work, its readings, rulings and
moves, which are no part of the build record), but for that list's exceptions (an entry that begins with !), which
stay.  Nothing reads
approvals.yaml for which proofs ship: it is a fact file, so facts.load reads it and rules.check
checks it while it exists (an invalid one stops the cut, as any error in the facts does), and
the cut removes it with what only this repository has (INTERNAL).  A fuzz target's
proofs folder is proofs/<project>/<harness>/ in the old layout and
projects/<project>/<harness>/proofs/ in the per-project one (layout.py); each fuzz target is
read in the layout its facts are in.

It leaves out what facts.hold holds back.  A project held whole (`release: private` in its
project.yaml, or a finding that holds it back) ships as a held project when OSS-Fuzz has it:
its project.yaml is rewritten to the held form (facts.held_form) and its page is rendered from
that, and everything else of it goes (the rest of projects/<p>/, its counterexamples,
patches/<p>/ or projects/<p>/patches/, notes/<p>.md, and its proofs).  A held
page says only that the project is held, so it tells a reader nothing the OSS-Fuzz issue does
not.  A project held whole that OSS-Fuzz does not have is removed whole.  An enrolled project
(`enrolled: true`) whose findings are all open keeps its page and its other statements, and
only the statements
those findings break are held back (with each held agreement's bound, decidability and
classifier statements, and each twin of a held statement), with their proofs and
counterexamples.  A fuzz target that a project's
private_harnesses holds goes whole while the rest of the project publishes: every folder of it
that layout.py gives, in both layouts (projects/<p>/<h>/, and proofs/<p>/<h>/,
counterexamples/<p>/<h>/ and findings/<p>/<h>/), with each proof of it;
its entry in project.yaml, with the comment lines directly above it; and, in each build record
the release keeps, the files of it in the copy of the port (provenance/port/) and the lines and
rows there that name it (disclosure.held_match).  The field private_harnesses goes from each
project.yaml, with its comments.  Where such a project's port is this repository's internal copy,
project.yaml (build.oss_verify) and each build record the release keeps (port) name the port
repository `none`, with the port commit's id, so no file of the release names this repository.
A project that publishes loses each flag of its project.yaml's `withheld` for which no item the
release keeps is withheld for that reason (cut_withheld): a held fuzz target, or a held
statement, may hold the project's only such item.  The whole key goes when no flag is left.
These edits are line edits: every other byte of the file stays.  Either way
release.yaml carries the counts and oss_fuzz.projects of the cut, and an image_libraries
entry no remaining build links goes.  It removes every finding entirely: findings/, and each
projects/<p>/<h>/findings/ and projects/<p>/unpatched.yaml (an undisclosed bug's record,
reproducer and patch never ship),
and what only this repository has (INTERNAL, the entries of lint.LINT_ONLY_INTERNAL,
paths.py's list and SKILLS written out, whose comment says why each is there; a directory is
removed whole, and never read for what is held back; and each file that a pattern of INTERNAL_PATTERNS, a
placeholder entry of lint.LINT_ONLY_INTERNAL, matches), and each file that a pattern of WRITTEN_AGAIN_PATTERNS
matches, each project's build file projects/<p>/BUCK, which names the project's held units; it rewrites
tools/oft/lint-exceptions.yaml without each entry whose path, in either layout's form, is at or
under a path the cut removes (an entry left for it would be unused, and a lint finding in the
release), and without every licence-pending entry, so a release carries none (the lines above its
`exceptions` key stay as written), and with the key removed_by_cut (lint.REMOVED_KEY): the sorted
fuzz targets whose whole proofs folder the cut removes, but the held entries and each name that
the cut's disclosure needles hold (removed_by_cut; the key is absent when no such fuzz target is
left, and the lint of a cut tree does not refuse a path in the proofs folder of a fuzz target that
it names, in the layout of the file that names the path); it writes .gitignore without the block of
the shared generated files (GITIGNORE_MARKER and the line
of each pattern of paths.SHARED under it, which keep them out of this repository's commits:
cut_gitignore), so a release commits what its last render writes, and a .gitignore with no such
block stays as it is; and it renders
the generated files again, so the statuses in the pages and the index say what the release
holds.  It names what it holds back (each project a finding holds back whole, each statement an
open finding holds back, each fuzz target of private_harnesses, and each refuting proof of a
fuzz target that ships), and each fuzz target
whose lib/ it keeps while removing some of its statement directories (that lib/ may hold
their proofs).  It writes AGENTS.md and each build file of MARKED_BUILD_FILES that it keeps
(each BUCK, PACKAGE, BUCK_TREE and .bzl file outside a project's folder projects/<p>/, where a fuzz target's sources
can hold build files of their own; a project's own projects/<p>/BUCK it removes) without each marked block (from a line
that holds BEGIN-INTERNAL through the next line that holds END-INTERNAL), buck2/memory_classes.bzl, whose entries are in
one block, among them.
Everything else (the facts, CHANGELOG.md among them, counterexamples) is left as it is, so the release's CHANGELOG
section must describe only what the release carries.

A project.yaml or a harness.yaml that names its own model (its semantics and images blocks,
OSSV-775) keeps them in the release, so the release states each unit's own model (OSSV-798):
the cut's line edits keep every other byte of a project.yaml, and a harness.yaml that the cut
writes again for its held statements keeps its keys in their order, so its blocks stay its last
entries.  A project held whole carries its held form, which names no model (facts.held_form),
and a fuzz target that private_harnesses holds goes whole.

With --public-tree TREE (a tree-ish that the checkout's git holds: the platform release's cut gives
public main's head H), the disclosure search reads no file whose blob TREE holds at the same path
(public_same, as git compares them): those bytes are public already, so a search of them finds nothing
that the release makes public (the rule of OSSV-1079's R1).  Each file that git does not track,
each tracked file whose blob differs from TREE's, and each render and write of the cut are searched as
without it.  A checkout that is no git work tree, or a TREE that git cannot read, stops the cut before
any change.

It refuses, and changes nothing, when the facts have an error; the checkout holds a symbolic
link outside an ignored path (proofs/, .github/, .claude/ and tools/ themselves among them, as
the cut would remove through them), or a path the cut removes is one (an ignored one, such as
a held project's bin/, among them); a fuzz target's proofs folder holds a file beside its statement
directories (its generated dune file aside), a file under the old layout's proofs/ is in no fuzz target's
proofs folder (proofs/lib/ among them, which no row admits), or a kept statement
directory holds a file other than Proof.v, proof.yaml, its generated dune and the witness
record beside them, <statement>.witness.json; git tracks a
file at an ignored path; tools/publish/private-harnesses.txt is missing or does not give the
fuzz targets that the private_harnesses fields hold (a tree with tools/publish/ only); a line
edit for a held fuzz target or a withheld flag cannot keep a file as the cut's facts have it; AGENTS.md or a
build file of MARKED_BUILD_FILES that the release keeps holds a marker line with no partner (a start inside a block, an
end outside one, a start never ended, or both texts on one line), or holds a marked block and is not UTF-8 text; such a
build file holds a marked block and a marker line that is no comment line (spaces, then #), or, without its marked
blocks, trips the parse guard (_starlark_lost: it does not parse, it holds two string literals side by side, or it uses
a name that only a load in a removed block binds; other text Buck2 cannot load is left to the public build); a build
file or a .buckconfig the release keeps holds a string, or a word of a string or a comment (of a .buckconfig, a word of
any line), that names a path that the cut removes for what only this repository has (INTERNAL) or as a file of
CUT_PATTERNS, read as a path from the file's folder or from the root, or as a Buck2 label with its package's BUCK, or a
path under a folder of the facts (FACT_FOLDERS: projects/, findings/, proofs/, counterexamples/, patches/, notes/) by a
part below it that is a name, not `...` and no glob, read as Buck2 reads it, which turns on no hold (build_file_names);
a file under .github/, or a file of the build that holds no marked block (a .buckconfig, a .buckroot, any other file
under buck2/ or workflow_steps/), that the release keeps holds a marker line, whose block the cut would not take out (a
comment line whose comment begins with BEGIN-INTERNAL or END-INTERNAL, text after the word included, and in a file of
the build `<!--` and such a word, AGENTS.md's form, and in a .buckconfig a `;` comment too; a later mention of the word
is none: github_marker_lines, build_marker_lines); the facts as the release will have them have an error; .gitignore
holds the marker line of the block of the shared
generated files but not that block (a second marker line, fewer lines under it than paths.SHARED
has, or a line under it that is not the next of them), or holds the marker and is not UTF-8; a
file the release keeps or writes, the rewritten lint-exceptions.yaml and .gitignore included,
discloses what is held back or names this internal repository (disclosure); or the generated
files are not current, the shared ones apart (paths.SHARED:
the line commits none of them, and this run's final render writes them into the cut).  Three of
these checks do not read the folder projects/<p>/<h> of a fuzz target <p>/<h> of --kept-public:
the check of a file where only a directory belongs (_plan), the disclosure search and the check
of the generated files; and the plan of the proofs folders removes nothing there, so no
lint-exceptions.yaml entry under it goes for such a removal.  The platform release's cut gives such
a folder public main's bytes, which public main's tools rendered, before this runs and again after
its last render (`release keep-public`); that byte-equality is its only check, and the cut refuses
no model that the folder's harness.yaml names (OSSV-798).  The facts rules read it as they read every
folder.  It refuses a --kept-public that is no fuzz target <project>/<harness>: a value of
another shape, or a project's own folder (layout.NOT_A_HARNESS: bin/, patches/, unpatched-bin/),
before it reads the checkout, and a name of a fuzz target that the checkout's facts do not hold
(no projects/<p>/<h>/harness.yaml) once it has loaded them.  Every check runs before the first
change.  It rewrites the checkout in place: run it in a scratch checkout.
"""
import ast
import collections
import copy
import fnmatch
import glob
import io
import json
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tokenize

import yaml

from . import deviation, disclosure, facts, generate, layout, lint, names, pack, paths, proofrule, rules, schema, yamlio

# a project's folder name, as the facts' schema allows it: the first column of each row of failure_handlers.tsv
PROJECT_NAME = re.compile(schema.SCALARS["project-name"])
# a fuzz target's folder name, as the facts' schema allows it: --kept-public names a fuzz target <project>/<harness>,
# whose name is none of layout.NOT_A_HARNESS too, the names of a project's own folders, which the pattern allows
HARNESS_NAME = re.compile(schema.SCALARS["harness-name"])

# What only this repository has, which the cut removes: each entry of lint.LINT_ONLY_INTERNAL (what only this
# repository has that lint alone judges, since a row of paths.TABLE would re-key every unit), then the INTERNAL of
# paths.py (TABLE's internal rows, then its INTERNAL_FILES and INTERNAL_DIRS), then SKILLS (below), written out here as
# a literal tuple equal to them (test_release_tree.test_every_internal_path_is_one_the_cut_removes).  SKILLS stay last:
# the publishing scan's reviewed exceptions match the tuple's text around their two lines, closing parenthesis
# included.  It is written
# out, not imported, because the release gate reads this file's INTERNAL from its syntax tree, as an assignment of a
# literal tuple of strings, and
# skips an import without a word (its R17 row: a published tree is a release-tree cut;
# test_the_release_gate_reads_every_internal_path_from_release_tree_py replays its reading).  An entry that ends in / is
# a directory, removed whole.  What each is: the list of the files that need judgement (CODEOWNERS), the automated
# facts review of a pull request and its criteria (the review runs on this repository's identity), and approvals.yaml,
# this repository's list of approved proofs, which its rules check but which does not decide the proofs a release
# carries; the pipeline that turns an enrollment into facts and its approvals (enroll.yml, enroll-build.yml,
# the workflows that start its redo runs, facts-refresh.yml and hold-state.yml, enroll-retry.yml, approvals-watch.yml
# and the tools/enroll/ directory they run), which a reader of a proof never needs; the released-proof index's workflow
# and builder, which push to this repository's branch proof-index, and the trigger that ossv/candidates carries to start
# that workflow; the render of the shared generated files after a merge (index.yml and regenerate-shared.sh), which
# only an internal line has: each publication renders its cut whole; the publishing workflows and the tools/publish/
# directory they run; the shared dune store's daily retention (store-retention.yml), which runs on this repository's
# identity against a bucket only it reaches; the change ledgers (changes/: oft change-ledger), whose sessions, costs
# and journals are this repository's own records; the reference book (docs/reference/: the worker briefs and the rules
# a proof's author follows, docs/reference/README.md), which is written for the people and agents who prove, not for a
# proof; and dev/stream/, the OSS Verify stream's operational tools (dev/stream/README.md), which run the stream rather
# than check a proof and which name this company's machines, buckets and sessions.  That last cut is what lets
# lint.internal_only read dev/stream/ as text no reader outside this company sees: the two lists are held to each other
# by tools/oft/tests/test_lint.py; and the `theorem prove` workflow (prove.yml) and its script (ci/prove-pr): the
# workflow posts a check on this repository's own pull requests with the workflow's own token, and a reader of a proof
# never needs it.  The tests that run regenerate-shared.sh, prove-pr and prove.yml go with them (a released
# test finds every file it needs: test_release_tree.ReleasedTests), and so does the test of disclosure.py's held-entry
# rule, which reads tools/publish/held-match-cases.tsv, a file the cut removes with tools/publish/.
# The move of this repository's export to the public repository (Dispatch issue OSSV-602) adds repo-pairs/, the parts
# of the repository pair, and nine workflows.  Dispatch issue OSSV-860 adds repo-pairs/ and the four workflows
# .github/workflows/repo-pair-export.yml, repo-pair-import.yml, repo-pair-preview.yml and repo-pair-scan.yml.  Dispatch
# issue OSSV-862 adds maintainer-holds.yml, repo-pairs-ready.yml, public-projection.yml and public-scan.yml in the same
# directory, and the last pull request of Dispatch issue OSSV-602 adds release-pull-request.yml there.  They are the
# parts and the workflows of the pair on this repository's side, so no release carries them.  The move also adds
# .public/, the public text of files that the export publishes at other paths.  It is an entry of
# lint.LINT_ONLY_INTERNAL, as repo-pairs/ and the nine workflows are.  The export publishes each file of it at another
# path, so no release carries the directory at its own path.
# Last come the two skill directories of SKILLS: the porting skill
# (.claude/skills/porting-released-proofs/), which tells a prover how to find the proof a new statement ports from
# through this repository's unreleased branches, its search tools and an outside delivery, none of which a release
# carries, and the clean-room skill (.claude/skills/clean-room-restatement/), the internal method of a clean-room
# rewrite, which a reader of a proof never needs.  paths.py does not name them: it is part of the checker, whose ids
# are in every key (keys.py), so lint admits their files alone (lint.LINT_ONLY_HAND).  First of all, the entries of
# lint.LINT_ONLY_INTERNAL, a directory with its trailing / and a file as it is: dev/enroll/, the enrollment scripts'
# place outside tools/, where they move from tools/enroll/ (OSSV-276; paths.TABLE's tools/enroll/** row, and so
# tools/enroll/ here, then match nothing until paths.py next changes), .github/rekey-window, the file whose bytes
# say whether a re-key window is open, which pr.yml's rekey job reads on this repository's main and which a release,
# having no such window, never carries (OSSV-413), dev/gateway-model/, the folder of the model that a whole program's
# dependency file may name (dependencies.REGISTRY), which no release carries (OSSV-498),
# repo-pairs/, the nine workflows of the repository pair and .public/ (Dispatch issue
# OSSV-602), the release workflow of this repository,
# .github/workflows/held-refscan.yml, the daily scan of the public refs for held fuzz targets, which the pull request of
# Dispatch issue OSSV-377 adds, .github/workflows/held-content-private.yml, the scan of the public repository's pull
# requests with the private rows, which no release carries (Dispatch issue OSSV-898),
# .github/README.md, the page GitHub shows on
# this repository's front page in place of the root README.md, which OSSV-668 stops committing (no release carries the
# page, since a release keeps its own rendered README.md), .github/workflows/candidate.yml, the workflow that runs the
# release checks of a pull request into this repository's main (Dispatch issue OSSV-892), which no check opens and no
# release carries, .github/facts-review/, the facts review's fresh reader (trim.py, which runs in the review job of
# facts-review.yml with the model credential) and the fixtures of its tests, which the cut removes whole, since the
# facts review is internal, and
# .github/actions/check-route/action.yml, the internal local action that the pull request of
# Dispatch issue OSSV-1011 adds, which holds the route of the proof checks of a pull request and calls agent-infra's
# action: it is here first, since pr.yml lints a change by its base's rules, it is named by its exact path, so a
# neighbour gets no class, and no release carries it.  The release workflow of this repository,
# .github/workflows/platform-release.yml, which the pull request of Dispatch issue OSSV-838 adds, makes each platform
# release from this repository's main.  It never ships: only this repository makes a release, as with publish.yml and
# publish-gate.yml below.
# .github/workflows/rocq-dev.yml, which the pull request of Dispatch issue OSSV-868 adds: the weekly check of every
# unit on a checker built from upstream Rocq's dev, which gates nothing and calls agent-infra's CI route; it is here
# first, since pr.yml lints a change by its base's rules; no release carries it.  It comes after
# held-content-private.yml and before .github/workflows/dequeued.yml.
# .github/workflows/dequeued.yml, which the pull request of Dispatch issue INFRA-5358 adds: on pull_request_target's
# `dequeued`, it cancels the pr.yml runs of the merge queue groups a pull request left.  The public repository has no
# merge queue, so no release carries it.  It comes after rocq-dev.yml and before .github/workflows/enroll-push.yml.
# .github/workflows/enroll-push.yml, which the pull request of Dispatch issue OSSV-1027 adds: on a push to an
# enroll/<p> branch, or to a build-only/<p>/input-row-<...> branch, it starts that project's image build
# (enroll-build.yml).  It runs in this repository alone, so no release carries it.  It comes after dequeued.yml and
# before .github/README.md.
# .github/actions/arc-check/action.yml and .github/actions/arc-check/arc-check.sh, the two files of the internal local
# action: it runs a proof check of rocq-dev.yml on agent-infra's ARC runner scale set
# linux-14cpu-ephemeral under runc, since the checker needs a 2 GiB stack, which gVisor does not give; they are here
# first, since pr.yml lints a change by its base's rules; each is named by its exact path, so a neighbour gets no
# class; no release carries them, so the cut removes them too.
# .github/workflows/branch-references.yml, of lint.LINT_ONLY_INTERNAL, scans every branch and cross-repository pull
# request head for OSSV branch cleanup: no release carries it.
# The internal files of the Buck2 build of Dispatch issue OSSV-1393, of lint.LINT_ONLY_INTERNAL: Buck2's local
# configuration (.buckconfig with the suffix .local, written in two parts, as the rule private-data reads the whole name
# as a private host name), which names the build service's instance, its header and its pools, buck2/internal/, the CI
# workflow's commands, its reports and its token's route (one folder whose name no released test joins through:
# ReleasedTests), and the three workflows .github/workflows/ci.yml, .github/workflows/native-merge-group.yml, whose job
# runs the merge group's build on this repository's own runner, and .github/workflows/ci-reentry.yml: no release
# carries them.  They come after branch-references.yml and before .github/workflows/gate-job-containers.yml, of
# lint.LINT_ONLY_INTERNAL too, which runs gate-job's job publicci in real containers for a change of it.
# buck2/rules/lint/, buck2/rules/release/ and buck2/rules/base/, of lint.LINT_ONLY_INTERNAL, the rules of the lint, of
# the release checks and of the checks of the pins and the archives, buck2/rules/checks.bzl, which loads them, and
# buck2/rules/run-inputs.tsv, whose rows name internal paths: they name paths that no release has, so no release carries
# them.  They come after buck2/internal/ and before .github/workflows/ci.yml.
# .github/workflows/pr.yml, of lint.LINT_ONLY_INTERNAL: a release carries .github/workflows/public-ci.yml in its place.
# tools/oft/tests/test_zlib_shared.py, of the same list, could fail on a release that is right
# (tools/oft/README.md, ZLIB'S SHARED CONTRACTS, says how).  The six test files after it, of the same list, test
# only the jobs of pr.yml and what those jobs call.  They come before .legion/.
# .legion/, the last entry of lint.LINT_ONLY_INTERNAL, holds Legion's role files for this repository's work: no release
# carries them, so the cut removes the directory whole, and it comes before approvals.yaml, the first entry of the
# INTERNAL of paths.py.
INTERNAL = (
    # first, as in lint.LINT_ONLY_INTERNAL: dev/enroll/, the enrollment scripts' place outside tools/
    "dev/enroll/",
    ".github/rekey-window",
    "dev/gateway-model/",
    "repo-pairs/",
    ".github/workflows/repo-pair-export.yml",
    ".github/workflows/repo-pair-import.yml",
    ".github/workflows/repo-pair-preview.yml",
    ".github/workflows/repo-pair-scan.yml",
    ".github/workflows/maintainer-holds.yml",
    ".github/workflows/repo-pairs-ready.yml",
    ".github/workflows/public-projection.yml",
    ".github/workflows/public-scan.yml",
    ".github/workflows/release-pull-request.yml",
    ".public/",
    ".github/workflows/platform-release.yml",
    ".github/workflows/held-refscan.yml",
    ".github/workflows/held-content-private.yml",
    ".github/workflows/rocq-dev.yml",
    ".github/workflows/dequeued.yml",
    ".github/workflows/enroll-push.yml",
    ".github/README.md",
    # The scope check uses a broker identity bound to this repository's protected main.
    ".github/workflows/ossv-maintainer.yml",
    ".github/actions/arc-check/action.yml",
    ".github/actions/arc-check/arc-check.sh",
    ".github/workflows/candidate.yml",
    ".github/facts-review/",
    ".github/actions/check-route/action.yml",
    ".github/workflows/branch-references.yml",
    ".buckconfig" ".local",
    "buck2/internal/",
    "buck2/rules/lint/",
    "buck2/rules/release/",
    "buck2/rules/base/",
    "buck2/rules/checks.bzl",
    "buck2/rules/run-inputs.tsv",
    ".github/workflows/ci.yml",
    ".github/workflows/native-merge-group.yml",
    ".github/workflows/ci-reentry.yml",
    ".github/workflows/gate-job-containers.yml",
    ".github/workflows/pr.yml",
    "tools/oft/tests/test_zlib_shared.py",
    "tools/oft/tests/test_failed_test_summary.py",
    "tools/oft/tests/test_made_from_records.py",
    "tools/oft/tests/test_pr_archive_check.py",
    "tools/oft/tests/test_shellcheck_cache.py",
    "tools/oft/tests/test_tool_test_lists.py",
    "tools/oft/tests/test_unread_tables_job.py",
    ".legion/",
    "approvals.yaml",
    ".github/CODEOWNERS",
    ".github/workflows/facts-review.yml",
    ".claude/skills/review-facts/SKILL.md",
    "review.md",
    ".github/workflows/enroll.yml",
    ".github/workflows/enroll-build.yml",
    ".github/workflows/facts-refresh.yml",
    ".github/workflows/hold-state.yml",
    ".github/workflows/enroll-retry.yml",
    ".github/workflows/approvals-watch.yml",
    "tools/enroll/",
    ".github/workflows/proof-index.yml",
    ".github/proof-index.py",
    ".github/workflows/proof-index-trigger.yml",
    ".github/workflows/index.yml",
    ".github/workflows/prove.yml",
    ".github/workflows/publish-request.yml",
    ".github/workflows/publish.yml",
    ".github/workflows/publish-gate.yml",
    "tools/publish/",
    ".github/workflows/store-retention.yml",
    "tools/oft/ci/regenerate-shared.sh",
    "tools/oft/tests/test_regenerate_shared.py",
    "tools/oft/tests/test_held_match.py",
    "tools/oft/ci/prove-pr",
    "tools/oft/tests/test_prove_pr.py",
    "tools/oft/tests/test_prove_workflow.py",
    "changes/",
    "docs/reference/",
    "dev/stream/",
    ".claude/skills/porting-released-proofs/",
    ".claude/skills/clean-room-restatement/",
)

# the directories of INTERNAL that paths.py does not name (lint.LINT_ONLY_HAND admits their files): the release gate
# reads only INTERNAL above, so these are written there too
SKILLS = (".claude/skills/porting-released-proofs/", ".claude/skills/clean-room-restatement/")

# What only this repository has that a path pattern names, where INTERNAL names literal paths: each entry of
# lint.LINT_ONLY_INTERNAL with a placeholder ({project}), written here with `*`, which matches one part of a path (no
# /).  The cut removes each file of the tree that one matches (plan, files), and no release carries one.
# tools/publish/verify and dev/stream/bin/ossv-gate's R17 read this tuple from this file's syntax tree, as they read
# INTERNAL, so it stays a literal tuple of strings; an older release_tree.py has none, which they read as empty.
INTERNAL_PATTERNS = ()

# The other files that the cut removes, in the form of INTERNAL_PATTERNS: a project's build file is the generator's
# output over the facts of its tree, so this repository's names held units.  No step of a release writes one again.  It
# is no internal path: a public tree that holds an internal path is refused, and public main can hold build files.
# tools/publish/verify reads this tuple as it reads INTERNAL_PATTERNS.
WRITTEN_AGAIN_PATTERNS = ("projects/*/BUCK",)
# Every pattern whose files the cut removes.
CUT_PATTERNS = INTERNAL_PATTERNS + WRITTEN_AGAIN_PATTERNS


def _patterns(patterns):
    """The source of one regular expression of paths for patterns of the form of INTERNAL_PATTERNS: `*` one part of a
    path, every other character itself."""
    return "|".join("(?:%s)" % "[^/]*".join(map(re.escape, p.split("*"))) for p in patterns)


# CUT_PATTERNS as one pattern of a path
_CUT_PATTERN = re.compile(_patterns(CUT_PATTERNS))

# The process records under a fuzz target's build-record folder provenance/ (layout.provenance_dir(p, h, lay), in either
# layout), which the cut removes from every proofs folder that it keeps whole or in part (_plan, _provenance_records):
# the assignment of the work, its readings, its rulings and its moves, which are no part of the build record.  Each
# entry is a path pattern relative to provenance/: an entry that ends in / is a folder, removed whole; an entry with no
# trailing / is one file; an entry that begins with ! is an exception, a path that an entry above it would remove and
# that the cut keeps (provenance_internal reads them so).  tools/publish/verify and dev/stream/bin/ossv-gate's R17 read
# this tuple from this file's syntax tree, as they read INTERNAL, so it must stay a literal tuple of strings written
# out here, with no import and no computed value (test_the_release_gate_reads_every_internal_path_from_release_tree_py
# replays their reading).  A later tree that writes process records under provenance/ names their folder here, with
# its reason (docs/adding-a-proof.md, requirement 6).  The comment line above each entry gives its reason.
PROVENANCE_INTERNAL = (
    # the TLS plan graph and its assignment of each function to an owning issue, with its cuts, waits, reviews and
    # rulings: issue keys as data
    "recipe/tls-assignment/",
    # kept: recipe/tls-tables/gen_tables.py imports it, and lib/Shello/Tab/ImgTables.v, which that renders,
    # holds its sha256
    "!recipe/tls-assignment/pgraph.py",
    # the never cuts that were ruled for the TLS assignment, each with its owning issue, and the check that grounds them
    "recipe/never-cuts/",
    # writes the contracts that the callers' owners agreed, from the assignment
    "recipe/world/agreed.py",
    # the contracts that the callers' owners agreed, by issue
    "recipe/world/agreed.tsv",
    # the test of agreed.py, which goes with it
    "recipe/world/test_agreed.py",
    # the caller owners' confirmations of the agreed contracts, with the links of their answers
    "recipe/world/confirmations.tsv",
    # the agreed contracts first found false, with their repairs and each owning issue
    "recipe/world/false-rows.tsv",
    # the record of the move of openssl/client to builds without the fuzzing mode,
    # and of its proof files and assignment tables
    "evidence/nofuzz/",
    # the record of the configuration check's rebuild, the address map and the move of the proof files
    "evidence/config-check/",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/addr-scan/at-names-findings.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/addr-scan/c20-role-rows.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/addr-scan/records.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/conn-layout/dwarf-cipher.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/conn-layout/ossv534-fields-v1.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/allow-OSSV-534.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/handshake-ext/claims/excluded-by-others.tsv",
    # a table that own_claims.py writes of the claims of the work between issues, which only that check, not run by the
    # release, reads (OSSV-286's ruling, OSSV-1143 list v5)
    "recipe/handshake-ext/claims/own-claims.tsv",
    # a table that own_claims.py writes of the claims of the work between issues, which only that check, not run by the
    # release, reads (OSSV-286's ruling, OSSV-1143 list v5)
    "recipe/handshake-ext/claims/own-facts-s4.tsv",
    # a table that own_claims.py writes of the claims of the work between issues, which only that check, not run by the
    # release, reads (OSSV-286's ruling, OSSV-1143 list v5)
    "recipe/handshake-ext/claims/own-facts-s4m.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/handshake-ext/claims/relocate-files.txt",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/handshake-ext/claims/rulings.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/closure.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/crlscan.out",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/crlscan_lu.out",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/decode-crosscheck.txt",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/derivation-hand-reads.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/port-allow-buildA.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/port-allow-copies-buildA.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/records.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a10.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a11.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a12.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a13.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a16.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a17.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a18.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a2.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a3.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a4.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a5.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a6.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a8.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/relocate-allow-a9.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-buildA.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-523.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-526.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-531.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-buildA-OSSV-533.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-523.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-526.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-531.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/handshake-ext/relocate-allow-copies-ossv702-OSSV-533.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/handshake-ext/relocate-allow.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/rename-map-e1.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/rename-map-r3.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/rename-map-r4.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/rename-map-r6.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/handshake-ext/renamed-files.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/handshake-ext/shapes.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/handshake-ext/stand-in-copies.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/level0/trial-theorems.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/record-keys/relocate-ours/",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/cipher-tables-scan-tight.txt",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/corpus-search.txt",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/decode-crosscheck.txt",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/records.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/run-once-size.md",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/sizes-after-runonce.md",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/C18-controls.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/SHA256SUMS",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/ccs11-before-v5.out",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/ccs12-before-v5.out",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/claims.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/config-ossv534-sm-hm.json",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/config-ossv534.json",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/fetch-cycle-report.txt",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/fixtures/ossl_algorithm_do_all.decode",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/bcc9.py",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/ccs11.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/comp-expand-cuts.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/comp_paths2.py",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/confargs.py",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/count_cycle.py",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/counting-carriers.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/inputs/differing-exceptions.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/dis.py",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/dup_calls.py",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/extra-syms.txt",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/final11.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/final12.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/joint-test.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/never-cuts-copyhold.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/never-cuts-nojoint.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/never-cuts-withcut.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/rec10g5.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/rec11.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/rec12.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/selftest.sh",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/tally.py",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/inputs/test_seed_stable.py",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/comp-expand-paths.txt",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/cycle-pass-rows.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/doall-calls.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/dup-calls.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/lists/duplicate-depth-names.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/empty-set-groups.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/lists/name-marks.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/lists/no-owner-definition.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/own-no-row-words.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/lists/short-names-twice.tsv",
    # a record of the work that no program the release runs reads (OSSV-534's classed files, OSSV-1143 list v6)
    "recipe/state-machine/stubscan/lists/stale-standins.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/target-unknown-read.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/lists/writable-sites.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/owner-tables/OSSV-526/",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/owner-tables/OSSV-531/",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/owner-tables/OSSV-534/depth-defs-tsv-v1",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/owner-tables/OSSV-534/depth-stubs-tsv-v2",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/rule1-dp1.tsv",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/st11-before-v5scanner.out",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/st12-before-v5scanner.out",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/st9-before-v5scanner.out",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/stubscan-v3-NOTES.md",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/stubscan-v4-NOTES.md",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/state-machine/stubscan/stubscan-v5-NOTES.md",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/state-machine/stubscan/stubscan-v6-NOTES.md",
    # a record of the work that no kept program, proof or check reads (OSSV-534's request, OSSV-1143 list v9)
    "recipe/state-machine/stubscan/stubscan-v7-NOTES.md",
    # a record of the work that no kept program, proof or check reads (OSSV-534's classed files, OSSV-1143 list v4)
    "recipe/top/",
)

# the files a kept statement directory may hold: its proof, its record, and the generated dune (paths.py), and the
# witness record beside them, `<statement>.witness.json` (OSSV-360).  The record is kept, never removed:
# it is worth something only inside the tree digest the audit computes, and a release that cut it would leave that
# audit reading "no record" for a proof that has one.  It cannot be a name here, because its stem is the statement,
# so it is matched by suffix -- the same `endswith` that paths.py's `*.witness.json` row is, so the two readers of
# this one file never disagree about it.
STATEMENT_FILES = ("Proof.v", "proof.yaml", "dune")
WITNESS_SUFFIX = ".witness.json"


def _statement_file(f):
    """Whether f, a name in a kept statement directory, is a file a release carries there."""
    return f in STATEMENT_FILES or f.endswith(WITNESS_SUFFIX)


PARTIAL = "kept the lib/ of %s, while removing some of its statement directories: that lib/ may hold their proofs"


def checkout_links(root):
    """Every symbolic link in root outside an ignored path (paths.ignored) and outside a directory the cut removes
    whole (an entry of INTERNAL that ends in /), before facts.load can read through one.  Such a directory is not
    walked: shutil.rmtree unlinks a link inside it rather than follow it, and `oft lint` refuses a tracked one, so an
    untracked one, as in the dev/stream/.venv that `uv run --project dev/stream` makes, does not refuse the cut.  Of
    the files inside one the cut reads three by name: tools/publish/'s two through facts.read_bounded, which never
    follows a link, and CORPUS_CHECKS (cut_pack_data), a tracked file, on whose path `oft lint` refuses a link.  A
    link AT such a directory is still one: rmtree would follow a link AT dev/stream."""
    removed_whole = tuple(entry for entry in INTERNAL if entry.endswith("/"))
    found = []
    for d, dirs, files in os.walk(root):
        rd = os.path.relpath(d, root)
        rd = "" if rd == "." else rd + os.sep
        found += [rd + n for n in dirs + files
                  if os.path.islink(os.path.join(d, n))
                  and not paths.ignored((rd + n).replace(os.sep, "/"))]
        dirs[:] = [x for x in dirs if not paths.ignored((rd + x).replace(os.sep, "/"))
                   and not (rd + x + "/").replace(os.sep, "/").startswith(removed_whole)]
    return sorted(found)


def tracked_ignored(tree):
    """The files git tracks at an ignored path (paths.ignored), which the checks above do not read: [] when the
    checkout is not a git work tree."""
    if not os.path.exists(tree.path(".git")):
        return []
    r = subprocess.run(["git", "-C", tree.root, "ls-files", "-z"], capture_output=True)
    if r.returncode:
        return ["git ls-files failed: %s" % r.stderr.decode("utf-8", "replace").strip()]
    return sorted(rel for rel in r.stdout.decode("utf-8", "surrogateescape").split("\0") if rel and paths.ignored(rel))


def public_same(root, tree):
    """The files of the checkout at root whose blob the tree-ish tree (public main's head H) holds at the same path:
    each regular file that git tracks there and that `git diff tree` does not name.  git diff compares tree with the
    files on disk, so a tracked file that differs on disk from its blob in tree, a mode change included, is named.  A
    file that git does not track is in no answer.  A ValueError when root is no git work tree, or git fails."""
    if not os.path.exists(os.path.join(root, ".git")):
        raise ValueError("%s is no git work tree" % root)
    answers = []
    diff = ("diff", "--name-only", "--no-renames", "-z", "--end-of-options", tree, "--")
    for args in (("ls-files", "-s", "-z"), diff):
        r = subprocess.run(["git", "-C", root, *args], capture_output=True)
        if r.returncode:
            raise ValueError("git %s failed: %s" % (args[0], r.stderr.decode("utf-8", "replace").strip()))
        answers.append([rec for rec in r.stdout.decode("utf-8", "surrogateescape").split("\0") if rec])
    tracked, changed = answers
    # `git ls-files -s`: <mode> <blob> <stage>\t<path>; a regular file's mode is 100644 or 100755
    files = {rec.split("\t", 1)[1] for rec in tracked if rec.split(" ", 1)[0] in ("100644", "100755")}
    return files - set(changed)


def _exceptions_unlisted(root, units):
    """{lint.EXCEPTIONS: its text in the checkout at root, without each fuzz target of units that the key lint.TAKEN_KEY
    lists}, as disclosure.search takes the text of a write.  Only the one block of text that yamlio.dump writes for the
    key goes, as a release writes it, so the search reads every other mention.  {} where the file is not there, is not
    UTF-8 or does not load, or where lint reads no list under the key: the search then reads all of it on disk."""
    try:
        text = facts.read_tree_file(root, lint.EXCEPTIONS).decode("utf-8")
        data = yamlio.load(text, lint.EXCEPTIONS)
    except (facts.BoundedFileError, UnicodeDecodeError, yamlio.YamlError):
        return {}
    if not isinstance(data, dict) or not lint.read_taken(data)[0]:
        return {}
    listed = data[lint.TAKEN_KEY]
    kept = [unit for unit in listed if unit not in units]
    return {lint.EXCEPTIONS: text.replace(yamlio.dump({lint.TAKEN_KEY: listed}), yamlio.dump({lint.TAKEN_KEY: kept}), 1)}


def tools_problems(tree, checkout=None):
    """Why tools/oft may not be published on its own, ahead of a release, as the runner image publishes a copy of it
    (.github/workflows/images.yml): [] when it may.  These are the rules of `oft release-tree` that reach a file under
    tools/oft: facts with an error, which may hide what is held back; and a file under tools/oft that discloses what
    facts.hold holds back, by its bytes or its path (disclosure.search, the release's own search), but for one list:
    the key lint.TAKEN_KEY of lint-exceptions.yaml may name a fuzz target of a project held whole that matches no held
    entry (disclosure.held_match), since a release lists there the folders that it took from the public repository
    (_exceptions_unlisted).  That each folder listed there is public, tools/publish/verify makes sure before a release,
    and not this check.  A held name under lint.REMOVED_KEY is a problem, since each step that writes that key leaves it
    out (removed_by_cut).  A file at an ignored path is a problem of its own here: the search does not read
    it, and a copy of the directory takes it whether or not git tracks it.  The facts are tree's; the tools/oft judged
    is checkout's (a directory, another checkout such as the public repository's), else tree's own."""
    rules.check(tree)
    if tree.errors:
        return ["the facts have an error, so what a release holds back is not known: %s" % e for e in tree.errors]
    root = tree.root if checkout is None else checkout
    tools = os.path.join(root, "tools")
    skip = [n for n in os.listdir(root) if n != "tools"]
    skip += ["tools/" + n for n in (os.listdir(tools) if os.path.isdir(tools) else []) if n != "oft"]
    try:
        held = facts.hold(tree)
        needles = disclosure.needles(tree, held)
    except facts.BoundedFileError as e:
        return ["a holding finding's evidence cannot be read within its cap, so what may not ship is not known: %s" % e]
    # the fuzz targets that disclosure.needles names for a project held whole
    whole = ("%s/%s" % (p, h) for p in held.whole
             for h in {*tree.projects[p].harnesses, *(e["name"] for e in tree.projects[p].entries())})
    units = {u for u in whole if not disclosure.held_match(u, sorted(held.entries))}
    exceptions = _exceptions_unlisted(root, units)
    out = ["%s names %s" % (rel, label)
           for rel, label in disclosure.search(root, needles, skip + list(exceptions), exceptions)]
    for d, dirs, files in os.walk(os.path.join(tools, "oft")):
        for name in sorted(dirs + files):
            rel = os.path.relpath(os.path.join(d, name), root).replace(os.sep, "/")
            if paths.ignored(rel):
                out.append("%s: an ignored path, so it is not read, and a copy of tools/oft takes it" % rel)
    return out


LINT_EXCEPTIONS = os.path.join("tools", "oft", "lint-exceptions.yaml")
# The packer's data files, which name a unit a row: the two in templates/ (pack.py says why both are there) and its
# sizing table, proof-times.tsv (pack.TABLE).  A row for a held project's fuzz target would say in the release that the
# target exists, which is the one thing a hold withholds, and a row for a unit the release does not carry weighs
# nothing there anyway.  So the cut writes them for the units it keeps: SWEEP_TIMES and PROOF_TIMES without the rows of
# the others, and CLUSTER_CHECKS, which this repository does not have, from the corpus check table (CORPUS_CHECKS, under
# dev/stream/, which the cut removes), since pack.cluster_checks reads the table here and the public repository has no
# table.  A tree with the packer and no table refuses, as a release whose sweep summary could name no standing check
# for any unit it leaves out.  No gate hashes any of the three, and keys.NOT_THE_CHECKER leaves each out of
# keys.checker, so the release's tools/oft hashes as this repository's does, no unit's key moves, and pack.py itself
# ships as it is.
PACK = os.path.join("tools", "oft", "pack.py")
SWEEP_TIMES = os.path.join("tools", "oft", "templates", "sweep-times.tsv")
PROOF_TIMES = os.path.join("tools", "oft", "proof-times.tsv")
CLUSTER_CHECKS = os.path.join("tools", "oft", "templates", "cluster-checks.tsv")
# The paths at or under an entry of INTERNAL that the cut reads to write a file of K, the release: CORPUS_CHECKS, from
# which cut_pack_data writes CLUSTER_CHECKS, and tools/publish/public-before-hold.tsv (disclosure.PUBLIC_BEFORE_HOLD),
# whose unit rows name the fuzz targets of a project held whole that a public release carried before the hold.  When a
# project is held whole, disclosure.needles reads that record and makes no needle of a fuzz target that a unit row names
# (one with facts that private_harnesses does not hold), so the key removed_by_cut of K's tools/oft/lint-exceptions.yaml
# lists such a fuzz target when the cut removes its whole proofs folder; with no row, the needles hold its name and the
# key leaves it out (removed_by_cut; overlay_oft's removed_names reads the same rows for a platform tree's value of the
# key).  The cut removes each of them, and yet a change of one alone can change K, so the release checks' plan compares
# the two checks cuts for it (tools/publish/release_checks.py reaches_k).  The plan reads this list from this file's
# syntax tree, as text, never importing it, as the one assignment of a literal tuple of strings, as it reads INTERNAL.
# A path there that the cut reads only to decide whether it stops (approvals.yaml among them) writes no file of K and is
# not listed; pr.yml's name scan step lists every path there that the cut reads, in a CUT_INPUTS of its own
# (.github/scripts/pr/lint-binscan.sh).  CORPUS_CHECKS is read from this list, so the two cannot drift apart.
CUT_INPUTS = ("dev/stream/data/corpus-checks.tsv", "tools/publish/public-before-hold.tsv")
CORPUS_CHECKS = os.path.join(*CUT_INPUTS[0].split("/"))


def _rows_kept(tree, rel, columns, keep, gone):
    """The text of the table at rel, whose header is `columns`, with every line as written but the rows of the units
    not in `keep`, each of which it adds to `gone`; None when no row goes.  pack.table_lines reads it, so a table with
    no such header or a row of another field count is a ValueError."""
    with open(tree.path(rel), encoding="utf-8") as f:
        text = f.read()
    out = []
    for line, cells in pack.table_lines(text, columns, rel):
        if cells is None or cells[0] in keep:
            out.append(line)
        else:
            gone.add(cells[0])
    return None if "".join(out) == text else "".join(out)


def cut_pack_data(tree, keep):
    """({path: text}, the units dropped): the packer's data files as the release has them, for `keep`, the units the cut
    carries.  CLUSTER_CHECKS always: one row for each unit of `keep` with a `pass` row in the tree's corpus check table
    (pack.corpus_cluster_checks: the last one), sorted by unit.  SWEEP_TIMES and PROOF_TIMES each when it changes: every
    line as written but the rows of the units not in `keep`.  The units dropped are those not in `keep` that have a
    reading, a size or a `pass` row.  The cut stops here rather than ship rows nobody filtered on a tree with no corpus
    check table, a table the packer cannot read, and a sweep-times file or a sizing table that is not there or that the
    packer cannot read row by row (pack.read_sweep_times and pack.sweep, pack.table_lines and pack.load).  None when
    there is no pack.py, so no packer to read any of them."""
    if not os.path.isfile(tree.path(PACK)):
        return None
    if not os.path.isfile(tree.path(CORPUS_CHECKS)):
        raise ValueError("%s: no corpus check table, which the release's %s is written from"
                         % (CORPUS_CHECKS, CLUSTER_CHECKS))
    kept, gone = [], set()
    for row in pack.corpus_cluster_checks(tree.path(CORPUS_CHECKS)):
        if row[0] in keep:
            kept.append(row)
        else:
            gone.add(row[0])
    writes = {CLUSTER_CHECKS: pack.cluster_checks_text(kept)}
    pack.sweep(pack.read_sweep_times(tree.path(SWEEP_TIMES)))
    readings = _rows_kept(tree, SWEEP_TIMES, pack.SWEEP_TIMES_COLUMNS, keep, gone)
    sizes = _rows_kept(tree, PROOF_TIMES, pack.TABLE_COLUMNS, keep, gone)
    pack.load(tree.path(PROOF_TIMES))
    writes.update((rel, text) for rel, text in ((SWEEP_TIMES, readings), (PROOF_TIMES, sizes)) if text is not None)
    return writes, sorted(gone)


# The build cluster's readings (pack.CLUSTER_TIMES_TSV), which name a unit per row as the packer's data files do and
# are cut for the same reason: the cut writes the file without the rows of the units it does not carry.  It
# reads the file with the packer's reader (pack.cluster_lines), so a line that is neither a comment, the header nor a
# reading stops the cut rather than ship rows nobody filtered.
CLUSTER_TIMES = os.path.join("tools", "oft", "templates", "cluster-times.tsv")


def cut_cluster_times(tree, keep):
    """(text, the units dropped): tools/oft/templates/cluster-times.tsv without each row whose unit is not in `keep`,
    the units the cut carries; its comments and its header stay as written.  A line pack.cluster_lines refuses is a
    ValueError.  None when no row is dropped, or the tree has no such file."""
    p = tree.path(CLUSTER_TIMES)
    if not os.path.isfile(p):
        return None
    with open(p, encoding="utf-8", newline="") as f:
        lines = pack.cluster_lines(f.read(), CLUSTER_TIMES)
    out, gone = [], []
    for line, cells in lines:
        if cells is None or cells[0] in keep:
            out.append(line)
        else:
            gone.append(cells[0])
    return ("".join(out), sorted(set(gone))) if gone else None


# analyses/failure-handlers/failure_handlers.tsv, the table of the fuzz targets whose failure_handlers is none: one
# row a unit (its project and harness columns), which facts.py writes for a private project's fuzz targets too.  The
# cut takes out the rows of the units the tree has and the release does not carry, and every row of a project held
# back whole, whether the tree still has that fuzz target or not (facts.py never removes a row): such a row would name
# in the release the project, its fuzz target and the evidence read from its private source.  A row of a unit the
# tree no longer has, of a project that ships, stays, as it always has.  The table is read as the publication gate
# (tools/publish/verify, handler_rows_held) reads it, records split at every line break, and the cut refuses what the
# gate would refuse, so a tree the cut accepts makes a release the gate accepts.
HANDLERS = os.path.join("analyses", "failure-handlers", "failure_handlers.tsv")
HANDLERS_HEADER = "project\tharness\t"


def cut_handler_rows(tree, withheld, hidden):
    """(text, the units dropped): failure_handlers.tsv without each row whose unit (project/harness, its first two
    columns) is in `withheld`, the units of the tree the cut does not carry, or whose project is in `hidden`, the
    projects held back whole.  The header stays.  A table that stops looking like one stops the cut rather than
    ship rows nobody filtered (ValueError): a header that is not HANDLERS_HEADER, a line break other than LF, or a
    line whose first column is not a project name (schema's project-name) or that has no harness.  None when no row is
    dropped."""
    p = tree.path(HANDLERS)
    if not os.path.isfile(p):
        return None
    with open(p, encoding="utf-8", newline="") as f:
        text = f.read()
    breaks = sorted({c for c in text if c != "\n" and c.splitlines() == [""]})
    if breaks:
        raise ValueError("%s: line breaks other than LF: %s" % (HANDLERS, ", ".join("U+%04X" % ord(c) for c in breaks)))
    lines = text.splitlines(True)
    if not lines or not lines[0].startswith(HANDLERS_HEADER):
        raise ValueError("%s:1: the header is not %r" % (HANDLERS, HANDLERS_HEADER + "..."))
    out, gone = [lines[0]], []
    for n, line in enumerate(lines[1:], 2):
        project, harness = (line.rstrip("\n").split("\t") + ["", ""])[:2]
        if not PROJECT_NAME.fullmatch(project) or not harness:
            raise ValueError("%s:%d: %r is no row naming a unit" % (HANDLERS, n, line.strip()[:80]))
        if project in hidden or "%s/%s" % (project, harness) in withheld:
            gone.append("%s/%s" % (project, harness))
        else:
            out.append(line)
    return ("".join(out), sorted(set(gone))) if gone else None


# AGENTS.md, what an agent reads first
AGENTS = "AGENTS.md"
# The build files of the Buck2 build, by the name of the file, in any folder but those of OUTSIDE_THE_BUILD, by
# fnmatch: BUCK, PACKAGE and BUCK_TREE, its build files, and each .bzl file, its Starlark modules.  The cut takes the
# marked blocks out of each: what a release may leave out (an internal test file of
# tools/oft/tests/, an internal target of the root's BUCK) is written inside marked blocks, so that the copy a release
# keeps names none of it.  They are Starlark, whose comments start with #, so each marker line in them is a comment
# line, and the strip passes the parse guard (_starlark_lost).  A build file the release keeps names no
# path the cut removes for what only this repository has and none under the facts' folders (build_file_names), in
# every run, lint's among them.  A literal tuple of strings, since tools/publish/verify reads it from this file's syntax
# tree, as it reads INTERNAL.
MARKED_BUILD_FILES = ("BUCK", "PACKAGE", "BUCK_TREE", "*.bzl")
# The folders whose files are no file of the build, in the form of INTERNAL_PATTERNS: a project's folder, projects/<p>/,
# since a fuzz target's upstream sources under source/ can hold build files of their own, and the cut removes the
# project's build file, projects/<p>/BUCK (WRITTEN_AGAIN_PATTERNS).  A literal tuple of strings, since
# tools/publish/verify reads it from this file's syntax tree, as it reads MARKED_BUILD_FILES.
OUTSIDE_THE_BUILD = ("projects/*",)
# OUTSIDE_THE_BUILD as one pattern of the start of a path, through the / after the folder
_OUTSIDE_THE_BUILD = re.compile("(?:%s)/" % _patterns(OUTSIDE_THE_BUILD))
# Buck2's configuration, by name in any folder but a project's: no Starlark and no marked block, but its values name
# labels and paths, which the guard of what a file names reads (build_file_names, build_file_guards)
CONFIG = ".buckconfig"
# The other files of the build, which hold no marked block, so that a marker line in one that the release keeps stops
# the cut (build_marker_lines), as one in a file under .github/ does: Buck2's configuration and its
# marker of the project's root, by name in any folder but a project's, and every file under the build's own folders
# but a build file (the wrapper, the generator, a step module of a shipped workflow)
MARKER_FREE_NAMES = (CONFIG, ".buckroot")
MARKER_FREE_FOLDERS = ("buck2/", "workflow_steps/")
# MARKED_BUILD_FILES as one pattern of a file's name, as fnmatch.fnmatchcase reads each, for the listing of the tree
_MARKED_NAME = re.compile("|".join("(?:%s)" % fnmatch.translate(p) for p in MARKED_BUILD_FILES))


def is_build_file(rel):
    """Whether rel, a path relative to the tree's root with / between its parts, is a build file of
    MARKED_BUILD_FILES, by its name, outside the folders of OUTSIDE_THE_BUILD, whose marked blocks the cut takes out,
    and which the guard of what a build file names reads (build_file_names)."""
    return _MARKED_NAME.match(rel.rsplit("/", 1)[-1]) is not None and not _OUTSIDE_THE_BUILD.match(rel)


def _marker_free(rel):
    """Whether rel is a file of the build that holds no marked block (MARKER_FREE_NAMES, MARKER_FREE_FOLDERS), outside
    the folders of OUTSIDE_THE_BUILD."""
    return not is_build_file(rel) and not _OUTSIDE_THE_BUILD.match(rel) and (
        rel.rsplit("/", 1)[-1] in MARKER_FREE_NAMES or rel.startswith(MARKER_FREE_FOLDERS))


def _is_config(rel):
    """Whether rel is Buck2's configuration (CONFIG), by its name."""
    return rel.rsplit("/", 1)[-1] == CONFIG


def _gone_test(gone):
    """A test of whether a path, with / between its parts, is at or under a path of gone (paths with / or os.sep, a
    folder with or without its trailing /), that costs one set lookup a part of the path; _under tests one path so."""
    tops = {t.replace(os.sep, "/").rstrip("/") for t in gone}

    def under(rel):
        parts = rel.split("/")
        return any("/".join(parts[:i]) in tops for i in range(1, len(parts) + 1))
    return under


# The folders that hold no file of the build that the walk of _listed must find: a fuzz target's folder, in a project's
# folder, where only the project's build file counts (OUTSIDE_THE_BUILD, CUT_PATTERNS), and which together hold
# nearly every file of the tree, and jj's own store, which no commit holds
_NO_BUILD_FILES = re.compile(r"(?:%s)/[^/]+|\.jj" % _patterns(OUTSIDE_THE_BUILD))
# What each path that _listed can name (_of_the_build, CUT_PATTERNS) ends with: what follows the last * of each
# name of MARKED_BUILD_FILES and MARKER_FREE_NAMES and of each pattern of CUT_PATTERNS (a file under
# MARKER_FREE_FOLDERS may end with anything), a test that costs one call a path where the index holds 453,000 on main;
# None where such a tail holds a glob of its own, which the test would not read
_LISTED_ENDS = tuple(p.rsplit("*", 1)[-1] for p in MARKED_BUILD_FILES + MARKER_FREE_NAMES + CUT_PATTERNS)
_LISTED_ENDS = None if any(c in e for e in _LISTED_ENDS for c in "?[") else _LISTED_ENDS


def _listed(tree, under):
    """The files of the tree that build_files and _cut_pattern_files can name (_of_the_build, or a pattern of
    CUT_PATTERNS), where its caller gives the plan no list, as the name scan step and `oft release-tree` do: in a
    git checkout each such path of git's index (git ls-files), no untracked file among them, which no commit of the
    tree holds; elsewhere each such file of a walk that enters no directory at or under a path of under (a _gone_test),
    so that it lists nothing of INTERNAL, no directory of _NO_BUILD_FILES, no symbolic link to a directory, which it
    lists as a file, as lint.walk does, and none at a path that paths.ignored names.  A pathspec that has git choose the
    paths takes 0.8 s in a pod, where its whole list and _LISTED_ENDS take 0.35 s.  lint.IndexUnreadable when git will
    not read the checkout's index."""
    def named(rel):
        return ((_LISTED_ENDS is None or rel.endswith(_LISTED_ENDS) or rel.startswith(MARKER_FREE_FOLDERS))
                and (_of_the_build(rel) or _CUT_PATTERN.fullmatch(rel) is not None))

    if os.path.exists(os.path.join(tree.root, ".git")):
        try:
            r = subprocess.run(["git", "-C", tree.root, "ls-files", "-z", "--cached"], capture_output=True)
        except OSError as e:
            raise lint.IndexUnreadable(str(e)) from None
        if r.returncode != 0:
            raise lint.IndexUnreadable("git could not read the index of %s" % tree.root)
        return sorted(p for p in r.stdout.decode().split("\0") if p and named(p))
    walked = []
    for d, dirs, files in os.walk(tree.root):
        rel_d = os.path.relpath(d, tree.root).replace(os.sep, "/")
        prefix = "" if rel_d == "." else rel_d + "/"
        linked = [x for x in dirs if os.path.islink(os.path.join(d, x))]
        dirs[:] = [x for x in dirs if x not in linked and not under(prefix + x) and not paths.ignored(prefix + x)
                   and not _NO_BUILD_FILES.fullmatch(prefix + x)]
        walked += [rel for rel in (prefix + f for f in files + linked) if named(rel) and not paths.ignored(rel)]
    return walked


def _of_the_build(rel):
    """Whether rel is named as a file of the build: a build file (is_build_file) or one that holds no marked block
    (_marker_free)."""
    return is_build_file(rel) or _marker_free(rel)


def build_files(tree, gone, listed):
    """The files of the Buck2 build that the release keeps, sorted: each file of listed that _of_the_build names.
    listed is the tree's files as lint.walk lists them (in a git checkout the tracked files and the untracked ones
    .gitignore does not exclude, elsewhere every file, none at a path that paths.ignored names), or those of them that
    _listed gives, so an uncommitted build file is cut too.  None at or under a path of gone, the paths the cut removes
    (INTERNAL, a held project's folder, a proofs folder that goes whole, a finding), and no symbolic link: the release
    carries none of it."""
    under = _gone_test(gone)
    found = [rel for rel in (r.replace(os.sep, "/") for r in listed) if _of_the_build(rel) and not under(rel)]
    return sorted(rel for rel in found if not os.path.islink(tree.path(rel)) and os.path.isfile(tree.path(rel)))


def _cut_pattern_files(tree, gone, listed):
    """The files of listed (as build_files reads it) that a pattern of CUT_PATTERNS matches, which the cut
    removes, sorted: none at or under a path of gone, which goes with its folder (a held project's build file)."""
    under = _gone_test(gone)
    return sorted(rel for rel in (r.replace(os.sep, "/") for r in listed)
                  if _CUT_PATTERN.fullmatch(rel) and not under(rel) and os.path.lexists(tree.path(rel)))


def strip_internal_blocks(text):
    """text without each marked block of a file the cut takes them out of (cut_marked_blocks).  A block is text
    for this repository only; it runs from a line that holds BEGIN-INTERNAL (a start) through the next line that holds
    END-INTERNAL (an end), in those capitals, anywhere in the line.  The text is split at every line break that
    str.splitlines knows, and each removed line goes with its own line ending, so an end line that is the last line with
    no line ending goes too, and a text that is one block only gives "".  Every other line stays as it is.  A marker
    line with no partner is a ValueError: a line that holds both texts, a start inside a block, an end outside one, or a
    start never ended.  The reading is line for line that of agents_md_cut_ok in tools/publish/verify and must stay so,
    for a tree the cut accepts must make files that the publication gate accepts; AgentsMdCut in
    tools/publish/tests/test_verify.py runs both on the same texts to hold the two equal."""
    kept, start = [], None   # start: the line number of the start of the open block, None outside a block
    for n, line in enumerate(text.splitlines(True), 1):
        begins, ends = "BEGIN-INTERNAL" in line, "END-INTERNAL" in line
        if begins and ends:
            raise ValueError("line %d holds both BEGIN-INTERNAL and END-INTERNAL" % n)
        if begins:
            if start is not None:
                raise ValueError("line %d starts a block inside the block that line %d starts" % (n, start))
            start = n
        elif ends:
            if start is None:
                raise ValueError("line %d ends a block that no line starts" % n)
            start = None
        elif start is None:
            kept.append(line)
    if start is not None:
        raise ValueError("line %d starts a block that no line ends" % start)
    return "".join(kept)


# tokenize's tokens of an f-string, from Python 3.12; before it, tokenize gives an f-string as one STRING
_FSTRING_START = getattr(tokenize, "FSTRING_START", None)
_FSTRING_END = getattr(tokenize, "FSTRING_END", None)


def _adjacent_strings(text):
    """Whether text, which parses, holds two string literals side by side (nothing but line breaks and comments
    between them), which Python joins into one and Starlark refuses.  An f-string is one string literal: from Python
    3.12, tokenize gives it as the tokens from an FSTRING_START to its FSTRING_END, and f-strings nest."""
    prev, depth = None, 0
    for tok in tokenize.generate_tokens(io.StringIO(text).readline):
        kind = tok.type
        if kind == _FSTRING_START:
            depth += 1
        elif kind == _FSTRING_END:
            depth -= 1
            kind = tokenize.STRING
        if depth or kind in (tokenize.NL, tokenize.COMMENT):
            continue
        if kind == tokenize.STRING and prev == tokenize.STRING:
            return True
        prev = kind
    return False


def _loaded(module):
    """The names that the load statements of module bind (a positional name after the file, or the name of a
    keyword)."""
    names = set()
    for node in module.body:
        call = node.value if isinstance(node, ast.Expr) else None
        if isinstance(call, ast.Call) and isinstance(call.func, ast.Name) and call.func.id == "load":
            names |= {a.value for a in call.args[1:] if isinstance(a, ast.Constant) and isinstance(a.value, str)}
            names |= {k.arg for k in call.keywords if k.arg}
    return names


# the nodes that open a scope of their own, whose names bind in it and not in the scope around them
_SCOPES = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp,
           ast.GeneratorExp)


def _bound(body):
    """The names that body, the statements of one scope, binds in that scope: each name it assigns, a target of a for
    or a with among them, and the name of each def, but none inside a def, a lambda or a comprehension (_SCOPES)."""
    names, todo = set(), list(body)
    while todo:
        node = todo.pop()
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            names.add(node.name)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            names.add(node.id)
        elif not isinstance(node, _SCOPES):
            todo += ast.iter_child_nodes(node)
    return names


def _unbound_uses(module, names):
    """Each of names that module uses where no scope binds it: at its top level, or in a def, a lambda or a
    comprehension (_SCOPES) whose own scope and each scope around it bind none of that name.  Every part of a def but
    its body (its defaults, the annotation of each parameter and of its return, its decorators) and a comprehension's
    first iterable are read in the scope around them, as Python reads them; each other part, in its own scope.  The
    walk keeps its own list of nodes, so that a long chain of operators costs no Python stack."""
    found, todo = set(), [(module, ())]
    while todo:
        node, scopes = todo.pop()
        if isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Load) and node.id in names and not any(node.id in s for s in scopes):
                found.add(node.id)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            a = node.args
            params = {x.arg for x in a.posonlyargs + a.args + a.kwonlyargs + [x for x in (a.vararg, a.kwarg) if x]}
            body = node.body if isinstance(node.body, list) else [node.body]
            inner = scopes + (frozenset(params | _bound(body)),)
            ids = {id(n) for n in body}
            todo += [(n, inner if id(n) in ids else scopes) for n in ast.iter_child_nodes(node)]
        elif isinstance(node, _SCOPES):
            gens = node.generators
            inner = scopes + (frozenset(n.id for g in gens for n in ast.walk(g.target) if isinstance(n, ast.Name)),)
            first = gens[0].iter
            todo += [(first, scopes)] + [(n, inner) for g in gens for n in ast.iter_child_nodes(g) if n is not first]
            todo += [(n, inner) for n in ast.iter_child_nodes(node) if not isinstance(n, ast.comprehension)]
        else:
            todo += [(n, scopes) for n in ast.iter_child_nodes(node)]
    return found


def _starlark_lost(text, cut):
    """Why cut, the strip of text, a build file of MARKED_BUILD_FILES, is refused, or None: the parse guard, which is
    three refusals of what a strip can break where text was whole.  The strip does not parse (ast.parse: Starlark's
    syntax is a part of Python's); it holds two string literals side by side where text holds none (_adjacent_strings:
    Python joins them, Starlark refuses them); or it uses, where no scope of it binds the name, a name that a load of
    text binds and no load of the strip does, so that the strip removed the load or the part of it that binds the name
    (_unbound_uses: a binding of the top level, a kept load among them, binds the name everywhere, and one inside a
    def, a lambda or a comprehension only there).  Any other text that Buck2 cannot load is left to the public build,
    which loads each build file.  A text that does not parse is not refused here, since its strip is no worse."""
    try:
        source = ast.parse(text)
    except Exception:   # SyntaxError, ValueError for a NUL byte, RecursionError for a very deep text
        return None
    try:
        module = ast.parse(cut)
    except Exception:
        return "without its marked blocks it does not parse, as it does with them, so Buck2 cannot read it"
    if _adjacent_strings(cut) and not _adjacent_strings(text):
        return ("without its marked blocks it holds two string literals side by side, which Starlark refuses (Python "
                "joins them)")
    lost = _loaded(source) - _loaded(module) - _bound(module.body)
    lost = sorted(_unbound_uses(module, lost)) if lost else []
    if lost:
        return ("without its marked blocks it uses %s, which only a load in a marked block binds, so Buck2 cannot "
                "resolve it" % ", ".join(lost))
    return None


def cut_marked_blocks(tree, rel):
    """The file rel of tree, AGENTS or a build file of is_build_file, as the release has it
    (strip_internal_blocks), or None when there is nothing to write: no regular file there, or a file with no marked
    block, whatever its bytes.  A link there is not read (checkout_links has refused it already).  The file is read as
    bytes and decoded as UTF-8 with surrogateescape, as agents_md_cut_ok reads it, so a line break other than LF stays
    as it is.  A ValueError, whose text the caller prefixes with rel, when strip_internal_blocks refuses the text,
    whether or not the file holds a whole block; and, when it holds one, for a build file a line that holds
    BEGIN-INTERNAL or END-INTERNAL and is no comment line (spaces, then `#`; a tab is no space here, and text after the
    word is allowed, so a marker line may say why), for every file a text that is not UTF-8, which the cut cannot write
    (the N of its `byte N` is the offset, counted from 0, of the first byte that is not UTF-8), and for a build file a
    strip that trips the parse guard (_starlark_lost).  Those three run after the return of None: once
    strip_internal_blocks accepts a text, each of its marker lines is in a block, so a marker line that is no comment
    line is a block's, and a file with no marker line meets none of them (its Starlark is not read). Each of these is
    about the text alone, so it stops lint's plan too; what a build file names is judged apart from them
    (build_file_names)."""
    p = tree.path(rel)
    if not os.path.isfile(p) or os.path.islink(p):
        return None
    with open(p, "rb") as f:
        data = f.read()
    text = data.decode("utf-8", "surrogateescape")
    cut = strip_internal_blocks(text)
    if cut == text:
        return None
    build = is_build_file(rel)
    if build:
        for n, line in enumerate(text.splitlines(True), 1):
            word = next((w for w in ("BEGIN-INTERNAL", "END-INTERNAL") if w in line), None)
            if word is not None and not line.lstrip(" ").startswith("#"):
                raise ValueError("line %d holds %s and is not a comment line (spaces, then #), as each marker line "
                                 "of a build file must be" % (n, word))
    try:
        data.decode("utf-8")
    except UnicodeDecodeError as e:
        raise ValueError("it holds a marked block and is not UTF-8 text (byte %d), so the cut cannot write it"
                         % e.start) from None
    lost = _starlark_lost(text, cut) if build else None
    if lost is not None:
        raise ValueError(lost)
    return cut


# The directory of the workflows, their scripts and the local actions
GITHUB = ".github"
MARKER_WORDS = ("BEGIN-INTERNAL", "END-INTERNAL")


def github_marker_lines(tree, gone):
    """Each marker line of a file under GITHUB that the release keeps, as the cut's stop names it ("<file>: line N
    ..."), by path and then by line: [] when there is none.  The cut takes the marked blocks out of AGENTS.md and the
    build files of MARKED_BUILD_FILES alone (cut_marked_blocks), so a block in a workflow or a local action would ship
    whole.  A marker line is one that, with its line ending and the spaces and tabs before it taken off, begins with #,
    and whose text after its leading #, spaces and tabs begins with BEGIN-INTERNAL or END-INTERNAL, in those capitals:
    `# BEGIN-INTERNAL` and `  #END-INTERNAL` count, and so does `# BEGIN-INTERNAL: why`.  A line where the word comes
    later does not count, so prose about the marker lines (`# the lines # BEGIN-INTERNAL and ...`) may stand in any
    file; nor does the word after code on its line, or in other capitals.  A file at or under a path of gone, the paths
    the cut removes, is not read, and no symbolic link is: os.walk descends into no link to a directory."""
    top, under = tree.path(GITHUB), _gone_test(gone)
    if not os.path.isdir(top) or os.path.islink(top):
        return []
    found = []
    for d, dirs, files in os.walk(top):
        dirs.sort()
        for name in sorted(files):
            p = os.path.join(d, name)
            rel = os.path.relpath(p, tree.root).replace(os.sep, "/")
            if under(rel) or os.path.islink(p) or not os.path.isfile(p):
                continue
            found += ["%s: line %d is a marker line (%s), which no file under %s/ that the release keeps may hold, as "
                      "the cut takes no marked block out of it" % (rel, n, word, GITHUB)
                      for n, word in _marker_lines(p)]
    return found


def _marker_lines(p, html=False, semicolon=False):
    """[(line number, word)] of each marker line of the file at p, as github_marker_lines and build_marker_lines read
    one: a comment line whose comment begins with a word of MARKER_WORDS; where html, a line that begins with `<!--`
    and then, after spaces and tabs, such a word (AGENTS.md's form of a marker line); and where semicolon, a comment
    line of `;` (Buck2's configuration takes both `#` and `;`).  The file is read as bytes, decoded as UTF-8 with
    surrogateescape, as cut_marked_blocks reads, and split at every line break that str.splitlines knows."""
    with open(p, "rb") as f:
        text = f.read().decode("utf-8", "surrogateescape")
    found = []
    for n, line in enumerate(text.splitlines(), 1):
        comment = line.lstrip(" \t")
        if comment.startswith("#") or semicolon and comment.startswith(";"):
            rest = comment.lstrip("#; \t" if semicolon else "# \t")
        else:
            rest = comment[4:].lstrip(" \t") if html and comment.startswith("<!--") else ""
        word = next((w for w in MARKER_WORDS if rest.startswith(w)), None)
        if word is not None:
            found.append((n, word))
    return found


def build_marker_lines(tree, builds):
    """[(path, what)] of each marker line (_marker_lines, AGENTS.md's form too, and a `;` comment in a .buckconfig) of
    a file of builds (build_files) that holds no marked block (_marker_free), what in the cut's words, by path and then
    by line: [] when there is none.  The cut takes no marked block out of such a file, so a block there would ship
    whole."""
    return [(rel, "line %d is a marker line (%s), which a file of the build other than %s may not hold, as the cut "
                  "takes no marked block out of it" % (n, word, ", ".join(MARKED_BUILD_FILES)))
            for rel in builds if _marker_free(rel)
            for n, word in _marker_lines(tree.path(rel), html=True, semicolon=_is_config(rel))]


# a quoted run of one line with no backslash and no quote of its own kind in it: a string of a Starlark text that
# ast.parse refuses (_strings)
_QUOTED = re.compile(r"([\"'])((?:(?!\1)[^\\\n])*)\1")
# a Buck2 label: whatever stands before its //, no `/` or place where words split (a cell's name, a load's `@`, a
# mapping's `target:`), which the guard does not read, the folder after it, read from the root, and an optional :<name>
# of a target or a file
_LABEL = re.compile(r"[^\s(),/]*//([^:\s]*)(?::(\S+))?")
# where a string or a comment splits into words: white space, and the parentheses and commas of a command
# (`$(exe //x:y)`) or a query (`deps(//x:y)`, `kind(rule, //x/...)`)
_WORD_SPLIT = re.compile(r"[\s(),]+")
# what may wrap a word, such as the brackets of a list or the backticks of a code span, and is no part of a path; and
# what may end it, the `.` of a sentence and the `:` before a list (a word's first `.` may begin a path: .buckconfig)
_WORD_WRAP = "()[]{}\"',;`"
_WORD_END = ".:"
# a command line's option before a path: `--config=//x:y`, `name=//x:y`, Buck2's `-c section.key=x/y`, and the
# `section.key=` of a .buckconfig line written with no blank
_OPTION = re.compile(r"^-*[A-Za-z_][\w.-]*=")
# the marks of a line's form that come off the front of each of its words too, as Buck2 reads past them: a Starlark
# comment's `#`, and in .buckconfig a comment's `#` and the `=` before a value, since Buck2 splits each line at its
# first `=` and trims both sides (a comment's `;` is in _WORD_WRAP).  A string's words keep a leading `#`
_COMMENT_MARKS = "#"
_CONFIG_MARKS = "#="


def _joined_runs(module):
    """The strings that the `+` chains of module join: each `+` whose operands are string literals or such `+` alone,
    as one string, and each run of two or more string literals next to each other in a chain, joined as one string.
    An f-string of string literals alone (f"buck2/") is a string literal here.  `+` groups from the left, so the run of
    `x + "a" + "b"` is no `+` of its own in the syntax tree, while the first two literals of `"a" + "b" + "c"` are one.
    A `+` of literals that is the left operand of another starts at the same operand, and only the widest `+` of
    literals that starts at an operand is read, since reading each would read a chain of n literals n times, each as
    long as the chain.  A `+` of literals as a right operand stands in brackets, which Python's parser nests at most
    200 deep.  Each chain is read whole, from its first `+`, with a list of its own and not by recursion, so that a long
    chain costs no Python stack.  Each string of a chain is given once."""
    def add(n):
        return isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add)

    def literal(n):
        if isinstance(n, ast.JoinedStr) and all(isinstance(v, ast.Constant) for v in n.values):
            return "".join(v.value for v in n.values)
        return n.value if isinstance(n, ast.Constant) and isinstance(n.value, str) else None

    inner = {id(c) for n in ast.walk(module) if add(n) for c in (n.left, n.right) if add(c)}
    found = []
    for chain in ast.walk(module):
        if not add(chain) or id(chain) in inner:
            continue
        # the value of each operand in its order (None for one that is no string literal), the range of operands of
        # each node that literals alone make, each `+` after its operands, and the end of the widest `+` of literals
        # alone that starts at each operand, moved last as it widens, so that the strings follow the order of their `+`
        values, span, ends, todo = [], {}, {}, [(chain, False)]
        while todo:
            n, read = todo.pop()
            if not add(n):
                values.append(literal(n))
                span[id(n)] = (len(values) - 1, len(values)) if values[-1] is not None else None
            elif not read:
                todo += [(n, True), (n.right, False), (n.left, False)]
            elif span[id(n.left)] and span[id(n.right)]:
                span[id(n)] = (span[id(n.left)][0], span[id(n.right)][1])
                ends.pop(span[id(n)][0], None)
                ends[span[id(n)][0]] = span[id(n)][1]
            else:
                span[id(n)] = None
        strings, run = ["".join(values[start:end]) for start, end in ends.items()], []
        for v in values + [None]:
            if v is not None:
                run.append(v)
                continue
            if len(run) > 1:
                strings.append("".join(run))
            run = []
        found += dict.fromkeys(strings)
    return found


def _strings(text):
    """(strings, comments) of text, Starlark.  strings: each str constant of its syntax tree (ast.parse), and each `+`
    of them and each run of them in a `+` chain as one string (_joined_runs), since `".buckconfig" + ".local"` names
    the file whole; comments: the text of each comment (tokenize).  Where text does not parse, each quoted run of
    _QUOTED, each run of them joined by `+`, and the text after the first # of each line."""
    try:
        module = ast.parse(text)
        comments = [t.string for t in tokenize.generate_tokens(io.StringIO(text).readline)
                    if t.type == tokenize.COMMENT]
    except Exception:   # SyntaxError, ValueError for a NUL byte, RecursionError, tokenize.TokenError
        runs, found = [], []
        for m in _QUOTED.finditer(text):
            if runs and re.fullmatch(r"\s*\+\s*", text[runs[-1][-1].end():m.start()]):
                runs[-1].append(m)
            else:
                runs.append([m])
            found.append(m.group(2))
        found += ["".join(m.group(2) for m in run) for run in runs if len(run) > 1]
        return found, [line.split("#", 1)[1] for line in text.splitlines() if "#" in line]
    constants = [n.value for n in ast.walk(module) if isinstance(n, ast.Constant) and isinstance(n.value, str)]
    return constants + _joined_runs(module), comments


def _words(s, every=False, marks=""):
    """Each word of s, a string or a comment, split at white space and at `(`, `)` and `,` (_WORD_SPLIT), without what
    wraps it (_WORD_WRAP) and each leading character of marks (_COMMENT_MARKS, _CONFIG_MARKS), an option before it
    (_OPTION), and after it a `.` or `:` (_WORD_END) before and after what wraps it, but the `...` that ends a target
    pattern, that holds / or begins with `:`: a label or a path inside a command, a query or a sentence; with every,
    each word that is left, as a line of .buckconfig is read.  So each word's leading `#`s come off in a comment, and
    its leading `#`s and `=` in a line of .buckconfig, so that the path of `#buck2/x`, of `y = 1 #.legion` and of
    `x =.legion` is read; a string's words keep a leading `#`, which is text there, as in `#fff`.  The end is taken off
    in those three steps, not as long as it lasts, so that the label `//projects/{}:{}` of a format string keeps its
    placeholder `{}`."""
    out, lead = [], _WORD_WRAP + marks
    for w in _WORD_SPLIT.split(s):
        w = _OPTION.sub("", w.lstrip(lead), count=1).lstrip(lead)
        head = w.rstrip(_WORD_END).rstrip(_WORD_WRAP).rstrip(_WORD_END)
        if head.endswith("/") and w[len(head):].startswith("..."):
            head += "..."
        if head and (every or "/" in head or head.startswith(":")):
            out.append(head)
    return out


def _readings(folder, s, plain):
    """The paths, from the tree's root, that s, a string or a word of a build file in folder, may name: a label
    `<what stands before>//<folder>[:<name>]` its folder, <folder>/<name> (the name of the label `//<folder>` is its
    folder's last part) and its package's build file <folder>/BUCK, read from the root whatever stands before its //,
    a target pattern's `...` kept as a part; `:<name>` <name> in folder; any other string, and a label with text
    before its //, which may be a path's own (`buck2//internal/x`), but an absolute path, itself read from each folder
    of plain ("" the root).  Each is joined and then normalised, `.` and `..` resolved; none that is the root or leads
    out of the tree."""
    label = _LABEL.fullmatch(s)
    if label:
        target = label.group(1).strip("/")
        name = label.group(2) or posixpath.basename(target)
        found = [target, posixpath.join(target, name) if name else "", posixpath.join(target, "BUCK")]
    elif s.startswith(":"):
        found = [posixpath.join(folder, s[1:])]
    else:
        found = []
    if not s.startswith(("/", ":")) and "\n" not in s:
        found += [posixpath.join(base, s) for base in plain]
    return [p for p in dict.fromkeys(posixpath.normpath(p) for p in found if p)
            if p not in (".", "..") and not p.startswith("../")]


# The folders of the facts: of the projects and their units, the findings, the proofs, counterexamples and patches of
# the old layout, and the notes.  A kept build file or .buckconfig outside a project's folder names no path under one
# whose first part below the folder is a name, outside a marked block (build_file_names): every file that the facts
# make the cut remove lies under one of them, so the guard turns on no hold, which a change of a project.yaml alone
# moves, and no build file that the release keeps lists projects or units by name, but by `//projects/...`, a query
# over it, a glob or a placeholder such as `{}` or `<project>`
FACT_FOLDERS = ("projects", "findings", "proofs", "counterexamples", "patches", "notes")
# what of a part of a path is a name: its letters, digits, `.`, `_`, `-` and `+` up to the first other character (`P`
# of `P:k`, `zlib` of `zlib's`), as a project's, a fuzz target's or a file's name is written; none where that is empty
# (a glob, a placeholder such as `<project>`, `{}` or `%s`) or a target pattern's `...`
_NAME = re.compile(r"[A-Za-z0-9._+-]*")
# a part of a path that holds a glob's character
_GLOB = re.compile(r"[*?\[]")


def _under_facts(p):
    """Whether p, a path from the root, lies under a folder of FACT_FOLDERS by a part below it that is a name."""
    parts = p.split("/", 2)
    return len(parts) > 1 and parts[0] in FACT_FOLDERS and _NAME.match(parts[1]).group() not in ("", "...")


def _probe(s):
    """The part of s, a plain string, that a reading from a folder must find there: s, or for a glob the parts before
    its first part that holds a glob's character."""
    parts = s.split("/")
    first = next((n for n, part in enumerate(parts) if _GLOB.search(part)), None)
    return s if first is None else "/".join(parts[:first])


def build_file_names(rel, text, internal, exists):
    """[(what, why)] of what text, the build file or .buckconfig rel as the release has it, names that it may not
    name: each string, and each word (_words) of a string or of a comment, with a reading (_readings), a plain string
    from rel's folder and from the root, at or under a path of internal, the paths that the cut removes whatever the
    hold (INTERNAL by name, and in the cut the files of the tree that CUT_PATTERNS match); or else with a reading under
    a folder of FACT_FOLDERS by a name (_under_facts), read as Buck2 reads it: a label from the root, and a plain string
    in a .bzl file from the root, since a macro's strings name paths of the BUCK that calls it, and in another file
    from its folder where that names a file or a folder (exists, a test of a path from the root; for a glob, the parts
    before its first glob: _probe), else from the root too.  Each gives its first such reading.  A .buckconfig
    (CONFIG) is no Starlark: its values stand unquoted, so each word of each of its lines is read, a word that holds no
    / among them (_words with every).  The text is read as it is written: a string that the build makes as it runs (a
    format, a join, a call), and the configuration and the cells that Buck2 evaluates, are outside what this reads.
    tools/publish/verify runs it on K's copy of each such file, in a process of its own, as it runs the cut's other
    texts."""
    folder, found, under = posixpath.dirname(rel), [], _gone_test(internal)
    if _is_config(rel):
        read = [("the word %r" % w, w) for line in text.splitlines()
                for w in _words(line, every=True, marks=_CONFIG_MARKS)]
    else:
        strings, comments = _strings(text)
        read = [("the string %r" % s, s) for s in strings]
        read += [("the word %r of a string" % w, w) for s in strings for w in _words(s) if w != s]
        read += [("the word %r of a comment" % w, w) for c in comments for w in _words(c, marks=_COMMENT_MARKS)]
    for what, s in read:
        gone = next((p for p in _readings(folder, s, (folder, "")) if under(p)), None)
        if rel.endswith(".bzl"):
            plain = ("",)
        else:
            plain = (folder,) if exists(posixpath.normpath(posixpath.join(folder, _probe(s)))) else (folder, "")
        held = next((p for p in _readings(folder, s, plain) if _under_facts(p)), None)
        if gone is not None:
            found.append((what, "names %s, read as a path, which the cut removes" % gone))
        elif held is not None:
            found.append((what, "names %s, under %s/, which a kept build file names only inside a marked block"
                          % (held, held.split("/", 1)[0])))
    return found


def build_file_guards(tree, builds, internal):
    """The guards of the text over builds, the files of the Buck2 build that the release keeps (build_files), with
    internal (build_file_names): (writes, stops).  writes is {path: text} of each build file (is_build_file) that the
    cut writes without its marked blocks (cut_marked_blocks).  stops is [(pairs, summary)] of each guard that stops,
    each pair (path, what) in the cut's words, which a stop of the plan writes as the line `<path>: <what>`, in this
    order: each build file whose marked blocks the cut cannot take out, what a build file or .buckconfig names
    (build_file_names, read in the text the release has, but not in a file of the first stop, whose text the release
    cannot have), and each marker line of a file that holds no marked block (build_marker_lines).  They turn on the
    text and the internal class alone, never on the hold: plan stops on the first, and lint's rule build-files reports
    each pair of each (lint.check_build_files)."""
    writes, stops, failed = {}, [], set()
    for rel in builds:
        if not is_build_file(rel):
            continue
        try:
            text = cut_marked_blocks(tree, rel)
        except ValueError as e:
            failed.add(rel)
            stops.append(([(rel, str(e))],
                          "oft release-tree: the cut cannot take the marked blocks out of %s; nothing changed" % rel))
            continue
        if text is not None:
            writes[rel] = text
    named = []
    for rel in builds:
        if rel in failed or not (is_build_file(rel) or _is_config(rel)):
            continue
        text = writes.get(rel)
        if text is None:
            with open(tree.path(rel), "rb") as f:
                text = f.read().decode("utf-8", "surrogateescape")
        named += [(rel, "%s %s" % (what, why)) for what, why in build_file_names(
            rel, text, internal, lambda p: os.path.lexists(tree.path(p)))]
    if named:
        stops.append((named, "oft release-tree: %d name(s) in the build files that the release keeps of a path that "
                             "the cut removes or under the facts' folders; nothing changed" % len(named)))
    markers = build_marker_lines(tree, builds)
    if markers:
        stops.append((markers, "oft release-tree: %d marker line(s) in a file of the build other than %s, whose "
                               "marked blocks the cut does not take out; nothing changed"
                               % (len(markers), ", ".join(MARKED_BUILD_FILES))))
    return writes, stops


def kept_build_file_stops(tree, listed):
    """[(path, what)] of the stops of the guards of the text (build_file_guards) over the files of the Buck2 build of
    tree that the release keeps whatever the hold: each of listed (as build_files reads it) but those at or under a
    path of INTERNAL and the files of CUT_PATTERNS, with those paths as the ones that the cut removes.  lint's
    rule build-files reads it in a run with no change list, with the head's tools."""
    internal = list(INTERNAL) + _cut_pattern_files(tree, INTERNAL, listed)
    return [pair for pairs, _ in build_file_guards(tree, build_files(tree, internal, listed), internal)[1]
            for pair in pairs]


# The block of the shared generated files in .gitignore: the marker line GITIGNORE_MARKER, then SHARED_IGNORES, one
# line for each pattern of paths.SHARED ("/" and its pattern, a project's folder as *), in that order.  OSSV-668 adds
# the block to .gitignore, so that main commits none of those files: ./oft generate --shared-only renders them.  A
# release commits the files its last render writes, so the cut writes .gitignore without the block (cut_gitignore).
# tools/publish/verify holds a copy of the marker and the lines, to accept that change in a publication
# (gitignore_block_dropped): change that copy with the marker here and with each pattern of paths.SHARED.
GITIGNORE = ".gitignore"
GITIGNORE_MARKER = ("# The shared generated files (tools/oft/paths.py SHARED): main holds none; ./oft generate "
                    "--shared-only renders them, and oft release-tree drops these lines from a release's copy.")
SHARED_IGNORES = tuple("/" + p.replace("{project}", "*") for p in paths.SHARED)


def cut_gitignore(tree):
    """.gitignore's text without the block of the shared generated files: the marker line and the lines of
    SHARED_IGNORES under it go, each with its own line ending, and every other byte stays, a blank line next to the
    block included; a block that is the whole file leaves it empty.  The file is read as its bytes are, and a line is
    compared without its line ending (str.splitlines).  None when there is nothing to write: no .gitignore, no marker
    in its bytes (whatever they are), or no line that is the marker.  A block that is not the one the cut removes
    stops the cut (ValueError, naming the line): the marker in a file that is not UTF-8 (the line of the first byte
    that is not), a second marker line, fewer lines under the marker line than SHARED_IGNORES has (the marker line),
    or a line under it that is not the next of them."""
    p = tree.path(GITIGNORE)
    if not os.path.isfile(p):
        return None
    with open(p, "rb") as f:
        data = f.read()
    if GITIGNORE_MARKER.encode("utf-8") not in data:
        return None
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as e:
        # the bytes before e.start are UTF-8: a character after them stands on the line of the byte at e.start
        n = len((data[:e.start].decode("utf-8") + "-").splitlines())
        raise ValueError("%s:%d: byte 0x%02x is not UTF-8, in a file that holds the marker of the shared generated "
                         "files" % (GITIGNORE, n, data[e.start]))
    lines = text.splitlines(True)
    bare = text.splitlines()
    at = [n for n, line in enumerate(bare) if line == GITIGNORE_MARKER]
    if not at:
        return None
    if len(at) > 1:
        raise ValueError("%s:%d: a second marker line of the shared generated files (the first is line %d)"
                         % (GITIGNORE, at[1] + 1, at[0] + 1))
    start, end = at[0], at[0] + 1 + len(SHARED_IGNORES)
    under = bare[start + 1:end]
    if len(under) < len(SHARED_IGNORES):
        raise ValueError("%s:%d: the marker line of the shared generated files has %d line(s) under it, not the %d of "
                         "the block" % (GITIGNORE, start + 1, len(under), len(SHARED_IGNORES)))
    for n, (read, wanted) in enumerate(zip(under, SHARED_IGNORES), start + 2):
        if read != wanted:
            raise ValueError("%s:%d: %r is under the marker line of the shared generated files, where the block has %r"
                             % (GITIGNORE, n, read, wanted))
    return "".join(lines[:start] + lines[end:])


def _under(rel, tops):
    return _gone_test(tops)(rel.replace(os.sep, "/"))


def check_generated(root, folders, out):
    """generate.run(root, check=True, out=OUT, shared=False), blind to each folder of FOLDERS: no file under one is
    compared with its rendering or called stale, and no Distribution.v there is judged.  Such a folder holds public
    main's bytes, which public main's tools rendered (`release keep-public`, --kept-public), so this checkout's renderer
    does not judge it.  The exit code of generate.run."""
    # generate.run reads render_all and existing_generated by their names in generate, so for this one call those names
    # give each path outside FOLDERS alone, and the finally below gives back the real ones whatever happens.  The skip
    # cannot live in generate.py, which is inside every unit key (keys.checker): a change there re-checks every fuzz
    # target.  A copy of generate.run's check here would drift from it when generate.py changes.
    render_all, existing_generated = generate.render_all, generate.existing_generated
    generate.render_all = lambda tree: {rel: text for rel, text in render_all(tree).items()
                                        if not _under(rel, folders)}
    generate.existing_generated = lambda r: [rel for rel in existing_generated(r) if not _under(rel, folders)]
    try:
        return generate.run(root, check=True, out=out, shared=False)
    finally:
        generate.render_all, generate.existing_generated = render_all, existing_generated


def _canonical(rel):
    """rel, a file or a folder, in the per-project layout: where layout.canonical moves it, an old-layout folder whose
    files move (proofs/<p>/<h>, counterexamples/<p>/<h>, patches/<p>) going where they go."""
    rel = rel.replace(os.sep, "/").rstrip("/")
    if layout.moved(rel):
        return layout.moved(rel)
    inside = layout.moved(rel + "/-")
    return inside[:-len("/-")] if inside else rel


def _cut_entry(e, goes):
    """Why the release does not carry lint-exceptions.yaml's entry e, as the text that names it, or None: it is a
    licence-pending entry (a release carries none: lint.apply_pending), or its path is at or under a path the cut
    removes (goes)."""
    if e.get("rule") == lint.PENDING:
        return "%s %s" % (lint.PENDING, e.get("unit"))
    if goes(e["path"]):
        return e["path"]
    return None


def removed_by_cut(units, held, needles):
    """The value of the key lint.REMOVED_KEY that the cut writes into lint-exceptions.yaml: each fuzz target of units
    (`<project>/<harness>`, each one whose whole proofs folder the cut removes), sorted, but a held entry (held.entries)
    and a name that the cut's disclosure needles hold (disclosure.found, as the search reads the file).
    disclosure.needles already holds every held entry (needles.held), so the clause on held.entries is a second guard
    that changes no list today.  A line of the file that named such a fuzz target would stop the cut, and
    tools/publish/verify refuses a line that names a held entry.  The lint of a cut tree does not refuse a path in the
    proofs folder of a fuzz target that the key names, in the layout of the file that names the path
    (lint.read_removed)."""
    return sorted(u for u in units
                  if u not in held.entries and not disclosure.found(LINT_EXCEPTIONS, u.encode("utf-8"), needles))


def cut_lint_exceptions(tree, cut, removed):
    """(text, dropped entries, removed) of tools/oft/lint-exceptions.yaml as the release has it.  The release does not
    carry an entry for a file the cut removes (_cut_entry), in either layout (lint matches an entry through
    layout.canonical): an entry left for it would be unused, and a finding in the public tree, and it may name what is
    held back.  It carries no licence-pending entry.  The key lint.REMOVED_KEY holds removed, the fuzz targets whose
    proofs folder the cut removes (removed_by_cut), and the key is absent when removed is empty.  Every line above the
    `exceptions` key (the leading comment, the schema) is kept as written.  The list, and anything after it, is written
    again in the canonical form, the key REMOVED_KEY last.  So a comment among the entries is not kept (an entry's why
    belongs in its reason).  None when the tree has no such file, or when no entry is dropped and the key does not
    change."""
    p = tree.path(LINT_EXCEPTIONS)
    if not os.path.isfile(p):
        return None
    with open(p, encoding="utf-8") as f:
        text = f.read()
    data = yamlio.load(text, LINT_EXCEPTIONS)
    entries = data.get("exceptions") or []
    moved = [_canonical(c) for c in cut]

    def goes(path):
        return _under(path, cut) or _under(layout.canonical(path), moved)

    gone = [g for g in (_cut_entry(e, goes) for e in entries) if g is not None]
    absent = object()
    if not gone and data.get(lint.REMOVED_KEY, absent) == (removed or absent):
        return None
    keys = yaml.compose(text, Loader=yamlio.StrictLoader).value
    line = next((k.start_mark.line for k, _ in keys if k.value == "exceptions"), len(text.splitlines()))
    rest = {k.value: data[k.value] for k, _ in keys if k.start_mark.line >= line}
    rest["exceptions"] = [e for e in entries if _cut_entry(e, goes) is None]
    rest.pop(lint.REMOVED_KEY, None)
    if removed:
        rest[lint.REMOVED_KEY] = removed
    return "".join(text.splitlines(True)[:line]) + yamlio.dump(rest), gone, removed


def _public_release(tree, public):
    """release.yaml as the release carries it, from the cut facts `public`: its counts and oss_fuzz.projects, and
    without an image_libraries entry no build of the cut links.  None when none of that changes anything."""
    r = copy.deepcopy(tree.release)
    if not r:
        return None
    harnesses = list(public.harnesses())
    r["counts"] = rules.counts(public)
    r["oss_fuzz"]["projects"] = public.oss_fuzz_project_count()

    known = r.get("image_libraries")
    if known is not None:
        linked = {n for h in harnesses for n in facts.image_libraries(h)}
        r["image_libraries"] = {n: v for n, v in known.items() if n in linked}
        if not r["image_libraries"]:
            del r["image_libraries"]
    return None if r == tree.release else r


WITHHELD_FLAG = {"source-bundle": "source_bundle", "not-yet-published": "unpublished"}


def withheld_reasons(h):
    """The reasons (the `withheld` values of harness.yaml) for which an item of harness h is withheld: a withheld
    build, a withheld image (a classifier or an original; rules._published_image checks that it shows no pin), and
    each statement of status withheld.  cut_withheld drops each flag that no item the cut keeps gives."""
    images = (list(h.data["builds"].values()) + [rec for _role, _b, rec in h.classifier_builds(False)]
              + [rec for _b, rec in h.original_builds(False)])
    reasons = {rec["withheld"] for rec in images if rec.get("withheld")}
    reasons.update(s.data.get("withheld") for s in h.statements.values() if s.data["status"] == "withheld")
    return reasons


def cut_withheld(public, pages):
    """Drop from the project.yaml data of each project of public, the facts that facts.cut left, that publishes (not
    one of pages, the held pages facts.cut returned) each flag of `withheld` that no item of the cut is withheld for
    (withheld_reasons, of each harness the cut keeps; WITHHELD_FLAG gives each flag's reason).  A fuzz target
    or a statement that the cut takes out may hold the project's only item withheld for a reason.  When no flag that
    is set is left, every flag goes, and the key with them, since
    a `withheld` that names no reason is an error of the facts (rules).  Returns {project: the flags dropped, sorted}
    for each project that loses one.  The cut writes the same edit into each project.yaml (cut_project_yaml), and
    tools/publish/verify computes the flags with this function to check that edit."""
    out = {}
    for n, proj in sorted(public.projects.items()):
        wh = proj.data.get("withheld") or {}
        if n in pages or not wh:
            continue
        reasons = set().union(*(withheld_reasons(h) for h in proj.harnesses.values()))
        gone = {flag for reason, flag in WITHHELD_FLAG.items() if wh.get(flag) and reason not in reasons}
        if gone and not any(v for k, v in wh.items() if k not in gone):
            gone = set(wh)
        if not gone:
            continue
        rest = {k: v for k, v in wh.items() if k not in gone}
        proj.data = dict(proj.data, withheld=rest) if rest else {k: v for k, v in proj.data.items() if k != "withheld"}
        out[n] = tuple(sorted(gone))
    return out


def private_harnesses_problem(tree, hold):
    """Why tools/publish/private-harnesses.txt (generate.PRIVATE_HARNESSES) of the checkout does not give the held
    fuzz targets of its private_harnesses fields, or None.  The cut reads the fields.  Every other reader of the held
    entries (tools/publish/ and dev/stream/) reads the file, so the two must agree before the cut removes the file.
    The expected text is generate's own rendering of the file (generate.private_harnesses_txt) from HOLD, the
    checkout's facts.hold.  Only a tree with tools/publish/ has the file, as generate.render_all writes it there alone.
    The internal tree always has tools/publish/, so a tree without it has no file to compare."""
    if not os.path.isdir(tree.path(os.path.dirname(generate.PRIVATE_HARNESSES))):
        return None
    want = generate.private_harnesses_txt(tree, hold)
    fields = ", ".join(want.split()) or "no fuzz target"
    rel = generate.PRIVATE_HARNESSES
    if not os.path.lexists(tree.path(rel)):
        return "%s is missing, and the private_harnesses fields hold %s: run ./oft generate" % (rel, fields)
    try:
        got = facts.read_bounded(tree.path(rel), facts.MAX_BYTES).decode("utf-8", "replace")
    except facts.BoundedFileError as e:
        return "%s cannot be read: %s" % (rel, e)
    if got != want:
        return ("%s lists %s, and the private_harnesses fields hold %s: run ./oft generate"
                % (rel, ", ".join(got.split()) or "no fuzz target", fields))
    return None


def _last_line(node):
    """The last line (0-based) that holds a part of the YAML node: a scalar or a flow collection ends at its end mark
    (the line before it when that mark is at the start of a line), and a block collection ends with its last item."""
    if isinstance(node, yaml.ScalarNode) or node.flow_style or not node.value:
        end = node.end_mark
        return end.line - 1 if end.column == 0 and end.line > node.start_mark.line else end.line
    last = node.value[-1]
    return _last_line(last[1] if isinstance(node, yaml.MappingNode) else last)


def _comment(line):
    """Whether line is a YAML comment line: a `#` after blanks alone."""
    return line.lstrip().startswith("#")


def _comments_above(lines, start, floor):
    """The first line of the comment lines directly above line start, not above line floor: start when there is
    none.  A blank line ends them."""
    while start > floor and _comment(lines[start - 1]):
        start -= 1
    return start


def _set_scalar(lines, node, value):
    """Write value in place of the scalar node in lines (the text's lines), every other character as it was.
    ValueError when the scalar is not on one line."""
    if not isinstance(node, yaml.ScalarNode) or node.start_mark.line != node.end_mark.line:
        raise ValueError("its value is not one scalar on one line")
    n, line = node.start_mark.line, lines[node.start_mark.line]
    lines[n] = line[:node.start_mark.column] + value + line[node.end_mark.column:]


def _key_lines(lines, pairs, i):
    """The lines (0-based) of pair i of a root mapping's pairs, with the comment lines directly above its key, the
    comment lines indented under it and the comments on its lines."""
    k, v = pairs[i]
    start = _comments_above(lines, k.start_mark.line, _last_line(pairs[i - 1][1]) + 1 if i else 0)
    end, below = _last_line(v), pairs[i + 1][0].start_mark.line if i + 1 < len(pairs) else len(lines)
    while end + 1 < below and _comment(lines[end + 1]) \
            and len(lines[end + 1]) - len(lines[end + 1].lstrip()) > k.start_mark.column:
        end += 1
    return range(start, end + 1)


def _cut_flow_pairs(lines, node, keys):
    """Take each pair of node, a flow mapping that keeps a pair, whose key is in keys out of its line in lines: a run
    of such pairs goes with the comma after it, or, at the end of the mapping, with the comma before it, and every
    other character stays.  ValueError when the mapping is not on one line."""
    if node.start_mark.line != node.end_mark.line:
        raise ValueError("withheld is a flow mapping over more than one line")
    pairs, spans, j = node.value, [], 0
    while j < len(pairs):
        if pairs[j][0].value not in keys:
            j += 1
            continue
        end = j
        while end + 1 < len(pairs) and pairs[end + 1][0].value in keys:
            end += 1
        spans.append((pairs[j][0].start_mark.column, pairs[end + 1][0].start_mark.column) if end + 1 < len(pairs)
                     else (pairs[j - 1][1].end_mark.column, pairs[end][1].end_mark.column))
        j = end + 1
    n = node.start_mark.line
    for a, b in reversed(spans):
        lines[n] = lines[n][:a] + lines[n][b:]


def cut_project_yaml(text, names, port_none, flags):
    """The text of a projects/<p>/project.yaml that the release keeps, as the cut edits it line by line (through the
    line marks of yamlio.compose): without the entry of each held fuzz target of names in `harnesses`, with the comment
    lines directly above it; without the field private_harnesses, with the comment lines directly above it, the
    comment lines indented under it and the comments on its lines; without each flag of `withheld` in flags
    (cut_withheld), with the comment lines directly above it, and without the whole key, as the field goes, when every
    flag of it goes (in a flow mapping on one line, a flag goes with a comma beside it); and, with port_none, with
    build.oss_verify.repository `none` (schema.NO_PORT_REPOSITORY).  Every other byte stays, the semantics and images
    blocks of a project that names its own model among them (OSSV-798).  ValueError when the text is not one YAML
    mapping, its `withheld` is not a mapping or is a flow mapping over more than one line that keeps a flag, or the
    port repository is not one scalar on one line.  The caller compares the result with the cut's facts."""
    root = yamlio.compose(text)
    if not isinstance(root, yaml.MappingNode):
        raise ValueError("it is not one YAML mapping")
    lines = text.splitlines(True)
    gone = set()
    pairs = root.value
    for i, (k, v) in enumerate(pairs):
        if k.value == "private_harnesses":
            gone.update(_key_lines(lines, pairs, i))
        elif k.value == "harnesses" and names and isinstance(v, yaml.SequenceNode):
            for j, item in enumerate(v.value):
                name = yamlio.mapping_value(item, "name")
                if isinstance(name, yaml.ScalarNode) and name.value in names:
                    floor = _last_line(v.value[j - 1]) + 1 if j else k.start_mark.line + 1
                    gone.update(range(_comments_above(lines, item.start_mark.line, floor), _last_line(item) + 1))
        elif k.value == "withheld" and flags:
            if not isinstance(v, yaml.MappingNode):
                raise ValueError("withheld is not a mapping")
            if all(fk.value in flags for fk, _fv in v.value):
                gone.update(_key_lines(lines, pairs, i))
            elif v.flow_style:
                _cut_flow_pairs(lines, v, flags)
            else:
                for j, (fk, fv) in enumerate(v.value):
                    if fk.value in flags:
                        floor = _last_line(v.value[j - 1][1]) + 1 if j else k.start_mark.line + 1
                        gone.update(range(_comments_above(lines, fk.start_mark.line, floor), _last_line(fv) + 1))
    if port_none:
        node = root
        for key in ("build", "oss_verify", "repository"):
            node = yamlio.mapping_value(node, key)
        _set_scalar(lines, node, schema.NO_PORT_REPOSITORY)
    return "".join(line for n, line in enumerate(lines) if n not in gone)


def cut_record_port(text):
    """The text of a build record (PROVENANCE.yaml) that the release keeps with port.repository `none` in place of
    the port's internal copy (schema.INTERNAL_PORT_REPOSITORY), every other byte as it was: what
    lint.check_records_every_lint compares, on every lint, with the project's build.oss_verify, which the cut writes so
    too.  None when port.repository names another repository.  ValueError when the edit changes another value of the
    record."""
    root = yamlio.compose(text)
    node = yamlio.mapping_value(yamlio.mapping_value(root, "port"), "repository")
    if not isinstance(node, yaml.ScalarNode) or node.value != schema.INTERNAL_PORT_REPOSITORY:
        return None
    lines = text.splitlines(True)
    _set_scalar(lines, node, schema.NO_PORT_REPOSITORY)
    out = "".join(lines)
    want = yamlio.load(text)
    want["port"] = dict(want["port"], repository=schema.NO_PORT_REPOSITORY)
    if yamlio.load(out) != want:
        raise ValueError("the edit of port.repository changes another value of the record")
    return out


def _named_lines(root, entries):
    """The lines (0-based) of each part of the YAML document root that names an item of entries by the rule of
    disclosure.held_match: each key with its value, and each list item, whose key, scalar value or flow collection
    names one, or that is a list item that does.  A block mapping that is a list item starts on the item's line, so
    the whole item goes when its first key goes."""
    out = set()

    def names(node):
        if isinstance(node, yaml.ScalarNode):
            return bool(disclosure.held_match(node.value, entries))
        parts = node.value if isinstance(node, yaml.SequenceNode) else [n for pair in node.value for n in pair]
        return any(names(n) for n in parts)

    def visit(node, item=False):
        """Add the lines of each part of node that goes; True when node goes whole (the caller removes it)."""
        if isinstance(node, yaml.ScalarNode) or node.flow_style:
            return names(node)
        if isinstance(node, yaml.SequenceNode):
            for x in node.value:
                if visit(x, item=True):
                    out.update(range(x.start_mark.line, _last_line(x) + 1))
            return False
        for i, (k, v) in enumerate(node.value):
            if names(k) or visit(v):
                if item and i == 0:
                    return True
                out.update(range(k.start_mark.line, _last_line(v) + 1))
        return False
    visit(root)
    return out


def cut_port_text(name, text, entries):
    """text, the file at name (its path under port/) of a build record's copy of the port, without each line that
    names an item of entries by the rule of disclosure.held_match: in a YAML file each key or list item that names one
    goes whole, with its value (_named_lines: manifest.yaml's `targets` key and `fuzz_targets` item of the fuzz target
    among them), and then, in every file, each other line that names one (a line of build.sh, a row of a table).
    ValueError when a YAML file is not one YAML document after the cut."""
    lines = text.splitlines(True)
    root = yamlio.compose(text) if name.endswith((".yaml", ".yml")) else None
    gone = _named_lines(root, entries) if root is not None else set()
    gone |= {n for n, line in enumerate(lines) if disclosure.held_match(line, entries)}
    out = "".join(line for n, line in enumerate(lines) if n not in gone)
    if root is not None and yamlio.compose(out) is None:
        raise ValueError("it is not one YAML document after the lines that name a held fuzz target go")
    return out


def cut_port_copies(tree, records, entries):
    """(files, writes, problems) of the copy of the port (provenance/port/) of each build record of records (the
    paths of the PROVENANCE.yaml files that the release keeps), where entries are the held fuzz targets
    (<project>/<harness>).  files lists each file whose path under port/ names a held fuzz target by the rule of
    disclosure.held_match: the files of the fuzz target under port/projects/<p>/.  writes gives the new text of each
    other file that names one (cut_port_text), and problems says why a file cannot be cut so.  The cut leaves a file
    that is not UTF-8 text as it is, and the release's search reads it."""
    files, writes, problems = [], {}, []
    for record in records:
        top = os.path.join(os.path.dirname(record), "port")
        for d, dirs, fs in os.walk(tree.path(top)):
            dirs.sort()
            for f in sorted(fs):
                rel = os.path.relpath(os.path.join(d, f), tree.root)
                name = os.path.relpath(rel, top).replace(os.sep, "/")
                if disclosure.held_match(name, entries):
                    files.append(rel)
                    continue
                with open(tree.path(rel), "rb") as fh:
                    data = fh.read()
                try:
                    text = data.decode("utf-8")
                except UnicodeDecodeError:
                    continue
                if disclosure.held_match(text, entries):
                    try:
                        writes[rel] = cut_port_text(name, text, entries)
                    except ValueError as e:
                        problems.append("%s: %s" % (rel, e))
    return files, writes, problems


def _files(tree, rel):
    """rel when it is a file, else every file under it, sorted."""
    if not os.path.isdir(tree.path(rel)):
        return [rel]
    return sorted(os.path.relpath(os.path.join(d, f), tree.root) for d, _, fs in os.walk(tree.path(rel)) for f in fs)


def _has_recipe_target(tree, recipe):
    """Whether recipe, a proofs folder's provenance/recipe/, holds a recipe target: a folder under its targets/ that
    holds a file, at any depth.  Both release gates take a harness's target from such a folder when they choose it for
    a rebuild (tools/publish/plan.py and ossv-gate recipe_provenance, which read the files git tracks, so a folder that
    holds none is no target to them), and read its pin and its harness patches there."""
    targets = tree.path(recipe, "targets")
    return os.path.isdir(targets) and any(
        fs for t in os.listdir(targets) if os.path.isdir(os.path.join(targets, t))
        for _, _, fs in os.walk(os.path.join(targets, t)))


# the entries of a proofs folder's provenance/ that the cut keeps for a fuzz target with a build record whose proofs
# folder holds nothing else (_plan): the record, its notes, its copy of the port, its licence texts and its recipe, each
# when present, less the process records that PROVENANCE_INTERNAL names, which go too (_provenance_records); any other
# entry (evidence/ among them, which can name internal work) goes with the rest of the folder, but for the TLS scans
# that lint's deviation rule reads when harness.yaml names a deviation (_deviation_scans)
RECORD_KEEP = ("PROVENANCE.yaml", "PROVENANCE.md", "port", "LICENSES", "recipe")


def _deviation_scans(tree, p, h):
    """The TLS scan files of the fuzz target p/h that the tree holds and that lint's deviation rule reads
    (lint.check_deviation): evidence/deviation/<build>.tls.tsv of its provenance/ for each build of its harness.yaml
    (deviation.scan_path), sorted.  No file when its harness.yaml names no deviation (or names it in no shape that the
    rule reads), since the rule then reads no scan."""
    harness = tree.projects[p].harnesses.get(h) if p in tree.projects else None
    if harness is None or not isinstance(harness.data.get("deviation"), dict) \
            or not isinstance(harness.data.get("builds"), dict):
        return []
    return sorted(rel for rel in deviation.scan_path(tree, harness).values() if os.path.isfile(tree.path(rel)))


def _all_but(tree, rel, keep):
    """The paths under rel, a folder, without the files of keep: each entry that holds none of them, whole, and the
    entries of each folder that holds one of them, in turn, in name order."""
    out = []
    for e in sorted(os.listdir(tree.path(rel))):
        sub = os.path.join(rel, e)
        if sub in keep:
            continue
        if any(k.startswith(sub + "/") for k in keep):
            out += _all_but(tree, sub, keep)
        else:
            out.append(sub)
    return out


def provenance_internal(rest):
    """Whether rest, the path of a file under a fuzz target's provenance/ ('/'-separated, relative to it), is a process
    record that the cut removes (PROVENANCE_INTERNAL): the file of an entry, or a file under the folder of an entry,
    that is no exception (the file of a ! entry, or a file under the folder of one), since an exception wins over every
    removal.  A folder entry names the paths under it alone: recipe/tls-assignmentX/a is not under
    recipe/tls-assignment/."""
    def named(entry):
        return rest.startswith(entry) if entry.endswith("/") else rest == entry
    return (any(named(e) for e in PROVENANCE_INTERNAL if not e.startswith("!"))
            and not any(named(e[1:]) for e in PROVENANCE_INTERNAL if e.startswith("!")))


def _provenance_records(tree, provenance, removed):
    """The paths under provenance, the provenance/ of a proofs folder that the cut keeps whole or in part, that
    PROVENANCE_INTERNAL removes, sorted, none at or under a path of removed (what the plan removes already) or another
    of them: the folder of an entry, whole, when it holds no exception, and else its other paths as _all_but gives
    them (each that holds no exception, whole, and the paths of each folder that holds one, in turn); and the file of
    an entry.  An entry that is not there, that is not the folder or the file it says, or that lies at or under an
    exception adds nothing.  So no file that provenance_internal keeps goes, and each file that it removes does."""
    if not os.path.isdir(tree.path(provenance)):
        return []
    folders = {}   # each folder that an entry lies in -> whether it is there, looked at once for all its entries

    def folder(rel):
        if rel not in folders:
            folders[rel] = os.path.isdir(tree.path(rel))
        return folders[rel]
    excepted = [os.path.join(provenance, e[1:].rstrip("/")) for e in PROVENANCE_INTERNAL if e.startswith("!")]
    excepted = [rel for rel in excepted if os.path.lexists(tree.path(rel))]
    found = []
    for e in PROVENANCE_INTERNAL:
        rel = os.path.join(provenance, e.rstrip("/"))
        if e.startswith("!") or _under(rel, excepted) or not folder(os.path.dirname(rel)):
            continue
        if e.endswith("/") and os.path.isdir(tree.path(rel)):
            inside = [k for k in excepted if _under(k, [rel])]
            found += _all_but(tree, rel, inside) if inside else [rel]
        elif not e.endswith("/") and os.path.isfile(tree.path(rel)):
            found.append(rel)
    out = []
    for rel in sorted(found):   # a folder sorts before each path under it
        if not _under(rel, removed + out):
            out.append(rel)
    return out


def _plan(tree, keep, held=(), unjudged=(), proof_reads=None):
    """(kept, removed, partial, stray) for a checkout with no symbolic link (checkout_links).  keep is the set of the
    ids of the proofs that ship (run: each proof that nothing holds back and that does not refute); held, the fuzz
    targets the cut removes whole (each of a held or private project, and each of private_harnesses).  Each fuzz
    target's proofs folder is read through the facts, in the layout they are in: kept and removed list a statement's
    proof directory, or the whole proofs folder when it keeps none of its proofs.  A proofs folder that keeps none of
    its proofs, of a fuzz target not in held, keeps part of its provenance/ (OSSV-768 R7).  When it holds the fuzz
    target's build record (tree.records_at) and nothing but provenance/, its generated dune file and the marker of
    the shared proof library (layout.COMMON_MARKER) (no statement folder, shipped or not), it keeps the entries of
    RECORD_KEEP (PROVENANCE.yaml, PROVENANCE.md, port/, LICENSES/
    and recipe/, each when present), since the release publishes that fuzz target's binaries and the record is how
    the gates check them.  When its harness.yaml names a deviation, it also keeps the TLS scans that lint's deviation
    rule reads (_deviation_scans: evidence/deviation/<build>.tls.tsv), and nothing else of evidence/.  One with a
    record and a statement folder goes whole.  With no record, when its provenance/recipe/ holds a targets/<target>/
    folder (_has_recipe_target), it keeps that provenance/recipe/ alone, since the release gates rebuild the fuzz
    target's published binaries from that target's pin and harness patches.  removed then lists each other entry of
    the folder (its generated dune file among them), of its provenance/ (evidence/ among them), and of its evidence/
    when it keeps scans.  From each proofs folder that it keeps whole or in part (the folder of a fuzz target with a
    proof that ships, less its statement folders that do not ship, or such a part of provenance/), removed also lists
    each path under its provenance/ that PROVENANCE_INTERNAL names, the process records of the work, which are no part
    of the build record (_provenance_records), and none at or under a path that it lists already.  The cut's facts
    (facts.cut) still leave such a kept record out, and the cut's own lint reads it and its scans from the files; run
    gives it the edits for the held fuzz targets that the records of the cut's facts get.
    A folder that keeps proofs keeps its marker of the shared proof library only while a .v file it keeps (its lib/ and
    the directories of the proofs that ship) requires the library in a form oft check counts
    (proofrule.requires_in); else removed lists the marker too, so the release's oft check does not refuse every proof
    of the fuzz target for it.
    partial lists each fuzz target whose lib/ is kept while some of its statement directories are removed.  stray lists
    every file where only a directory belongs: beside the statement directories (a generated file and a regular file
    named layout.COMMON_MARKER aside), and anywhere
    under the old layout's proofs/ outside a fuzz target's proofs folder (proofs/lib/ among it, which no row admits);
    and anything in a kept statement directory that is not a file of STATEMENT_FILES or a witness record
    (_statement_file).  A folder of UNJUDGED (--kept-public) holds public main's bytes, whose only check is that
    byte-equality, and stays whole: no file under it is stray, and the plan removes nothing under it, so no
    lint-exceptions.yaml entry under it goes (cut_lint_exceptions); kept lists its proofs that ship, as the cut's facts
    need them (facts.cut)."""
    kept, removed, partial, stray = [], [], [], []
    sids = {}   # fuzz target -> the ids of its proofs
    for sid in sorted(tree.proofs):
        sids.setdefault(sid.rsplit("/", 1)[0], []).append(sid)
    folders = set()
    for unit in sorted(u for u, kinds in tree.unit_kinds.items() if "proofs" in kinds):
        p, h = unit.split("/")
        d = layout.proofs_dir(p, h, tree.unit_layout(unit))
        folders.add(d)
        shipped = [sid for sid in sids.get(unit, ()) if sid in keep]
        if _under(d, unjudged):
            kept += [tree.proofs[sid].path for sid in shipped]
            continue
        entries = sorted(os.listdir(tree.path(d)))
        # beside the statement directories: a generated file, and the marker of proofs that use the shared proof
        # library (layout.COMMON_MARKER), which goes with what the folder keeps, as its generated dune files do
        bad = [os.path.join(d, e) for e in entries
               if not os.path.isdir(tree.path(d, e)) and not paths.is_gen(os.path.join(d, e))
               and not (e == layout.COMMON_MARKER and os.path.isfile(tree.path(d, e))
                        and not os.path.islink(tree.path(d, e)))]
        if bad:
            stray += bad
            continue
        if not shipped:
            provenance = os.path.join(d, "provenance")
            scans = []
            if (p, h) in tree.records_at:
                # only a folder of its build record alone, beside its generated dune file, and the TLS scans that
                # lint reads of it
                part = RECORD_KEEP if all(e in ("provenance", layout.COMMON_MARKER)
                                          or paths.is_gen(os.path.join(d, e)) for e in entries) else ()
                scans = _deviation_scans(tree, p, h) if part else []
            else:
                part = ("recipe",) if _has_recipe_target(tree, os.path.join(provenance, "recipe")) else ()
            if unit in held or not part:
                removed.append(d)
                continue
            removed += [os.path.join(d, e) for e in entries if e != "provenance"]
            removed += [os.path.join(provenance, e) for e in sorted(os.listdir(tree.path(provenance)))
                        if e not in part and not (scans and e == "evidence")]
            if scans:
                removed += _all_but(tree, os.path.join(provenance, "evidence"), scans)
            # and, from what it keeps of provenance/, the process records
            removed += _provenance_records(tree, provenance, removed)
            continue
        for sid in shipped:
            sd = tree.proofs[sid].path
            stray += [os.path.join(sd, f) for f in sorted(os.listdir(tree.path(sd)))
                      if not _statement_file(f) or not os.path.isfile(tree.path(sd, f))]
        kept += [tree.proofs[sid].path for sid in shipped]
        cut = [tree.proofs[sid].path for sid in sids[unit] if sid not in keep]
        removed += cut
        if cut and unit in tree.proof_libs:
            partial.append(unit)
        # A marker with no remaining import makes oft check refuse every proof of the unit.
        marker = layout.common_marker(p, h, tree.unit_layout(unit))
        if os.path.lexists(tree.path(marker)):
            if proof_reads is None:
                uses = proofrule.requires_in(tree.root, d, names.rocq_common(tree.namespace), skip=cut) is not None
            else:
                uses = False
                for dp, dn, fn in os.walk(tree.path(d)):
                    dn[:] = sorted(n for n in dn if not (dp == tree.path(d) and n == "provenance"))
                    for name in sorted(fn):
                        rel = os.path.relpath(os.path.join(dp, name), tree.root)
                        if not name.endswith(".v") or _under(rel, cut):
                            continue
                        if rel not in proof_reads:
                            raise ValueError("%s: no proof read record for %s" % (unit, rel))
                        uses |= proof_reads[rel].get("common", False)
            if not uses:
                removed.append(marker)
        # and the process records under its provenance/
        removed += _provenance_records(tree, os.path.join(d, "provenance"), removed)
    # the old layout's proofs/ holds only fuzz targets' proofs folders, proofs/<project>/<harness>/
    base = tree.path("proofs")
    for p in sorted(os.listdir(base)) if os.path.isdir(base) else []:
        if not os.path.isdir(tree.path("proofs", p)):
            stray.append(os.path.join("proofs", p))
            continue
        for h in sorted(os.listdir(tree.path("proofs", p))):
            if os.path.join("proofs", p, h) not in folders:
                stray += _files(tree, os.path.join("proofs", p, h))
    return kept, removed, partial, stray


def _findings(tree):
    """Every finding's place in the checkout, which no release carries: findings/, each projects/<p>/<h>/findings/,
    each projects/<p>/unpatched.yaml, and each projects/<p>/unpatched-bin/ that `oft fetch --findings` filled (untracked,
    as findings/<p>/bin/ was, which went with findings/)."""
    found = glob.glob(tree.path(layout.findings_dir("*", "*", layout.NEW)))
    found += glob.glob(tree.path(layout.unpatched_path("*", layout.NEW)))
    found += glob.glob(tree.path(layout.unpatched_bin_dir("*")))
    return ((["findings"] if os.path.lexists(tree.path("findings")) else [])
            + sorted(os.path.relpath(f, tree.root) for f in found))


def _remove(tree, rel, out):
    """Remove rel, a file or a directory, and each parent below the top level that this leaves empty."""
    if os.path.isdir(tree.path(rel)):
        shutil.rmtree(tree.path(rel))
        print("removed %s/" % rel, file=out)
    else:
        os.remove(tree.path(rel))
        print("removed %s" % rel, file=out)
    parent = os.path.dirname(rel)
    while os.sep in parent and not os.listdir(tree.path(parent)):
        os.rmdir(tree.path(parent))
        parent = os.path.dirname(parent)


# The last line run prints where the cut stops on paths that are not plain directories or expected files
PATHS_STOP = "oft release-tree: %d path(s) that are not plain directories or expected files; nothing changed"


class Plan(collections.namedtuple("Plan", "kept removed partial refuting dropped files findings writes exceptions "
                                          "public public_folders stop",
                                  defaults=(None,) * 12)):
    """What the cut does to a checkout (plan).  kept, removed and partial as _plan gives them, and refuting, each proof
    that its refutation alone leaves out; dropped, what the release leaves out of each project; files, the entries of
    INTERNAL the checkout has and each file a pattern of CUT_PATTERNS matches; findings, every finding's place
    (_findings); writes, {path: text} of each file the cut writes; exceptions, cut_lint_exceptions's answer; public, the
    facts as the release has them; public_folders, the folder projects/<p>/<h> of each fuzz target <p>/<h> of
    --kept-public (plan's kept_public), which holds public main's bytes.  stop is None, or where the cut stops before
    its search, as (the lines run prints after `error: `, the line it prints last): then the plan stopped there too,
    and holds nothing else."""

    @property
    def skip(self):
        """The paths at or under which the search reads no file on disk (disclosure.search): what the cut removes,
        each file it writes, whose text the search reads in its place, and each folder of public_folders, where the
        search reads nothing (run leaves out what the cut renders or writes there too)."""
        return self.removed + self.dropped + self.files + list(self.writes) + self.findings + self.public_folders


def plan(tree, held, whole=True, kept_public=(), needles=None, listed=None, proof_reads=None):
    """The Plan of the cut of tree, whose facts are loaded and checked with no error, for held (facts.hold of tree).
    Once the paths of the checkout are plain (stray, tracked_ignored), it loads the facts a second time, as public, and
    turns them into the facts the release has (facts.cut and release.yaml's counts), and checks them, as the cut does.
    It changes no file and says nothing, and it stops where the cut stops, before any later step: run says why
    (Plan.stop), and else cuts by the plan.  lint's rule `held` reads each file a change touches as the search reads
    it, by the plan too (lint.check_held), so the two read the same files, with the same texts.  Unless whole, it
    skips two checks that decide neither which files the release keeps nor what it reads in them: the files git tracks
    at an ignored path (tracked_ignored, which asks git) and the rules over the release's facts (rules.check of
    public); lint's rule passes whole=False.  It refuses no model that a published project.yaml or harness.yaml names:
    each published unit names its own (OSSV-798).  kept_public: the fuzz targets <project>/<harness> of --kept-public,
    which run has checked: _plan leaves the folder of each whole, and the search reads nothing there
    (Plan.public_folders); lint's rule passes none.  needles: the cut's disclosure needles
    (disclosure.needles of tree and held), which removed_by_cut reads.  With None, as
    .github/scripts/pr/lint-binscan.sh calls it, the plan makes them itself when a fuzz target loses its whole proofs
    folder.  Where a holding finding's evidence cannot be read within its cap, the plan then stops, in the words of
    run.  listed: the tree's files as lint.walk lists them, which lint has listed already; with None, the plan lists
    them (_listed).  Plan.files holds each file a pattern of CUT_PATTERNS names, which the cut removes with the
    entries of INTERNAL."""
    held_ids, held_units = held.ids, held.entries
    # a proof ships when nothing holds it back (its fuzz target is not one of private_harnesses, its project is not held
    # whole, its statement is not held back) and it does not refute: a release carries no Refutation.v
    # (STATEMENT_FILES).  refuting lists each proof that its refutation alone leaves out.
    unheld = {sid: pd for sid, pd in tree.proofs.items() if sid not in held_ids
              and sid.partition("/")[0] not in held.whole and sid.rsplit("/", 1)[0] not in held_units}
    keep = {sid for sid, pd in unheld.items() if not pd.refutes}
    refuting = sorted(set(unheld) - keep)
    # the folders of KEPT_PUBLIC, whose only check is their byte-equality with public main's (`release keep-public`)
    public_folders = [os.path.join("projects", *u.split("/")) for u in kept_public]
    # a held or private project's fuzz targets, and each of private_harnesses, lose their whole proofs folder
    kept, removed, partial, stray = _plan(tree, keep, {u for u in tree.unit_kinds
                                                       if u.partition("/")[0] in held.whole or u in held_units},
                                          public_folders, proof_reads=proof_reads)
    problems = ["%s: a file a release cannot carry there" % rel for rel in stray]
    if whole:
        problems += ["%s (tracked by git at an ignored path): a file a release cannot carry" % rel
                     for rel in tracked_ignored(tree)]
    if problems:
        return Plan(stop=(problems, PATHS_STOP % len(problems)))
    # the facts as the release will have them, checked before the first change
    public = facts.load(tree.root)
    hidden = sorted(held.whole)
    # the cut decides which projects held whole keep a held page
    kept_dirs = set(kept)
    shipped = {sid for sid, pd in tree.proofs.items() if pd.path in kept_dirs}
    held_page = facts.cut(public, shipped, held)
    # each withheld flag of a project that publishes whose reason only items the cut takes out had goes from the cut's
    # facts here, and from its project.yaml below
    withheld_flags = cut_withheld(public, held_page)
    # the build records the release keeps: each of the cut's facts, and each that _plan keeps for a fuzz target with no
    # proof, which facts.cut leaves out; each gets the edits for the held fuzz targets below
    records = {k: r for k, r in tree.records_at.items() if not _under(r, removed)}
    # the one removal path: what a release leaves out of each project
    dropped = [os.path.join("projects", p) for p in hidden if p not in held_page]
    dropped += [os.path.join("projects", p, x) for p in held_page
                for x in sorted(os.listdir(tree.path("projects", p))) if x not in ("project.yaml", "README.md")]
    for p in hidden:
        # its counterexamples, in the layout of each fuzz target, and its patches in either layout
        dropped += [layout.counterexamples_dir(p, u.split("/")[1], lay)
                    for u, lay in sorted(tree.unit_layouts.items()) if u.split("/")[0] == p]
        dropped += [layout.patches_dir(p, layout.OLD), layout.patches_dir(p, layout.NEW),
                    os.path.join("notes", p + ".md")]
    # a statement an open finding holds back takes its counterexample with it
    dropped += [layout.counterexample_dir(p, h, s, tree.unit_layout("%s/%s" % (p, h)))
                for p, h, s in (sid.split("/") for sid in sorted(held_ids))]
    # a held fuzz target (private_harnesses) of a project that publishes: each folder of it that layout.py gives, in
    # both layouts (its statement folder, which holds the per-project ones, and the proofs, counterexamples and
    # findings folders of the old layout), and its files in the copy of the port of each build record the release keeps
    for unit in sorted(held_units):
        p, h = unit.split("/")
        if p not in hidden:
            dropped.append(layout.statement_dir(p, h))
            dropped += [kind(p, h, lay) for lay in layout.LAYOUTS
                        for kind in (layout.proofs_dir, layout.counterexamples_dir, layout.findings_dir)]
    port_gone, port_writes, cut_problems = ([], {}, []) if not held_units else \
        cut_port_copies(tree, sorted(records.values()), sorted(held_units))
    dropped += port_gone
    # each path once, none inside another (a held project's own folder holds what it has in the per-project layout),
    # and none that the plan removes already (a held fuzz target's proofs folder of the old layout)
    dropped = [rel for i, rel in enumerate(dropped) if os.path.lexists(tree.path(rel)) and rel not in dropped[:i]
               and not any(rel.startswith(other + os.sep) for other in dropped) and rel not in removed]
    # checkout_links reads no ignored path (projects/<p>/bin/, a _build/), and the cut removes such a path of a held
    # project: a symbolic link there would stop rmtree after the first change, or take the cut out of the checkout
    linked = [rel for rel in removed + dropped if os.path.islink(tree.path(rel))]
    if linked:
        return Plan(stop=(["%s: a symbolic link, which the cut could follow out of the checkout" % rel
                           for rel in linked], PATHS_STOP % len(linked)))
    files = [f for f in INTERNAL if os.path.lexists(tree.path(f.rstrip("/")))]
    findings = _findings(tree)
    # the tree's files as lint lists them, once, for the files a pattern of CUT_PATTERNS names, which the cut
    # removes too, and for the files of the Buck2 build (build_files)
    gone = removed + dropped + list(INTERNAL) + findings
    try:
        listing = _listed(tree, _gone_test(gone)) if listed is None else listed
    except lint.IndexUnreadable as e:
        return Plan(stop=(["git could not list this checkout's files (%s)" % (str(e) or "no message")],
                          "oft release-tree: the files of the checkout cannot be listed; nothing changed"))
    patterned = _cut_pattern_files(tree, gone, listing)
    files += patterned
    gone += patterned
    release_yaml = _public_release(tree, public)
    if release_yaml is not None:
        public.release = release_yaml
    if whole:
        rules.check(public)
        if public.errors:
            return Plan(stop=(["after the cut: %s" % e for e in public.errors],
                              "oft release-tree: %d error(s) in the facts as the release would have them; nothing "
                              "changed" % len(public.errors)))
    # every file the cut writes, in one place: the search reads it, the walk skips the old file, and the cut writes it
    writes = {os.path.join("projects", p, "project.yaml"): yamlio.dump(public.projects[p].data) for p in held_page}
    writes.update({os.path.join("projects", unit, "harness.yaml"): yamlio.dump(public.projects[p].harnesses[h].data)
                   for unit in {sid.rsplit("/", 1)[0] for sid in held_ids} for p, h in [unit.split("/")]})
    if release_yaml is not None:
        writes["release.yaml"] = yamlio.dump(release_yaml)
    # the files a held fuzz target, the field private_harnesses or a withheld flag the cut drops changes, edited line by
    # line so that every other byte stays: the project.yaml of each project that publishes; where the project's port is
    # the port's internal copy, the build record of each of its fuzz targets that the release keeps (port.repository
    # `none`); and each file of a kept build record's copy of the port that names a held fuzz target (port_writes)
    for n, proj in sorted(tree.projects.items()):
        names = held.harnesses.get(n, ())
        if n not in public.projects or n in held_page or ("private_harnesses" not in proj.data and not names
                                                            and n not in withheld_flags):
            continue
        rel = os.path.join("projects", n, "project.yaml")
        internal = bool(names) and (facts.port(proj) or {}).get("repository") == schema.INTERNAL_PORT_REPOSITORY
        try:
            raw, flags = facts.read_raw(tree.path(rel)), withheld_flags.get(n, ())
            text = cut_project_yaml(raw, names, internal, flags)
            if yamlio.load(text, rel) != public.projects[n].data:
                raise ValueError("the edit gives other facts than the cut of the facts")
            writes[rel] = text
        except ValueError as e:
            cut_problems.append("%s: %s" % (rel, e))
        for record in sorted(r for (p, _), r in records.items() if p == n and internal):
            try:
                text = cut_record_port(facts.read_raw(tree.path(record)))
            except ValueError as e:
                cut_problems.append("%s: %s" % (record, e))
                continue
            if text is not None:
                writes[record] = text
    writes.update(port_writes)
    if cut_problems:
        return Plan(stop=(cut_problems, "oft release-tree: %d file(s) that the cut cannot edit line by line for a held "
                                        "fuzz target or a withheld flag; nothing changed" % len(cut_problems)))
    # the rewritten lint-exceptions.yaml ships, so the search reads its text as the release will have it.  Its key
    # removed_by_cut lists each fuzz target whose whole proofs folder the cut removes (_plan puts that folder in
    # removed), but a held entry and a name of the needles (removed_by_cut)
    whole_folders = set(removed)
    gone_units = [u for u, kinds in sorted(tree.unit_kinds.items()) if "proofs" in kinds
                  and layout.proofs_dir(*u.split("/"), tree.unit_layout(u)) in whole_folders]
    if gone_units and needles is None:
        try:
            needles = disclosure.needles(tree, held)
        except facts.BoundedFileError as e:
            return Plan(stop=(["a holding finding's evidence cannot be read within its cap: %s" % e],
                              "oft release-tree: the evidence to search for is unreadable; nothing changed"))
    exceptions = cut_lint_exceptions(tree, removed + dropped + files + findings,
                                     removed_by_cut(gone_units, held, needles))
    if exceptions is not None:
        writes[LINT_EXCEPTIONS] = exceptions[0]
    # the packer's data files, the build cluster's readings and failure_handlers.tsv name one unit a row, so the cut
    # writes them for the units it carries, the build-cluster checks from the corpus check table, before the search reads
    # them: a row for a held project's fuzz target names what the hold withholds
    carried = {"%s/%s" % (h.project.name, h.name) for h in public.harnesses()}
    withheld = {"%s/%s" % (h.project.name, h.name) for h in tree.harnesses()} - carried
    try:
        data = cut_pack_data(tree, carried)
        cluster = cut_cluster_times(tree, carried)
        handler_rows = cut_handler_rows(tree, withheld, set(hidden))
    except (OSError, ValueError) as e:
        return Plan(stop=([str(e)], "oft release-tree: the packer's data files cannot be cut row by row, or written "
                                    "from the corpus check table, or a table of units cannot be read row by row; "
                                    "nothing changed"))
    if data is not None:
        writes.update(data[0])
    if cluster is not None:
        writes[CLUSTER_TIMES] = cluster[0]
    if handler_rows is not None:
        writes[HANDLERS] = handler_rows[0]
    # AGENTS.md ships without its marked blocks, which are for this repository only, so the search reads the text the
    # release has
    try:
        text = cut_marked_blocks(tree, AGENTS)
    except ValueError as e:
        return Plan(stop=(["%s: %s" % (AGENTS, e)], "oft release-tree: the cut cannot take the marked blocks out of "
                                                    "%s; nothing changed" % AGENTS))
    if text is not None:
        writes[AGENTS] = text
    # and each file of the Buck2 build that the release keeps, as the guards of its text cut it, which turn on no hold
    # and so stop every plan, lint's among them (build_file_guards)
    built, stops = build_file_guards(tree, build_files(tree, gone, listing), list(INTERNAL) + patterned)
    if stops:
        pairs, summary = stops[0]
        return Plan(stop=(["%s: %s" % pair for pair in pairs], summary))
    writes.update(built)
    markers = github_marker_lines(tree, gone)
    if markers:
        return Plan(stop=(markers, "oft release-tree: %d marker line(s) in a file under %s/, whose marked blocks the "
                                   "cut does not take out; nothing changed" % (len(markers), GITHUB)))
    # .gitignore without the block of the shared generated files, so that the release commits the files its last
    # render writes
    try:
        gitignore = cut_gitignore(tree)
    except ValueError as e:
        return Plan(stop=([str(e)], "oft release-tree: .gitignore's block of the shared generated files is not the one "
                                    "the cut removes; nothing changed"))
    if gitignore is not None:
        writes[GITIGNORE] = gitignore
    return Plan(kept, removed, partial, refuting, dropped, files, findings, writes, exceptions, public,
                public_folders)


def _proof_reads(root, filename, unjudged):
    with open(filename, encoding="utf-8") as source:
        value = json.load(source)
    if not isinstance(value, dict) or value.get("schema") != "proof-reads/1" or value.get("scanner") != "reads":
        raise ValueError("%s: not a proof-reads/1 record" % filename)
    listed, reads = value.get("files"), value.get("reads")
    if not isinstance(listed, list) or not isinstance(reads, dict) \
            or not isinstance(value.get("needles"), str) or not re.fullmatch(r"[0-9a-f]{64}", value["needles"]):
        raise ValueError("%s: proof files, reads and needles must be listed" % filename)
    identities = {}
    for row in listed:
        if not isinstance(row, list) or len(row) != 4:
            raise ValueError("%s: invalid proof file row %r" % (filename, row))
        path, mode, oid, size = row
        if not isinstance(path, str) or path in identities or mode not in ("100644", "100755") \
                or not isinstance(oid, str) or not re.fullmatch(r"[0-9a-f]{40}", oid) \
                or not isinstance(size, int) or size < 0:
            raise ValueError("%s: invalid or repeated proof file %r" % (filename, path))
        identities[path] = (mode, oid)
    if set(reads) - set(identities):
        raise ValueError("%s: read has no file row: %s" % (filename, sorted(set(reads) - set(identities))[0]))
    empty = {"common": False, "names": [], "runs": [], "differ": [], "tags": [], "byte_fact": None}
    for path, row in reads.items():
        if not isinstance(row, dict) or set(empty) - set(row):
            raise ValueError("%s: incomplete proof read fields" % path)
        if not isinstance(row["common"], bool) or any(not isinstance(row[key], list)
                for key in ("names", "runs", "differ")) or row["tags"] is not None \
                and not isinstance(row["tags"], list):
            raise ValueError("%s: invalid proof read fields" % path)
        if any(not isinstance(label, str) for label in row["names"]) or row["tags"] is not None \
                and any(not isinstance(tag, str) for tag in row["tags"]):
            raise ValueError("%s: invalid proof names or tags" % path)
    r = subprocess.run(["git", "-C", root, "ls-files", "-s", "-z"], capture_output=True)
    if r.returncode:
        raise ValueError("%s: git cannot list proof identities: %s" % (root, os.fsdecode(r.stderr).strip()))
    indexed = {}
    for row in r.stdout.split(b"\0"):
        if row:
            meta, raw = row.split(b"\t", 1)
            mode, oid, stage = meta.decode().split()
            path = os.fsdecode(raw)
            if re.fullmatch(r"projects/[^/]+/[^/]+/proofs/.+\.v", layout.canonical(path)):
                if stage != "0":
                    raise ValueError("%s: unresolved proof index entry" % path)
                indexed[path] = (mode, oid)
    found = {}
    for path, identity in indexed.items():
        if _under(path, unjudged):
            continue
        if path not in identities:
            raise ValueError("%s: no proof read record" % path)
        if identities[path] != identity:
            raise ValueError("%s: proof read mode or blob differs from the index" % path)
        found[path] = reads.get(path, empty)
    return found, indexed


def _recorded_names(records, skip):
    """[(path, label)]: each name that a proof file's record holds, without the files that the search leaves out by
    SKIP. Both hold some 400,000 paths."""
    skip = {path.rstrip("/") for path in skip}
    return [(rel, label) for rel, row in records.items() if row.get("names") and disclosure.reads_blob(rel, skip)
            for label in row["names"]]


def run(root, out=sys.stdout, kept_public=(), public_tree=None, proof_reads=None):
    """The cut of the checkout at ROOT, in place.  KEPT_PUBLIC: the fuzz targets <project>/<harness> of --kept-public,
    whose folder projects/<project>/<harness> holds public main's bytes: the plan of the proofs folders (_plan) leaves
    it whole, and the disclosure search and the check of the generated files (check_generated) do not read it.  A value
    of another shape, or that names a project's own folder (layout.NOT_A_HARNESS), is refused before the checkout is
    read, and one that names no fuzz target of the checkout's facts (no projects/<project>/<harness>/harness.yaml) once
    they are loaded, before any change.  PUBLIC_TREE: --public-tree (public main's head H), or None.  When it is given,
    the disclosure search reads no file whose blob H holds at the same path (public_same)."""
    odd = [u for u in kept_public if not (u.count("/") == 1 and PROJECT_NAME.fullmatch(u.split("/")[0])
                                          and HARNESS_NAME.fullmatch(u.split("/")[1])
                                          and u.split("/")[1] not in layout.NOT_A_HARNESS)]
    if odd:
        for u in odd:
            print("error: --kept-public %r is no fuzz target <project>/<harness>" % u, file=out)
        print("oft release-tree: %d --kept-public that name no fuzz target; nothing changed" % len(odd), file=out)
        return 1
    root = os.path.abspath(root)
    # A facts path is untrusted until this check says it cannot point outside root. facts.load and rules.check inspect
    # source/ and finding files, so this precedes every checkout read.
    links = checkout_links(root)
    if links:
        for rel in links:
            print("error: %s: a symbolic link, which the cut could follow out of the checkout" % rel, file=out)
        print("oft release-tree: %d path(s) that are not plain directories or expected files; nothing changed"
              % len(links), file=out)
        return 1
    tree = facts.load(root)
    rules.check(tree)
    if tree.errors:
        for e in tree.errors:
            print("error: " + e, file=out)
        print("oft release-tree: %d error(s) in the facts; nothing changed" % len(tree.errors), file=out)
        return 1
    # a value of --kept-public of the right shape whose fuzz target the facts do not hold: the folder it names would
    # leave the stray-file check, the disclosure search and the check of the generated files with no fuzz target there
    targets = {"%s/%s" % (h.project.name, h.name) for h in tree.harnesses()}
    absent = [u for u in kept_public if u not in targets]
    if absent:
        for u in absent:
            print("error: --kept-public %r is no fuzz target of the checkout: it has no %s"
                  % (u, os.path.join("projects", u, "harness.yaml")), file=out)
        print("oft release-tree: %d --kept-public that name no fuzz target of the checkout; nothing changed"
              % len(absent), file=out)
        return 1
    held = facts.hold(tree)
    problem = private_harnesses_problem(tree, held)
    if problem:
        print("error: " + problem, file=out)
        print("oft release-tree: the held fuzz targets of %s are not those of the private_harnesses fields; nothing "
              "changed" % generate.PRIVATE_HARNESSES, file=out)
        return 1
    held_ids, held_units = held.ids, held.entries
    # the needles of the search, before the plan: the plan's lint-exceptions.yaml lists no fuzz target whose name is
    # one of them (removed_by_cut)
    try:
        needles = disclosure.needles(tree, held)
    except facts.BoundedFileError as e:
        print("error: a holding finding's evidence cannot be read within its cap: %s" % e, file=out)
        print("oft release-tree: the evidence to search for is unreadable; nothing changed", file=out)
        return 1
    # what the release keeps and writes, and the facts as it will have them, checked before the first change: plan
    # stops where the cut stops
    try:
        records, proof_files = (_proof_reads(root, proof_reads, ["projects/" + u for u in kept_public])
                                if proof_reads is not None else (None, {}))
    except (OSError, ValueError) as e:
        print("error: %s" % e, file=out)
        print("oft release-tree: proof read records are incomplete; nothing changed", file=out)
        return 1
    cut = plan(tree, held, kept_public=kept_public, needles=needles, proof_reads=records)
    if cut.stop is not None:
        errors, last = cut.stop
        for e in errors:
            print("error: " + e, file=out)
        print(last, file=out)
        return 1
    kept, removed, partial, refuting = cut.kept, cut.removed, cut.partial, cut.refuting
    dropped, files, findings, writes, exceptions = cut.dropped, cut.files, cut.findings, cut.writes, cut.exceptions
    public = cut.public
    # an internal path the render gives (tools/publish/private-harnesses.txt, which names each held fuzz target) is no
    # file of the release: the cut removes tools/publish/ whole, so it neither searches nor keeps one
    rendered = {rel: text for rel, text in generate.render_all(public).items() if not paths.is_internal(rel)}
    # a folder of KEPT_PUBLIC is not searched, neither its files on disk (cut.skip) nor what the cut renders or writes
    # there: it holds public main's bytes, which the platform release's cut puts back after its last render.  With
    # PUBLIC_TREE, no file on disk whose blob H holds at the same path is searched either: its bytes are public already
    # (OSSV-1079's rule R1).  Each render and write is searched as without it
    skip = cut.skip
    if public_tree is not None:
        try:
            skip = skip + sorted(public_same(root, public_tree))
        except ValueError as e:
            print("error: --public-tree %s: %s" % (public_tree, e), file=out)
            print("oft release-tree: the files that public main's head holds are not known; nothing changed", file=out)
            return 1
    proof_names = []
    if records is not None:
        proof_names = _recorded_names(records, skip)
        print("oft release-tree: %d proof files not opened" % len(proof_files), file=out)
        skip = skip + list(proof_files)
    named = sorted(set(proof_names + disclosure.search(
        root, needles, skip, {rel: text for rel, text in {**rendered, **writes}.items()
                             if not _under(rel, cut.public_folders)})))
    if named:
        for rel, label in named:
            print("error: %s names %s" % (rel, label), file=out)
        print("oft release-tree: %d disclosure(s) of what is held back in files the release keeps; nothing changed"
              % len(named), file=out)
        return 1
    # a stale rendering would fail only after the cut: find it first.  Not the shared generated files
    # (paths.SHARED): the line commits none of them, so a checkout holds none or a render that may be stale, and this
    # run's own final render writes them into the cut.  Not the files of a folder of KEPT_PUBLIC either: they are
    # public main's bytes, which public main's tools rendered, and the platform release's cut puts them back after its
    # last render.
    buf = io.StringIO()
    if check_generated(root, cut.public_folders, buf):
        out.write(buf.getvalue())
        print("oft release-tree: the generated files are not current (run ./oft generate); nothing changed", file=out)
        return 1
    # every check has passed: only now does anything change
    for rel in removed + dropped:
        _remove(tree, rel, out)
    for rel, text in sorted(writes.items()):
        with open(tree.path(rel), "w", encoding="utf-8") as f:
            f.write(text)
        if rel == LINT_EXCEPTIONS:
            if exceptions[1]:
                print("rewrote %s without the exception(s) for %s, which the release does not carry"
                      % (LINT_EXCEPTIONS, ", ".join(exceptions[1])), file=out)
            if exceptions[2]:
                print("listed in %s, under %s, the fuzz target(s) whose proofs folder the cut removes: %s"
                      % (LINT_EXCEPTIONS, lint.REMOVED_KEY, ", ".join(exceptions[2])), file=out)
            elif not exceptions[1]:
                print("rewrote %s without its key %s: the cut removes no fuzz target that the key may name"
                      % (LINT_EXCEPTIONS, lint.REMOVED_KEY), file=out)
        elif rel == GITIGNORE:
            print("rewrote %s without the block of the shared generated files (%d lines), which the release commits"
                  % (GITIGNORE, 1 + len(SHARED_IGNORES)), file=out)
        else:
            print("wrote %s as the release has it" % rel, file=out)
    # the generated files were current before the cut, so a generated file its facts no longer produce (the
    # Characterise.v of a harness whose agreements all went, say) is one the cut left behind; the final render writes
    # the rest
    for rel in generate.existing_generated(root):
        if rel not in rendered:
            _remove(tree, rel, out)
    # the facts were loaded, and checked, with the findings in place: only now are they cut
    for f in files:
        p = tree.path(f.rstrip("/"))
        if os.path.isdir(p) and not os.path.islink(p):
            shutil.rmtree(p)
        else:
            os.remove(p)
    gone = []
    for rel in findings:
        if not os.path.lexists(tree.path(rel)):
            continue   # a held project's own folder, removed above, held it
        if os.path.isdir(tree.path(rel)):
            shutil.rmtree(tree.path(rel))
            gone.append(rel + "/")
        else:
            os.remove(tree.path(rel))
            gone.append(rel)
    gone += files
    for p in sorted(held.held):
        print("held back by a finding that is not public: %s" % p, file=out)
    for sid in sorted(held_ids):
        print("held back by an open finding: %s" % sid, file=out)
    for unit in sorted(held_units):
        print("held back by private_harnesses: %s" % unit, file=out)
    for sid in refuting:
        print("held back as a refutation: %s" % sid, file=out)
    for unit in partial:
        print(PARTIAL % unit, file=out)
    print("oft release-tree: kept %d proof(s) of %d fuzz target(s); removed %d path(s) of proofs folders; removed %s"
          % (len(kept), len({os.path.dirname(k) for k in kept}), len(removed), " and ".join(gone)), file=out)
    rc = generate.run(root, out=out)
    if rc == 0:
        print("the cut's statements, for its CHANGELOG.md section: %s" % generate.counts_sentence(public),
              file=out)
    return rc
