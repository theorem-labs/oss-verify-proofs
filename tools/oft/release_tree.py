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
fuzz target held whole keeps none).  Nothing reads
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
removed whole, and never read for what is held back); it rewrites
tools/oft/lint-exceptions.yaml without each entry whose path, in either layout's form, is at or
under a path the cut removes (an entry left for it would be unused, and a lint finding in the
release), and without every licence-pending entry, so a release carries none (the lines above its
`exceptions` key stay as written); it writes .gitignore without the block of the shared
generated files (GITIGNORE_MARKER and the line of each pattern of paths.SHARED under it, which
keep them out of this repository's commits: cut_gitignore), so a release commits what its last
render writes, and a .gitignore with no such block stays as it is; and it renders
the generated files again, so the statuses in the pages and the index say what the release
holds.  It names what it holds back (each project a finding holds back whole, each statement an
open finding holds back, each fuzz target of private_harnesses, and each refuting proof of a
fuzz target that ships), and each fuzz target
whose lib/ it keeps while removing some of its statement directories (that lib/ may hold
their proofs).  It writes AGENTS.md and .github/workflows/pr.yml without each marked block (from
a line that holds BEGIN-INTERNAL through the next line that holds END-INTERNAL).  Everything else (the facts,
CHANGELOG.md among them, counterexamples) is left
as it is, so the release's CHANGELOG section must describe only what the release carries.

A project.yaml or a harness.yaml that names its own model (its semantics and images blocks,
OSSV-775) keeps them in the release, so the release states each unit's own model (OSSV-798):
the cut's line edits keep every other byte of a project.yaml, and a harness.yaml that the cut
writes again for its held statements keeps its keys in their order, so its blocks stay its last
entries.  A project held whole carries its held form, which names no model (facts.held_form),
and a fuzz target that private_harnesses holds goes whole.

With --publish-archives-with-held <project>/<harness> (ARCHIVES_WITH_HELD, repeatable), a held fuzz
target whose folder a published -bin archive of its project carries keeps an entry in project.yaml:
archives_with_held_entry, where its entry stood, so oft fetch skips that folder of the archive.  The
cut's facts have the same entry.  The disclosure search reads project.yaml and the render without
these entries.  The cut refuses a value that is no held fuzz target of a project that publishes, or
whose entry is not in its project's harnesses (archives_with_held_problems).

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
edit for a held fuzz target or a withheld flag cannot keep a file as the cut's facts have it; AGENTS.md or pr.yml holds
a marker line with no partner (a start inside a block, an end outside one, a start never ended, or both texts on one
line), or holds a marked block and is not UTF-8 text; pr.yml holds a marked block and a marker line that is no comment
line (spaces, then #), or, without its marked blocks, does not load as YAML or has no step `id: plan` with a `run`
script in its plan job, the step the release gate reads; a file under .github/ other than pr.yml holds a marker line,
whose block the cut would not take out (a comment line whose comment begins with BEGIN-INTERNAL or END-INTERNAL, text
after the word included; a later mention of the word is none: github_marker_lines); the facts as the release will have
them have an error; .gitignore holds the marker line of the block of the shared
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
import collections
import copy
import glob
import io
import os
import re
import shutil
import subprocess
import sys

import yaml

from . import deviation, disclosure, facts, generate, layout, lint, pack, paths, rules, schema, yamlio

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
# lint.LINT_ONLY_INTERNAL, a directory with its trailing / and a file as it is: .github/workflows/search-rows.yml,
# which publishes the search rows of main's commits with this repository's own account (OSSV-464), dev/enroll/, the
# enrollment scripts'
# place outside tools/, where they move from tools/enroll/ (OSSV-276; paths.TABLE's tools/enroll/** row, and so
# tools/enroll/ here, then match nothing until paths.py next changes), .github/rekey-window, the file whose bytes
# say whether a re-key window is open, which pr.yml's rekey job reads on this repository's main and which a release,
# having no such window, never carries (OSSV-413), dev/gateway-model/, the model gateway's formal model, which no
# release carries (OSSV-498), .github/workflows/gateway-model.yml, which builds and checks it,
# .github/workflows/gateway-model-group.yml, the workflow of the model's jobs in a merge queue group, which pr.yml's
# gateway_model job calls (the cut drops both the file and, by the marked blocks of pr.yml, that job and each line of
# pr.yml that names it, OSSV-1046), dev/evals/, the tools
# that run this repository's evals, which no release carries (OSSV-643), .github/workflows/paired-run.yml, which
# runs the paired run's tests, repo-pairs/, the nine workflows of the repository pair and .public/ (Dispatch issue
# OSSV-602), .github/workflows/rocq-release.yml, the shared Rocq build service's release test, the one workflow whose
# token its release-test account accepts (OSSV-299, INFRA-4207), the two files of the CI reviewer, the release workflow
# of this repository,
# .github/workflows/held-refscan.yml, the daily scan of the public refs for held fuzz targets, which the pull request of
# Dispatch issue OSSV-377 adds, .github/workflows/held-content-private.yml, the scan of the public repository's pull
# requests with the private rows, which no release carries (Dispatch issue OSSV-898),
# .github/workflows/verdicts.yml, the one writer of the store of build-cluster results
# (Dispatch issue OSSV-832), which no check opens and no release carries, .github/README.md, the page GitHub shows on
# this repository's front page in place of the root README.md, which OSSV-668 stops committing (no release carries the
# page, since a release keeps its own rendered README.md), .github/workflows/candidate.yml, the workflow that makes a
# release candidate at each push to this repository's main (Dispatch issue OSSV-892), which no check opens and no
# release carries, .github/actions/check-route/action.yml, the internal local action that the pull request of
# Dispatch issue OSSV-1011 adds, which holds the route of the proof checks of a pull request and calls agent-infra's
# action: it is here first, since pr.yml lints a change by its base's rules, it is named by its exact path, so a
# neighbour gets no class, and no release carries it, and last .github/scripts/pr/stream-tools-test-blobs.sh (below).
# The two files of the CI reviewer, which the pull request of
# Dispatch issue OSSV-774 adds, are .github/workflows/ci-review.yaml, the caller that runs agent-infra's CI reviewer on
# each pull request that Legion does not run, and .github/ci-review.md, the rules file that holds this repository's own
# check for that reviewer.  The public repository can use neither: the caller calls a workflow of agent-infra, and the
# rules file holds this repository's own check.  So no release carries them.  The release workflow of this repository,
# .github/workflows/platform-release.yml, which the pull request of Dispatch issue OSSV-838 adds, makes each platform
# release from this repository's main.  It never ships: only this repository makes a release, as with publish.yml and
# publish-gate.yml below.
# .github/workflows/rocq-dev.yml, which the pull request of Dispatch issue OSSV-868 adds: the weekly check of every
# unit on a checker built from upstream Rocq's dev, which gates nothing and calls agent-infra's CI route; it is here
# first, since pr.yml lints a change by its base's rules; no release carries it.  It comes after verdicts.yml and before
# .github/workflows/dequeued.yml.
# .github/workflows/dequeued.yml, which the pull request of Dispatch issue INFRA-5358 adds: on pull_request_target's
# `dequeued`, it cancels the pr.yml runs of the merge queue groups a pull request left.  The public repository has no
# merge queue, so no release carries it.  It comes after rocq-dev.yml and before .github/workflows/enroll-push.yml.
# .github/workflows/enroll-push.yml, which the pull request of Dispatch issue OSSV-1027 adds: on a push to an
# enroll/<p> branch, or to a build-only/<p>/input-row-<...> branch, it starts that project's image build
# (enroll-build.yml).  It runs in this repository alone, so no release carries it.  It comes after dequeued.yml and
# before .github/README.md.
# .github/scripts/pr/stream-tools-test-blobs.sh, the script of the step of pr.yml's stream_tools job that fetches the
# blobs the job's tests read.  It holds the full ids of two internal commits, so the release gate's check of commits
# refuses a release that carries it.  Only the internal stream_tools job uses it.  pr.yml runs that step only where the
# base holds the script (the step's `if:` ends in hashFiles of that path), so on public main the step is skipped.  So
# no release carries it.  It is the last entry of lint.LINT_ONLY_INTERNAL: it comes after
# .github/actions/check-route/action.yml and before approvals.yaml, the first entry of the INTERNAL of paths.py.
INTERNAL = (
    # first, as in lint.LINT_ONLY_INTERNAL: .github/workflows/search-rows.yml, which publishes the search rows of
    # main's commits with this repository's own account (OSSV-464)
    ".github/workflows/search-rows.yml",
    "dev/enroll/",
    ".github/rekey-window",
    "dev/gateway-model/",
    ".github/workflows/gateway-model.yml",
    ".github/workflows/gateway-model-group.yml",
    "dev/evals/",
    ".github/workflows/paired-run.yml",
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
    ".github/workflows/rocq-release.yml",
    ".github/workflows/ci-review.yaml",
    ".github/ci-review.md",
    ".github/workflows/platform-release.yml",
    ".github/workflows/held-refscan.yml",
    ".github/workflows/held-content-private.yml",
    ".github/workflows/verdicts.yml",
    ".github/workflows/rocq-dev.yml",
    ".github/workflows/dequeued.yml",
    ".github/workflows/enroll-push.yml",
    ".github/README.md",
    ".github/workflows/candidate.yml",
    ".github/actions/check-route/action.yml",
    ".github/scripts/pr/stream-tools-test-blobs.sh",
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


def _inside_a_cut(rel):
    """Whether `rel` is inside an INTERNAL entry this cut removes whole, rather than being that entry itself.

    The gate below exists so that no facts path the cut reads can point out of the checkout; it runs before
    `facts.load`, which is why it cannot wait for the cut.  A file inside `tools/enroll/`, or inside `dev/stream/` but
    `dev/stream/data/corpus-checks.tsv` (below), is read by nothing here and is deleted whole by `shutil.rmtree`,
    which unlinks a child link rather than following it, so a link there can take the cut nowhere.  Gating it instead
    refuses the whole cut: with `dev/stream/lane/`'s three mirrored links in the tree, `oft release-tree` exited 1 and
    changed nothing, so the first release cut from a main carrying them would have failed (the review of pull request
    669, B1).  The entry itself is still gated: a link AT `dev/stream` is what rmtree would follow.

    The directories of INTERNAL meet that test, and all are meant: `dev/stream/`, `tools/enroll/`, `dev/enroll/`,
    `dev/gateway-model/`, `dev/evals/`, `repo-pairs/`, `.public/`, `tools/publish/`, `changes/`, `docs/reference/` and
    the two skill directories of SKILLS.  None is read by `facts.load` or `rules.check`, and no later step of the cut
    reads a file in one but `dev/stream/data/corpus-checks.tsv` and two files of `tools/publish/` (below) --
    `tools/enroll/` and `dev/enroll/` are the enrollment scripts that enroll.yml runs (they move from the first to the
    second, OSSV-276), `dev/gateway-model/` the model gateway's formal model (OSSV-498), `dev/evals/` the tools that
    run this repository's evals (OSSV-643), `repo-pairs/` the parts of the repository pair and `.public/` the public
    text of files that the export publishes at other paths (Dispatch issue OSSV-602), `tools/publish/`
    the publication's own tools, `changes/` the change ledgers, `docs/reference/` the reference book and the skill
    directories agents' instructions -- and each is removed by one `shutil.rmtree`.  Under INTERNAL the cut reads five
    things: `approvals.yaml`, a fact file, which `facts.load` reads and `rules.check` checks while it exists, and which
    no step of the cut reads for the proofs the cut keeps; `dev/stream/data/corpus-checks.tsv`, which `cut_pack_data`
    reads when `tools/oft/pack.py` is a file, to write the release's `tools/oft/templates/farm-checks.tsv`; each
    regular file under `.github/` but pr.yml, the INTERNAL files there among them, whose marker lines
    `github_marker_lines` reads; `tools/publish/private-harnesses.txt` (generate.PRIVATE_HARNESSES), which
    `private_harnesses_problem` holds to the private_harnesses fields before the cut removes it, and which
    `check_generated` then compares with its render; and `tools/publish/public-before-hold.tsv`
    (disclosure.PUBLIC_BEFORE_HOLD), which `disclosure.needles` reads when a project is held whole.
    `private_harnesses_problem` and `disclosure.needles` read their file with `facts.read_bounded`, which never follows
    a symbolic link (`facts.open_bounded` opens with O_NOFOLLOW): a link at the first file stops the cut, before
    `check_generated` runs, as a file that cannot be read, and a link at the second reads as no record
    (disclosure.public_before_hold), so that no needle relaxes.  So a link there takes the cut nowhere either.  The
    name scan's step in pr.yml plans the cut with `facts.load`, `facts.hold`, `plan` (whole=False) and
    `lint._cut_texts` alone, and these read neither file.  The rest, `review.md` among them,
    are only listed and deleted.  The other entries are files, not directories, so no path is ever "inside" them and the
    gate still covers every one of them; that is why this skip is of a path inside a cut entry rather than of
    INTERNAL itself, and why the cut cannot simply run before the gate.  A link under `tools/enroll/` is still
    refused by `oft lint`, whose LINKS_ALLOWED is `dev/stream/lane/` alone, so it cannot reach main in the first
    place: the two rules answer different questions and both are kept.  A link at `dev/stream/data/corpus-checks.tsv`
    is inside `dev/stream/` too, so the gate skips it, and `cut_pack_data` would open the file through it.  Such a
    link still cannot reach the cut: `oft lint` refuses every link outside LINKS_ALLOWED (`dev/stream/lane/`, in
    tools/oft/lint.py), so it cannot reach main.  The name scan's step in pr.yml plans the change's head with the call
    that lint's own rule `held` makes in the lint step: `release_tree.plan(tree, hold, whole=False)`, after
    `facts.load` (`release_search`, in tools/oft/lint.py).  So the step's plan reads no file that lint's plan of the
    same head does not read.  A directory entry of INTERNAL ends in `/` (as INTERNAL in paths.py writes it), and an
    entry is compared without it, so `dev/stream` and `dev/stream/` read alike.
    """
    return any(rel.startswith(entry.rstrip("/") + "/") for entry in INTERNAL)


def checkout_links(root):
    """Every symbolic link in root outside an ignored path (paths.ignored) and outside what the cut removes whole
    (_inside_a_cut), before facts.load can read through one."""
    found = []
    for d, dirs, files in os.walk(root):
        rd = os.path.relpath(d, root)
        rd = "" if rd == "." else rd + os.sep
        found += [rd + n for n in dirs + files
                  if os.path.islink(os.path.join(d, n))
                  and not paths.ignored((rd + n).replace(os.sep, "/"))
                  and not _inside_a_cut((rd + n).replace(os.sep, "/"))]
        dirs[:] = [x for x in dirs if not paths.ignored((rd + x).replace(os.sep, "/"))]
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


def tools_problems(tree, checkout=None):
    """Why tools/oft may not be published on its own, ahead of a release, as the runner image publishes a copy of it
    (.github/workflows/images.yml): [] when it may.  These are the rules of `oft release-tree` that reach a file under
    tools/oft: facts with an error, which may hide what is held back; and a file under tools/oft that discloses what
    facts.hold holds back, by its bytes or its path (disclosure.search, the release's own search).  A file at an
    ignored path is a problem of its own here: the search does not read it, and a copy of the directory takes it
    whether or not git tracks it.  The facts are tree's; the tools/oft judged is checkout's (a directory, another
    checkout such as the public repository's), else tree's own."""
    rules.check(tree)
    if tree.errors:
        return ["the facts have an error, so what a release holds back is not known: %s" % e for e in tree.errors]
    root = tree.root if checkout is None else checkout
    tools = os.path.join(root, "tools")
    skip = [n for n in os.listdir(root) if n != "tools"]
    skip += ["tools/" + n for n in (os.listdir(tools) if os.path.isdir(tools) else []) if n != "oft"]
    try:
        needles = disclosure.needles(tree, facts.hold(tree))
    except facts.BoundedFileError as e:
        return ["a holding finding's evidence cannot be read within its cap, so what may not ship is not known: %s" % e]
    out = ["%s names %s" % (rel, label) for rel, label in disclosure.search(root, needles, skip, {})]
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
# the others, and FARM_CHECKS, which this repository does not have, from the corpus check table (CORPUS_CHECKS, under
# dev/stream/, which the cut removes), since pack.farm_checks reads the table here and the public repository has no
# table.  A tree with the packer and no table refuses, as a release whose sweep summary could name no standing check
# for any unit it leaves out.  No gate hashes any of the three, and keys.NOT_THE_CHECKER leaves each out of
# keys.checker, so the release's tools/oft hashes as this repository's does, no unit's key moves, and pack.py itself
# ships as it is.
PACK = os.path.join("tools", "oft", "pack.py")
SWEEP_TIMES = os.path.join("tools", "oft", "templates", "sweep-times.tsv")
PROOF_TIMES = os.path.join("tools", "oft", "proof-times.tsv")
FARM_CHECKS = os.path.join("tools", "oft", "templates", "farm-checks.tsv")
CORPUS_CHECKS = os.path.join("dev", "stream", "data", "corpus-checks.tsv")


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
    carries.  FARM_CHECKS always: one row for each unit of `keep` with a `pass` row in the tree's corpus check table
    (pack.corpus_farm_checks: the last one), sorted by unit.  SWEEP_TIMES and PROOF_TIMES each when it changes: every
    line as written but the rows of the units not in `keep`.  The units dropped are those not in `keep` that have a
    reading, a size or a `pass` row.  The cut stops here rather than ship rows nobody filtered on a tree with no corpus
    check table, a table the packer cannot read, and a sweep-times file or a sizing table that is not there or that the
    packer cannot read row by row (pack.read_sweep_times and pack.sweep, pack.table_lines and pack.load).  None when
    there is no pack.py, so no packer to read any of them."""
    if not os.path.isfile(tree.path(PACK)):
        return None
    if not os.path.isfile(tree.path(CORPUS_CHECKS)):
        raise ValueError("%s: no corpus check table, which the release's %s is written from"
                         % (CORPUS_CHECKS, FARM_CHECKS))
    farm, gone = [], set()
    for row in pack.corpus_farm_checks(tree.path(CORPUS_CHECKS)):
        if row[0] in keep:
            farm.append(row)
        else:
            gone.add(row[0])
    writes = {FARM_CHECKS: pack.farm_checks_text(farm)}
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
# the workflow that checks each change; its marked blocks hold what only this repository runs (the route of the proof
# checks, Dispatch issue OSSV-1011, and the gateway model's job gateway_model with each line that names it, Dispatch
# issue OSSV-1046)
PR_YML = ".github/workflows/pr.yml"


def strip_internal_blocks(text):
    """text without each marked block of AGENTS.md or of .github/workflows/pr.yml (cut_marked_blocks).  A block is text
    for this repository only; it runs from a line that holds BEGIN-INTERNAL (a start) through the next line that holds
    END-INTERNAL (an end), in those capitals, anywhere in the line.  The text is split at every line break that
    str.splitlines knows, and each removed line goes with its own line ending, so an end line that is the last line with
    no line ending goes too, and a text that is one block only gives "".  Every other line stays as it is.  A marker
    line with no partner is a ValueError: a line that holds both texts, a start inside a block, an end outside one, or a
    start never ended.  The reading is line for line that of agents_md_cut_ok in tools/publish/verify and must stay so,
    for a tree the cut accepts must make an AGENTS.md and a pr.yml that the publication gate accepts; AgentsMdCut in
    tools/publish/tests/test_verify.py runs both on the same texts to hold the two equal.  dev/gateway-model/ci/route.sh
    holds one more copy of the reading (its Python's `released`, since that script imports nothing of tools/oft), which
    must read the blocks the same way."""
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


def _plan_step_lost(text):
    """Why the release gate cannot read the plan step from text, the strip of PR_YML, or None when it can.  The reading
    is that of public_ci_plan_step in dev/stream/bin/ossv-gate, which is its authority and which it follows (this module
    may not import dev/stream/, which no release carries): yaml.safe_load, as the gate loads the file, with every
    exception taken as a text that does not load (a value that does not fit its YAML type, such as `!!int abc`, raises
    no YAMLError); then `jobs` a mapping, its `plan` a mapping, the plan job's `steps` a list, exactly one step that is
    a mapping with `id: plan`, and that step's `run` a string.  It reads nothing else of the jobs: a job of pr.yml may
    move into a called workflow, so a strip without another job, or with a `needs` that names a job a block held, is
    not refused."""
    try:
        doc = yaml.safe_load(text)
    except Exception:
        return "without its marked blocks it does not load as YAML, so the release gate cannot read its plan step"
    jobs = doc.get("jobs") if isinstance(doc, dict) else None
    plan = jobs.get("plan") if isinstance(jobs, dict) else None
    steps = plan.get("steps") if isinstance(plan, dict) else None
    found = [s for s in (steps if isinstance(steps, list) else []) if isinstance(s, dict) and s.get("id") == "plan"]
    if len(found) != 1 or not isinstance(found[0].get("run"), str):
        return ("without its marked blocks it has no step `id: plan` with a `run` script in its plan job, which the "
                "release gate reads")
    return None


def cut_marked_blocks(tree, rel):
    """The file rel of tree, AGENTS or PR_YML, as the release has it (strip_internal_blocks), or None when there is
    nothing to write: no regular file there, or a file with no marked block, whatever its bytes.  A link there is not
    read (checkout_links has refused it already).  The file is read as bytes and decoded as UTF-8 with surrogateescape,
    as agents_md_cut_ok reads it, so a line break other than LF stays as it is.  A ValueError, whose text the caller
    prefixes with rel, when strip_internal_blocks refuses the text, whether or not the file holds a whole block; and,
    when it holds one, for PR_YML a line that holds BEGIN-INTERNAL or END-INTERNAL and is no comment line (spaces, then
    `#`; a tab is no space here, and text after the word is allowed, so a marker line may say why), for either file a
    text that is not UTF-8, which the cut cannot write (the N of its `byte N` is the offset, counted from 0, of the
    first byte that is not UTF-8), and for PR_YML a strip from which the release gate cannot read the plan step
    (_plan_step_lost).  Those three run after the return of None: once strip_internal_blocks accepts a text, each of its
    marker lines is in a block, so a marker line that is no comment line is a block's, and a file with no marker line
    meets none of them (its YAML is not read)."""
    p = tree.path(rel)
    if not os.path.isfile(p) or os.path.islink(p):
        return None
    with open(p, "rb") as f:
        data = f.read()
    text = data.decode("utf-8", "surrogateescape")
    cut = strip_internal_blocks(text)
    if cut == text:
        return None
    if rel == PR_YML:
        for n, line in enumerate(text.splitlines(True), 1):
            word = next((w for w in ("BEGIN-INTERNAL", "END-INTERNAL") if w in line), None)
            if word is not None and not line.lstrip(" ").startswith("#"):
                raise ValueError("line %d holds %s and is not a comment line (spaces, then #), as each marker line "
                                 "of pr.yml must be" % (n, word))
    try:
        data.decode("utf-8")
    except UnicodeDecodeError as e:
        raise ValueError("it holds a marked block and is not UTF-8 text (byte %d), so the cut cannot write it"
                         % e.start) from None
    if rel == PR_YML and (lost := _plan_step_lost(cut)) is not None:
        raise ValueError(lost)
    return cut


# The directory of the workflows, their scripts and the local actions, where pr.yml alone may hold marker lines
GITHUB = ".github"
MARKER_WORDS = ("BEGIN-INTERNAL", "END-INTERNAL")


def github_marker_lines(tree):
    """Each marker line of a file under GITHUB other than PR_YML, as the cut's stop names it ("<file>: line N ..."),
    by path and then by line: [] when there is none.  The cut takes the marked blocks out of AGENTS.md and pr.yml alone
    (cut_marked_blocks), so a block that moves out of pr.yml, into a called workflow or a local action, would ship
    whole; R4 of Dispatch issue OSSV-1011 has the cut refuse such a tree instead.  A marker line is one that, with its
    line ending and the spaces and tabs before it taken off, begins with #, and whose text after its leading #, spaces
    and tabs begins with BEGIN-INTERNAL or END-INTERNAL, in those capitals: `# BEGIN-INTERNAL` and `  #END-INTERNAL`
    count, and so does `# BEGIN-INTERNAL: why`, since a start line of pr.yml may say why after its word.  A line where
    the word comes later does not count, so prose about the marker lines (`# the lines # BEGIN-INTERNAL and ...`) may
    stand in any file; nor does the word after code on its line, or in other capitals.  So each line counted is one
    that strip_internal_blocks reads as a marker and that is a comment and nothing else.  Every regular file is read,
    whether the release keeps it or removes it (INTERNAL): the rule is where the file is.  A file is read as bytes,
    decoded as UTF-8 with surrogateescape, as cut_marked_blocks reads, and split at every line break that
    str.splitlines knows.  A symbolic link is not read (checkout_links has refused each outside what the cut removes
    whole)."""
    top = tree.path(GITHUB)
    if not os.path.isdir(top) or os.path.islink(top):
        return []
    found = []
    for d, dirs, files in os.walk(top):
        dirs.sort()
        for name in sorted(files):
            p = os.path.join(d, name)
            rel = os.path.relpath(p, tree.root).replace(os.sep, "/")
            if rel == PR_YML or os.path.islink(p) or not os.path.isfile(p):
                continue
            with open(p, "rb") as f:
                text = f.read().decode("utf-8", "surrogateescape")
            for n, line in enumerate(text.splitlines(), 1):
                comment = line.lstrip(" \t")
                rest = comment.lstrip("# \t") if comment.startswith("#") else ""
                word = next((w for w in MARKER_WORDS if rest.startswith(w)), None)
                if word is not None:
                    found.append("%s: line %d is a marker line (%s), which only pr.yml may hold under %s/, as the cut "
                                 "takes no marked block out of this file" % (rel, n, word, GITHUB))
    return found


# The block of the shared generated files in .gitignore: the marker line GITIGNORE_MARKER, then SHARED_IGNORES, one
# line for each pattern of paths.SHARED ("/" and its pattern, a project's folder as *), in that order.  OSSV-668 adds
# the block to .gitignore, so that main commits none of those files: ./oft generate --shared-only renders them.  A
# release commits the files its last render writes, so the cut writes .gitignore without the block (cut_gitignore).
# tools/publish/verify holds a copy of the marker and the lines, to accept that change in a publication
# (gitignore_block_dropped), and tools/publish/tests/test_verify.py holds the two equal.  The marker is a literal
# (adjacent string literals, never an expression), since that test reads it with ast.literal_eval from this file's
# syntax tree.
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
    rel = rel.replace(os.sep, "/")
    return any(rel == t or rel.startswith(t + "/") for t in (t.replace(os.sep, "/").rstrip("/") for t in tops))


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


def cut_lint_exceptions(tree, cut):
    """(text, dropped entries): tools/oft/lint-exceptions.yaml without each entry for a file the cut removes
    (_cut_entry), in either layout (lint matches an entry through layout.canonical), which the
    release does not carry (an entry left for it would be unused, and a finding in the public tree), and which may
    name what is held back, and without every licence-pending entry.  Every line above the `exceptions` key (the
    leading comment, the schema) is kept as
    written; the list, and anything after it, is written again in the canonical form, so a comment among the entries
    is not kept (an entry's why belongs in its reason).  None when no entry is dropped."""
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
    if not gone:
        return None
    keys = yaml.compose(text, Loader=yamlio.StrictLoader).value
    line = next(k.start_mark.line for k, _ in keys if k.value == "exceptions")
    rest = {k.value: data[k.value] for k, _ in keys if k.start_mark.line >= line}
    rest["exceptions"] = [e for e in entries if _cut_entry(e, goes) is None]
    return "".join(text.splitlines(True)[:line]) + yamlio.dump(rest), gone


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


def cut_withheld(public, pages):
    """Drop from the project.yaml data of each project of public, the facts that facts.cut left, that publishes (not
    one of pages, the held pages facts.cut returned) each flag of `withheld` that no item of the cut is withheld for
    (lint.withheld_reasons, of each harness the cut keeps; lint.WITHHELD_FLAG gives each flag's reason).  A fuzz target
    or a statement that the cut takes out may hold the project's only item withheld for a reason, and lint refuses a
    flag that nothing is withheld for.  When no flag that is set is left, every flag goes, and the key with them, since
    a `withheld` that names no reason is an error of the facts (rules).  Returns {project: the flags dropped, sorted}
    for each project that loses one.  The cut writes the same edit into each project.yaml (cut_project_yaml), and
    tools/publish/verify computes the flags with this function to check that edit."""
    out = {}
    for n, proj in sorted(public.projects.items()):
        wh = proj.data.get("withheld") or {}
        if n in pages or not wh:
            continue
        reasons = set().union(*(lint.withheld_reasons(h) for h in proj.harnesses.values()))
        gone = {flag for reason, flag in lint.WITHHELD_FLAG.items() if wh.get(flag) and reason not in reasons}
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


# --publish-archives-with-held ENTRY, repeatable: ENTRY is a held fuzz target <project>/<harness> whose folder a
# published -bin archive of its project carries.  oft fetch refuses a member of an archive that no entry of project.yaml
# names.  So the cut writes archives_with_held_entry in place of the entry of each such fuzz target.  The option is
# temporary: Dispatch issue OSSV-858 removes it when the hold ends.  Each part of it has archives_with_held in its name.
ARCHIVES_WITH_HELD = "--publish-archives-with-held"


def archives_with_held_problems(tree, hold, values):
    """Why the cut cannot write archives_with_held_entry for each of values (ARCHIVES_WITH_HELD), [] when it can.  A
    value must be a held fuzz target (hold.entries) of a project that is not held whole, because the page of such a
    project lists no fuzz target.  Its project's harnesses must have its entry, because the cut replaces that entry."""
    out = []
    for value in sorted(set(values)):
        project, _, harness = value.partition("/")
        if value not in hold.entries:
            why = "no held fuzz target of its project (a name of its private_harnesses)"
        elif project in hold.whole:
            why = "its project is held whole, so the release lists no fuzz target of it"
        elif not any(isinstance(e, dict) and e.get("name") == harness for e in tree.projects[project].entries()):
            why = ("projects/%s/project.yaml has no entry of it in harnesses, so the cut has no entry to replace"
                   % project)
        else:
            continue
        out.append("%s %s: %s" % (ARCHIVES_WITH_HELD, value, why))
    return out


def archives_with_held_entry(entry):
    """The entry that the cut writes in place of entry, the harnesses entry of a fuzz target that ARCHIVES_WITH_HELD
    names: its name, status not-included, its origin when it has one, and reason held, in this order, as public zlib's
    api-driver entry has them.  The origin stays because the rules read an entry with no origin as one of OSS-Fuzz."""
    out = {"name": entry["name"], "status": "not-included"}
    if "origin" in entry:
        out["origin"] = entry["origin"]
    out["reason"] = "held"
    return out


def archives_with_held_entries(entries, names, archives_with_held):
    """entries, the harnesses of a project.yaml, as the cut's facts have them: without the entry of each held fuzz
    target of names, as facts.cut removes it, but with archives_with_held_entry of each fuzz target of
    archives_with_held (ARCHIVES_WITH_HELD) where its entry stood."""
    out = []
    for e in entries:
        if not (isinstance(e, dict) and e.get("name") in names):
            out.append(e)
        elif e["name"] in archives_with_held:
            out.append(archives_with_held_entry(e))
    return out


def archives_with_held_lines(lines, item):
    """The lines of archives_with_held_entry that the cut writes in place of item, an entry of a block list harnesses
    (ARCHIVES_WITH_HELD).  The first line has the dash and the blanks of item, and each other line has as many blanks.
    Each line has the line end of the first line of item.  The name and the origin keep their text as written.
    ValueError when item does not start on the line of its dash, or its name or origin is not one scalar on one line."""
    line = lines[item.start_mark.line]
    lead = line[:item.start_mark.column]
    if not re.fullmatch(r" *- +", lead):
        raise ValueError("an entry of harnesses that the cut keeps as held does not start on the line of its dash")
    end = line[len(line.rstrip("\r\n")):] or "\n"
    written = {}
    for key in ("name", "origin"):
        node = yamlio.mapping_value(item, key)
        if node is None:
            continue
        if not isinstance(node, yaml.ScalarNode) or node.start_mark.line != node.end_mark.line:
            raise ValueError("the %s of a held entry is not one scalar on one line" % key)
        written[key] = lines[node.start_mark.line][node.start_mark.column:node.end_mark.column]
    return "".join("%s%s: %s%s" % (lead if i == 0 else " " * len(lead), k, v, end)
                   for i, (k, v) in enumerate(archives_with_held_entry(written).items()))


def cut_project_yaml(text, names, port_none, flags, archives_with_held=()):
    """The text of a projects/<p>/project.yaml that the release keeps, as the cut edits it line by line (through the
    line marks of yamlio.compose): without the entry of each held fuzz target of names in `harnesses`, with the comment
    lines directly above it, and archives_with_held_lines where the entry of each of archives_with_held stood
    (ARCHIVES_WITH_HELD); without the field private_harnesses, with the comment lines directly above it, the comment
    lines indented under it and the comments on its lines; without each flag of `withheld` in flags (cut_withheld), with
    the comment lines directly above it, and without the whole key, as the field goes, when every flag of it goes (in a
    flow mapping on one line, a flag goes with a comma beside it); and, with port_none, with build.oss_verify.repository
    `none` (schema.NO_PORT_REPOSITORY).  Every other byte stays, the semantics and images blocks of a project that names
    its own model among them (OSSV-798).  ValueError when the text is not one YAML mapping, its `withheld` is not a
    mapping or is a flow mapping over more than one line that keeps a flag, the port repository is not one scalar on one
    line, or archives_with_held_lines cannot write an entry.  The caller compares the result with the cut's facts."""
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
                    if name.value in archives_with_held:   # ARCHIVES_WITH_HELD: its entry stays, as held
                        lines[item.start_mark.line] = archives_with_held_lines(lines, item)
                        gone.discard(item.start_mark.line)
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
# when present; any other entry (evidence/ among them, which can name internal work) goes with the rest of the folder,
# but for the TLS scans that lint's deviation rule reads when harness.yaml names a deviation (_deviation_scans)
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


def _plan(tree, keep, held=(), unjudged=()):
    """(kept, removed, partial, stray) for a checkout with no symbolic link (checkout_links).  keep is the set of the
    ids of the proofs that ship (run: each proof that nothing holds back and that does not refute); held, the fuzz
    targets the cut removes whole (each of a held or private project, and each of private_harnesses).  Each fuzz
    target's proofs folder is read through the facts, in the layout they are in: kept and removed list a statement's
    proof directory, or the whole proofs folder when it keeps none of its proofs.  A proofs folder that keeps none of
    its proofs, of a fuzz target not in held, keeps part of its provenance/ (OSSV-768 R7).  When it holds the fuzz
    target's build record (tree.records_at) and nothing but provenance/ and its generated dune file (no statement
    folder, shipped or not), it keeps the entries of RECORD_KEEP (PROVENANCE.yaml, PROVENANCE.md, port/, LICENSES/
    and recipe/, each when present), since the release publishes that fuzz target's binaries and the record is how
    the gates check them.  When its harness.yaml names a deviation, it also keeps the TLS scans that lint's deviation
    rule reads (_deviation_scans: evidence/deviation/<build>.tls.tsv), and nothing else of evidence/.  One with a
    record and a statement folder goes whole.  With no record, when its provenance/recipe/ holds a targets/<target>/
    folder (_has_recipe_target), it keeps that provenance/recipe/ alone, since the release gates rebuild the fuzz
    target's published binaries from that target's pin and harness patches.  removed then lists each other entry of
    the folder (its generated dune file among them), of its provenance/ (evidence/ among them), and of its evidence/
    when it keeps scans.  The cut's facts (facts.cut) still leave such a kept record out, and the cut's own lint reads
    it and its scans from the files; run gives it the edits for the held fuzz targets that the records of the cut's
    facts get.
    partial lists each fuzz target whose lib/ is kept while some of its statement directories are removed.  stray lists
    every file where only a directory belongs: beside the statement directories (a generated file aside), and anywhere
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
        bad = [os.path.join(d, e) for e in entries
               if not os.path.isdir(tree.path(d, e)) and not paths.is_gen(os.path.join(d, e))]
        if bad:
            stray += bad
            continue
        if not shipped:
            provenance = os.path.join(d, "provenance")
            scans = []
            if (p, h) in tree.records_at:
                # only a folder of its build record alone, beside its generated dune file, and the TLS scans that
                # lint reads of it
                part = RECORD_KEEP if all(e == "provenance" or paths.is_gen(os.path.join(d, e)) for e in entries) \
                    else ()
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
                                          "archives_with_held_texts archives_with_held_unlisted public public_folders "
                                          "stop",
                                  defaults=(None,) * 14)):
    """What the cut does to a checkout (plan).  kept, removed and partial as _plan gives them, and refuting, each proof
    that its refutation alone leaves out; dropped, what the release leaves out of each project; files, the entries of
    INTERNAL the checkout has; findings, every finding's place (_findings); writes, {path: text} of each file the cut
    writes; exceptions, cut_lint_exceptions's answer; archives_with_held_texts and archives_with_held_unlisted,
    ARCHIVES_WITH_HELD's (run reads them); public, the facts as the release has them; public_folders, the folder
    projects/<p>/<h> of each fuzz target <p>/<h> of --kept-public (plan's kept_public), which holds public main's bytes.
    stop is None, or where the cut stops before its search, as (the lines run prints after `error: `, the line it
    prints last): then the plan stopped there too, and holds nothing else."""

    @property
    def skip(self):
        """The paths at or under which the search reads no file on disk (disclosure.search): what the cut removes,
        each file it writes, whose text the search reads in its place, and each folder of public_folders, where the
        search reads nothing (run leaves out what the cut renders or writes there too)."""
        return self.removed + self.dropped + self.files + list(self.writes) + self.findings + self.public_folders


def plan(tree, held, archives_with_held=(), whole=True, kept_public=()):
    """The Plan of the cut of tree, whose facts are loaded and checked with no error, for held (facts.hold of tree).
    Once the paths of the checkout are plain (stray, tracked_ignored), it loads the facts a second time, as public, and
    turns them into the facts the release has (facts.cut, release.yaml's counts, and the entry archives_with_held_entry
    of each value of archives_with_held, ARCHIVES_WITH_HELD), and checks them, as the cut does.  It changes no file and
    says nothing, and it stops where the cut stops, before any later step: run says why (Plan.stop), and else cuts by
    the plan.  lint's rule `held` reads each file a change touches as the search reads it, by the plan too
    (lint.check_held), so the two read the same files, with the same texts.  Unless whole, it skips two checks that
    decide neither which files the release keeps nor what it reads in them: the files git tracks at an ignored path
    (tracked_ignored, which asks git) and the rules over the release's facts (rules.check of public); lint's rule
    passes whole=False.  It refuses no model that a published project.yaml or harness.yaml names: each published unit
    names its own (OSSV-798).  kept_public: the fuzz targets <project>/<harness> of --kept-public, which run has
    checked: _plan leaves the folder of each whole, and the search reads nothing there (Plan.public_folders); lint's
    rule passes none."""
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
                                          public_folders)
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
    # ARCHIVES_WITH_HELD: project -> the names of its held fuzz targets that the option gives.  The cut's facts have
    # archives_with_held_entry of each, where the line edit below writes it, so the rules check the entry.
    # archives_with_held_unlisted keeps the harnesses of facts.cut, without these entries, for the search.
    archives_with_held_names, archives_with_held_unlisted = {}, {}
    for value in archives_with_held:
        p, h = value.split("/")
        archives_with_held_names.setdefault(p, set()).add(h)
        archives_with_held_unlisted[p] = public.projects[p].data["harnesses"]
    for p, hs in archives_with_held_names.items():
        public.projects[p].data["harnesses"] = archives_with_held_entries(tree.projects[p].entries(),
                                                                          held.harnesses[p], hs)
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
    archives_with_held_texts = {}   # ARCHIVES_WITH_HELD: project.yaml without archives_with_held_entry, for the search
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
            if n in archives_with_held_names:   # ARCHIVES_WITH_HELD: the search reads the text without the entries
                archives_with_held_texts[rel] = text
                text = cut_project_yaml(raw, names, internal, flags, archives_with_held_names[n])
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
    # the rewritten lint-exceptions.yaml ships, so the search reads its text as the release will have it
    exceptions = cut_lint_exceptions(tree, removed + dropped + files + findings)
    if exceptions is not None:
        writes[LINT_EXCEPTIONS] = exceptions[0]
    # the packer's data files, the build cluster's readings and failure_handlers.tsv name one unit a row, so the cut
    # writes them for the units it carries, the farm checks from the corpus check table, before the search reads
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
    # AGENTS.md and pr.yml ship without their marked blocks, which are for this repository only, so the search reads the
    # text the release has; when both files fail, the stop names AGENTS.md
    for rel in (AGENTS, PR_YML):
        try:
            text = cut_marked_blocks(tree, rel)
        except ValueError as e:
            return Plan(stop=(["%s: %s" % (rel, e)],
                              "oft release-tree: the cut cannot take the marked blocks out of %s; nothing "
                              "changed" % rel))
        if text is not None:
            writes[rel] = text
    # a marker line in another file under .github/ is a block the cut would ship whole (github_marker_lines)
    markers = github_marker_lines(tree)
    if markers:
        return Plan(stop=(markers, "oft release-tree: %d marker line(s) in a file under %s/ other than %s, whose "
                                   "marked blocks the cut does not take out; nothing changed"
                                   % (len(markers), GITHUB, PR_YML)))
    # .gitignore without the block of the shared generated files, so that the release commits the files its last
    # render writes
    try:
        gitignore = cut_gitignore(tree)
    except ValueError as e:
        return Plan(stop=([str(e)], "oft release-tree: .gitignore's block of the shared generated files is not the one "
                                    "the cut removes; nothing changed"))
    if gitignore is not None:
        writes[GITIGNORE] = gitignore
    return Plan(kept, removed, partial, refuting, dropped, files, findings, writes, exceptions,
                archives_with_held_texts, archives_with_held_unlisted, public, public_folders)


def run(root, out=sys.stdout, kept_public=(), archives_with_held=()):
    """The cut of the checkout at ROOT, in place.  KEPT_PUBLIC: the fuzz targets <project>/<harness> of --kept-public,
    whose folder projects/<project>/<harness> holds public main's bytes: the plan of the proofs folders (_plan) leaves
    it whole, and the disclosure search and the check of the generated files (check_generated) do not read it.  A value
    of another shape, or that names a project's own folder (layout.NOT_A_HARNESS), is refused before the checkout is
    read, and one that names no fuzz target of the checkout's facts (no projects/<project>/<harness>/harness.yaml) once
    they are loaded, before any change."""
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
    archives_with_held_refused = archives_with_held_problems(tree, held, archives_with_held)
    if archives_with_held_refused:
        for p in archives_with_held_refused:
            print("error: " + p, file=out)
        print("oft release-tree: %d value(s) of %s name no fuzz target that the cut can list as held; nothing changed"
              % (len(archives_with_held_refused), ARCHIVES_WITH_HELD), file=out)
        return 1
    held_ids, held_units = held.ids, held.entries
    # what the release keeps and writes, and the facts as it will have them, checked before the first change: plan
    # stops where the cut stops
    cut = plan(tree, held, archives_with_held, kept_public=kept_public)
    if cut.stop is not None:
        errors, last = cut.stop
        for e in errors:
            print("error: " + e, file=out)
        print(last, file=out)
        return 1
    kept, removed, partial, refuting = cut.kept, cut.removed, cut.partial, cut.refuting
    dropped, files, findings, writes, exceptions = cut.dropped, cut.files, cut.findings, cut.writes, cut.exceptions
    public = cut.public
    # ARCHIVES_WITH_HELD: from here on, the facts are those of facts.cut, without archives_with_held_entry, which names
    # its held fuzz target on purpose.  So the search reads the render of each other fact.  The render gives the same
    # paths, and the final render reads project.yaml as the cut writes it.
    for p, unlisted in cut.archives_with_held_unlisted.items():
        public.projects[p].data["harnesses"] = unlisted
    # an internal path the render gives (tools/publish/private-harnesses.txt, which names each held fuzz target) is no
    # file of the release: the cut removes tools/publish/ whole, so it neither searches nor keeps one
    rendered = {rel: text for rel, text in generate.render_all(public).items() if not paths.is_internal(rel)}
    try:
        needles = disclosure.needles(tree, held)
    except facts.BoundedFileError as e:
        print("error: a holding finding's evidence cannot be read within its cap: %s" % e, file=out)
        print("oft release-tree: the evidence to search for is unreadable; nothing changed", file=out)
        return 1
    # a folder of KEPT_PUBLIC is not searched, neither its files on disk (cut.skip) nor what the cut renders or writes
    # there: it holds public main's bytes, which the platform release's cut puts back after its last render
    named = disclosure.search(root, needles, cut.skip,
                              {rel: text for rel, text in {**rendered, **writes, **cut.archives_with_held_texts}.items()
                               if not _under(rel, cut.public_folders)})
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
            print("rewrote %s without the exception(s) for %s, which the release does not carry"
                  % (LINT_EXCEPTIONS, ", ".join(exceptions[1])), file=out)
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
    for value in sorted(set(archives_with_held)):
        print("listed as held in its project.yaml, as a published archive of its project carries its folder (%s): %s"
              % (ARCHIVES_WITH_HELD, value), file=out)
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
