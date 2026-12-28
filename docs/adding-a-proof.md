# Adding a proof

A proof enters the repository when its pull request meets every requirement
below; [proving.md](proving.md) says how to write one.

## Requirements

1. **Binaries.** The proof is about binaries this repository publishes: the
   ones `harness.yaml` pins by SHA-256. New binaries, built in builder images
   that `release.yaml` lists, with a recipe it lists or by the OSS Verify port
   (`build.oss_verify`), enter only through a release pull request. When a
   port-built binary has an attached port archive, `assets.port` contains the
   port source, including the linked `infra/base-builder/driver/`. A rebuild
   from the published recipe and sources gives the same SHA-256 for each
   recipe-built binary.
2. **Statements.** The release's statements, unedited, on the LPS version of
   the model of their fuzz target: the one that `release.yaml` names, or the
   one that the fuzz target's `harness.yaml` or its project's `project.yaml`
   names ([checking.md](checking.md#a-project-or-a-harness-at-its-own-model)).
   A proof does not change LPS.
3. **Check.** In the checker image of that model, with the packages tools/oft/requirements.txt
   pins on PYTHONPATH, `./oft check <project>/<harness> --parts statements,proofs` passes:
   every proof compiles on Rocq 9.2.0 and assumes only the axioms in
   [toolchain/allowed-axioms.txt](../toolchain/allowed-axioms.txt)
   ([checking.md](checking.md)).
   The check of a harness's counterexamples counts only in the runner image
   that `release.yaml` pins (`images.runner`).
4. **Programs.** No patch fixes or reveals a bug that is not yet disclosed
   upstream ([SECURITY.md](../SECURITY.md)). Build glue is allowed, and the
   build record labels it. Each patch of a port build names its source: a
   `patches` entry of `project.yaml` with the patch's bytes, which is a fix
   disclosed upstream (`upstream` `reported` or `fixed-upstream`, with a
   `url`) or build glue (`upstream: not-a-defect`). Every `./oft lint` checks
   this for each project that ships ([facts.md](facts.md), "Public patches").
5. **Text.** Comments and names hold nothing private: no internal names and no
   paths from the machine the proof was written on. A path that a release
   removes stands in a published file only where the release already names
   it; otherwise a record names that source by its SHA-256.
6. **Records.** `projects/<project>/<harness>/proofs/provenance/` holds the
   binaries' build record: `PROVENANCE.yaml`, `PROVENANCE.md`, what built
   them, and the licence of every program in them (`LICENSES/`). What built
   them is `recipe/`, the slice of the recipe that built the target, for a
   recipe-built project; for a port-built project (`build.oss_verify` in its
   `project.yaml`) it is `port/`: `port/manifest.yaml`, the build manifest the
   port's `tools/check --twice` wrote, less every `host` key, and
   `port/projects/<project>/`, the port's files for the project
   (its `Dockerfile`, `build.sh`, `sources` and the rest) at
   `build.oss_verify.commit`. A build record has one of the two, the one its
   `project.yaml` says, and a port-built project's `PROVENANCE.yaml` cites no
   recipe. GPL and LGPL code has its source archive and manifest in the source
   release, and the recipe or port archive that built it is attached too. The
   maintainer writes and updates the build record. Where a build record's
   licence text (`proofs.licence`, with the `licence` text of each
   `licence.components` row, and `proofs.origin` of
   `proofs/provenance/PROVENANCE.yaml`, and the section
   `## The proofs' licence` of `proofs/provenance/PROVENANCE.md`) tells its
   Rocq files apart by licence, it names each kind of Rocq file and its
   licence, and gives no count of files by licence kind; a dated fact, such as
   the `modified` text, is not such a count. `./oft lint`, rule
   `records`
   ([tools/oft/README.md](../tools/oft/README.md#the-rules-oft-lint)), holds
   each record to the pins of its `project.yaml` in every run, and to the
   rest of the facts with `--release`.
   Process records under `provenance/` (an assignment of the work, readings,
   rulings, moves) are not the build record. A tree that writes them names
   their folder in `PROVENANCE_INTERNAL` of
   [tools/oft/release_tree.py](../tools/oft/release_tree.py), with its reason,
   so the release does not publish them.
7. **Licences.** Each file has the licence lines of its case:

   | Case | Which file | Its licence lines, in this order |
   |---|---|---|
   | 1 | A file that restates the instruction words of a program, or holds data computed from one, also when you wrote them. A comment that holds a list or table of values read from the program image makes the file hold data computed from the program, and a comment that cites one such value does not. | Line 1: the one-line comment of its kind, as in the file it came from or in another file here of that kind. It begins `(* This file states or restates instruction words of the task's compiled program` or `(* Machine-generated data computed from the task's compiled program image`. Under it: the `Modified by` lines of the file it came from. It has no Anthropic lines and no licence tag: the program's code in it keeps the program's licences. |
   | 2 | A file made from a file with Anthropic's two lines, a whole copy or a part. A file made from part of a file of case 1 that holds none of its instruction words or data is of case 2 too. | In the first 10 lines, unchanged: `(* Copyright 2026 Anthropic PBC *)`, then `(* SPDX-License-Identifier: Apache-2.0 OR MIT *)` ([licensing.md](licensing.md)). Under them, also unchanged, the lines that the source has under them: its `Copyright 2026 Theorem Labs` line, if it has one, then its `Modified by` lines. From a file of case 1: Anthropic's two lines, then that file's `Modified by` lines. A change that touches a file with Anthropic's two lines checks whether the file holds an item of the kind that the first of the two rules below the table names. A file that holds none loses Anthropic's lines, and takes the lines that the rule gives it. |
   | 3 | A file that comes from another project's proofs and keeps that project's licence. A row of `tools/oft/third-party-proofs.yaml` pins it by its path and the SHA-256 of its bytes. Its project's licence file is `LICENSES/<owner>-<name>-LICENSE` for the upstream repository `<owner>/<name>`. | In the first 10 lines: `(* SPDX-License-Identifier: LGPL-2.1-or-later *)`. Below it: the upstream author's notice, unchanged. |
   | 4 | Any other file, outside a project of the next row. It was written here, under the MIT licence. | One of three forms: no licence lines, the line `(* SPDX-License-Identifier: MIT *)` alone in the first 10 lines, or a `Copyright 2026 Theorem Labs` line above that tag. It has the Theorem Labs line when it holds code copied from a file with that line. |
   | `release: private` | A file of none of cases 1, 2 and 3 in a project whose `project.yaml` says `release: private` and whose folder holds a `NOTICE`. | The two lines below, in the first 10 lines, the copyright line above the tag, with the name of its project in place of `<project>`. The file is under `projects/<project>/NOTICE`. |

   The two lines of the last row are:

       (* Copyright Theorem Labs. All rights reserved: see projects/<project>/NOTICE. *)
       (* SPDX-License-Identifier: LicenseRef-Proprietary *)

   The lines under the copyright line and the tag, or under the one-line
   comment, follow them in order, with no line limit. In a project of the
   last row, its two lines take the place of case 4 in the rules below, and
   they are one set of lines.

   A file of the shared proof library `common/` is of no project: it is of
   case 2, 3 or 4, no project's `NOTICE` covers it, and one with Anthropic's
   lines ships with the texts `LICENSES/anthropic-proofs-*`, which `oft lint`
   requires in the tree.

   In case 2, a file is made from a part of an Anthropic-lined file when it
   holds a whole delivered top-level item (a Definition, Fixpoint, Inductive,
   Record, Instance, Lemma, Theorem or Corollary statement, a proof, or a
   tactic definition by `Ltac`, `Ltac2` or `Tactic Notation`) or one adapted
   from it (renamed or retyped); lines that only state hypotheses or goals
   over the kit's names, with no whole item, do not make it so. A whole
   delivered item counts whatever its size, its name included. The one
   exception is an item whose name and text are both of a form that any author
   writes the same, such as a lone constant with a one-letter name
   (`Definition X : nat := 3.`): it does not make a file made from a part.
   Short renamed or adapted items alone do not make a file made from a part:
   such a file is made from a part when an adapted item reaches 40 tokens, or
   when the file's history shows that it was made from the delivered file.

   Two rules hold for these lines:

   - An Anthropic claim that cannot be shown is deleted. A change that
     touches a file with Anthropic's two lines checks whether the file holds
     a delivered item, by the paragraph above on when a file is made from a
     part. If it holds none, the change deletes Anthropic's lines, and the
     file takes case 4's lines. The change deletes only Anthropic's two
     lines and a `NOTICE` line directly under them
     (`(* The proofs in this file are Anthropic's; ... (see NOTICE). *)`),
     puts case 4's lines in their place (`Copyright 2026 Theorem Labs` over
     `SPDX-License-Identifier: MIT`, or in a project of the last row its two
     lines), keeps every `Modified by` line under them byte for byte and in
     order, and adds no `Modified by` line of its own. In a unit with a
     licence record (its `proofs/provenance/evidence/licence/` holds
     `made-from.tsv`), the file instead keeps no licence lines, its
     `Modified by` lines included; the unit's `left-bare.tsv` declares it
     with a reason that names the lines it removed, and the change writes the
     unit's `made-from.tsv` again with the unit's `made_from.py --record`,
     after it takes out by hand a row that the record keeps for the file as
     applied, as the strip check and the made-from check (the lines of "What
     the checks do with licence lines and provenance lines", below) ask.
   - No correction project. Nobody changes files only to correct their
     licence lines. A file changes its lines only when another change
     touches it. The same holds for the one-line comment of case 1.

   Files made from other files, and code that you write:

   - Copied code (code from a file, as the last rule defines it) keeps the
     licence lines of the file it came from, unchanged, except where the
     rules below, the paragraph that says when a file is made from a part, or
     case 2 for a part of a file of case 1 give it other lines.
   - Code copied from files with different sets of licence lines goes in
     separate files, one file for each set. A set of lines is the copyright
     line and the licence tag, or the kind of the one-line comment. The
     lines under them make no other set. The three forms of case 4 are one
     set. A file made from two files with one-line comments of one kind has
     the comment of one of them. Instruction words or data, also when you
     wrote them, do not share a file with code from a file with Anthropic's
     lines, or with instruction words or data of the other kind. Code that
     you write goes in the file that you add it to, except as the last rule
     says.
   - A new file made from more than one file of case 1 or case 2 with the
     same set of lines has those lines one time. Then it has every line under
     them in each source, each line one time. Then it has one new
     `Modified by` line for its own change, which names each source and a
     commit of theorem-labs/oss-verify-proofs that holds it.
   - A file that is of case 4 before the change and takes code copied from a
     file with Anthropic's lines keeps its own lines. The copied code goes in
     a new file of case 2, whose one new `Modified by` line names the source
     and a commit of theorem-labs/oss-verify-proofs that holds it.
   - A file with Anthropic's two lines that was there before the change, and
     takes code from another such file, is not made from that file. It copies
     none of the other file's licence lines. Unless it holds no delivered item
     (the first rule of "Two rules hold for these lines", above), it keeps its
     own licence lines, and its one new `Modified by` line names the other
     file, a commit of theorem-labs/oss-verify-proofs that holds it, and the
     lines taken.
   - Code from a file is text copied from it: a definition, a statement or a
     proof, whole or with other names or arguments. Code that you write is
     not code from a file, also when it calls lemmas of that file or has a
     `Require` of it. A copied proof that names no lemma or definition that
     the source file defines is not code from it. A lemma whose proof is code
     from a file goes, with its statement, where that code goes.

   A changed file of case 1, 2 or 3 has one new `Modified by` line of its own,
   true of this file: who changed it, when, and what changed in it, from its
   diff against the file it came from. The line has this form:
   `(* Modified by <name>, <year>-<month>: <what changed in this file>. *)`.
   A file made from part of a file, or from more than one file, is a changed
   file, and a change of addresses, numbers or module names is a change. A
   whole copy of one file that you did not change gets no new line, and a
   file that you write whole gets none. The new line goes under the licence
   lines that are there, after the last `Modified by` line, and the lines
   that are there stay as they are. A `Modified by` line holds no licence tag
   and no copyright of Anthropic. A change that Theorem Labs made is in the
   name `Theorem Labs`, never in the name of one of its people. A change that
   an outside contributor makes is in that contributor's own name. A commit
   that a new `Modified by` line names is a commit of
   theorem-labs/oss-verify-proofs. Cases 1, 2 and 4 and the rules are yours
   to apply, and case 3 is a maintainer's: a maintainer writes its row of
   `tools/oft/third-party-proofs.yaml` and adds its project's licence file
   to `LICENSES/`. The pull request says which files came from which files
   of the repository, and the maintainer records that in the build record.
   When you add to a proof file a line that names another fuzz target's
   proofs folder, the build record's `proofs.sources` names that fuzz
   target, `<project>/<harness>`. A file names it so when its first 10 lines
   hold Anthropic's copyright line and a path that begins
   `projects/<project>/<harness>/proofs/` or `proofs/<project>/<harness>/`
   and is not part of a longer path.
   In a pull request from outside, the maintainer adds the name. The pull
   request adds no notices, attribution or licence file and no statement
   that the repository's `LICENSE` covers the copied files.

   What the checks do with licence lines and provenance lines:

   - `oft lint`, rule `licence`, refuses licence lines of a wrong form or
     place, a file whose first 10 lines name a licence in words but hold no
     licence line, a file of case 3 whose bytes are not the ones its row
     pins, and a licence text that lint pins whose bytes are not its pin. Its
     rules for each `--pr-kind` are `scan_licence` in
     [tools/oft/lint.py](../tools/oft/lint.py) and the rule table of
     [tools/oft/README.md](../tools/oft/README.md#the-rules-oft-lint).
   - `oft lint`'s `sources` rule, in every lint whose kind is not
     `contributor` (in CI, for example: the lint job of a pull request that
     is not a contributor's, the lint job of a push to `main` that no merge
     queue group checked, the merge queue, and the whole-tree lint of the
     `whole_tree_lint` job, which lints with no kind), and not in the lint
     job of a contributor's pull request, because the maintainer writes the
     build record before the merge, refuses a build record with a `proofs:`
     block whose `proofs.sources` does not name each other fuzz target whose
     proofs folder a proof file of the record's fuzz target names (the
     paragraph before this list says when a file names one), and a
     `proofs.sources` that is not a list of strings. In
     theorem-labs/oss-verify-proofs the `whole_tree_lint` job lints every
     pull request that is not a draft, a contributor's included, so there a
     missing name fails that job until the maintainer adds it. Its rules are
     `check_sources` in [tools/oft/lint.py](../tools/oft/lint.py) and its row
     of the rule table of
     [tools/oft/README.md](../tools/oft/README.md#the-rules-oft-lint).
   - `oft lint`'s `provenance-path` rule, in every kind of run, a
     contributor's included, refuses a provenance line of a proof file whose
     path is neither a file of the repository nor a folder that holds one. A
     provenance line is a line in the file's first 10 lines with
     `copied from`, `relocated from`, `ported from` or `made from`, in any
     case, and a path as the next word (or a fuzz target
     `<project>/<harness>` and then a path that begins `lib/`), or a line
     anywhere in the file that holds `by derive_y.py`. A line that pins its
     source by a commit or a digest, on that line or on the next line of
     the same comment, or that an entry of
     [tools/oft/lint-exceptions.yaml](../tools/oft/lint-exceptions.yaml)
     lists for its own file, is not refused, but neither exempts a line that
     holds `by derive_y.py`. A contributor's pull request cannot change that
     file, so fix such a line, or make a line that does not hold
     `by derive_y.py` pin its source by a commit. Its rules, among them those
     for a line that a file carries from one of its sources and those of a
     tree with no `tools/publish/`, are `check_provenance_paths` in
     [tools/oft/lint.py](../tools/oft/lint.py) and its row of the rule table
     of [tools/oft/README.md](../tools/oft/README.md#the-rules-oft-lint).
   - The strip check, a step of the lint job of
     [.github/workflows/pr.yml](../.github/workflows/pr.yml), fails a change
     that takes Anthropic's copyright line off a proof file of a fuzz target
     with a licence record
     (`proofs/provenance/evidence/licence/made-from.tsv`).
   - The made-from check, the `made_from` job of `.github/workflows/pr.yml`,
     holds a fuzz target's licence record to its proof files (the module
     docstring of [dev/licence/made_from.py](../dev/licence/made_from.py)).
     Exit 7, a count of the fuzz target's Rocq files that its build record
     states and the tree does not hold, fails every fuzz target too, a
     proofs-only one included: a pull request that adds or removes a `.v`
     file in such a fuzz target edits the count in the same pull request.
   - The name scan, `dev/stream/bin/ossv-binscan`, refuses a name of its
     list in a comment of a proof file, for example in a `Modified by` line.
     The lint job of `.github/workflows/pr.yml` runs it, in the step that
     names the base's ossv-binscan. It runs only in Theorem Labs' internal
     repository, and a release does not carry it.
   - A fuzz target whose licence lines are applied in a series of their own
     has a `licence-pending` entry in
     [tools/oft/lint-exceptions.yaml](../tools/oft/lint-exceptions.yaml),
     whose header and [tools/oft/README.md](../tools/oft/README.md) (its
     `./oft lint` row and its section
     "[The rules (`./oft lint`)](../tools/oft/README.md#the-rules-oft-lint)")
     give the rules of such an entry.
8. **No unused files.** Each `.v` file that the pull request adds is required
   by a proof, directly or through other files. A file that witnesses the
   premises of a released statement, and each file such a witness requires,
   is exempt.

## Steps

1. On a branch, put the proofs in `projects/<project>/<harness>/proofs/`: one
   directory per statement ([proving.md](proving.md)), and the `.v` files they
   share, if any, in `lib/`, at any depth. A file `lib/A/B.v` is the module
   `OSSVerify.Proofs.<project>.<harness>.lib.A.B`, as in the harness's
   `rocq:` field. In the project and harness names, each character other than
   a letter, a digit or `_` is written as `_` (knot-dns is `knot_dns`), and a
   name that starts with a digit gets `h_` in front (`64bit_fuzzer` is
   `h_64bit_fuzzer`).
   Change nothing outside the harness's `proofs/` and `counterexamples/`
   folders and `docs/`, apart from your fuzz target's files that
   `./oft generate --skip-shared` renders.
2. Remove each file that no proof requires and that requirement 8 does not
   exempt, and give every file its licence lines (requirement 7).
   `From A Require B` also finds a file `A/x/B.v`, so the check of step 3 is
   the test: it fails when you deleted a file that a proof needs.
3. Run the lint that CI runs, `oft lint`.
   Commit, with what `oft generate --skip-shared` renders (each release
   renders the shared pages and the index, which `tools/oft/paths.py`
   lists in `SHARED`, and lint refuses a pull request that carries one)
   and a DCO sign-off, before
   the lint, so that `git diff` lists every changed path:

       ./oft fetch <project>
       ./oft generate --skip-shared
       git add -A && git commit -s
       changed="$(mktemp)"
       git -c core.quotePath=false diff --no-renames --name-only origin/main...HEAD > "$changed"
       ./oft lint --changed "$changed" --changed-only "$(git merge-base origin/main HEAD)" --pr-kind contributor
       python3 -m pip install --require-hashes --target "$HOME/oft-pydeps" -r tools/oft/requirements.txt
       docker run --rm --network none --ulimit stack=-1:-1 -u "$(id -u):$(id -g)" -e HOME=/tmp -e PYTHONPATH=/pydeps \
         -v "$HOME/oft-pydeps:/pydeps:ro" -v "$PWD:/work" -w /work <checker image of the harness page> \
         ./oft check <project>/<harness> --parts statements,proofs

   `<checker image of the harness page>` is the checker image that the page
   of the fuzz target, `projects/<project>/<harness>/README.md`, names in its
   section "Check it": the one that release.yaml names (`images.checker`),
   or, for a fuzz target at its own model, the one that its `harness.yaml`
   or its project's `project.yaml` names
   ([checking.md](checking.md#a-project-or-a-harness-at-its-own-model)).

   When `origin` is your fork, write the remote of
   theorem-labs/oss-verify-proofs (for example `upstream`) in place of
   `origin` in the two commands that name `origin/main`. Give `--pr-kind`
   the kind that CI gives your pull request (`KIND` in
   `.github/workflows/pr.yml`): `contributor`, as in the command, for a pull
   request from outside, `maintainer` for one from an owner, a member or a
   collaborator of the repository or from a branch of it, and `release` for
   such a pull request whose branch name starts with `release/`, in capitals
   or not.

   The whole-unit `oft check` that counts for a pull request is the one that
   the check jobs of `.github/workflows/pr.yml` run, or a check of record that
   `pr.yml` takes in their place ([checking.md](checking.md#what-ci-runs)).
   You need not run the last two commands of the block: they run the same
   check on your own machine. A harness's counterexamples are checked in the
   runner image with `--parts counterexamples`
   (tools/oft/ci/check-units.sh, step 4, "Counterexamples").

4. Open a pull request. CI runs these checks and more
   ([checking.md](checking.md#what-ci-runs)). A maintainer reviews the proof
   and merges it.
