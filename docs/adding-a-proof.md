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
   every proof compiles on the Rocq of that image and assumes only the axioms in
   [toolchain/allowed-axioms.txt](../toolchain/allowed-axioms.txt)
   ([checking.md](checking.md)). `./oft lint` passes too (step 3 of
   [Steps](#steps)). For now `oft lint` refuses one of these axioms,
   `propositional_extensionality` ([checking.md](checking.md#axioms) says why).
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
7. **Licences.** One question decides a file's licence lines: was it copied
   from a file that has some?

   - **A file copied or moved from another file, whole or in part, keeps that
     file's licence lines.** The pull request's author knows which files these
     are.
   - **Every other file is ours,** and so is a file that nobody can say was
     copied. Nobody searches the repository for similar text, and neither an
     author nor a reviewer has to show that a file was not copied.
   - **Nobody changes a file only to correct its licence lines.** When another
     change touches a file with Anthropic's lines and nobody can say that it
     was copied from Anthropic's proofs, that change may give it our lines
     (a fuzz target with a licence record has a rule of its own, below).

   The lines of each case:

   | Case | Which file | Its licence lines, in this order |
   |---|---|---|
   | 1 | A file that you know to restate a program's instruction words, or to hold data computed from a program, and that was not copied, whole or in part, from a file with Anthropic's two lines (case 2). | Line 1 is the one-line comment of its kind, as in another file here of that kind. It begins `(* This file states or restates instruction words of the task's compiled program` or `(* Machine-generated data computed from the task's compiled program image`. Under it stay the `Modified by` lines of the file it was copied from. It has no Anthropic lines and no licence tag, because the program's code in it keeps the program's licences. |
   | 2 | A file copied, whole or in part, from a file with Anthropic's two lines. | In the first 10 lines, unchanged: `(* Copyright 2026 Anthropic PBC *)`, then `(* SPDX-License-Identifier: Apache-2.0 OR MIT *)` ([licensing.md](licensing.md)), then the lines that the source has under them. |
   | 3 | A file that comes from another project's proofs and keeps that project's licence. A maintainer adds its row to `tools/oft/third-party-proofs.yaml`, which pins it by its path and the SHA-256 of its bytes, and its licence file `LICENSES/<owner>-<name>-LICENSE`. | In the first 10 lines: `(* SPDX-License-Identifier: LGPL-2.1-or-later *)`. Below it: the upstream author's notice, unchanged. |
   | 4 | Any other file, outside a project of the next row. It is under the MIT licence. | No licence lines, or the line `(* SPDX-License-Identifier: MIT *)` in the first 10 lines, with or without a `(* Copyright 2026 Theorem Labs *)` line above it. |
   | `release: private` | A file of none of cases 1, 2 and 3 in a project whose `project.yaml` says `release: private` and whose folder holds a `NOTICE`. | The two lines below, in the first 10 lines, with the name of its project in place of `<project>`. |

       (* Copyright Theorem Labs. All rights reserved: see projects/<project>/NOTICE. *)
       (* SPDX-License-Identifier: LicenseRef-Proprietary *)

   A file has the lines of one case. So code that you copy from a file with
   Anthropic's lines goes in a file with those lines, and not in a file of
   case 1 or 4. A file of the shared proof library `common/` is of case 2, 3
   or 4. In a project of the last row, its two lines take the place of case
   4's: a file of ours that you copy into such a project, or out of it, gets
   our lines of its new place.

   A file of case 1, 2 or 3 that you copied and changed gets one new line
   under its licence lines and its other `Modified by` lines:
   `(* Modified by <name>, <year>-<month>: <what changed>. *)`. It names the
   source file, and says in a few words what changed. It need not list every
   change. The name is `Theorem Labs` for a change that Theorem Labs made, and
   your own name for a change from outside. The line holds no licence tag and
   no copyright of Anthropic. The pull request says in one sentence which
   files were copied from where.

   A few fuzz targets have a licence record, the folder
   `proofs/provenance/evidence/licence/` with a `made-from.tsv`. There, a tool
   compares the texts, and the record says which lines a file has. A change of
   their proof files writes the record again with that folder's own copy of
   the tool, run from the top of the checkout:
   `python3 <folder>/made_from.py --record <folder>/made-from.tsv`, with
   `--history <folder>/history-named.tsv` before the record where the folder
   holds that file. A file that loses Anthropic's lines there keeps no licence
   line and no `Modified by` line, and gets a row in the folder's
   `left-bare.tsv` that names the lines it lost.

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
     theorem-labs/oss-verify-proofs no job finds a missing name on a
     contributor's pull request, so the maintainer who writes the record runs
     `./oft lint` over the whole tree before the merge. Its rules are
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
   - The strip check, a step of the lint job of `.github/workflows/pr.yml`,
     fails a change that takes Anthropic's copyright line off a proof file of
     a fuzz target with a licence record
     (`proofs/provenance/evidence/licence/made-from.tsv`). That workflow runs
     only in Theorem Labs' internal repository.
   - The made-from check, the `made_from` job of `.github/workflows/pr.yml`,
     holds a fuzz target's licence record to its proof files (the module
     docstring of [dev/licence/made_from.py](../dev/licence/made_from.py)).
     In Theorem Labs' internal repository the job runs in the merge queue and
     not on the pull request, so run its check before the pull request enters
     the queue: `python3 L/made_from.py --check` from the top of the checkout,
     with `L` the folder
     `projects/<p>/<h>/proofs/provenance/evidence/licence`.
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
   `.github/workflows/public-ci.yml`): `contributor`, as in the command, for a pull
   request from outside, `maintainer` for one from an owner, a member or a
   collaborator of the repository or from a branch of it, and `release` for
   one from a branch of it whose name starts with `release/`, in capitals or
   not.

   The whole-unit `oft check` that counts for a pull request is the one that
   CI's check jobs run, or a check of record that CI takes in their place
   ([checking.md](checking.md#what-ci-runs)).
   You need not run the last two commands of the block: they run the same
   check on your own machine. A harness's counterexamples are checked in the
   runner image with `--parts counterexamples`
   (tools/oft/ci/check-units.sh, step 4, "Counterexamples").

4. Open a pull request. CI runs these checks and more
   ([checking.md](checking.md#what-ci-runs)). A maintainer reviews the proof
   and merges it. In Theorem Labs' internal repository, where the check of a
   unit takes longer than the job `build` of `ci.yml`, that job ends at its
   time limit while the unit's actions go on at the build service. With no
   failure, the check says `neutral`, not passed, and gives the numbers of
   compiles and checks asked for, passed and left. Once the run has ended,
   click "Re-run all jobs" to go on: what has passed comes from the cache,
   and a new request joins an action that the service already runs.
