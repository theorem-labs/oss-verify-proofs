# tools/oft

The tools of this repository: Python 3, PyYAML and, for `./oft lint`, idna
(`requirements.txt`, pinned by hash), nothing else.  Run them as
`./oft <command>` from the repository root; `./theorem <command>` passes its
arguments to `./oft`, for a developer's `./theorem prove`.

`./oft` finds those two packages in this order: the interpreter itself, where it
already imports them (a runner that installed `requirements.txt`, and the checker
image, which is run with `PYTHONPATH=/pydeps`, so a check in it reads nothing outside
the tree); else a virtual environment of its own, which `uv` builds once from
`requirements.txt` under `$OFT_VENV_ROOT` (default
`${XDG_CACHE_HOME:-$HOME/.cache}/oft-venv`), in a directory named for that file and
for the `python3` of this box, on which it is built, so a box that ships neither
package runs `./oft lint` with no install by hand, every later run reuses it and
needs no network, and a change to `requirements.txt`, or an upgrade or move of
`python3`, builds a new directory beside the old one.  A directory whose interpreter
has gone is built again.  Where neither holds, the run names the
requirement it could not import, the line of `requirements.txt` that pins it and every
directory it looked in, instead of a bare `ModuleNotFoundError`
([`__main__.py`](__main__.py)).

`./oft lps-impact` and `./oft release-tree` refuse a Jujutsu-only workspace. Use
a Git checkout for those commands. In the internal repository, `./oft lint`
checks provenance against the tracked files in either kind of workspace.

| command | what it does |
|---|---|
| `./oft generate [--check] [--skip-shared \| --shared-only]` | renders every generated file from the facts; `--check` compares instead of writing, and is what CI runs. The *shared generated files* (`tools/oft/paths.py` `SHARED`: `README.md`, `index/*`, `analyses/harness-checks/checks.tsv`, `analyses/known-issues.md`, each `projects/<p>/README.md`) are rendered from the whole tree, so every proof pull request would change them. `--skip-shared` renders or compares every other generated file, and is what a pull request, a merge queue group and a push run; `--shared-only` renders the shared files alone, in a checkout that holds none of them, as the internal repository's `main` holds none. In a tree that has `tools/publish/` (the internal tree), it also renders `tools/publish/private-harnesses.txt` (`generate.PRIVATE_HARNESSES`) from the `private_harnesses` field of each project: one `<project>/<harness>` line for each name, sorted, each ended by a newline, and no byte when no project holds a fuzz target. It is no shared file, so `--skip-shared` renders and compares it too, and `--check` refuses a tree whose file is missing or gives another list. A release cut renders every file but that one, because the cut removes `tools/publish/` whole |
| `./oft lint [--release] [--changed-only BASE] [--pending-base DIR] [--list-pending] [--jobs N] [--max-rss-gib G] [--cross-project \| --project P... --inputs DIR] [--report FILE]` | the repository's rules (below); every run compares each build record with its `project.yaml`'s pins and judges the port patches of each project that ships (part of the rule `records`); `--release` adds what only a release must satisfy (the rest of the rule `records`, and the rules `model` and `pins`, the last two read from GitHub); with no mode flag the run is whole, and it runs in two modes, each with or without `--release`: `--project P` (repeat it for each project) runs the per-project mode, the rules whose findings read one project's files, for those projects alone, with what the rest of the tree and the flags give them read from `DIR/P.json` in `--inputs DIR`, which `./oft lint-inputs` writes, and takes no flag but `--release`, `--jobs`, `--max-rss-gib`, `--list-pending`, `--list-donors` and `--report`; `--cross-project` runs the cross-project mode, every other rule, among them the two rules of a `licence-pending` entry that read the date, for every project's entries, and the per-project rules of a project folder that is no subject (a symbolic link, or a folder that git's exclude files leave out of `walk`), with every other flag as the whole run takes it; the findings of the per-project mode for every project, with those of the cross-project mode, are the findings of the whole run, each one time; `--report FILE` also writes the findings, pending lines, donor lines and expired entries of each part of the run (each project's, and the cross-project one) to FILE as JSON (a FILE it cannot write is refused before the run, with exit 2, as `./oft lint-inputs` refuses an `--out` it cannot write); a licence finding of a fuzz target that [`lint-exceptions.yaml`](lint-exceptions.yaml) lists as `licence-pending` (but the finding of a file held to the pin of `LICENSES/anthropic-proofs-NOTICE`, which fails) is counted, on one line per fuzz target marked `pending` (each finding with `--list-pending`) and on the last line, and does not fail, and so is an expired entry that the change does not touch, printed with the mark `expired` and as a GitHub `::warning::` line; `--pending-base` names a git checkout of the pull request's base commit, which may be sparse (`pr.yml` passes its own), whose HEAD's `lint-exceptions.yaml` lint reads through git: a pull request that changes proof files has no `licence-pending` entry that the base commit lacks; when the text rules read 256 files or more they run on every CPU `nproc` counts, at most every CPU the process may run on (its affinity set, so `taskset` narrows it; a runner of the self-hosted pool's nproc counts its pod's CPU quota, where the affinity set counts the node's), but on no more processes than the available memory holds at 1 GiB each: `MemAvailable`, and no more than the narrowest cgroup (version 2) above the process allows, which is its `memory.max` less its `memory.current` plus the page cache the kernel can hand back — `memory.current` counts that cache, which the kernel reclaims rather than failing an allocation, so `memory.stat`'s `inactive_file`, no more than the `file` total beside it and less the `shmem` in it that no swap can reclaim, counts as available. `memory.current` and `memory.stat` are separate files and so separate moments, and each figure is taken at its least favourable reading: a cgroup is read five times, `memory.stat`, `memory.max`, `memory.current`, `memory.stat`, `memory.current`, with the total taken at the larger of its two readings and the cache at the smaller of its two, so that a cgroup which moves once while they are made cannot have cache credited against a total read without it. The cache credited is never more than the total, nor more than what is left of the total once the larger `anon` of the two readings is set aside; a total that cannot be read a second time credits nothing. Nothing rebuilds `memory.current` out of `memory.stat`'s own fields — such a sum leaves out whatever that kernel does not print there (`kernel` before Linux 5.19, `sock`, and whatever is added next), and each omission reads as memory that is free when it is held. This is a bound and not a guarantee: measured over every interleaving of a family of readings, a cgroup that moves once or twice while the five are made never reads above what it holds, and one that moves three times or more can, by no more than the cache that moved. A reading a box does not have (cgroup version 1, no `memory.stat`, no `inactive_file`, `file`, `shmem` or `anon` in it) subtracts nothing, which is the low side, and is named rather than passed in silence. A run that chose the number itself prints one line on stderr: the processes, the CPUs, the memory available, `MemAvailable`, and the readings of the one cgroup that bound the answer — not of every level it looked at — so that a run on one process says whether the machine is small or the reading of it was. `--jobs` sets the number of processes, 1 or more, and the findings do not depend on it; each process stops the run when it holds more resident memory than `--max-rss-gib` (default 4), and the run then exits 3 with no verdict; `--root` may be a sparse worktree: lint lists the files with `git ls-files` and reads only those on disk (the rules `held` and `provenance-path` also read the left-out files that they need, from git's objects: the paragraph on a sparse checkout under "The rules" below), so it judges the files present as a full checkout does, but a lint without `--changed-only` reports an exception whose file is not checked out as unused; `--changed-only` runs the per-file text rules (`private-data`, `links`, `proofs`, `licence`), and the reads of a proof file's first lines by the rules `sources` and `provenance-path`, only over the files that differ from commit `BASE` (`provenance-path` reads the provenance lines of every proof file when the change deletes or renames one, or edits, in one that `BASE` holds, a line that a verdict on another file can read: one of its first 11 lines, a line of its leading comments that names a source, or a derive_y line), and reports an unused exception only for a path that differs from it, or, saying so on stderr, runs them over every file when a fact (a file [`paths.py`](paths.py) classes as facts, but `CHANGELOG.md`, which no other file's verdict reads), a finding's `finding.yaml`, a build record (`provenance/PROVENANCE.yaml` in a fuzz target's proofs folder), a project's `NOTICE` (`projects/<project>/NOTICE`, which decides the `licence` rule on its project's proof files), a `.gitattributes`, [`lint-exceptions.yaml`](lint-exceptions.yaml), [`third-party-proofs.yaml`](third-party-proofs.yaml), a licence text lint pins (`PINNED_VERBATIM` in [`lint.py`](lint.py): `LICENSES/anthropic-proofs-LICENSE`, `-LICENSE-MIT` and `-NOTICE`, and `LICENSES/coq-community-huffman-LICENSE`) or the running tools (this directory, when it is inside the tree) differ from it, since these decide what a file may hold; the rules over the whole tree still run, but the byte checks of `paths` read only the files the per-file rules read and each path under the `classifier/` folder of a directory whose `proof.yaml` they read, a deleted one too (that file says whether the path is the program it pins), and every path keeps its name checks (below). It needs `--root` at the top of a git checkout and a `BASE` that names a commit, and fails otherwise. Its verdict on an unchanged file is the one that file had at `BASE`: `pr.yml` passes it for each change into main (a pull request, a merge queue group, a push), each judged on its own change, and lints every file for a pull request into any other branch and for a push with no base to compare with. A run over the whole tree (no `--changed-only`) also prints on stderr how many proof files carry no licence line at all — no SPDX tag, no copyright line of Anthropic's and no licence named in words in their first ten lines, and not a file that opens with the comment of its kind — in total and one line per fuzz target. That is a count and no rule: requirement 7 of [docs/adding-a-proof.md](../../docs/adding-a-proof.md) says a file with no licence lines was written here under MIT, so none of them is a finding (none outside a project that is `release: private` with a `NOTICE`, where no proof file is under MIT), but a file whose Anthropic header was dropped is the same bytes as one written here, and within lint only a count makes the second visible. The strip check of the lint job of `pr.yml` sees the drop in the change itself: it fails the change in a fuzz target whose `proofs/provenance/evidence/licence/made-from.tsv` is in the tree at the base or at the head, and prints a notice in other fuzz targets. The count fails nothing |
| `./oft lint-inputs --out DIR [--project P...] [--changed FILE] [--pr-kind KIND] [--changed-only BASE] [--pending-base DIR] [--jobs N]` | writes `DIR/<P>.json`, the input file of `./oft lint --project P`, for each project of the tree (each `--project`, else every one): each value that P's per-project rules read and that is no file of P, from the whole tree (the values of `release.yaml` they read, the facts layout, whether the tree has `tools/publish/`, where `cluster-word` runs, the donor builds that P's `Read from:` comments name, P's entries of `lint-exceptions.yaml`, and P's fuzz targets that its key `taken_from_public` names, with the comments that `comment-start` leaves alone in their changed files), and from the flags, which it takes as `./oft lint` takes them. The file also holds the fact URLs that admit a link of P's files, which no rule reads. So one project's change moves no other project's input file. It reads no clock: the rules of a `licence-pending` entry that read the date are the cross-project mode's, so the date moves no input file. Run it on the tree that the per-project runs judge: an input file written from another tree gives wrong findings and no error |
| `./oft ledger --base REV [--tip REV]` | the findings ledger over the history `REV..TIP` (below) |
| `./oft fetch <project>...` | downloads a project's binaries from its release asset and checks the archive's SHA-256 and every file's; `--findings` fetches the unpatched binaries its findings run on instead, into `projects/<project>/unpatched-bin/` (never tracked). A release that is not public (a draft, or a release of another repository) has no download URL: with `OFT_RELEASES_REPO=<owner>/<repo>` and a token in `GH_TOKEN` or `GITHUB_TOKEN`, the assets come from that repository's release of the same tag through the GitHub API, a draft included, with the same checks |
| `./oft verify-sha <project>...` | checks fetched binaries against their `harness.yaml` |
| `./oft check <project>/<harness>...` | builds the images and statements and has the kernel type each statement `harness.yaml` lists that `Statements.v` carries and print what they assume, checks every proof through a wrapper and every assumption the wrapper prints against `toolchain/allowed-axioms.txt`, and re-runs every counterexample; after the statements build, the statements part reads, for each `live: code` check and each build without UBSan, the build's line fact with its published binary ([`binary_code.py`](binary_code.py), the tool check: the fact's sequences tie to `.text` and to the frame records of `.eh_frame`, and a conditional branch whose row names a line of the check's range reaches `unimp` or `ebreak`), prints a verdict line for each and fails the part when it refuses one (`python3 -m oft.binary_code --root R P/H` prints the same verdicts); `--parts findings` re-runs every finding on the unpatched binaries and compares each run with its record, and `--record` prints the runs of a finding that has none yet, only when its input shows each statement false and its control shows none false; `--parts lemmas` compiles each top lemma that a whole program's `proofs/lib/top-lemmas.txt` lists, through a wrapper of its own for each module, with or without a statement, and fails each lemma that the library does not define, that is an axiom (`Admitted`, `Axiom`, `Parameter`) or that assumes an axiom outside the allowlist, naming it ([docs/checking.md](../../docs/checking.md#a-whole-programs-top-lemmas)); `--rocqchk` adds an independent re-check with `rocqchk`, which can take hours for one proof and is not part of the verdict. `--proof-jobs N` builds a harness's proof library and its proof directories once, with dune, then audits each statement's proof in a process of its own (`python3 -m oft.check UNIT --parts proofs --statements S --lib DIR --proofs-built`), N at once; a statement passes only when its process exits 0 and prints the statement's own line, and with `--rocqchk` the proofs stay in one process. Without `--parts` it checks each of statements, proofs, counterexamples and lemmas that the unit has. It refuses a unit it examined nothing in: one whose `Statements.v` is missing, lacks one of those statements, states one as an axiom (`Axiom`, `Parameter`, `Admitted`) or makes them assume an axiom outside the allowlist, or has none to define (each withheld or withdrawn), but a whole program, which may hold no statement and is then checked on its images, its `Symbols.v` and its shape files; one with no proof when `--parts` names proofs (`ci/check-units.sh` checks the units a job's `proof_units` leaves out with `--parts statements`); and one with no list of top lemmas when `--parts` names lemmas (`ci/check-units.sh` names them for the units of a job's `lemma_units` alone). For a whole program whose `proofs/lib/dependencies.yaml` names `dev/gateway-model`, it writes the model's untracked dune file, `dev/gateway-model/theories/dune`, before it builds the unit, and gives each wrapper the theory `GatewayModel` ([docs/checking.md](../../docs/checking.md#the-model-as-a-dependency)). A run that requests statements or proofs but compiles nothing is VOID, not a failed proof (below). Every check first loads the facts of the whole tree and checks its rules; two options split that from the rest, so that a unit can be checked in a view that holds only its own files. `--facts-to DIR` loads the facts and checks the rules of the whole tree, writes the facts each unit's check reads (and nothing of another unit or of the whole tree but the release's namespace and opam stem, and its model and checker, which say whether the unit is at another model, all of which a view holds no `release.yaml` to give) to `DIR/<project>/<harness>.yaml` with the SHA-256 of each unit file they came from and the list of the unit's proof, counterexample and finding directories, and builds and runs nothing. `--facts-from DIR` checks each unit as a plain check would, with its facts from `DIR` and without loading the tree or checking its rules, so `--root` may be a view of the unit; it stops the run as VOID when a unit's facts file is missing, malformed, of another format version or of another unit, or its namespace does not give `harness.yaml`'s `rocq`, or, for a part it checks, its facts came from a file that is missing under `--root` or differs, or its directories differ. It compares nothing else; the rules read more, in the unit (`source/`, `Distribution.v`, `proofs/<p>/<h>/provenance/`) and in the rest of the tree (`theories/Shapes.v`), so it cannot show that the facts and the view come from one tree. So the facts must be written from the checkout the views are made from, `DIR` must not be writable by a unit's check (mount it read-only), or one unit's check could change the facts it or another unit is checked with, and a unit's check gets only its own file, since another unit's file holds that unit's facts. The file's format is part of the checker, so a change to it re-keys every unit. CI runs it as `python3 -m oft.check`, which loads the checker and none of the other commands' modules. Before the `statements`, `proofs` and `lemmas` parts it sets the stack's soft limit to the smaller of the hard limit and 2 GiB, refuses no hard limit, measures the stack it got with `stackprobe.c` (compiled with `cc`), and prints one line, `stack: <N> MiB usable (soft <S>, hard <H>; started with soft <s0>, hard <h0>; runtime <gvisor\|linux>)`; a step that runs out of stack fails as `stack exhausted at <N> MiB`, a class apart from `does not compile` ([docs/checking.md](../../docs/checking.md#stack-size)) |
| `./oft plan [--base REV] [--pr-kind KIND] [--store gs://<bucket>/verdicts/oft-check] [--units FILE] [--hosted] [--corpus-checks FILE] [--explain PROJECT/HARNESS \| --contracts PROJECT/HARNESS]` | the parts CI checks, as JSON for its job matrix. Each part of each harness (`build`: its statements, proofs and top lemmas, for a harness with published builds and a statement `Statements.v` carries, and for a whole program with published builds, with a statement or none; `counterexamples`; `findings`) has a content key: the SHA-256 of the git object ids, and the checkout attributes, of what that part's check reads, except that its own regular `Statements.v` is read by its Rocq code (`oft.rocq.code`), with its bytes kept for a `:{{` quotation, a comment or string literal open at the end, a NUL byte, a carriage return, bytes that are not valid UTF-8, a file over `facts.MAX_BYTES`, or `imeout` outside comments; comments and layout otherwise move no key though they remain in the check's view, because no keyed check's verdict depends on them (OSSV-537, R10). The key also holds the checker image or the runner image and the checker itself, every file of `tools/` but the files that `keys.NOT_THE_CHECKER` names ([keys.py](keys.py)). The build key of a whole program whose `proofs/lib/dependencies.yaml` names `dev/gateway-model` also holds `dev/gateway-model/theories/`, read at `--change` as its proofs are (the component `dependency:dev/gateway-model`); no other key holds a file of `dev/gateway-model/`. A part is checked when its key has no pass record in the store that `--store` names (below the table), and, with `--base`, when its key differs from its key at the base: so a change is checked on what it changes, and a change to a file no check opens checks nothing. A build part that `--corpus-checks` defers (below the table) is not checked either. For `--pr-kind maintainer` or `contributor` the statements are the base's, as `pr.yml`'s check job takes them; `--tools REV` names the tools the check jobs run (default: the base, else `HEAD`). Each part's row says why it is or is not checked; `--explain` prints one harness's rows with every input of each key. `--contracts` prints, as JSON, the work key of each contract file of one harness (a `<fn>_c.v` under `Prog/` of its proof library) at `--change`: which contracts need an agent after a change, never a basis for verdict reuse (a proof imports its harness's whole image module, which the key does not hold), so it refuses `--store`. The key is the SHA-256 of the id of the contract file; the code (`rocq.code`: comments and layout left out) of each file it requires (its `Require` commands, transitively), of the proof library (`lib/<path>`) or of the statement library (`harness/<file>`: `Statements.v`, `Images.v`, `Characterise.v`, `Distribution.v`); the proof environment as the build key holds it (`theories/`, `toolchain/allowed-axioms.txt`, the project's `dune-project` stanzas, the statement folder but its `harness.yaml`, `images/`, `symbols/`, `lines/`, `Symbols.v`, `source/` and those Rocq files); for each function, data object or section it or those files name from `Symbols.v`, its masked bytes (`masked` in the symbol fact) and, for a function, its targets (`targets`: what the immediates its mask zeroed point at, so that a call or a read of another symbol changes the key), or bytes, and its size when it has no bytes or a `Size.` reference names it, never its address; the checker and the checker image. A contract that uses a module of `Symbols.v` as a whole (`Import Symbols.Plain`, `Module S := Symbols.Plain`, `Import Symbols`, `Module S := Symbols`), or names from it what cannot be resolved (a build with no symbol fact, a name its fact gives no identifier), has the state `unknown` and no key. Each row has its `state`, `key` and `unknown` (why the key is unknown, and where); its `references`, each with its `build`, its path in the build's module as `written` (`s_x`, `Size.s_x`, `Sec.s_x`), and `status` `resolved` with the `name` and `kind` of the symbol it names, or `unresolved` (an identifier is never read as a symbol's name); `base` (`no base`, `not at the base`, `unknown at the base` with `base_unknown`, or `keyed at the base`); `changed`, when both keys are known, each component whose id differs from the base's with its `type` (`contract`, `library`, `environment`, `symbol`) and, for a symbol, its `build`, `name` and `kind` and `size` at each commit (`before`, `after`); and `why`, text written from them ([contracts.py](contracts.py) `contract_keys`). No CI job reads these keys: every check compiles every proof. Each job lists its `check_units` (whose build it checks) and, of those, its `proof_units` (with a proof of one of their statements) and its `lemma_units` (whole programs with a list of top lemmas, `proofs/lib/top-lemmas.txt`). The checked units are dealt into jobs by [`pack.py`](pack.py), from the minutes the weekly sweep measured for each ([`templates/sweep-times.tsv`](templates/sweep-times.tsv), a data file and no template, read by `pack.sweep()`): first, alone in a job of its own, each harness with proofs or top lemmas that [`proof-times.tsv`](proof-times.tsv) gives fewer CPUs than its most, or that takes longer than `pack.CAP`, or whose check no run ever saw finish (such a harness counts as longer than any timed one, never as a middling one); then the other harnesses with proofs or top lemmas longest first, each to the job with the least measured time so far; then the rest, each to the job with the fewest. A harness with both proofs and top lemmas is counted once. With `--hosted` the plan first leaves out each harness the sweep measured above `pack.HOSTED_CAP`, which no hosted job can be planned to check at all, and carries one sentence about each in its `skipped` for the run's summary, naming the last passing build-cluster check of record that still stands for it (`pack.cluster_checks()`, which in this repository reads the `pass` rows of `dev/stream/data/corpus-checks.tsv`, and in the public tree `templates/cluster-checks.tsv`, which the release cut writes from those rows) or saying that none was found. Each job's `cpus`, which `ci/check-units.sh` gives its checker container, is the fewest the table gives any of the harnesses whose proofs or top lemmas it checks, and 0, every CPU of the runner, when each of them passed at the table's full width. The plan's `cluster` is `{harness: reason}` for each planned harness with a proof or top lemmas that `pack.cluster_units` says no hosted job can check in the time it may run: one the sweep measured above `pack.HOSTED_CAP`, whether its check finished or the 6-hour limit cut it, and one with no finished sweep reading whose longest passing check on the build cluster in [`templates/cluster-times.tsv`](templates/cluster-times.tsv), of those run on 16 CPUs or more, projected to the runner's 16 (`pack.at_16`), took longer than the cap. A harness that neither table reads is not named, and gets a job of its own. `pr.yml`'s elsewhere step answers for a run's markers as a whole (the path rule, the change's `keys.checker`, `plan.vm_evidence_keys`): when it refuses them, it fails a merge queue group whose plan holds a harness of `cluster`, and in the run of a pull request that a merge queue checks after it leaves each such harness to the group. A plan with no `cluster` was written by tools older than that rule |
| `./oft plan-drop --plan FILE --units FILE` | writes to standard output the plan in `--plan` (as `./oft plan` wrote it) without the units `--units` lists, one per line: they leave the plan's `units` and `check_units` and each job's `units`, `check_units`, `proof_units`, `lemma_units`, `counterexamples` and `findings`; each job's `projects` and `cpus` are computed again from what the job keeps, as `./oft plan` computes them, with its proof and lemma units counted once for sizing, a job left with no unit goes, and the jobs left are numbered again from 0. The plan's `parts` and every other field stay as they were. It is for a run that leaves some units' verdicts to elsewhere: the run of a pull request that a merge queue checks after it, which leaves its units of the plan's `cluster`, which no marker covers, to that group. The rest are not dealt again, so no job grows, and a job that keeps one unit is not merged with another |
| `./oft lps-impact --commit SHA --checker-image REF --out DIR` | checks every unit in a checker image built from an LPS commit and says what each unit's first error is, for an LPS move: it runs `oft check` of each unit in that image as the unit check of [`ci/check-units.sh`](ci/check-units.sh) runs it (`--parts statements,proofs` for a unit with a proof, `--parts statements` for one with none, no network, dune's cache off), but over the whole tree and not over that unit's view, so a unit is checked here with more of the tree readable than CI gives it and the run loads the tree's facts once per unit. It does not add the part `lemmas`, which check-units.sh adds for a whole program with a list of top lemmas. Each arm is read proof by proof, never unit by unit: `oft check` runs every step and names each step it failed (`FAIL <proof path>: ...`) and each proof that passed, so a statement whose own proof passed in a run its unit failed reads `pass`. `--control-image REF` checks a failing unit again in the release checker, and a statement reads `pre-existing` only when its own proof fails in that image too, so a unit with one proof that was broken before the model moved does not hide the proofs the move broke; a control check that could not run, or that ended before this statement's proof, reads `control-infra`, which attributes the failure to nothing. `--units proved` checks only the units with a proof; `--shard K/N` takes the K-th of N disjoint parts, for a run over several machines; `--first FILE` checks the units that file lists before the others, each named unit once; `--jobs N` checks N units at once, and from 2 each worker checks in a copy of the tree of its own, since one `_build` and one dune workspace lock serve one build at a time and `oft check` renders each proof library's `lib/dune` into the tree it checks. It writes `DIR/units.tsv` (a first line naming the model commit, the image, the proofs tree and the scope, then `unit parts result stage exit first_error proofs_pass proofs_fail wall_s control control_stage control_exit`), `DIR/impact.tsv` (one row per statement: `id kind reading status revision_change proof recheck class stage first_error`), a log per unit and per control run under `DIR/logs/`, and under `DIR/logs/<unit>.d/` every log `oft check` wrote inside the container: the container's `TMPDIR` is `DIR/work/<unit>` of this host, mounted, because a `--rm` container takes with it the Rocq log that each error names, and without it every failure is one line naming a file that is gone. `DIR/work/<unit>` is removed once its logs are copied out.  The container is the thing being measured, so it does not choose what the host reads back: only a regular file is copied, never a link, and the log an error names is read only when a line that starts with `FAIL ` names it and it resolves to a regular file inside that unit's own `logs/<unit>.d/`; a path with a `..` segment is refused, and each path refused is one line on standard error, once for each path in one arm. Outside `DIR` the run writes only `--work` (default `/var/tmp/lps-impact`): the per-worker trees and a dune cache per image; at `--jobs 1` the check also builds `_build` in the checkout itself and renders `lib/dune` there, and the run clears that `_build` before it starts. A unit whose check could not run (the image, docker, the out-of-memory killer, a worker tree that could not be made, a host or docker-client error while the unit was checked, a non-zero exit with no `FAIL` line, or a run the checker refused before its first step: it could not raise the stack limit, read the unit's facts, or find the part `--parts` names) reads `infra`, never `fail`, in `result` and in `recheck` alike, and its class is `infra`, never a failure class; it has no failure to attribute, so the control image is not spent on it; `stage` and `exit` say what stopped it, so that a row which could not run is never read as a finding of the model. A check that ran past `--timeout` has its container removed, so that it cannot go on building in the tree the next unit is checked in, and reads `timeout`. A statement with no proof of its own in a unit that failed in another statement's proof reads `not-attributed`, never `fail`. It opens no file of the checker, so it changes no unit's key |
| `./oft release-tree` | turns a checkout into the files of a release, in place: keeps the proof of each statement that nothing holds back (its fuzz target not held by `private_harnesses`, its project not held whole, the statement not held, and the proof no refutation), with its fuzz target's whole `lib/` and build record, and removes every other proof (a fuzz target's whole proofs folder when it keeps none of its proofs, but for part of the folder's `provenance/`: when the folder holds the fuzz target's build record, `PROVENANCE.yaml`, and nothing else but its generated `dune` (no statement folder, shipped or not), that file with `PROVENANCE.md`, `port/`, `LICENSES/` and `recipe/`, each when present (`release_tree.RECORD_KEEP`; `evidence/` and any other entry of `provenance/` go, but for the TLS scans that lint's deviation rule reads, `evidence/deviation/<build>.tls.tsv` of each build, which stay when the fuzz target's `harness.yaml` names a `deviation`), while a record beside a statement folder goes with the whole folder; with no record, its `provenance/recipe/` when it holds a `targets/<target>/` folder that holds a file: the recipe target whose pin and harness patches the release gate rebuilds the fuzz target's published binaries from (`recipe_provenance` in `tools/publish/plan.py`); the cut keeps that part and removes the rest of the proofs folder, its generated `dune` among it, which the final render writes again in the per-project layout; the cut's facts (`facts.cut`) leave such a kept record out, so the cut gives it the edits for a held fuzz target below as it gives every build record it keeps, and the cut's own `oft lint` reads it from the files; a fuzz target held whole, or held by `private_harnesses`, keeps none of it), whatever `approvals.yaml` lists (a fact file, which the rules check while it exists and the cut removes); removes, under each `provenance/` that it keeps whole or in part, the process records that `release_tree.PROVENANCE_INTERNAL` names (an assignment of the work, readings, rulings, moves: no part of the build record), with its `!` exceptions kept; leaves out what the hold (`facts.hold`) holds back: by one removal path, turns each project held whole (`release: private` in its `project.yaml`, or a finding `patched` or `reported`, or `open` in a project that is not enrolled) that OSS-Fuzz has into a held project (its `project.yaml` rewritten to `schema`, `project`, `homepage`, `language`, `oss_fuzz`, `status: held`, `reason: held`, and the rest of `projects/<p>/`, its counterexamples and patches, `notes/<p>.md` and proofs removed), and removes whole one OSS-Fuzz does not have (a held page for a project never released would tell the reader that a finding exists), printing `held back by a finding that is not public: <project>` for each project a finding holds whole; for an enrolled project (`enrolled: true`) whose holding findings are all `open`, removes only the statements they name and every agreement or halts statement their recorded input shows false, with each held agreement's bound, decidability and classifier statements and each twin of a held statement (a held counting twin also holds its first and that first's other twins), their proofs and counterexamples (a hold that would leave a harness with no statement, or a harness that publishes a build with only withheld statements, or in a project with a proof library, `proofs/<p>/<h>/lib/`, which ships unchecked, or in one with a published binary that `findings/<p>/unpatched.yaml` does not pin as the one its findings run on, holds the whole project instead); writes `release.yaml`'s `counts` and `oss_fuzz.projects` as the cut leaves them, and drops each `image_libraries` entry no build of the cut links; removes every finding entirely (`findings/`, each `projects/<p>/<h>/findings/` and each `projects/<p>/unpatched.yaml`) and what only this repository has (the entries of `LINT_ONLY_INTERNAL` of [`lint.py`](lint.py), then `INTERNAL` of [`paths.py`](paths.py), and then the two skill directories of `release_tree.SKILLS`, which paths.py does not name, written out as [`release_tree.INTERNAL`](release_tree.py), whose comment says why each is there; a directory it removes whole and never reads for what is held back; a test the release keeps finds each file it needs there, or checks that the file exists and skips without it; rewrites `tools/oft/lint-exceptions.yaml` without each entry whose path, in either layout's form, is at or under a path the cut removes, and without every `licence-pending` entry, so a release carries none (the lines above its `exceptions` key stay as written), and with its key `removed_by_cut`: the sorted fuzz targets whose whole proofs folder the cut removes, but the held entries and each name that the cut's disclosure needles hold (`release_tree.removed_by_cut`; the key is absent when none is left), which the `provenance-path` rule of the cut's own lint reads; writes the packer's data files ([`pack.py`](pack.py)) for the fuzz targets it carries, `templates/cluster-checks.tsv` from the last `pass` row of each in `dev/stream/data/corpus-checks.tsv`, and `templates/sweep-times.tsv`, the build cluster's readings `templates/cluster-times.tsv` and the sizing table `proof-times.tsv` without the rows of the others, so that `pack.py` and every other file a gate hashes ship as they are; writes `AGENTS.md` and each build file of `release_tree.MARKED_BUILD_FILES` that it keeps (each `BUCK`, `PACKAGE`, `BUCK_TREE` and `.bzl` file outside the folders of `release_tree.OUTSIDE_THE_BUILD`, a project's folder `projects/<p>/`, where a fuzz target's upstream sources can hold build files of their own, which holds in blocks the targets of what a release may leave out, an internal test file's among them, but the project's own `projects/<p>/BUCK`, the generator's output over this repository's facts, which holds no block and which the cut removes: `release_tree.WRITTEN_AGAIN_PATTERNS`) without each block from a line that holds `BEGIN-INTERNAL` through the next line that holds `END-INTERNAL` (`release_tree.cut_marked_blocks`, by `release_tree.strip_internal_blocks`, the reading `tools/publish/verify` checks in each of these files), since a block holds text for this repository only, and a file with no block stays as it is (`buck2/memory_classes.bzl` holds its entries in one block, since the public build reads no memory class and a build of a cut tree on the build service lays the source's table over it); writes `.gitignore` without the block of the shared generated files (the marker line `release_tree.GITIGNORE_MARKER` and one line for each pattern of `paths.SHARED` under it, which keep those files out of this repository's commits), so a release commits what its last render writes, and a `.gitignore` with no such block stays as it is; renders again and prints the cut's statement counts for its CHANGELOG section; it names each refuting proof it leaves out (`held back as a refutation: <project>/<harness>/<statement>`), and each fuzz target whose `lib/` it keeps while removing some of its statement directories; and it changes nothing, since every check runs before the first change, when the facts have an error (an `approvals.yaml` entry of a held or private project, a held statement or a refutation among them, while that file exists), the checkout holds a symbolic link outside an ignored path, a path the cut removes is a symbolic link (an ignored one, `projects/<p>/bin/` or a `_build/` of a held project, among them), git tracks a file at an ignored path, a fuzz target's proofs folder holds a file beside its statement directories (its generated `dune` aside), a file under `proofs/` is in no fuzz target's proofs folder (`proofs/lib/`, which no path pattern admits, among them), a kept statement directory holds anything but `Proof.v`, `proof.yaml`, `dune` and a `<statement>.witness.json` (the witness record, carried with the proof it is of, never removed from a kept statement: `release_tree._statement_file`, by the same `*.witness.json` suffix `paths.py` owns), `AGENTS.md` or a build file of `release_tree.MARKED_BUILD_FILES` that the cut keeps holds a marker line with no partner (a start inside a block, an end outside one, a start never ended, or both texts on one line) or a marked block in text that is not UTF-8, a marked block of such a build file starts or ends on a line that is no comment line (spaces, then `#`; text after the word may say why), such a build file without its marked blocks trips the parse guard (`release_tree._starlark_lost`, its three refusals: it does not parse with `ast.parse`, it holds two string literals side by side, which Python joins and Starlark refuses, or it uses, where no scope of its own binds it, a name that a `load` binds only in a removed block or by a removed part of a `load`; other text Buck2 cannot load is left to the public build), a build file or a `.buckconfig` the cut keeps holds a string (each `+` of string literals alone, and each run of them in a `+` chain, as one, also after a name), or a word, split at blanks, `(`, `)` and `,`, of a string or a comment that holds `/` or begins with `:`, or of a `.buckconfig`, which is no Starlark, any word of any line (without what wraps it, `()[]{}"',;` and backticks, each leading `#` of a word of a comment and each leading `#` and `=` of a word of a line of `.buckconfig`, while a string's words keep a leading `#`, an option before it such as `--config=` or `-c section.key=`, and a `.` or `:` after it, before and after what wraps it, but a target pattern's `/...`), that, read as a path from the file's folder or from the root, or as a Buck2 label (`//<folder>:<name>`, also after whatever stands before its `//`, such as a cell's name, `@root` or `target:root`, which the guard does not read as a cell, but as a path's own text too (`buck2//internal/x`), `//<folder>` with its last part as the name, `:<name>` in the file's folder) with its package's `BUCK`, names an internal file that the cut removes (`release_tree.INTERNAL` by name, whether the tree holds it or not, and the files of `release_tree.CUT_PATTERNS`), or names a path under a folder of the facts (`release_tree.FACT_FOLDERS`: `projects/`, `findings/`, `proofs/`, `counterexamples/`, `patches/`, `notes/`) by a first part below it whose letters, digits, `.`, `_`, `-` and `+`, up to its first other character, are a name, not empty and not `...` (`projects/P:k` names `P`; a glob or a placeholder such as `<project>` names none), read as Buck2 reads it (a label from the root, as text: Buck2's cells, its configuration and a string that the build makes as it runs are outside what the guard reads; a plain string in a `.bzl` file from the root, as a macro's strings name paths of the `BUCK` that calls it, and in another file from its folder where that names a file or a folder, for a glob the parts before its first glob, else from the root too; so `//...`, `//projects/...`, a query over them, `projects/*/bin` and `//projects/{}:{}` name none, and `//projects/<p>/...`, `deps(//projects/<p>:<h>)` and `projects/zlib/x` do), in every run, lint's among them, as the guard turns on no hold (`release_tree.build_file_names`, which `tools/publish/verify` also runs on K), a file under `.github/`, or a file of the build that holds no marked block (a `.buckconfig`, a `.buckroot`, any other file under `buck2/` or `workflow_steps/` but a build file: `release_tree.MARKER_FREE_NAMES`, `release_tree.MARKER_FREE_FOLDERS`), that the cut keeps holds a marker line, whose block the cut would not take out (a comment line whose comment begins with `BEGIN-INTERNAL` or `END-INTERNAL`, text after the word included, and in a file of the build `<!--` and such a word, `AGENTS.md`'s form, and in a `.buckconfig` a `;` comment too; a later mention of the word in a comment, or one after code on its line, is none: `release_tree.github_marker_lines`, `release_tree.build_marker_lines`), the facts as the release will have them have an error, `.gitignore` holds the marker line of the block of the shared generated files but not that block (a second marker line, fewer lines under it than `paths.SHARED` has, or a line under it that is not the next of them), or holds the marker and is not UTF-8, a holding finding's evidence cannot be read within its cap, the checkout has `tools/oft/pack.py` and no corpus check table, or no readings or sizing table, or one the packer cannot read row by row, the generated files are not current, or a file the release keeps or writes (the held page, a rewritten `harness.yaml`, the rewritten `lint-exceptions.yaml` and `.gitignore`, the packer's data files, `release.yaml` and every generated file, as the cut's facts render them) discloses what is held back, whole or in part, or names the internal repository, and each refusal names the file, the kind of what it holds and the finding or project it belongs to. A fuzz target that a project's `private_harnesses` holds (the `harnesses` of `facts.hold`) goes whole, and the rest of its project publishes. The cut removes every folder of it that [`layout.py`](layout.py) gives, in both layouts (`projects/<p>/<h>/`, and `proofs/<p>/<h>/`, `counterexamples/<p>/<h>/` and `findings/<p>/<h>/`), with each proof of it. In each `projects/<p>/project.yaml` that the release keeps, it removes the entry of each such fuzz target, with the comment lines directly above it, and the field `private_harnesses`, with its comment lines and inline comments. In each build record that the release keeps, it removes the files of such a fuzz target from the copy of the port (`provenance/port/`), and the lines and rows there that name one by the rule of `disclosure.held_match`. In a YAML file of that copy, a key or a list item that names one goes whole, with its value (`manifest.yaml`'s `targets` key and `fuzz_targets` item among them). Where such a project builds from the port's internal copy, the cut writes the port repository `none`, and keeps the port commit's id, in `build.oss_verify` and in the `port` of each build record that the release keeps. A project that publishes also loses each flag of `withheld` in its `project.yaml` for which no item the release keeps is withheld for that reason (`release_tree.cut_withheld`, which reads the reasons as lint's `withheld` rule does: a withheld build, classifier or original, and each statement of status `withheld`), with the comment lines directly above the flag: a held fuzz target, or a held statement, may hold the project's only such item. The whole key goes when no flag is left, and a flag of a flow mapping on one line goes with the comma beside it. `tools/publish/verify` computes the same flags with `cut_withheld` to check this edit. These are line edits: every other byte of each file stays. The cut prints `held back by private_harnesses: <project>/<harness>` for each such fuzz target. It also changes nothing when `tools/publish/private-harnesses.txt` is missing or does not give the fuzz targets of the `private_harnesses` fields (in a tree that has `tools/publish/` only), or when a line edit for a held fuzz target or a withheld flag cannot give a file as the cut's facts have it. The search of the files the release keeps or writes ([`disclosure.py`](disclosure.py)) always looks for the full name of the internal repository, so it reads each such file in every cut, whether anything is held or not. It runs on lint's forked file scanner, so a worker that dies fails the cut. What it catches is a closed list, frozen on 2026-10-26: findings never ship, a held project is removed or cut to its held page, and every release pull request is reviewed, so the search is a safety net for the common accident. It catches a copy of a holding finding's evidence (1) whole, or any part of 32 or more letters and digits, or a whole short unit (a hunk's lines, its added text or its removed text, or a printable run of 8 or more characters of an input's payload); (2) with changes of white space, line endings, case or Unicode normal form; (3) in UTF-8, UTF-16 or UTF-32; (4) through HTML character references, percent escapes and the backslash escapes of C, Python, JSON and YAML, octal and YAML's `\0`, `\a`, `\e` and `\_` among them; (5) with the line prefixes of Markdown quoting and code comments; (6) as hex in the layouts of `xxd -p` and `xxd` (with item 5's marks on each line, too), and as a C array of bytes (`xxd -i`, Python's `hex()`, or decimal items); and (7) by an input's exact bytes or its SHA-256; and it catches the names below. Each item applies on its own: a combination of items is out of scope, and so is everything else: word and colour diffs, quoted-printable, a URL query's `+` for a blank, the layouts of `od` and `hexdump`, per-line decorations such as `cat -n`, `cat -A`, `git blame` and `git grep`, base64 (YAML's `!!binary` among them), and anything retyped or paraphrased. It reads each file's text by its byte order mark, or as UTF-8 and as UTF-16 and UTF-32 from every offset, with HTML character references, percent escapes and backslash escapes (JSON's `\uXXXX`, and `\f`, `\v`, `\b`, `\a`, `\e`, `\0` and YAML's `\_`, `\N`, `\L` and `\P` as the characters they stand for, among them; a backslash before an octal digit as C and Python read it, and, when an input holds a NUL before an octal digit, also as YAML reads `\0` then; a backslash before a line break keeps the break, and the bytes below join the lines) decoded until nothing changes (at most eight rounds, by a decoder that never raises: a numeric reference of more than seven digits after its leading zeros stays as it is), NFKC-normalised and case-folded, and compares it in three forms. In the long form, only its letters and digits, so comment prefixes (`//`, `#`, `*`, `>`, `|`), quotes, doubled quotes, punctuation, white space, zero-width characters and soft hyphens all read the same, it compares evidence in windows: every run of 32 characters of a holding finding's summary (whole and each sentence), of each patch's subject and commit message, of each hunk's removed lines joined and of its added lines joined, of each hunk's new side (its context and added lines in file order) where the run holds a character the change adds or spans the place of one it removes, of the printable text of each input's payload, and of the hex of each input and each digest, is a key of one hash table, except a run of fewer than 8 different characters, which is chance text, and a run made only of the outcome vocabulary (`disclosure.OUTCOME_WORDS`: build names, outcomes, connectives and digits), which every counterexample note writes; a 16-character index of the windows is probed every 17 positions of a file's long text and each hit is checked against the windows around it, so every 32-character copy is found, and the upstream context lines a harness quotes never count by themselves. In the punctuation form, each line without the marks a copy puts at its ends (diff's `+`, `-`, `<` and `>`, a reply quote's `>`, a table's `|`, a comment's `#`, `//`, `*`, `;` or `(* *)`, a string's quotes; a backslash before a line break keeps the break here, so each line keeps its marks) and then without white space, with a run of one quote read as one, short evidence counts whole, from 8 characters and whatever its characters: each hunk's lines in diff order (context included), its removed text and its added text, and each printable run of each input's payload, so a fix of a few characters and a reproducer that is mostly punctuation count; it counts in the plain form too, the text without white space alone, so a copy rewrapped, or folded by YAML's writer, counts where a new line begins with a character a mark would take (`(*t`). In the bytes a file spells, one byte per character (its own; the text of each decoding round, and of each decoder alone, so that none reads the bytes another wrote, a backslash before a line break there joining the lines and the blanks after it, as YAML's writer folds a string; `\0` before an octal digit read as YAML reads it, a NUL and the digit, when an input holds that byte pair; percent escapes read one byte each; each of these with adjacent string literals joined and with each `0xNN` or `0xN` item of a C array read as its byte, and as it is; and the bytes of its `xxd` and `xxd -p` lines and of its decimal arrays in brackets or braces), each input's bytes and every run of 32 of them with at least 8 different bytes count, so a copy as Python's `repr`, a C string of `\x` or octal escapes, YAML's escapes and this repository's YAML writer, percent escapes, `xxd`, `xxd -p` or `xxd -i` writes it counts. An input that is the driver's header alone counts not at all, and neither does the SHA-256 of empty output. It looks for names at a name boundary, so that a prefix of another name never matches and a name followed by a source or header suffix (`openssl/x509.h`) is read as a file's name, in the file's path and its text with each path resolved (`.`, `..`, repeated slashes), each line break and each blank beside a `/` deleted, and every dash read as `_`: each fuzz target of a project held whole that no unit row of `tools/publish/public-before-hold.tsv` names, or that `private_harnesses` holds (a unit row relaxes no held fuzz target), as `<project>/<harness>` and as its Rocq module with or without its namespace (`<namespace>.`, release.yaml's), and of each other one a unit row names, each statement its facts hold that no statement row names, as a held statement is caught below (the record's rows are the fuzz targets, and their statements, that a public release carried before the hold began, since what went public before a hold stays public: the hold's pull request adds them, pr.yml's `public_rows` job checks them, and an unreadable record, or one with a line that is no row or a statement row that does not fit its unit row, relaxes nothing; a statement that was public before the hold and that a held bug later shows false keeps its row, since the bug changes its status and not its name; the file is this repository's alone, and the cut removes it with the rest of `tools/publish/`); the slug, each patch file name (every `*.patch` of its directory, whether or not a field names it) and each recorded output digest of a finding that holds its project back, and the SHA-256 of each non-empty input; each held statement as `<project>/<harness>/<statement>`, as its folders of the per-project layout, `<project>/<harness>/proofs/<statement>` and `<project>/<harness>/counterexamples/<statement>` (under `projects/`, where its id is no part of the path), by its Rocq names with or without the root, as `<harness>/<statement>` (not after a `/`, where it ends another fuzz target's name), and, in a file of its own fuzz target (under its directories or the project's notes, or one that names its Rocq module), as `<statement>` or `<statement>_holds`. It also looks, in the same way, for the full name of the internal repository, in every cut, and for the Rocq module of each fuzz target that `private_harnesses` holds, with or without its namespace. Such a fuzz target also counts by the rule of `disclosure.held_match`, in the file's path and in each text reading of its bytes, with no escape decoded and no case folded. That rule has three forms: `projects/<p>/<h>/` wherever it stands, and `<p>/<h>` and the bare name `<h>` where no letter, digit or `_` stands on either side |
| `./oft approvals FILE --approved-by LOGIN --date DATE` | writes `approvals.yaml`: one entry for each line of FILE whose fuzz target has a proof in the checkout: a line with a submission's record names the proofs that record covers (it must name them, and each must be a statement of the fuzz target), a bare line names every other proof of its fuzz target; a fuzz target may have one bare line and record lines with different records and disjoint statements; a refutation, or a fuzz target of a private project, is never listed; a fuzz target of a project a finding holds back is omitted and printed as `held by a finding that is not public: <project>/<harness>`, and a statement an open finding of an enrolled project holds back as `held by an open finding: <project>/<harness>/<statement>` (a line whose every proof is held gets only those lines); an existing entry for the same fuzz target, origin and record whose content is unchanged keeps its approver and date |
| `./oft revisions PREVIOUS [--write-pins] [--repin-changed] [--write-revisions] [--earlier OLDER...]` | fingerprints this tree and `PREVIOUS`, a checkout of the previous release, with the same tools, and gives each statement's meaning (same, changed, re-rendered: these tools render other code for it than `PREVIOUS`'s did, or model-changed: the model's name, version, repository or commit differs), the revision it must have and what happens to its proof; prints a note, and asks for no new revision, when `release.yaml`'s checker image or its Rocq moved, since a checker is a fact of a check and not of a statement's meaning; fails when a revision is wrong; `--write-pins` sets the pin of each proof that carries forward to its statement's fingerprint here; `--repin-changed` does the same, and also sets the pin of each re-checked or new proof that holds its statement's fingerprint in `PREVIOUS` when that fingerprint changed: only for a change whose re-check is the next corpus run (a change to the code of `theories/Shapes.v`), or whose own pull request checks the proofs it moves (an edit of the model's theories or of a unit's shape files, which moves each `until-stopped` statement that reads them, [docs/versioning.md](../../docs/versioning.md)), never to silence a proof that failed; a re-checked or new proof whose pin is neither fingerprint keeps it; against a commit that is not a release (a proof branch's base before that change) only the pins count, and the revision errors and the exit status, which compare with that commit, are to be ignored there; `--write-revisions` sets each wrong revision in `harness.yaml` to the one the statement must have (a `revision:` line after `status:`, none for revision 1), every file computed before any is written, names the render to run next (`./oft generate`, with `--skip-shared` when the tree's own tools offer it), and then does not fail on it. It fails, and writes nothing, when `PREVIOUS` or an `OLDER` holds a file that `oft release-tree` removes from every release (`approvals.yaml`, `review.md`, ...), since against any commit but a release the revision it writes is wrong, or when a new statement's revision is above 1 (name with `--earlier` the release that has it, or, if no release has it, remove its `revision:` line); `--earlier` names the releases before `PREVIOUS`, strictly newest first (by date, and on one date by release, a candidate `-rc.N` by N and before its release; another order compares nothing), so that a statement `PREVIOUS` left out (held back by a finding, or private) is compared with the newest of them that has it instead of counting as new ([docs/versioning.md](../../docs/versioning.md)) |
| `./oft port-layout [--dry-run]` | moves the old layout of a checkout to the per-project one (below), in place: every file under `proofs/<project>/<harness>/`, `counterexamples/<project>/<harness>/`, `findings/<project>/<harness>/` and `patches/<project>/`, and each `findings/<project>/unpatched.yaml`, whatever its name; it moves everything or nothing: it refuses, and moves nothing, when any path has no place in the per-project layout (`proofs/lib/`, `proofs/lib-lean/`, a file directly under `proofs/<project>/`), is a symbolic link, or would land on a path that holds other content; a second run moves nothing; `./oft generate` then writes the new folders' `dune` files. `--commit REV` does the same to REV's tree without a checkout and prints the id of the tree it writes into the repository |
| `./oft port-branch BRANCH [--layout-commit LC] [--namespace-commit NC] --worktree DIR [--onto REF]` | ports an old-layout branch or pull request head onto the per-project layout in DIR (a worktree of BRANCH): merges `LC^1` (the last old-layout commit) when BRANCH lacks it, rendering generated files again where they conflict, ports the merged tree with `port-layout --commit`, commits it with LC (the pure move, whose tree is `port-layout --commit LC^1`) as second parent, checks that the change against LC is the change against `LC^1` with every path moved, merges REF (default `origin/main`) and runs DIR's own `./oft generate` (the tools the branch now has, which its CI runs), with `--skip-shared` when an option line of those tools' `generate --help` lists it; with `--skip-shared` it then gives each shared generated file (those tools' `paths.is_shared`) REF's version and removes the ones REF lacks, so the port carries none, as lint's `paths` rule requires of a pull request; it prints the `git push` and `gh pr comment` commands and runs neither. The push it prints is `git -c pack.useSparse=false push`, because git's default sparse object walk sends every moved file again with a commit on top of the move (a 2.41 GB push against 462 KB, over GitHub's 2 GB limit). With `--namespace-commit NC` (the commit `./oft rename-namespace` made: its tree is its first parent's renamed), after the layout when both are given, it merges `NC^1` when BRANCH lacks it, takes NC's tree with each file BRANCH changed against `NC^1` taken from BRANCH and renamed as `rename-namespace` renames it (no whole-tree rename runs), commits that with NC as second parent, and checks it file by file: every file BRANCH did not change is NC's, every file it changed is the rename of BRANCH's, and NC changed no file BRANCH changed by more than the rename (else that change would be lost); a BRANCH that already holds NC has the files it changed since renamed. Exit 0 ported, 2 a conflict the owner resolves, 3 a refused path (or a file the rename refuses), 4 the check found a difference, 5 no merge base with `LC^1` (or `NC^1`) |
| `./oft symbols --unstripped U --stripped S [--lines L] [--map M] --harness P/H --build B` | writes build B's symbol fact, `projects/P/H/symbols/B.tsv` ([`symbols.py`](symbols.py)): every function (kind `func`), of size 0 too, and every data object with a size (kind `object`) of the symbol table of U, the build's unstripped twin (aliases each under its own name), and every allocated section of S (kind `section`, named with its leading `.`), with its address and its size. A function with a size also gets the SHA-256 of its bytes in S, exact and with its address immediates masked (a jal's or a branch's displacement whose target leaves the function, auipc, a lui whose every use as a base forms an address inside an allocated section of S, and the 12-bit low halves and gp-relative offsets that complete them, where a register holds a high half on every path inside the function: an auipc's also through the frame slot the compiler spills it to; a jump through a register goes only to the targets of a jump table proven from the code and the bytes S cannot write, and leaves the function as a tail call when its target is a loaded pointer or a number the code makes that is no address inside it, S (outside its unwind tables and the entries of the jump tables proven from a function's code, which are offsets) holds the address of none of its instructions but its entry, the function forms an address of itself only to call itself or jump to its entry, and no value an auipc or a lui makes in it, at any distance, goes into arithmetic other than a 12-bit immediate or into memory; when every such tail call is through a loaded pointer, that last rule is narrower: no such value is stored, and none that arithmetic moved (but a stack address plus a number, or a comparison's 0 or 1) is moved to an FP register, passed to a call or a tail call (a jal that leaves the function too), or given back; any other one may go anywhere in the function; a call to a global or weak function `symbols.NORETURN` names, or to a sanitizer runtime's function `symbols.NORETURN_RUNTIME` names (`__sanitizer::CheckFailed`, which a static link makes local), does not return, and after any other call no register the callee may overwrite holds a high half; and no register holds one in a function with landing pads, an FDE of S's `.eh_frame` with an LSDA), the SHA-256 of what those masked immediates point at (`targets`: each as the row of the same fact whose address and size hold it, the smallest function or data object, else the section, and the offset in that row, so that a move leaves it as it is; `-` for a function whose mask zeroed no immediate, and `?` for one whose immediate lands in no symbol and no section), and its source lines from L, the output of `llvm-dwarfdump --debug-line U` run in the toolchain image of `release.yaml` (a fuzz target needs L; a whole program with no line table takes none, and each of its functions' lines is `-`); a function of size 0 (musl's `_start`) gets `-` for all four. A data object or a section gets the SHA-256 of its bytes in S, or `-` for one with no file contents (`.bss`), and `-` for masked bytes, targets and lines. A whole program (`whole_program: true` in `harness.yaml`) needs M, lld's link map of the build (`ld.lld -Map=M`), and its fact is revision 4: each row has a ninth column, `object`, which is, for a function, the object file of the input section of M that holds its address (`[VMA, VMA + Size)`, so a function of size 0 at the start of a section takes that section), as the archive's base name and the member (`libcrypto.a(libcrypto-lib-bss_mem.o)`) or the object's base name, the build's folders left out, and `-` for a data object and a section; it refuses a function no input section holds, and two functions of one name whose object files have one name, naming each with the path M gives its file. A fuzz target refuses M, and its fact stays revision 2, byte for byte as before. One case is still trusted as a tail call: a GNU C label address biased far from the function (`lla a0,.L2+8192`) and passed as a call argument to a callee that does the label arithmetic and stores the result, which the function then loads and jumps to; no path then leads from that jump to the label, so a field offset at the label can be masked as a low half and a changed function can read as `moved`. That is acceptable because a function's class only directs agents to the proofs to revisit, and Rocq checks every proof whatever the class; closing it (a value an auipc or a lui makes, passed as a call argument, takes the tail calls) made 610 of the 1,814 functions with a jump through a register in libreac's 36 v1.9.0 builds conservative under the rule of Ruling 53, which made 264; 122 are conservative now. Refuses an S whose SHA-256 is not the one `harness.yaml` pins for B, and a pair whose `.text`, a data object's bytes, or an allocated section (its bytes too, but a note's: each link writes its own build-id) differ. No check reads the fact: `elf.py` and `symbols.py` are not the checker (`keys.NOT_THE_CHECKER`) |
| `./oft lines --unstripped U --stripped S --lines L --harness P/H --build B` | writes the line fact of build B, `plain` or `asan`, `projects/P/H/lines/B.tsv` ([`symbols.py`](symbols.py), in the format [`binary_code.py`](binary_code.py) reads): each sequence of L, the output of `llvm-dwarfdump --debug-line U` (U the build's unstripped twin), that has a row of a file whose DWARF md5 is that of a copy under `source/`, every row of it with its address and, for such a file, its `source/` path and line (a row of another file as `-`), its end, and in an `asan` fact the address of `__asan_handle_no_return` of U's `.symtab`. S must be the binary `harness.yaml` pins and have U's `.text`; a sequence whose rows are all outside `.text`, whose code the linker removed, is left out and counted; a fact whose structure the tool check would refuse (`binary_code.structure`: each sequence in `.text`, its rows not going back, and one frame record of `.eh_frame`) is not written. The tool check of each check's branch runs in `oft check`, not here. A release pull request writes it for each harness with a `live: code` check ([docs/facts.md](../../docs/facts.md#a-check)) |
| `./oft classify BASE.tsv HEAD.tsv [--json]` | compares two builds' symbol facts ([`classify.py`](classify.py)) and prints one row per function, with its class, its names and its address and size in each build, then a count per class (`--json`: the rows, with each build's row of the fact, and the counts). Data objects, sections and functions of size 0, which have no bytes to compare, are not classified. A function is the names that share an address and a size (a name and its aliases). Functions are matched through their names: first each name with one function in each build matches those two; then a name with more than one function in either build (static functions of different files) matches each of them with the one an alias of that function already matched it with, so aliases stay together, then by bytes: the same address and exact bytes first, then the same masked bytes. A function is `identical` (the same bytes at the same address, with the same targets), `moved` (the same masked bytes and the same targets: only an address immediate, its own address, or the address of something it names, differs), `changed` (other masked bytes, other targets, or targets that landed where its build's fact has no symbol and no section, `?`, which is equal to nothing), `added` (a name only HEAD has, or a duplicate with no match) or `removed` (a name only BASE has, or a duplicate with no match). Two facts whose headers name one SHA-256 are of one binary: its functions are matched by address and size, not by name, each function that both facts have is `identical`, also one with a target `?` or another name in each fact, and its row holds every name either fact gives it. The masked bytes alone are too little: `mask` zeroes a call's displacement and the halves of a data address, so a function that calls or reads another symbol masks equal, and the targets of the fact say which symbol and which offset. Exits 1 naming a fact that does not load. No check runs it: `classify.py` is not the checker (`keys.NOT_THE_CHECKER`) |
| `./oft prove PROJECT/HARNESS --base REF [--head REF] [--json] [--post-check OWNER/REPO@SHA]... [--post-check-optional OWNER/REPO@SHA]...`, or `./theorem prove ...` | a change's functions, contracts and source lines in one report ([`prove.py`](prove.py)), between commit `REF` of `--base` and `--head` (default `HEAD`): the class of each function of each build with a symbol fact at either commit (`oft classify`; a build with a fact at one commit only has every function added or removed) and a count per class over every build; each changed, added or removed function with its source lines from the head's symbol fact (a removed function's from the base's); and each contract file of the fuzz target at the head with its state, the first that holds: `changed contract` (its own file is new or changed), `needs work` (a function it names from `Symbols.v` is changed, added or removed; a reference the head's fact cannot resolve is resolved through the base's identifiers, never read as a symbol's name), `unknown` (its work key, `oft plan --contracts`, cannot be computed at the head or at the base), `needs work` (its work key differs from the base's in another component: a file it requires, the proof environment, a function's or a data symbol's kind or size), `data changed` (its work key differs only in the bytes of data objects or sections it names, each of the same kind and size at both commits: Rocq decides, and no agent is predicted) or `unchanged` (its work key is the base's), with why; then each contract file of the base that the head lacks, `removed`. The state is a prediction of which proofs need an agent, never a verdict: Rocq checks every proof. Prints Markdown; `--json` prints, under `schema: oss-verify/prove/1` (a reader refuses any other), every function with its class, names, source lines and place in each build, and every contract with its state, why, `base`, `changed` and `references` as `oft plan --contracts` gives them, and `functions`, the class and source lines of each function it names, for the change ledger. `--post-check` also posts the report as the pull request check `theorem/prove: PROJECT/HARNESS` (each fuzz target's check run has a name of its own, so a pull request that changes two shows both), a GitHub check run on commit `SHA` (the full commit id of the pull request's head) of `OWNER/REPO` ([`check_run.py`](check_run.py)): `action_required` when a contract needs work, is a changed contract, is removed or is unknown; `neutral` when every other contract is `data changed` (the summary says Rocq decides); else `success`. Its title is `<n> contracts need work, <m> functions changed` (n: needs work, changed contract and removed; m: the changed, added and removed functions of every build), then `, <k> data changed` and `, <u> unknown` when there are any; its summary is the Markdown, cut to GitHub's limit of 65,535 characters when it is longer: the counts stay whole, then come the rows of the contracts that are changed contracts, removed, need work or are unknown, then the changed, added and removed functions, then the other contracts, and a last line says how many rows are left out (the full report is the command's output, and every row is in `--json`). `--post-check` may be given more than once, and each is posted; `--post-check-optional` is posted after every `--post-check`, the same way, except that GitHub's refusal with 403 or 404 (the App is not installed on `OWNER/REPO`, or may not write its checks) is a warning, `WARN ...; no check run there`; a refusal stops no other post. The token is `GH_TOKEN`, a GitHub App installation token or a workflow's `GITHUB_TOKEN` with `checks: write` on `OWNER/REPO`, and the API is `GITHUB_API_URL` (default `https://api.github.com`); a line on stderr, after the report, names each check run and its page, or GitHub's answer and the permission it asks for. A token that holds whitespace, a control character or a non-ASCII character is refused unsent and is not shown. In the stderr line, `[token]` stands for each whole copy of the token in GitHub's message, its body (when it has no message, cut to 200 characters after the token is replaced), a header or an error; a part of the token, or the token written in another form (escaped or encoded), is not found. Exits 0 with a report and every check run asked for (an optional one GitHub refused with 403 or 404 apart), whatever its states, and 1 naming a unit that is not `PROJECT/HARNESS` or has no symbol fact and no contract file, a commit git does not have, a symbol fact that does not parse, `--post-check` or `--post-check-optional` with no `GH_TOKEN` or a malformed one (both before the report), or, after every other post, a check run GitHub did not make (its refusal, no answer, or an answer cut short). No check runs it: `prove.py`, `check_run.py` and `ci/prove-pr` are not the checker (`keys.NOT_THE_CHECKER`). On a pull request, [`prove.yml`](../../.github/workflows/prove.yml) runs it in one leg for each unit main's plan names that has a symbol fact (below) |
| `./oft change-ledger tag (CHANGE or --target PROJECT/HARNESS) --step STEP --session ID --host HOST --transcript PATH [--vm NAME]... [--from TIME] [--until TIME]`, `./oft change-ledger check CHANGE --step STEP (--time-log PATH | --cluster-run DIR)`, `./oft change-ledger no-work CHANGE --step STEP --why TEXT`, `./oft change-ledger sum (CHANGE or --target PROJECT/HARNESS) [--unit PROJECT/HARNESS --base REF [--head REF]] [--vm-samples FILE]... [--vm-deletions FILE]...` | what one change cost, from the records that hold it ([`change_ledger.py`](change_ledger.py)), in `changes/CHANGE/`, which only this repository has (`oft release-tree` removes `changes/`). `tag` records in `sessions.tsv` an agent session that worked on a step of the change, the machine it ran on, the VMs it drove and its window (`--from`, `--until`: ISO 8601 times with a time zone; `-` is no bound); the transcript must be the session's own, and a session counts in one step of one change. A session that worked on several steps or changes (a walk over upstream commits, one change each) is tagged once for each, each tag with a window, no two windows of one session overlapping: each transcript entry counts in the one tag whose window holds its timestamp (`--from` is in the window, `--until` is not; a turn counts whole in the window of its own timestamp) and in no change when none does, so no cost is summed twice and none is a typed share; with a window, a usage with no timestamp is not measured, and a window that holds no entry is refused. A resumed agent's transcript, `X-2.jsonl` beside `X.jsonl`, is a fragment of the same session (under a new session id or its first): it is tagged in the same step (or with a window apart from the others'), `sessions` counts the session once, an entry a fragment repeats counts once, by its id, and a fragment's wall time and machine span are those of its own entries. `check` records in `checks.tsv` a check run: its GNU `time -v` log, or the directory `ossv-job fetch cluster/RUN DIR` wrote for its build-cluster run (`result.json` and `job.log`), since the build cluster writes no `time -v` log; each option is refused for the other's kind. `no-work` records in `no-work.tsv` that a step needed no work and why (`--why`, such as `oft prove` finding no function changed between the upstream commits): its row reads 0 for the agent figures, `vcpu_hours` and `check_seconds`, `-` for its wall time, and `gaps.tsv` names nothing for it; the total reads so when every step needed no work. A step with a tagged session or a check log did work and is refused; a step with no record at all still reads `not measured`. `sum` checks each tag again (the transcript's own session, one step of one change per session or windows apart, no session or check log in a step that needed no work), then writes `ledger.tsv`, one row per step and then `total`, with the columns `step, sessions, wall_start, wall_end, agent_hours, waiting_hours, tool_hours, waiting_clock_hours, input_tokens, output_tokens, cache_read, cache_write, cost_usd, vcpu_hours, check_seconds, proof_lines_added, proof_lines_removed, identical, moved, changed, added, removed, contracts_changed, contracts_needing_work, edits_address, edits_layout, edits_content`; `session-totals.tsv`, each tag of a session with its window, the model it asked for and the models that answered; `gaps.tsv`, each figure not read in full and why, and each session file that ran inside the change's window, in a folder of one of its transcripts or below it, that no tag of the change claims (column `sessions`), with the change that does tag it, if any; a session file there whose span cannot be read or is uncertain (an empty file, one that cannot be opened, one with no entry with a readable timestamp, one with a line that cannot be read or dated other than omp's untimed `title` entries) may have run inside the window, so it is named the same way with the reason, never left out, and so is a folder there that cannot be listed; a file's span is its earliest and latest timestamp over every line, read whole however long, since entries are not in time order (a background call's result is written after later entries); `inputs.tsv`, the unit, the commits and the sample and deletion files it read, and when; `check-results.tsv`, each recorded check's seconds and what it found, read from its own output: `passed` only when it exited 0, its last `oft check:` line says no step failed and it proved or refuted a statement (its own line for a passing statement, in either layout, with a bound if it has one), else `failed` or `not read`, with the statements proved, those refuted when there are any (a refutation shows its statement false, so it is counted apart), the steps passed and failed and the exit status; with no check recorded, a sum removes the file an earlier sum wrote; with `prove.json` (`oft prove --json`, saved when the change was made and before any contract was edited), `contracts.tsv`, each contract's predicted state against whether its file was edited; and, when it is missing, `journal.md` from [`templates/journal.md.tmpl`](templates/journal.md.tmpl). The tokens and `cost_usd` are each assistant turn's `message.usage` (omp's price of the call) and those of omp's own calls for the session (`model_usage`); `agent_hours` is each assistant turn's time from the transcript entry just before it over the turns of 10 minutes or less, `waiting_hours` the same over the turns longer than that, where the agent waited, so the two together are all turn time, and `tool_hours` the time the session's tool calls took, from each turn that asked for calls to the last result of that turn's calls, one interval per turn, which is where a build or a build-cluster run shows up and is none of it inside a turn; no second is in two of the three, and none of them is the span; `waiting_clock_hours`, in `ledger.tsv` alone, is not a sum but the time with at least one of the row's sessions waiting on a tool, so a wait two of them share counts once, and a turn with no timestamp, after an entry with none or timed before it not measured; `vcpu_hours` is the samples (`--vm-samples`: `notes/compute-ledger.tsv`, `notes/idle-stop.tsv`) of each session's host and VMs inside the session's span, each interval between two samples under 45 minutes apart times the vCPUs its machine type names (`<series>-<class>-<vcpus>` or a custom type; any other form names none); two samples of different lives of a VM (`idle-stop.tsv`'s `created` and `last_start`; a sample with no life takes that of the latest start before it, unless a recorded deletion ended that life first) make no interval, and a life counts from its last start; a deletion the compute inventory records (`--vm-deletions`: `gone=`; one that a later sample of a running life contradicts is another VM's) ends the life it falls in, and less than 45 minutes after the life's last sample the time up to it counts; each part of a span in which a machine may have run with no measurement (a sampling gap of 45 minutes or more, the time after a life's last sample up to its deletion if one is recorded, the stretch between two deletions with no sample between them, the time after a deletion before the next sample of a life of no known start, a machine type with no vCPU count, a machine with no sample) is named in `gaps.tsv`, and so is a span in which no record shows a machine running; a `vcpu_hours` with no measured interval is `not measured`, never 0.00; `check_seconds` is each time log's elapsed time; with `--unit`, the proof lines are `git diff --numstat` over the unit's proofs folder, the function classes and `contracts_changed` are `oft prove`'s, and each rewritten line pair of `git diff -U0` there is `edits_address` (equal with its hex literals masked), `edits_layout` (equal with every number masked) or `edits_content`. A figure no record holds is `not measured`, one read in part `<sum> + not measured`, never zero (0 is written only for a step `no-work.tsv` records); `-` does not apply to its row (the git figures are on the total row). A transcript cut by a crash (a tail of zero bytes or half a line) counts what it holds, and `gaps.tsv` names it; a tagged transcript or check log that cannot be read, a malformed line in a transcript, a tag that breaks `tag`'s rules, or a `prove.json` of another unit or base exits 1 and writes nothing. No check runs it: `change_ledger.py` is not the checker (`keys.NOT_THE_CHECKER`). `tag` and `sum` take a fuzz target instead of a `CHANGE` (`--target PROJECT/HARNESS`), whose records are `changes/targets/PROJECT/HARNESS/`: the same files with the same columns, so that what a target cost, and from it new linked kB per agent-hour, is read from the sessions that settled it rather than inferred from commit trailers. The target must be one this repository has (`projects/PROJECT/HARNESS/harness.yaml`), else the command is refused and writes nothing, and `targets` is therefore no change's name; the row's two name segments in [`paths.py`](paths.py) are `*`, not placeholders, so a ledger stays readable after its fuzz target leaves the tree. The change ledgers and the target ledgers are separate axes over the same sessions, each with the one-tag rule inside it, so the session that settled a target as part of a change is tagged once in each and neither sum counts it twice; a target's `gaps.tsv` names an unclaimed session file in its own words (`this fuzz target's window`, `tagged to no fuzz target`), with the other targets that tag it. `check` and `no-work` take a `CHANGE`, so a target's ledger holds its sessions alone and its `check_seconds` is `not measured`, with that reason in `gaps.tsv`. A `tag --target` writes one local file and reads no repository, so it runs with no credential, but it is not a pure writer: it opens and parses `--transcript`, holds that file's own session entry to `--session`, and refuses a window that holds no entry of it, so the transcript must be on the disk of the machine that runs the command and a path string alone is not enough. It says what it did on one line and in its exit status: 0 and `tagged now`; 3 and `already tagged` when this target already counts this session in a window that shares a moment with this one, which writes nothing and is no error, so a settle step may run again, from another machine (another host, another VM list, the transcript at another path) or after the session grew — 3 and not 2, because argparse exits 2 on a usage error and prints nothing, which a caller reading the status alone must not confuse with a target already recorded; 1 and `FAIL oft change-ledger: refused: <reason>`, which writes nothing (a transcript it cannot read, or one whose own session entry is another, is such a refusal). A tag whose window shares no moment with the session's other tags of that target is a second stretch of its work, and is recorded. A `sum --target` with no tagged session is refused rather than written, since an empty ledger read as 0 hours would make a settled target look free (a `sum CHANGE` with none is written as before, `not measured` with its reason in `gaps.tsv`); with `--base` and no `--unit` it takes the target as the unit, and reads this checkout's git history for that unit's figures |
| `./oft rename-namespace --to NAME --opam-stem STEM [--check] [--jobs N]` | renames the Rocq namespace and the opam stem (release.yaml's `namespace` and `opam_stem`, the defaults when it names neither) in every tracked file of the checkout but the tools, `CHANGELOG.md`, `docs/versioning.md`, `docs/statements.md`, `tests/negative/old_namespace/`, each fuzz target's `proofs/provenance/evidence/` and its source copy `source/` (the bytes of the harness its build compiled), `dev/stream/`, `dev/licence/` and the shared generated files, the three stored proof encodings among them (below); sets both in `release.yaml` and runs `./oft generate --skip-shared`. It writes nothing unless every file passed: it refuses a tree whose `release.yaml` already names NAME, a tracked path that holds the old name, a file that already holds NAME or `rocq-STEM` (the rename must be one-to-one), and any file it cannot rename, each with its path and line. Then no file but those it leaves alone may hold the old name or `rocq-<old stem>`. It lists each blob it leaves unparsed and the count per fuzz target. `--check` runs the refusals and the before-gate and writes nothing. `--verify A B` instead compares commit B with the rename of commit A, by each one's `release.yaml` names, and exits 0 only with no problem |

`oft plan --store gs://<bucket>/verdicts/oft-check` reads a store of pass
records, such as the bucket `theorem-ossv-runs`, under `verdicts/oft-check/`.
The store holds one record for each pass of a part,
at `verdicts/oft-check/units/<project>/<harness>/<part>/<key>.json`. Each record
names the part, its key and the key's components, the checker and the image. It
also names the commit, the check that ran, and the SHA-256 of the check's log
([`plan.py`](plan.py) `RECORD_FIELDS`). The plan reads one record for each part,
at the part's own key. A part with a valid record there is not checked, and the
`why` of its row names the record. The plan reads no object outside
`verdicts/oft-check/units/`. A unit whose name is not of the form of the
store's names (`schema.SCALARS["fuzz-target"]`, as a project folder with an
upper-case letter gives) has no record. The plan asks the store for none of its
parts. A base still credits such a part when it did not change, and with no
`--base` the `why` of its row says that the store cannot name its records.

The plan reads the store through the Cloud Storage JSON API, with the access
token in `OFT_STORE_TOKEN`. The reader uses the Python standard library alone,
so it adds no dependency. The plan fails with a message when it cannot read the
store. The causes are: no token, a missing bucket, a refused read (401 or 403),
and a record that is not valid. No answer after three tries 10 seconds apart is
a cause too, and an answer of 429 or of a 5xx counts as no answer. The plan never
reads such a store as empty.

`oft plan --corpus-checks FILE` reads the corpus check table,
`dev/stream/data/corpus-checks.tsv` (one row per unit per corpus run), as the
base holds it. `pr.yml`'s `corpus_rows` job recomputes each row a pull request
adds before it merges, so only the rows after those the table held when that
job came count, and a table that does not
begin with exactly those rows counts none ([`plan.py`](plan.py)
`corpus_passes`, which names those rows by their count and the sha256 of their
cells, `plan.CORPUS_BEFORE_JOB`). pr.yml's plan step passes the table for a
merge queue group at another tree than the one the base's migration pin defers,
while the group's `tools/` and `theories/` are the base's and `main`'s, so that a
group queued behind an entry that changes either defers nothing. A `build` part
that would be checked is not checked when such a `pass` row names its harness at
the part's own key; the `why` of its row names
the rows' runs. A key holds the checker that keys it (`keys.checker`), so a pass
at the key is a pass under that checker. A row counts only when its `job` is a
build-cluster run (`pack.RUN_ID`): `cluster/<run>`, or a run recorded before the
rename under the build cluster's old word, and no other prefix, and its
`run_commit` is the full id of a commit of the repository `--root` is in
(`plan.held_commits` fetches it from `origin` by that id when the clone lacks it,
one commit deep in a shallow clone). Those fetches take at most
`plan.FETCH_SECONDS` (120 s) in all, more than 44 times the 2.7 s that fetching
the two `run_commit`s of `main`'s table by id took from GitHub in a clone of
the plan job's shape, and they run inside the 600 s bound of the `oft plan`
call in pr.yml's plan step. The table's writer refuses any other row, but
the planner reads a file that a change can edit, so it checks the job and the
commit itself. Every other part is checked as it would be: a part with no such
row, a row at another key, a row that is not `pass`, a row from before the job, a
row whose job is not a build-cluster run (`-`, an empty cell, `cluster/latest`,
another service's `gha/<run>`), a row
whose `run_commit` is no commit there (an id no object has, a tree, a file, a tag,
a short id or a ref name), and a `counterexamples` or `findings` part; the plan
names those jobs and commits. A table that cannot be read defers nothing; the plan
says so and goes on.

The timing tables in a release contain readings only for the fuzz targets that
the cut keeps. Their longest reading and number of units over the hosted cap can
differ from the source tree's tables. The cap and packing rule remain the same.

## Check outcomes and compilation

`oft check` returns 0 for a pass and 1 for a failed check. It returns 7 for VOID:
no verdict, because a unit's supplied facts cannot be read or used, or a run that
requested statements, proofs or lemmas covered no compiling work and its guard
refused no proof directory. A proof directory the guard refuses (a `dune` file
other than `oft generate`'s, a symbolic link, a `.v` below its top) is a failed
proof, so such a run returns 1 with `COMPILED 0`. A list of top lemmas that
does not read is a failed part in the same way. A facts refusal stops before
the next unit.
`--facts-to` only writes facts, and counterexamples-only and findings-only runs
compile nothing by design; they are not VOID merely for that reason.

Every VOID refusal prints one line on stdout, with `VOID: ` at its start:

    VOID: <reason>; NOT A VERDICT (exit 7): any FAIL, ERROR or step count above describes the harness this run was given, not its proofs.

The stream's kit job script prints a line of the same shape and exits 7 for
a round it voids itself, so a lane greps `^VOID: ` and reads exit 7 whichever of
the two spoke.

The final two lines of a run that reaches its steps' end, when it asked for
statements, proofs or lemmas, are:

    COMPILED C file(s) with dune -j J
    oft check: N step(s) passed, M failed; work files in W

The `oft check: ` line is unchanged byte for byte, and it is still LAST.
The check-of-record tool's build-service rule takes the last non-blank line of
`job.log` and requires it to be that line, so a line
printed after it would leave every passing check of record `unresolved`. The
counts therefore go on the line BEFORE it, which starts with neither
`oft check: ` nor `FAIL `. A counterexamples or findings run compiles nothing
by design: it prints no COMPILED line and is never voided for that.

`C` counts each target given to dune, including cache hits: the statement
side's (`.vo` files and directory aliases), the proof library's `.vo` files and
each proof directory's `.vo` files. It also counts each `rocq compile` that
`oft check` starts itself: the file that names each listed statement, each
proof's wrapper and each wrapper of the top lemmas. dune compiles every proof
file; `oft check` compiles none of
them and runs no `rocq dep`. It includes failed compiles and the counts
reported by per-proof checker processes (each its wrapper), not compiles
inferred from dune's log. Each dune
build uses the same job count, `_jobs()` floored at 1, so `-j` is always
positive; `J` is `-` when no dune build ran. A zero-compilation refusal follows
the summary; an unreadable facts file stops the run immediately.

## `./oft check` reads the whole tree

`./oft check <project>/<harness>` loads the facts of the whole checkout and checks
their rules before it looks at the fuzz target it was given, as `generate`, `lint`,
`plan`, `approvals` and `release-tree` do (`ledger` and `change-ledger` read the
history instead, and load no tree).  So a partial tree -- one project copied into an
empty directory, a bundle cut down to the unit under test -- fails that reading, and
never reaches Rocq.  What it prints is a wall of two kinds of line, one per fuzz
target the tree no longer holds:

    error: release.yaml: image_libraries lists ...
    error: approvals.yaml: ... is not an included fuzz target

and no Rocq error at all, because nothing was compiled.  Read a run that ends that way
as a tree that is short of files, not as a proof that failed, and send the whole tree
to the check: a `git archive` of the commit, or a clone of it.

A unit genuinely does have a check of its own files alone, and it is `--facts-to` and
`--facts-from` ([`check.py`](check.py)): one run over the whole tree writes each unit's
facts to a directory, and each later run reads its unit's facts from there and checks
it in a view that holds only that unit's files, loading no tree.  A cut-down tree
without `--facts-from` is not that; it is the error above.

## Where a fuzz target's files live

Each fuzz target's statements, proofs, counterexamples and findings live in its own folder,
`projects/<project>/<harness>/` ([`layout.py`](layout.py) spells every path). A whole program's files
(`whole_program: true` in its `harness.yaml`, [docs/facts.md](../../docs/facts.md#a-whole-program)) live in the
same places. The table also gives the three kinds of file that only a whole program has: its shape files, its list
of top lemmas and its dependency file.

| path | contents |
|---|---|
| `projects/<project>/<harness>/` | the facts and the rendered statements (`harness.yaml`, `Statements.v`, `Images.v`, `images/`, `source/`, each build's symbol fact, `symbols/<build>.tsv`, with `Symbols.v` rendered from them, and the line fact of each build without UBSan of a harness with a `live: code` check, `lines/<build>.tsv`) |
| `projects/<project>/<harness>/shape/*.v` | a whole program's shape files: the Rocq definitions of the shape of its `until-stopped` statements, facts that a person writes ([docs/facts.md](../../docs/facts.md#an-until-stopped-statement)) |
| `projects/<project>/<harness>/proofs/<statement>/` | one statement's proof: `Proof.v` (or `Refutation.v`), `proof.yaml`, `dune` |
| `projects/<project>/<harness>/proofs/lib/` | the unit's proof library |
| `projects/<project>/<harness>/proofs/lib/top-lemmas.txt` | a whole program's list of the top lemmas of its proof library, one `<module>.<lemma>` a line, which `oft check --parts lemmas` compiles and audits ([`lemmas.py`](lemmas.py)) |
| `projects/<project>/<harness>/proofs/lib/dependencies.yaml` | the dependencies that a whole program's proofs read: today only `dev/gateway-model`, the model gateway's formal model, whose theory is `GatewayModel` ([`dependencies.py`](dependencies.py)) |
| `projects/<project>/<harness>/proofs/provenance/` | the build record of its binaries |
| `projects/<project>/<harness>/counterexamples/<statement>/` | one statement's counterexample |
| `projects/<project>/<harness>/findings/` | its findings (`<slug>/`) and their `series` |
| `projects/<project>/unpatched.yaml`, `projects/<project>/patches/` | a project's unpatched pins and its patches |
| `common/` | the shared proof library `OSSVerify.Common` (package `rocq-oss-verify-common`), which no statement depends on; its `dune` is generated, as is the package's stanza in `dune-project`, both only while `common/` holds a `.v` file |
| `projects/<project>/<harness>/proofs/uses-common` | an empty file: this fuzz target's proofs use `common/`, so its proof and library `dune` files list `OSSVerify.Common`, and its build key and view hold `common/`; `oft check` refuses it unless a `.v` file of the proofs folder requires a module of `OSSVerify.Common` as `From OSSVerify.Common Require ...` or `Require OSSVerify.Common.<module>` does (no other form counts: `From OSSVerify Require Common.X.` can name the fuzz target's own `lib/Common/X.v`), and refuses such a file without it; `oft check` runs the scan of the `proofs` rule ([`proofrule.py`](proofrule.py)'s `scan_proof`) on each `.v` file of `common/` for such a fuzz target; it does not refuse there what `scan_every_rocq` of [`lint.py`](lint.py) refuses, which `oft lint` alone does |
| `dev/gateway-model/theories/dune` | the dune file of the model, which `oft check` writes before it builds a unit whose `dependencies.yaml` names the model, as it writes `proofs/lib/dune`, but never keeps: `proofs/lib/dune` is tracked, and this file is not (`.gitignore` names it). `oft generate` writes no file under `dev/gateway-model/` |

A generated `dune` file in each `proofs/` and `counterexamples/` folder shuts it out of the statement theory of the
folder above.  The tools also read the old layout, in which these lived under `proofs/<project>/<harness>/`,
`counterexamples/<project>/<harness>/`, `findings/<project>/<harness>/`, `findings/<project>/unpatched.yaml` and
`patches/<project>/`; a fuzz target with files in both layouts is an error.  `./oft port-layout` and
`./oft port-branch` move a tree or a branch from one to the
other.  Lint exceptions match a path in either layout.

## The facts, and what is rendered from them

The facts are `release.yaml`, `projects/<project>/project.yaml`, public patch
text in `projects/<project>/patches/` (`patches/<project>/` in the old layout;
each `patches` entry names its file there), `projects/<project>/<harness>/harness.yaml`
(with the harness's `source/` copy, `Distribution.v`, the symbol facts `oft
symbols` writes beside it, the line facts `oft lines` writes, and a whole
program's shape files, `shape/*.v`), and the proof and counterexample
directories. Their YAML schemas are in [`schemas/`](schemas/), in a small
closed vocabulary that [`schema.py`](schema.py) reads: any key a schema does
not list is an error.  [`rules.py`](rules.py) adds the rules that relate one fact to
another; among them, a statement's name follows from its fields, and the
header of `Distribution.v` must agree with the definitions in its body.
`rules.symbol_facts`, which `oft generate` runs and `oft check` does not
(`symbols.py` is not the checker), refuses a symbol fact that does not load,
two names of one that give one identifier of `Symbols.v`, a fuzz target's
fact that names object files, a whole program's that names none (revision 1
or 2: a whole program's fact is revision 4, `oft symbols --map`), and, in a
whole program's, a function of a name other functions share that names no
object file or the object file of another of them (a function of a unique
name may name none); lint's `schema` rule (`check_binary_facts`) refuses each
too.

From the facts, `generate` renders `Statements.v` (none for a whole program
with no statement), `Characterise.v`,
`Images.v`, `Symbols.v`, `images/dune`, the per-harness `dune` file,
`dune-project`, every README, `index/`, and the header of each
`Distribution.v`; it fails a `Distribution.v` whose body is not in one of the
two forms [`claims.py`](claims.py) reads, with the values and weights
`harness.yaml` gives, each weight above 0; the second form, for a model whose
file system is a record, is only for a payload of plain bytes with no envp
component.  `Symbols.v` (`<namespace>.<p>.<h>.Symbols`), for a
unit with a symbol fact, has a module for each build with one (`Plain`,
`Ubsan`, `Asan`, `AsanUbsan`) that defines `s_<name> : Z`, the address of each
function and data object, and, in its module `Size`, `s_<name> : Z`, its size,
with each character of the name outside `[A-Za-z0-9_]` written `_`, and the
same in its module `Sec` for each allocated section, less the leading `.` of
its name (`names.symbol_idents`); a name that two or more functions or
objects, or two or more sections, of the build share has no identifier there,
and the module says so.  In a whole program, whose symbol fact names each
function's object file (revision 4: `oft symbols --map`), a function whose
name other functions share has one of its own, its name and its object file,
`s_<name>__<object>`, each with each character outside `[A-Za-z0-9_]` written
`_` (`s_mem_free__libcrypto_a_libcrypto_lib_bss_mem_o_` is `mem_free` of the
member `libcrypto.a(libcrypto-lib-bss_mem.o)`), and a name one function alone
has keeps `s_<name>`, so a rebuild that moves a function keeps its identifier; data
objects and sections keep the rule above.  A contract names a function or an
object as `Symbols.<Build>.s_<name>`, its size as `Symbols.<Build>.Size.s_<name>`, and
data no symbol names, such as a GOT slot, as a section and an offset,
`Symbols.<Build>.Sec.s_got + 0x10`, never by its address (lint's
`contract-literals` rule).  All of
the prose is in [`templates/`](templates/) and
[`phrasebook.yaml`](phrasebook.yaml); [`shapes.py`](shapes.py) is the one
place that maps a statement's fields to the definition of
`theories/Shapes.v` (or, for a classifier statement,
`theories/ClassifierShapes.v`, and for an `until-stopped` statement,
`until_stopped` of the unit's own `shape/Shape.v`) it uses, and refuses a
combination it does not list.
Rendering is deterministic, and `render_all` is importable, so a tree and its
preview are rendered by the same code.

Proved, refuted and counterexample statuses are never written in the facts:
they follow from each fuzz target's proofs and counterexamples.

`approvals.yaml`, in a checkout that has one, lists approved proofs, by fuzz target and
statement, with one entry per source of a fuzz target's proofs
([`schemas/approvals.yaml`](schemas/approvals.yaml)). It does not decide which proofs a release
carries: `./oft release-tree` keeps each proof that nothing holds back, whether or not an entry
lists it, and reads no entry for that. The file is still a fact file: the rules check it while it
exists, so an entry in error stops the cut as any error in the facts does, and `./oft release-tree`
removes it, so a release never holds it. An entry that the merge of a project's enrollment
pull request on the OSS Verify port writes (`origin: enrollment`, with an `enrollment` block
that names the merge) lists the statements that the enrollment's facts pull requests wrote.
No such entry lists a fuzz target whose build record names a package: that
error stops every `./oft` command that checks the facts, `./oft approvals` among them, which
keeps each `enrollment` entry as written, so such an entry must be removed from
`approvals.yaml` by hand.

So what the command table above and the `schema` rule below say of an `approvals.yaml` entry
holds for an entry of origin `this-repository` or `submission`. In an `enrollment` entry, a
held or private project, a held or refuted statement, and a fuzz target or statement that no
longer exists are no error. An
`enrollment` block goes with that origin and no other, as `record`
goes with `submission`. `./oft approvals` keeps every `enrollment` entry as written, and a bare
line names only the proofs that its fuzz target's `enrollment` entries do not list; it writes
nothing when `approvals.yaml` cannot be read, or an `enrollment` entry in it does not match its
schema.

A finding, a library bug found while proving, is kept on the proof branch as
`projects/<project>/<harness>/findings/<slug>/` (old layout: `findings/<project>/<harness>/<slug>/`):
`finding.yaml` (the statements it shows false, its state, its summary, its patch and its recorded runs),
`input.bin`, `control.bin` and its patch.  `projects/<project>/unpatched.yaml` (old layout:
`findings/<project>/unpatched.yaml`) pins the binaries built without the patches, which the findings run on, and
the fuzz target's findings `series` lists the patches in build order.  A
finding's `input.bin` and `control.bin` are whole driver inputs, header and
payload, so they may be as large as 1 MiB (a harness may read a payload of 64
KiB or more); every other file of the findings is at most 64 KiB.  A public
finding's patch ships as an entry in its project's `patches` list, and a build
patch with no finding can be listed there with its upstream state;
[`docs/facts.md`](../../docs/facts.md) ("Public patches") says what each entry,
and the copied port record of a port build that can ship, must agree with.
A finding is never deleted.  It stops holding its project only through a checked
state change to `pruned`, `not-a-defect` or `public`.  No rendered file reads
the findings, and they never ship: `./oft release-tree` removes them.  A project
with a finding that is `patched` or `reported` ships only as `status: held`,
`reason: held`.  An enrolled project (`enrolled: true` in its `project.yaml`)
whose holding findings are all `open` ships without the statements they name, and without any their recorded input shows false (with each held agreement's bound, decidability and classifier statements, and each twin of a held statement). Holding a counting twin also holds its first statement and that first's other twins. A release of the whole repository adds nothing new of such a project until those findings are settled. The whole project is held instead if that would leave a harness with no statement, or a harness that publishes a build with only withheld statements, if the project has a proof library (`lib/` in a fuzz target's proofs folder, which ships unchecked), or if it publishes a binary that its `unpatched.yaml` does not pin as the one its findings run on, since that build may carry the fix;
once one is `patched` or `reported`, its binaries carry the fix, and the whole
project is held.  A state never returns to `open` from `patched`, `reported` or
`public`, whose patch the pinned build carries; it may from `pruned` or
`not-a-defect`.

A proof branch takes pushes and merges, so a finding could be added and then
deleted or rewritten between the two trees a pull request compares.
`./oft ledger` judges the history instead.  A record (a directory with
`finding.yaml`) is anchored at its first version that is evidence, decided by
its own files alone: its `input.bin` and `control.bin` are regular files of at
most 1 MiB that begin with a complete driver header, each of its `statements`
is an agreement or halts statement by its name, and its input and control each
hold a run of every build those statements name, of the shape `oft check
--record` prints.  Any recorded runs of that shape anchor a record, whether or
not they show its statements false, so a record's runs must come only from
`oft check --record`, which prints them only when each run has that shape (no
timeout, no signal a finding does not record), the input shows each statement
false and the control shows none.  No schema, `harness.yaml` or
`unpatched.yaml` decides it, so neither another file nor a later change to
the tools turns evidence back into a draft.  Before its anchor a record is a
draft, which CI never re-ran, and may change in any way or be renamed or
deleted.  Anchors are found by ancestry, and two that differ in `input.bin`,
`control.bin`, `statements` or recorded runs are refused.  From its
anchor on, every file of the record that a commit of `BASE..TIP` or a parent
of one had is in `TIP`; its `input.bin` and `control.bin` are the anchor's, its
`statements` include the anchor's, and the unpatched pin of each build its
statements name keeps its first value after the anchor (a pin for another
build may be added).  Its recorded runs are the anchor's too: a push to a
proof branch runs no check, so a pin in the anchor commit may already name a
fixed binary, and the same binaries in the same runner give the same runs.
Only a new runner image can change an honest record's runs.  A record anchored
outside `BASE..TIP` is held to where `TIP`'s history meets `BASE`.  For each
merge base of the two (`git merge-base --all`; more than one only after a
criss-cross merge), its entry commit is the oldest commit of `BASE`'s
first-parent line that has it, which passed CI as long as `BASE` takes changes
only through checked pull requests (a branch rule on `BASE` enforces that, not
these tools).  The merge base alone may be a proof-branch commit that no check
judged, put right before main merged it.  So the reference is the merge base
when its entry commit has the same runner and recorded runs (its text may
differ), and otherwise the newest commit of that line that `TIP` has, since
the entry commit then holds main's changes too.  In a pull request both are
`BASE`; on a push to a proof branch, a
branch that lags main is held to what it has.  The record keeps the runs each
reference has, except one whose `images.runner` in `release.yaml` (the image CI
re-runs findings in) differs from `TIP`'s, as in lint's base comparison.  A
record anchored only in `BASE..TIP` keeps its anchor's runs whatever the
runner, since that commit's `release.yaml` was not checked either.  If a new
runner changes such a
record's runs, CI's re-run fails, so its branch cannot merge and its project
stays held.
Each parent of a merge counts.  The rule is net: only `TIP` is judged, so a
file beside a record that `paths.py` does not list (an old `run.sh`) may go,
and restoring what was deleted clears the finding.  No replace ref or graft is
read.  CI runs it in a pull request's lint job and on every push to a
`proofs/` branch, where a forced push fails: a proof branch is never
rewritten.

## The rules (`./oft lint`)

| rule | what | where it runs |
|---|---|---|
| `paths` | every path matches exactly one entry of [`paths.py`](paths.py), which says who owns it, or, when it matches none, an entry of `LINT_ONLY_HAND` or `LINT_ONLY_INTERNAL` in [`lint.py`](lint.py); CI compares the proposed findings ledger with its trusted base, file by file, so a finding and its unpatched pins are never deleted, moved or renamed, a base finding's `input.bin` and `control.bin` and the unpatched pin of each build its statements name never change, nor do its recorded runs of those builds unless the proposed `release.yaml` pins another runner image, its `statements` only grow, and its state never returns to `open` from `patched`, `reported` or `public` (its state may otherwise change, from `pruned` or `not-a-defect` back to `open` too, as may its summary, `upstream` and patch text, and a pin for another build may be added), and `./oft ledger` holds every commit of the change's history to the same rule from each record's anchor, its first version whose `input.bin` and `control.bin` are regular files that begin with a complete driver header and whose `finding.yaml` names agreement or halts statements only and records a run of every build they name, of the shape `oft check --record` prints (a draft before it may change, be renamed or be deleted, two anchors of one record that differ are refused, and only a record anchored in the base's history may record its runs again under another runner image); every finding file is a bounded regular file before the loader reads it, so links and special files are refused before their target can be opened; exported facts change only in a release pull request; a contributor's pull request touches only `proofs/`, `counterexamples/`, `docs/` and generated files, and the paths only this repository has (`INTERNAL` of `paths.py`) are a maintainer's; in the internal repository (a tree that has `tools/publish/`), no pull request adds or changes a shared generated file, a release included (`SHARED`: each release renders them, and that repository's `main` holds none, so run `./oft generate --skip-shared`); in the public repository, only a release pull request adds or changes one, and only as `./oft generate` renders it from its own tree; a pull request of either repository may delete one; no `.vo`, `.hex`, `.pyc`, ELF file (but the small ones the tests of `oft symbols` read, in [`tests/fixtures/elf/`](tests/fixtures/elf/README.md)), LFS pointer, symbolic link or other file that is not regular (none is followed, opened or read for the text rules); a classifier program under a proof's `classifier/` is the one ELF file there, the program its `proof.yaml` pins (`classifier.elf`, with its `classifier.sha256`); no `.gitattributes`, in any case of the name, but the one at the top of the tree named so, and no LFS filter or `working-tree-encoding` in that one (a checkout by another file's rules, or in another encoding, would hide a file's text from the text rules; a case-insensitive checkout on macOS or Windows reads `.GitAttributes` as `.gitattributes`); no name with a `"`, a `\` or a control character (git lists such a name quoted, and CI could not judge it); a symbol fact is named for a build its `harness.yaml` publishes, and a line fact (`lines/<build>.tsv`) for one without UBSan, `plain` or `asan`; a shape file (`shape/*.v` of a statement folder, class `facts`) is a whole program's whose `proofs/lib/dependencies.yaml` names the model `dev/gateway-model`, with or without an `until-stopped` statement, and the finding of any other names its path; size caps (a file over its cap is not read for the text rules) | CI |
| `schema` | closed schemas; no repeated YAML key, no YAML alias and no YAML collection nested more than 64 deep; the rules between facts (counts, names, the images, withheld builds and statements, and a harness that publishes a build carries a statement `Statements.v` defines, unless it withdrew every one or is a whole program); a finding's recorded input shows each of its statements false (none, once it is pruned) and its control none, a harness's series is exactly the patches of its patched, reported and public findings; the `patches` entries and copied port records agree with the findings as [`docs/facts.md`](../../docs/facts.md) ("Public patches") says; `enrolled` is `true` and never `false`, and the maintainers' `project.yaml` in each build record of a port-built project's own `build.oss_verify` decides it: those copies agree, and the field is there when they name a `primary_contact` that is a person and not there when they do not. A project whose records keep no such copy, and a recipe-built one, say nothing about the maintainers, and their field stands (`check_enrolled`: the field weakens a hold, and the enrollment is the one writer); a not-a-defect finding's statements are recorded as false; only a project held back whole (a finding holds it back whole, or its `project.yaml` says `release: private`), or a project with a held fuzz target (`private_harnesses`), builds from the port's internal copy, and only a project a finding holds back attaches to `findings-<project>`; an asset on an enrollment commit's drafts is on the project's own, `enroll-<project>-<12 hex>` for the binaries and the same with `-src` for the rest, of one commit; `release.yaml`'s counts describe the tree the file is in, and `oft release-tree` writes the release's own into the cut; each `approvals.yaml` entry names an included fuzz target, at most once per source (origin and record), of a project no finding holds back and not private, statements it has, each in one entry of its fuzz target only, none of them refuted or held back by an open finding of an enrolled project, and, for a fuzz target whose build record says its proofs came from a package, only statements `proofs.written_here` names in a `this-repository` entry and none of them in a `submission` entry (and only such a record has `written_here`), and a record exactly when it is a submission; a symbol fact (`symbols/<build>.tsv`) reads whole, its `sha256=` is the one `harness.yaml` pins for its build, which must be one it publishes (`paths`), and it gives `Symbols.v` (`rules.symbol_fact`, above); a line fact (`lines/<build>.tsv`) reads as [`binary_code.py`](binary_code.py) reads it, naming the line it refuses, and its `sha256=` is its build's pin; a check's or reject's `where` range starts at line 1 or later, and not after its last line; a trap check recorded `live: code` has, in its `where` file and range, the plain form that [`docs/facts.md`](../../docs/facts.md), "A check", lists, as a reader that fails closed reads it, and a trap check recorded `live: true` calls in its range, in a plain file, no macro defined as that section says, since such a macro prints no text (`check_trap_checks`). An `enrollment` entry of `approvals.yaml` names a pull request on the OSS Verify port, or a pull request on the internal repository for a project that may build from the port's internal copy only: a project held back whole (a finding holds it back whole, or its `project.yaml` says `release: private`), or a project with a held fuzz target (`rules._approvals`, by the set of `rules.internal_port_projects`). Each project's `private_harnesses` is a list of harness names (`check_private_harnesses`). Each name is listed one time, has the form `[a-z0-9][a-z0-9_-]*` that every reader of the held entries takes, and has 8 characters or more. No name is a harness of another project (a folder with a `harness.yaml`, or an entry of that project's `project.yaml`), because the scanners match a held fuzz target by its bare name. No name of another harness and no name of a project, of any project and the project's own included, holds a name by the bare form of that match rule (`disclosure.held_match`), which matches where no letter, digit or `_` is next to the name: lint refuses a held `held_target` beside a harness `held_target-v2`, and takes it beside `held_target_v2`. No name has the Rocq module of a kept harness of its own project when case is ignored (`names.ident` writes `-`, `.` and `+` as `_`): lint refuses a held `url_fuzzer` beside a kept `URL_FUZZER`, `url-fuzzer`, `url.fuzzer` or `url+fuzzer`, because the cut looks for the module of a held fuzz target in every kept file and ignores case. More widely, lint refuses every held name that the cut or either `ossv-binscan --held` finds in the name, the entry, the path or the rendered Rocq module of a kept fuzz target of any project, or in a project's name, in the case each of them reads: the cut's own needles (`disclosure.held_name_stops`) and the scanners' held needles in lower case (`disclosure.held_scan_match`). So lint refuses a held `url_fuzzer` of zlib beside json's `url-fuzzer`, whose module is `json.url_fuzzer`, and a held `parse_cbor_x` beside json's `PARSE_CBOR_X`, because each would stop every publication. A name may come before the files of its fuzz target exist. Each of these findings tells a person to hold such a fuzz target with its whole project instead (`release: private`). A field does not hold every fuzz target of its project that builds (that has a published build) when the project has one and is not `release: private`: the cut would then keep no binary of the project and stop (`'assets' with every binary withheld`). That finding tells a person to hold the whole project with `release: private`. The cut holds a `release: private` project back whole, so its field may hold every fuzz target. In a tree that has `tools/publish/` (the internal tree), no `build.oss_verify.repository` and no build record's `port.repository` is `none`, the form that only the cut writes (`check_port_none`). A whole program (`whole_program: true`) has the fields that [`docs/facts.md`](../../docs/facts.md) ("A whole program") gives it, and it may hold no statement. An `until-stopped` statement is a whole program's whose `proofs/lib/dependencies.yaml` names the model `dev/gateway-model`. Its `property` is `GatewayModel.<module>.<definition>`, each name of its `assumes` is a `Definition` of the unit's `shape/TrustBase.v`, each name of its `also` is a `Definition` of the unit's `shape/Shape.v`, it names one build and it is read `may-fail` ([`docs/facts.md`](../../docs/facts.md), "An `until-stopped` statement") | CI |
| `private-data` | in every NUL-free file read as text, link or not: no host path (one under `/data`, `/home` but `/home/opam`, `/srv`, `/Users`, `/legion`, `/root`, `/mnt/disks` or `/mnt/nvme`; the change ledgers in `changes/` may name one, since each records where its logs and inputs are on the machine that summed it and `oft release-tree` removes `changes/`), private key, access token, or `theorem-labs` repository outside the public ones (among them the OSS Verify port, `theorem-labs/oss-verify`) named as `theorem-labs/<name>` or `theorem-labs.github.io/<name>` (after `/`, `\` or `:`) or as `theorem-labs:<name>` (GitHub's owner:name, as a compare link's `main...theorem-labs:<name>:main` writes it), in any case, also written with `%2F` or a character reference, in a path whose steps (`..`, `.`, `//`) resolve to one (`theorem-labs/rocq/../<name>`), or, in a file GitHub renders as Markdown, split by a backslash escape or an HTML comment; the port's internal copy is allowed only as the value of `build.oss_verify.repository` in `projects/<p>/project.yaml` and of `port.repository` in a build record of `<p>` (`provenance/PROVENANCE.yaml`, in either layout), for a project `<p>` held back whole (a finding holds it back whole, or its `project.yaml` says `release: private`) or with a held fuzz target (`private_harnesses`). A project that says `release: private` and builds from the port's internal copy, as a library whose repository is not public does, may name its own library's repository (its `library.repository`, a `theorem-labs` repository on GitHub) in its own files and in its rows of `analyses/failure-handlers/failure_handlers.tsv`, which `oft release-tree` keeps out of a release, and nowhere else; on any line of its fuzz targets' source copies (`projects/<p>/<h>/source/`, the harness's own bytes, which may name the copy that builds it) it may also name the port's internal copy as `theorem-labs/<name>`, not after `/`, `\` or `:`. Outside upstream copies (a fuzz target's source copied from upstream, the licence texts and the recipe slice of a build record), also no private IPv4 address (including Tailscale's shared range, `100.64/10`), e-mail address or private host name (a name under `localhost`, `internal`, `internal.cloudapp.net`, `local`, `corp`, `lan`, `home.arpa` or `ts.net`, in any case). In a file under `projects/`, upstream copies and Rocq code outside comments too, also no branch name of this repository (`scan_branch_names`): `origin/` and a letter or a digit, but the name `main` with no letter, digit, `_`, `/` or `-` after it and no `.` that a letter, a digit or `_` follows (`origin/main.` at a sentence's end is none, `origin/main.x` is one), and `cold/` (a lane's snapshot branch, or a path in a lane's `cold/` folder) with no letter, digit, `_`, `.` or `-` before it and a letter, a digit, `*` or `{` after it, each in that case (`refs/remotes/origin/*` and a regular expression such as `cold/[\w./-]+` are none). In a third-party proof file whose bytes its row of [`third-party-proofs.yaml`](third-party-proofs.yaml) pins, the rule does not read the lines of the upstream author's notice that the row names by number, and reads every other line. A reviewed entry in [`lint-exceptions.yaml`](lint-exceptions.yaml) can clear one occurrence in an upstream copy or copied port `project.yaml`, or one e-mail address in another copied port project file (such as an author's copyright line; never a URL's user information) | CI |
| `links` | links in the files this repository wrote, in the port's files of a port build record, and in an OSS Verify target's source copy, as a regular expression reads them (in a file whose name GitHub renders as Markdown, in any case, also the forms GitHub renders as a link, and each line read again as GitHub shows its text, without backslash escapes and HTML comments), judged by what a browser opens, as [`urls.py`](urls.py) parses it after the WHATWG URL standard: never a machine on a private network, including through a non-web scheme with a DNS-shaped or IP-literal host, and a `theorem-labs` repository, on any host, only if it is a public one, or the own library of a private project in that project's files and rows, as `private-data` says; a URL whose host IDNA refuses is a finding. Upstream source copies, licence texts and the recipe slice of a build record are not read for links; port files and an OSS Verify target's source copy are held to the private-host and private-repository checks. Markdown HTML reads `href`, `src`, `srcset`, `cite` and `longdesc` | CI |
| `release` | when `release.yaml` holds the record of a build of the checker image from Theorem's fork of Rocq (`images.checker_build`), each value the record copies is the value it copies: `rocq.opam_version` is `rocq.version`; the `labels` name `rocq`'s repository, tag and commit; `rocq.archive.url` and the `url` of each `contexts.rocq-opam-released.derived` entry are the archive GitHub makes of `rocq.commit` (`<repository>/archive/<commit>.tar.gz`), and each entry's `checksum` is `sha256=` and `rocq.archive.sha256`; `contexts.lps.commit` is `semantics.commit`, `contexts.lps.paths` the pathspecs of `toolchain/lps-core.paths`, and `contexts.lps.tree_sha256` the `LPS_TREE_SHA256` of `toolchain/checker.Dockerfile`; and with `--release` only, since a change of the checker's recipe merges before `images.yml` can build the image a record describes, `build_args.ROCQ_OPAM_REPO_SHA` and `contexts.rocq-opam-released.base.commit` are the Dockerfile's `ROCQ_OPAM_REPO_SHA`, `build_args.OPAM_BASE` its `OPAM_BASE`, and `build_args.OPAM_PACKAGES` its default `OPAM_PACKAGES` with `rocq-runtime.9.2.0` and `rocq-core.9.2.0` at `rocq.opam_version` and `coq-core` added at it, as `images.yml` builds the fork (each build argument read from its one line `ARG <name>=<value>`). One finding per value that differs, naming both. With no record, `rocq.version` has no `+` part, which only the fork's opam version has (`9.2+bet-…`): with no record the checker is the official release, and the README names it so | CI |
| `licence` | a proof file's licence lines agree with [`NOTICE`](../../NOTICE) and [docs/adding-a-proof.md](../../docs/adding-a-proof.md), requirement 7: they open the file, in its first 10 lines (a licence tag, a copyright of Anthropic, changed or not, or the words of the copyright line of a project's `NOTICE`, in any case, below them is refused); every `SPDX-License-Identifier` tag there names one licence (a second tag may restate it), `Apache-2.0 OR MIT`, `MIT` or `LicenseRef-Proprietary`, or `LGPL-2.1-or-later` in a third-party proof file, which a row of [`third-party-proofs.yaml`](third-party-proofs.yaml) names by its path and pins by the SHA-256 of its bytes (a row's file whose bytes are not the row's is refused, whatever its lines say, and one whose bytes are the row's, so under the row's licence, is refused while that licence's text, `LICENSES/<owner>-<name>-LICENSE` of the row's upstream repository `<owner>/<name>`, is not in the tree or is not a text lint pins other than Anthropic's three; a row may come before its file, and a table or a row that is not exact is a finding, which names each field of a row that is not of the form [`schemas/third-party-proofs.yaml`](schemas/third-party-proofs.yaml) gives); a licence text lint pins (`PINNED_VERBATIM` in [`lint.py`](lint.py): `LICENSES/anthropic-proofs-LICENSE`, `-LICENSE-MIT` and `-NOTICE`, and `LICENSES/coq-community-huffman-LICENSE`) is refused, at its path, when its bytes are not the pinned ones, whatever else it holds; a file named `anthropic-proofs-NOTICE` whose own folder is named `LICENSES`, at any depth (a build record's copy of the notice), is held to the pin of `LICENSES/anthropic-proofs-NOTICE` the same way; a file with Anthropic's copyright line, `(* Copyright <year> Anthropic PBC *)`, says `Apache-2.0 OR MIT` and names no changed copyright of Anthropic beside it, and a file that says `Apache-2.0 OR MIT` has that line; such a file is in a fuzz target's proofs folder whose build record lists `LICENSES/anthropic-proofs-LICENSE`, `-LICENSE-MIT` and `-NOTICE` under `proofs.texts` (not checked in a contributor's pull request, whose record the maintainer writes); a file that opens with the comment of a program's instruction words or of data computed from one has no other licence lines; a file that says `LicenseRef-Proprietary` is in a project whose `project.yaml` says `release: private` and whose folder holds a `NOTICE` (`projects/<project>/NOTICE`, a `paths` finding in any other project), and has the line `(* Copyright Theorem Labs. All rights reserved: see projects/<project>/NOTICE. *)` of its own project above the tag in its first 10 lines (`lint.PRIVATE_LINES`), a line no other file has; no file names another project's `NOTICE`, and no file holds that line's words in another case (a changed line, refused as a changed copyright of Anthropic is, and not counted among the files with no licence line); in such a project no file says `MIT`, a file with no licence line is refused unless it opens with the comment of its kind (and is not counted among the files with no licence line), and a third-party proof file keeps its row's licence; and a file whose first 10 lines hold no licence line but name a licence in words outside string literals (a licence's name, such as `GPL` or `Apache License`, or the opening words of its notice) carries that licence's `SPDX-License-Identifier` line, as it would otherwise read as a file written here, under MIT or, in such a project, under its `NOTICE` (it is a finding, so no part of the count of files with no licence line above). The rule reads each proof file on its own: it compares no file's text with another file's, so it finds no copy. A change to a licence text lint pins, or its removal, makes `--changed-only` read every file. A `licence-pending` entry in [`lint-exceptions.yaml`](lint-exceptions.yaml) (`unit`, `rule`, `due`, `series`, `reason`) lists a fuzz target whose licence lines a series of its own applies: lint prints and counts that fuzz target's licence findings as pending and does not fail on them. No entry holds the finding of a file held to the pin of `LICENSES/anthropic-proofs-NOTICE` whose bytes are not the pin: it fails, and it still counts as a licence finding of its fuzz target. The series removes its own entry: an entry is a finding when its fuzz target has a Rocq file and no licence finding left (judged when every file is read; an entry may wait for a fuzz target whose proofs have not come yet), and when it is not exact; after its due date (in UTC) it is a finding for a lint with no change to judge and for a change that touches its fuzz target (in either layout) or adds or edits the entry in `lint-exceptions.yaml` (compared with the base; with no base, any change of the file), and a warning for any other change, so a series that deletes its own entry fails on no other; and in a pull request's lint (`--pending-base`) an entry that the base commit does not have is a finding when the pull request changes a file of a fuzz target's proofs folder, so the list only shrinks: a proof pull request adds no entry, and a pull request of the tools adds one and its review judges it. A carriage return before a line feed is part of the line end | CI |
| `contract-literals` | a contract file (`<fn>_c.v` under `lib/Prog/`, `lib/U/Prog/`, `lib/A/Prog/` or `lib/B/Prog/` of a unit's proofs folder, in subfolders too) of a unit with a symbol fact writes no numeral, hexadecimal or decimal, outside comments and strings, whose value (read whole, with its fraction and its exponent: `0x1.32ap16` is `0x132a0`, and `784.96e2` is `78496`, the same number) is an integer that an allocated section (a `section` row of the fact) of one of its builds holds: that is an address, and it names the function, object or section from `Symbols.v`; the finding names the section and the first build, in the order plain, ubsan, asan, asan-ubsan, that holds it. Any other numeral (a count, a size, an offset, the image's base, a division's magic multiplier, a float's bits, a stack bound, a value that is no integer, a numeral inside a name) is no address `Symbols.v` names and passes. Each reference to `Symbols.v` it writes, `Symbols.<Build>.<path>` (under the library's path or not) or, after `Require Import Symbols`, `<Build>.s_<name>`, `<Build>.Size.…` or `<Build>.Sec.…`, read as the whole name Rocq reads (blanks and comments may stand before each `.field`), is one the build's module defines: a name the build's symbol fact lacks (a function the compiler inlined, say), a longer path under a defined name, a name two or more of its rows share (in a whole program, the finding gives the identifier of each function of that name, `s_<name>__<object>`), and a build with no symbol fact are findings, before any compile. A change to a symbol fact makes `--changed-only` read every file | CI |
| `read-from` | a Rocq file of a fuzz target's proofs folder need not say which binary its numerals were read from, but where it does, in a comment of its own — `(* Read from: <file> (<project>/<harness> <build>) sha256 <hex>; unstripped twin sha256 <hex> *)`, or with the pin written inside the parenthesis — that comment must agree with the facts: `<file>` is the `file` of a build this fuzz target's own `harness.yaml` records, and every SHA-256 the comment holds is that build's size-and-SHA-256 pin there. The finding for a digest that is not the pin names the file, the line, the digest the comment holds and the digest `harness.yaml` pins. A comment that names a binary that is no build of this fuzz target is a finding naming its builds, and one that holds no SHA-256 of the binary at all is a finding naming the pin. Four things are left alone, each because the facts cannot judge it or it is not this fuzz target's claim: the unstripped twin, which is the same link without `--strip-all`, read for its symbol names, and which no `harness.yaml` pins ([`symbols.py`](symbols.py)), so its clause is cut out before the digests are read; a withheld build, which shows no digest at all (`withheld`); a build record's copy of someone else's proof text (`provenance/recipe/`, `provenance/port/`), which ships as it is and describes the donor's image; and a relocated file's donor line. A proof ported from another fuzz target keeps the donor's line, which says which image the donor's numerals were read from, and gains a line of its own: rewriting the donor's line would make the file say something false to satisfy a check. That donor line passes only where the same file also carries a `Read from:` naming a build of its **own** fuzz target whose name and SHA-256 are the pin that unit's `harness.yaml` gives in the tree being linted. A name that is no build of any fuzz target the tree records is still a finding, a donor line with no line of this fuzz target's own beside it is still a finding, and a pin that cannot be read — a withheld build, or a record with no `sha256` — is not a pin that matched, so it clears nothing. An exempt donor line does not fail and is not silent either: `oft lint` counts it and prints one line per fuzz target with its count, or each line with `--list-donors`, and names the total in its summary. The comment's text runs to its `*)`, or to the end of the file when it has none | CI |
| `proofs` | no `Axiom`, `Parameter` (but a field of a sealed tie: a `Parameter` of `Module Type X_seal_t`, which `Module X_seal : X_seal_t`, the sentence right after the type's End, ascribes opaquely and defines field by field, the type's name standing nowhere else, in the form [docs/proving.md](../../docs/proving.md) gives), `Admitted`, `admit`, `Admit Obligations`, plugin, file effect (among them `Print Universes`, `Print Sorted Universes` and `Profile` with a file name, each of which writes that file) or `Unset ... Checking` in a fuzz target's proofs folder or in the shared proof library `common/` (the scan is [`proofrule.py`](proofrule.py)'s `scan_proof`, the checker's, and `oft check` runs it on each `.v` file of `common/` for a fuzz target that uses it; what `scan_every_rocq` of [`lint.py`](lint.py) refuses is not in that scan, and `oft lint` alone refuses it in `common/`), no axiom declared another way there (`Declare Instance`, `Declare Module`, and `Variable`, `Hypothesis` or `Context` outside a Section, where a Section that the control flag `Fail` or `Succeed` opens is none, and `#[Fail]` is no such flag; lint counts no Section or Module that has a `#[...]` attribute either, although Rocq opens it; as intended, the `End` of one then closes for lint the Section or Module around it, so lint can refuse a `Variable`, `Hypothesis` or `Context` after that `End`, also one that Rocq reads inside a Section, and each `Parameter` of a sealed tie in the file, wherever the tie stands), no `Include` (including `Type` and `!`), `Module Type` sentence holding `:=` or sentence holding `<+` in which any name's last part is on `LIBRARY_MODULE_TYPES` or ends in `_seal_t` (the whole sentence is read, with comments and strings blanked and qualified names joined across Rocq's blanks around dots, so in such a sentence a listed name that includes nothing is refused too: one in a term or in the type of a functor's parameter, and, as universe annotations are kept, one used as a universe), no `deprecated` or `warn` attribute (its note prints where the theorem is used), no `Attributes` command and no `Reset` (but `Reset Ltac Profile`), and no `Load`, `Cd` or `Extra Dependency` in a generated Rocq file of `projects/` or in a `.v` file of `tests/` or `theories/` (comments and strings are skipped by a real lexer; in a proofs folder, a notation token or a comment that could make Rocq lex them otherwise is refused, and so is a declared token that ends in `.` (but `..`), which would end a sentence for these rules; a reviewed entry in [`lint-exceptions.yaml`](lint-exceptions.yaml) that names one such token exactly (path, line, message, its string literal, count 1) clears it; an entry less exact, or one no finding matches, is a finding; in either, a Rocq file that is not text is refused); a whole program's shape files (`shape/*.v`) are scanned as the files of a proofs folder are, and a finding says "a shape file"; no wall-clock limit in a Rocq file of the repository (the proofs folders, `theories/`, `projects/`, `tests/` and the `.v.tmpl` templates): no `timeout` or `timeoutf` used as a name, Ltac2's `Control.timeout` and `Control.timeoutf` among them, no `Timeout <n>` and no `Set Default Timeout <n>`, unless the line that has it ends with `(* timeout-ok: <why> *)` saying why an expiry cannot fail the check, which a reviewer judges; and a Ltac2 `@external` binds only a primitive of `lint.EXTERNAL_ALLOWED`, which no such comment clears ([docs/proving.md](../../docs/proving.md)); no `.v` file and no dune file (`dune`, `dune-file`, `dune-project` or `dune-workspace`, by its name) of the repository names `Skip Qed Typecheck`, the option of Theorem's fork of Rocq that skips the kernel's check of a proof at `Qed`: `scan_skip_qed` of [`lint.py`](lint.py) searches the text, comments and strings too, for the name's letters in their order, in any case, with nothing but characters that are no ASCII letter or digit between any two of them, a line end among those, so for the name and for the flag `-skip-qed-typecheck`, and no list and no entry of `lint-exceptions.yaml` lets a file past; a `.v` file or a dune file that the per-file rules cannot read as text, such as one with a NUL byte in a comment, is refused (`scan_file`); no `.v` file of the repository holds `with Definition` in a sentence that does not begin with `Module Type`, since after `Module M : T with Definition x := c.` a `vm_compute` that reaches `M.x` can stop with Rocq's anomaly "Missing VM index" ([rocq#22449](https://github.com/rocq-prover/rocq/issues/22449)): `scan_with_definition` of [`lint.py`](lint.py) reads each sentence with comments and strings blanked, no entry of `lint-exceptions.yaml` clears it, and [docs/proving.md](../../docs/proving.md) gives the form to use; for now, no `.v` file of the repository names `propositional_extensionality` or the library file that states it, `PropExtensionality` ([docs/checking.md](../../docs/checking.md#axioms) says why): `scan_prop_ext` of [`lint.py`](lint.py) reads each file with comments and strings blanked, and no entry of `lint-exceptions.yaml` clears it; no `.v` file of the repository declares a universe or an order between universes, or makes something polymorphic or cumulative in its universes: `scan_universes` of [`lint.py`](lint.py) refuses the commands, flags, options, attributes and lists `@{...}` that [docs/proving.md](../../docs/proving.md) names, with comments and strings blanked, and no entry of `lint-exceptions.yaml` clears one; no `.v` file of the repository seals a module (`Module M : T`, or a functor whose result has a type after `:`; `<:` passes): `scan_sealed_modules` of [`lint.py`](lint.py) reads each `Module` sentence with comments and strings blanked, and no entry of `lint-exceptions.yaml` clears it; [docs/proving.md](../../docs/proving.md) describes the one exception, the sealed tie; in a `.v` file of the repository no string of a `Notation`, `Infix` or `where` holds a `"`, a `(` inside a token (but right after `.`, a backquote or `:`) or a token that ends in `.` (but `..`), because lint and Rocq can read it in two ways otherwise (`scan_notation_strings`); in a `Tactic Notation` and a `Ltac2 Notation`, each string is one token (`_lexer_doubts`, which reads every `.v` file, refuses such a word of a string, and a comment right after `.`, a backquote or `:`); a goal selector before a brace names one goal, with no blank in the name, because lint and Rocq can read it in two ways otherwise (`scan_selectors`); between two words of a sentence (its lead, a `Timeout <n>`, a goal selector, `Set Default Timeout <n>`, `Reset Ltac Profile`, a sealed tie) lint takes only Rocq's blanks, a space, a tab, a CR or a LF: U+00A0, which Rocq reads as a letter (so U+00A0 before `Section S.` makes a name, and no Section opens), and VT and FF, which it reads as no blank, separate no two words; the wrapper's `Print Assumptions` and the allowlist are the authority | CI |
| `comment-start` | in every `.v` file of the repository a comment starts after a blank, at the start of the file or right after another comment, because lint and Rocq can read it in two ways otherwise (`scan_comment_start` of [`lint.py`](lint.py)); one right after `.`, a backquote or `:` is a finding of `proofs`. An entry of [`lint-exceptions.yaml`](lint-exceptions.yaml) clears one comment by its path, line, message, key (the character before the comment and its `(*`) and count 1; one that clears no comment is a finding, and a maintainer removes it, also after a contributor's change that adds the blank; in the internal tree one that the base's list does not hold is a finding too. In a tree with no `tools/publish/`, a file of a fuzz target that `taken_from_public` of that list names is the public repository's own: a run with no `--changed-only` finds no such comment in it, and a run with `--changed-only` finds those that the change adds or alters (`passed_comments`) | CI |
| `withheld` | a withheld item shows no detail: a withheld build has no size, SHA-256 or segment count and ships no binary, and a withheld statement has no evidence and no fingerprint | CI |
| `held` | with `--changed`, in a tree that has `tools/publish/` (the internal tree, which `./oft release-tree` cuts): no file the change touches names what the release holds back where the release keeps it, nor a file the change makes the release keep (the rest of a statement folder it touches, and the proofs folder, library and build record with it, of a fuzz target whose first kept proof it brings, by git's tree at `BASE`), nor a file the cut writes (some ten on the real tree, whose text can come from a file the release does not keep: `tools/oft/templates/cluster-checks.tsv` from the corpus check table). Each file is read as the cut's search reads it, with the cut's own needles (`disclosure.needles`) and plan (`release_tree.plan`): a file the cut writes (a `project.yaml` without its `private_harnesses`, `AGENTS.md` and the build files of `release_tree.MARKED_BUILD_FILES` (each `BUCK`, `PACKAGE`, `BUCK_TREE` and `.bzl` file outside `projects/<p>/`) without their marked blocks, a build record, `lint-exceptions.yaml`, a table of units) as the text it writes, a generated file as the cut renders it, any other as it is, and none that the cut removes or that is not there. So a change that names a held fuzz target in a kept file (a workflow comment, say), or that makes the release keep a file that names one, fails its own pull request, in the cut's words, and not the cut. With `--changed-only` it reads the touched files that the per-file rules read. Where the cut would stop before its search on a stray file of a proofs folder, a symbolic link where it removes, a file it cannot edit line by line, a table, `AGENTS.md`, a build file or `.gitignore` it cannot write, a marker line in a file under `.github/` that it keeps or in a file of the build that holds no marked block, a kept build file or `.buckconfig` that names an internal path or a path under the facts' folders, or a holding finding's evidence it cannot read, the rule says why, in the cut's words, and reads no file. It does not repeat the cut's two other stops (`release_tree.plan`'s `whole=False`): a file git tracks at an ignored path and the rules over the facts as the release has them. Neither decides which files the release keeps nor what it reads in them; lint's own rules check the facts, and `./oft release-tree` still runs both. It reads a build file the cut writes only where the change touches it, so a change of a hold alone, which touches no build file, passes, and the release cut's search reads every build file. A project's build file (`projects/<p>/BUCK`) the cut removes (`release_tree.WRITTEN_AGAIN_PATTERNS`), so the rule reads none. A tree whose facts have an error, or with no `release.yaml` (a skeleton, whose facts' errors `lint --skeleton` clears), gets no finding of this rule. A file it reads that a sparse checkout leaves out (a proof library, in `pr.yml`'s lint of a pull request) is read from git's objects, but a touched one that differs from `BASE`, which is lint's `paths` finding and which the lint job checks out; one whose bytes git cannot give is this rule's finding. Left to the cut: a changed hold can make text in a kept, untouched file name what is held. A new hold or a row removed from `tools/publish/public-before-hold.tsv` can do this. Adding a fuzz target to a project held whole, or a line to `tools/publish/private-harnesses.txt`, changes `disclosure.needles`. The change's own labelled run finds such text through its G7 cut. `./oft release-tree` also finds it at the release cut. No exception clears it | CI (a pull request, a merge queue group, a push to main) |
| `build-files` | with no change list, in a run that holds the cross-project rules (the whole run, and the part `cross` of `pr.yml`'s `whole_tree_lint`, which runs the head's tools in every merge group and on every pull request that changes `tools/`; a per-project part does not run it), in a tree that has `tools/publish/`: no file of the Buck2 build that the release keeps whatever the hold fails a guard of the cut's text, by the cut's own function (`release_tree.kept_build_file_stops`, `release_tree.build_file_guards`): a marked block the cut cannot take out, a name of an internal path or of a path under the facts' folders, or a marker line in a file of the build that holds no marked block. A change's own lint meets the same guards through the cut's plan (`held`), but with the base's tools, which do not know an entry that the change adds to the internal class (`release_tree.INTERNAL`, `release_tree.INTERNAL_PATTERNS`); so the change that makes a path internal meets here each kept build file that names it, before it merges. A finding names the file and, in the cut's words, what fails there. No exception clears it | CI (a merge queue group, a push to main) |
| `cluster-word` | in a tree that has `tools/publish/` (the internal tree; a release cut has none, and the rule does not run there): no line of a text file and no path of this repository says the old name of the build cluster, the four letters f-a-r-m, or with an s, in any case, as a part of a name or of text. It reads every text file, each internal path among them (which the other text rules read for a private key or an access token alone), and the name of every file, also in a lint with `--changed-only`, which may read the text of the changed files alone. The text is split at each character that is no ASCII letter, and each run of letters before each capital that has a lower-case letter before it or after it, so `HF_arm` says no part of it, nor does a run that splits into `F`, `Mpf` and `Arm`. A run id of the old form (`<name>/<YYYYMMDD>t<HHMMSS>z-<6 hex digits>`, with no letter or digit on either side) is not read, in any file; under `projects/` alone, a run of 512 characters or more with no whitespace is not read either (encoded proof data), and outside `projects/` every run is read. The finding names the file and the line, and each part of the line that says the name. [`lint-exceptions.yaml`](lint-exceptions.yaml) allows a line by a line entry (`path`, `rule`, `key`, the key of the whole line, `count` and `reason`), which clears up to `count` such lines of its file, and a folder by a folder entry (`path`, ending in `/`, `rule` and `reason`), which clears every such line of every file under it, but no name. An entry that clears nothing is a finding; a folder entry is judged so only by a lint that reads every file. In a release cut no entry of the rule is read: it clears nothing and is not reported | CI |
| `model-field` | a project names its own model and checker in its `project.yaml`, which its units are checked at in place of `release.yaml`'s, and a harness its own in its `harness.yaml`, which its unit is checked at in place of its project's or `release.yaml`'s ([`unitmodel.py`](unitmodel.py) reads them), only in this form: `semantics` (of `release.yaml`'s form) and `images: {checker: ...}`, both or neither, each a mapping; `semantics.name` is `release.yaml`'s; `images.checker` is `ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>`. Any project may, public or private, and any harness. A release keeps the two blocks of each file that it publishes, while their model commit is public, so it states the own model of each such unit ([docs/checking.md](../../docs/checking.md#a-release-with-units-at-several-models)). Each block the file's parsed keys hold is a line `semantics:` or `images:` and nothing else (no quote, no escape, no flow mapping), since the resolver parses a `harness.yaml` only when its bytes hold the name of a block, and so misses no block this rule passes; and a `harness.yaml`'s two blocks are its last top-level entries, so that the key and the view of each sibling, which hold the file less them (`unitmodel.strip_model`), cut them as whole lines. A top-level key the schema does not list whose name reads as a model's (it holds `model`, `semantic`, `checker`, `lps` or `image`, in any case) is refused naming that form. A `project.yaml`'s own `images`, and a `harness.yaml`'s alike, may also hold `checker_build`, the record of its checker's build from Theorem's fork of Rocq, in `release.yaml`'s form (`unitmodel.py` gives no record, so this rule reads it from the block, a `harness.yaml`'s as a `project.yaml`'s): each value it copies is the value it copies, as the `release` rule holds `release.yaml`'s record, with the build arguments of `toolchain/checker.Dockerfile` with `--release` only, except that its `contexts.lps.commit` is the file's own `semantics.commit`, its `contexts.lps.paths` and `contexts.lps.tree_sha256` are the pathspecs and the `sha256` of that commit's line of the tree's own `tools/oft/model.yaml` (a commit on no line, or on a `cut: package/` line, is one finding that names it), and it has no `rocq.opam_version` to hold, since a project or a harness has no `rocq.version`. A project's or a harness's own checker holds a record exactly when `release.yaml`'s does: from the switch to the fork's Rocq, when `release.yaml` holds a record, an own `images` with no `checker_build` is refused, and before it an own `images` with one is refused. An own `images` with no `checker_build` also passes from the switch on when a release took each fuzz target that takes it from the public repository (`taken_from_public` of `lint-exceptions.yaml`, which only a release's tree has): those stay at the checker that checked them there, which can be the stock one. Two files, or a file and `release.yaml`, that name one `images.checker` with two different records are refused, naming both files. Each finding names the `project.yaml` or the `harness.yaml` | CI |
| `model-import` | a Rocq file at one model requires no file that is checked at another ([`unitmodel.py`](unitmodel.py) says each fuzz target's model: its harness's own, else its project's own, else `release.yaml`'s): a fuzz target's file requires no file of another fuzz target at another model, of its own project or of another, so two harnesses of one project at two models meet in no proof; and, at a model other than `release.yaml`'s, no file of `theories/` but those that compile at every model (`Shapes.v`, `Images.v`, `Driver.v` and `ClassifierShapes.v`, `unitmodel.CORE_AT_EVERY_MODEL`) and no file of `tests/`, which are checked at `release.yaml`'s model; such a fuzz target keeps a copy of what it needs, at its model, in its proof library. A file's model is the model together with the checker that checks it, so a project or a harness that names `release.yaml`'s model commit with another checker is at another model. Each `Require`, in the `From X Require Y.` form or the qualified `Require X.Y.`, is resolved as [`contracts.py`](contracts.py) resolves it, as Rocq 9.2 finds a library, against the logical paths of every fuzz target at once. With no fuzz target at a model of its own it reads no file; with one, it reads every Rocq file of that fuzz target, and every other Rocq file whose bytes hold the identifier of its project or of its fuzz target beside a dot. Each finding names the requiring file, the file it requires and both models, each with the file that names it and its checker | CI |
| `whole-program-private` | a whole program (`whole_program: true` in `harness.yaml`) is a unit of a project whose `project.yaml` says `release: private`. No public release takes a whole program yet, and the finding gives the reasons ([`docs/facts.md`](../../docs/facts.md), "A whole program") | CI |
| `top-lemmas` | a whole program's proof library lists its top lemmas in `top-lemmas.txt`: UTF-8 text, one `<module>.<lemma>` a line, with `#` comments and blank lines, and no name twice. An empty list is no finding. A fuzz target's library has no such list, and a unit with no proof library needs none. The rule reads the tracked names, so it judges a sparse checkout too ([`lemmas.py`](lemmas.py)) | CI |
| `dependencies` | a proof library's `dependencies.yaml` holds `schema: oss-fuzz-theorems/dependencies/1` and `dependencies:`, a list of paths of `dependencies.REGISTRY` ([`dependencies.py`](dependencies.py): today only `dev/gateway-model`), none twice, and nothing else. Only a whole program's library has one. Each module of a dependency's folder (`dev/gateway-model/theories/`) that a check can build, every one but those the dependency's `exclude` names (`Extract`), passes the rules of `proofs` as a proof file does (`lint.scan_proof`, `lint.FORBIDDEN_IN_PROOFS`): it declares no axiom, loads no ML module, reads or writes no file (`Extraction` and its forms, `Redirect`, and `Print Universes`, `Print Sorted Universes` and `Profile` with a file name among them) and changes no load path; each finding is one of `dependencies` | CI |
| `sources` | a build record with a `proofs:` block names, in an entry of its `proofs.sources`, each other fuzz target that a proof file of its own fuzz target names. A proof file names the fuzz target `<project>/<harness>` (a folder `projects/<project>/<harness>/` with a `harness.yaml`) when its first 10 lines hold Anthropic's copyright line, as the `licence` rule writes it, and a path that begins `proofs/<project>/<harness>/` or `projects/<project>/<harness>/proofs/` and is not part of a longer path, whatever word comes before it; a path of the file's own fuzz target, in either layout, is not counted, while the file's other paths are. An entry names the fuzz target when it holds the whole name `<project>/<harness>`, with no letter, digit, `_`, `.`, `+` or `-` on either side: `/` is a boundary, so an entry that gives the proofs folder's path names it, and `zlib/api-driver-two` does not name `zlib/api-driver`. Only the string items of `proofs.sources` count: a name in `proofs.origin`, in `proofs.modified` or in a YAML comment does not. Where `proofs.sources` is present, it is a list of strings. The findings are on the build record: one for each pair of a record and a fuzz target that no entry names, which names the fuzz target and the first file, in sorted order, that names it, and one for a `proofs.sources` that is not a list of strings, whose pairs are judged against its string items. A record that does not load, or that has no `proofs:` mapping, is not judged (other rules report a bad record). In a tree with no `tools/publish/`, the rule leaves alone each fuzz target that [`lint-exceptions.yaml`](lint-exceptions.yaml) names under `taken_from_public`, the fuzz targets whose folder a release (a platform release or a project publication) took from the public repository, a held project's, each kept unit (a fuzz target whose model is not public) and each unit that a platform release leaves out (`--exclude-unit`), but no held entry and no fuzz target whose proofs folder a platform release takes from the internal tree (`--held-proofs-from-source`): no proof file of one names a fuzz target, and its build record is not judged, neither its pairs nor its shape. A proof file of another fuzz target that names one is judged as before. In such a tree, a `taken_from_public` that is not a list of `<project>/<harness>` is a finding of the rule `provenance-path`, and names no fuzz target. A tree that has `tools/publish/` does not read the key. With `--changed-only` it reads the changed proof files, and a changed build record or `harness.yaml` makes it read every file. It reads the first 10 lines of each file only, on `--jobs` processes, and runs in the cross-project mode, since it reads the fuzz targets of the whole tree (`check_sources`) | every lint whose kind is not `contributor`; in CI, for example: the lint job of a pull request that is not a contributor's, the lint job of a push to `main` that no merge queue run checked, a merge queue group and the whole-tree lint of the `whole_tree_lint` job, which lints with no kind; not the lint job of a contributor's pull request (`--pr-kind contributor`), because the maintainer writes the build record before the merge. In theorem-labs/oss-verify-proofs the `whole_tree_lint` job runs on every pull request that is not a draft, a contributor's included, so there a missing name fails that job until the maintainer adds it |
| `provenance-path` | a provenance line of a `.v` file under `projects/*/*/proofs/` (or `proofs/<project>/<harness>/` in the old layout) or under `common/` names a path that the tree holds. A line in the file's first 10 lines with `copied from`, `relocated from`, `ported from` or `made from`, in any case, is judged by the next word, with `'s`, `:N`, `:N-M`, `.`, `,`, `;`, `:` and `)` removed from its end again and again until none is there: `projects/<p>/<h>/proofs/<rest>` and `proofs/<p>/<h>/<rest>` name `<rest>` in the proofs folder of `<p>/<h>` (the folder itself when `<rest>` is empty), read in the layout of the file; `lib/<rest>` names `lib/<rest>` in the file's own proofs folder (in `common/` for a file of `common/`, which has no proofs folder of its own); and a fuzz target `<p>/<h>` followed by a word that begins `lib/` names that word in the proofs folder of `<p>/<h>`. A line whose word has none of these forms is not judged. Nor is a line that pins its source by a commit (a token of seven or more characters of `0-9a-f` with no letter or digit beside it) or by `file sha256 <hex>` or `generator <hex>`, on that line or on the next line while the comment that holds the match is still open. Each line of the file that holds `by derive_y.py`, at any line, is judged by the forms that derive_y.py writes instead: `derived from <path> of this library` names a path under the file's own proofs folder, and `copied from <path>.v` a path in either layout; a commit on such a line is not read. The rule refuses a judged path that is neither a file nor a folder that holds a file, among the files of git's index that are on disk or that a sparse checkout leaves out, so a deletion that is not committed counts (a tree with no `.git` reads the files on disk; where git cannot read its index, each judged path is a finding that says so). A source of a file is each proof `.v` file that a provenance line of the file names, or a line of its leading comments (the comments from line 1 to its first code, nested as Rocq reads them, past line 10 too), a line that a pin exempts too, and the rule does not check that the file came from it. A line that the file carries byte for byte from the first 10 lines of a source is not refused when it passes in that source by its paths, as the rule reads it there: there a pin on the next line exempts it, as in the file itself (for line 10 of the source, a pin on its line 11), and each line of the source that holds `by derive_y.py` is read too. It also passes when the source carries it from a source of its own in the same way, and so on down a chain of at most 8 sources, the first one included (`lint.CARRIED_DEPTH`). An entry of a source does not make the line pass: when the line passes in a source only because an entry of that source lists it, the file needs its own entry for the line, and the finding says so and names the missing entry. Requirement 7 of [docs/adding-a-proof.md](../../docs/adding-a-proof.md) has a copy carry its licence lines so (case 2), but the rule checks no case. A source that a sparse checkout leaves out is read from git's objects at `HEAD`, so the line gets the verdict of a whole checkout, and the rule judges no line of a left-out file. A source that git's index does not hold, or that git cannot give, carries no line, and neither does a symbolic link, on disk or in git. In a tree that has `tools/publish/` (the internal tree) the rule judges every line with all its sources present and reads no hold, so a hold that a change adds or lifts changes no verdict there. The finding names the file and its line (`<file>:<n>`), the word as written, the path it reads and why. An entry of rule `provenance-path` in [`lint-exceptions.yaml`](lint-exceptions.yaml), with exactly the keys `path`, `rule`, `line` (the whole line) and `reason`, lists a line that the rule refused when the rule was added, and clears each refused line of that file with that text, never a derive_y line and never a line of another file. An entry is a finding when it is not exact, when its file is gone, when its line is gone from the file's first 10 lines (judged when the run reads the file), when every path its line names is now held, when the rule refuses its line in its file but the line passes in a source of the file by its paths, with no entry along the way, so the finding says to remove the entry (judged when the run reads the file; no entry makes another entry unneeded), and, in a lint with `--pending-base` of a tree that has `tools/publish/`, when the base's `lint-exceptions.yaml` has no entry with the same `path` and `line`, unless the line is carried from a source line that the base already lists (an entry that both the base and the tree hold lists the line in a source down the chain; an entry that only the tree holds gives no such leave), so the list grows only by such entries. Nor is an entry new when it stands for an entry of the base for the same file that the tree no longer holds: each line of the file's first 10 lines with the entry's `line` (not a derive_y line), whether the rule judges it or not, names exactly the paths that each line of the base's copy of the file with that entry's `line` names, as the rule reads them, a pin on the next line included, wherever the lines stand in the file; and no later change outside those lines (one that only removes the next line's pin, one that only makes words `<p>/<h>` fuzz targets, or one that does only both) can make them name a path that the base's lines, after the same change, would not. The new entries take such entries of the base in the order of `lint-exceptions.yaml`, each the first one that names its paths and that no earlier new entry took, so an entry of the base stands for one new entry at most, and a pull request that rewrites only the words of a listed line, and its entry with it, passes, also when it drops a path that a pin on the next line hid. An entry is still new when the edit changes, adds or drops a path of the line, when it adds a path that a pin on the next line hides or that a `<p>/<h> lib/...` names for a fuzz target the tree does not hold yet, or moves a path from behind one of those to behind the other, or names a path through another such fuzz target, when it puts the line's paths behind the next line's pin, when it removes the next line's pin so that the line's paths are judged, or when a second copy of the line names other paths; and so is a second new entry for the same entry of the base, and a new entry beside an entry of the base that the tree still holds. The rule reads the base's copy of the file from git's objects at the `HEAD` of the `--pending-base` checkout; a copy that git cannot give, of the base or of the tree, matches nothing, and the entry stays new. A tree with no `tools/publish/` does not refuse an entry for being new: its entries came through the cut from the internal tree, and a publication brings the entries of the files that it publishes. With `--changed-only` it reads the provenance lines of the changed proof files, and the sources of their refused lines. It reads the provenance lines of every proof file, and says so on stderr, when the change deletes or renames a proof `.v` file (`lint.deleted_proof_files`), or when it edits, in a proof `.v` file that the commit that `--changed-only` names holds, one of its first 11 lines, a line of its leading comments that names a source, or a line that holds `by derive_y.py` (`lint.head_altered_proof_files`, which compares these lines, `lint._compared_lines`): a line of a file that did not change can name the deleted file, or be carried from the edited one. An edit of another line of the leading comments, such as the prose of a licence header, does not count. In CI that commit is the base that the plan names (a pull request's base, a merge queue group's base, or main before a push). When a sparse checkout then leaves proof files out, one finding names the first deleted or edited file and asks for the whole checkout. When the change adds a proof `.v` file, the run judges every entry and reads the file of each, from git's objects when a sparse checkout leaves it out, but not every proof file: the line of an entry can pass in the added file. A tree with no `tools/publish/`, a cut such as theorem-labs/oss-verify-proofs, reads two keys of `lint-exceptions.yaml`, each a list of `<project>/<harness>`: `removed_by_cut`, the fuzz targets whose proofs folder the cut removed, but the held entries and the names that the cut's disclosure needles hold, which `oft release-tree` and a platform release write (`release_tree.removed_by_cut`, `overlay.removed_by_cut`; a platform release names only fuzz targets whose names are public already), and `taken_from_public`, the fuzz targets whose folder a release (a platform release or a project publication) took from the public repository, a held project's, each kept unit (a fuzz target whose model is not public) and each unit that a platform release leaves out (`--exclude-unit`). A fuzz target whose proofs folder a platform release takes from the internal tree (`--held-proofs-from-source`) is not in `taken_from_public`, since that folder is not the public repository's copy. A listed fuzz target is a fuzz target of either list. In such a tree, in every run, with or without `--release`, a path that lies in the proofs folder of a listed fuzz target, in the layout of the file, is not refused, and a listed fuzz target `<p>/<h>` followed by a word that begins `lib/` names that word also with no `harness.yaml`. The rule reads a written proofs-folder prefix in the layout of the file and then resolves the path's `.` and `..` parts as text. A final `..` of the next word is removed as two `.` endings, so it is not resolved; a `..` that stays in the path can take the path out of that proofs folder. The exemption follows the proofs folder, in the layout of the file, in which the resolved path lies, not the fuzz target that the written prefix names: a path that resolves into another fuzz target's proofs folder is exempt only when that fuzz target is listed, and a path that resolves into a fuzz target's counterexamples or findings, or into a proofs folder of the other layout, gets no exemption. A path in a fuzz target that neither key names is refused when the tree lacks it, also when that fuzz target's proofs folder holds no file. The rule judges every line of each file of a fuzz target under `removed_by_cut`: the cut removed that proofs folder, so a change wrote each file that it holds. It judges no line of an unchanged proof file of a fuzz target under `taken_from_public`: the tree holds the public repository's older copy of it, and the lint of this repository judges the line where the file is present. A run without `--changed-only`, the release gate's among them, judges no line of such a file, also with a `--changed` list. A `--changed-only` run judges such a file that the change adds or edits, also when its per-file rules read every file, but only the lines that the change adds or alters: each judged line that no judged line of the file at the commit that `--changed-only` names matches in its text and in the paths that it names (`lint._base_provenance`), so a pin that the change removes from the next line makes the line new. It judges every line of the file when git cannot give the file at that commit. For a file inside a listed fuzz target that the rule judges, a path in the proofs folder of the file's own fuzz target is not exempt, a path in the proofs folder of another listed fuzz target stays exempt, and rule (i) does not apply; so a file that a change adds to a fuzz target under `removed_by_cut` changes no other file's exemption. Like any file that a change adds, it can make a path exist that a line of another file names: that line then passes, and an entry whose line now names only paths that the tree holds is refused, which a maintainer removes, since a contributor's pull request cannot. The rule judges an entry for a file of a fuzz target under `taken_from_public` by its keys alone. When the rule's search for a refused line reaches a source in a listed fuzz target, a source of the file or a source further down a chain of sources that hold the line in their first 10 lines (`lint._carried`), rule (i) reads the line as if it stood in that source. The line passes when each path that it names there lands in the proofs folder of a listed fuzz target, in the layout of that source. A derive_y line never passes so, and each other refused line of the file is judged on its own. Rule (i) has a residual: a missing relative path (`lib/...`) in a file that names a listed source can pass when every path of its line, read in that source, resolves into the proofs folder of a listed fuzz target, in the layout of that source. That is one way for such a path to pass, not the only one; the lint of this repository judges that line with every file present. Rule (i) is for the judged lines alone: a listed source never makes the line of an entry pass, so such a tree does not refuse an entry that the internal tree needs. In such a tree, a value of either key that is not a list of `<project>/<harness>` is one finding of this rule, and names no fuzz target. A contributor's pull request cannot change the keys: the `paths` rule refuses its change of `lint-exceptions.yaml`. A tree that has `tools/publish/` reads neither key. It runs in the cross-project mode, since it reads git's index of the whole tree (`check_provenance_paths`) | CI: every kind of run, a contributor's included |
| `records` | on every lint, with or without `--release` or `--changed-only`: each build record says what its `project.yaml` pins. A port record (one with a `port` and no `fallback` block) names its `project.yaml`'s `build.oss_verify` as its `port` (repository, commit and path), and its `assets.port` as its `port.asset`. Every record's `binary_asset` and `source_asset` are its `project.yaml`'s `assets.bin`, `assets.src` and `assets.src_manifest`. Each archive is named by file, bytes and SHA-256: a record names no release, since `project.yaml`'s assets are the one place that names one (Contract C1, [`tools/enroll/README.md`](../enroll/README.md)), and a record written before C1 that still names one names `project.yaml`'s. A port-built project's binary archive goes with its port archive (`assets.port`). So a change of a pin alone fails each record it leaves behind. Also on every lint, each port patch of a project that ships names its source. A project ships when the hold (`facts.hold`) does not hold it whole: it is not `release: private`, and no finding holds it back whole. Each item of a record's `port.patches` (a fallback record's too) has the bytes of a `patches` entry of its `project.yaml`: the SHA-256 of that entry's file in the project's patches folder is the item's `sha256`, whatever file the entry names. That entry has `upstream` `reported` or `fixed-upstream` and a `url` (a fix disclosed upstream), or `upstream: not-a-defect` (build glue). And `port.patches` lists, in order, the patches that the record's copy of the port's `series` lists (`port/<port.path>/series` beside the record), so a record that lists a patch has that copy ([`docs/facts.md`](../../docs/facts.md), "Public patches"). With `--release`: every fuzz target with a proof has a build record, `provenance/PROVENANCE.yaml` in its proofs folder (in the layout its facts are in: `projects/<project>/<harness>/proofs/`, or `proofs/<project>/<harness>/` in the old one), and each record is complete and says what the facts say. Its `binaries` are the published builds of its `harness.yaml`, by SHA-256 and size. Its `toolchain.builder_image` is one of `release.yaml`'s `images.builder`, the one its `project.yaml`'s `build.builder` names, and a record a recipe built names `images.builder[0]`, since the publishing workflow, whose `tools/publish/plan.py` gives its gate job the image, rebuilds every recipe-built target in that image; a port record may name another listed builder. Every record a recipe or a port built names one static-asan commit (`toolchain.static_asan.commit`). A port record names no recipe. A fallback record names a reason, the recipe commit and the builder image by digest, its two static-asan commits (every fallback record one public one), and a rebuild that gave `identical x4`, with its evidence. `LICENSES/` holds exactly the texts its `licence.components` name; `upstream.licence` is set; the `licence.source_bundle` of a GPL- or LGPL-licensed component is C1's list of `{file, sha256}` entries, which cites the project's `-src.tar.zst`, each file once, and each with the SHA-256 that its `project.yaml`'s assets or `release.yaml`'s recipes and sources pin it with, which the publishing workflow downloads and checks; every recipe patch is build glue; and each `recipe.overlay` file has the SHA-256 that `recipe/MANIFEST.tsv` gives. The recipe a record cites is the `schema` rule's | the comparisons with `project.yaml` and the port patches: CI, on every lint; the rest: a release (`release.yml`, the publishing workflow) |
| `model` | with `--release`: the model the checker image builds is the one `release.yaml` names. The cut of the model at `semantics.commit` (the files `toolchain/lps-core.paths` lists, or without that file `package/`), fetched from the model's public repository and hashed as `toolchain/checker.Dockerfile` hashes it, is the `LPS_TREE_SHA256` that file pins, and the hash [`model.yaml`](model.yaml) requires of a commit on that line of the model's history. And the commit of each model a `project.yaml` or a `harness.yaml` names (any project's or harness's, in an uncut tree and in a release, which keeps the blocks of each file it publishes while their model commit is public) is the `commit` of a line of `model.yaml`, and the cut of that commit with the line's cut (its inline `paths:`, or the file its `cut:` names) hashes to the line's `sha256`; the finding names the `project.yaml` or the `harness.yaml` that names the model | a release (`release.yml`, the publishing workflow) |
| `pins` | with `--release`, read from GitHub: `release.yaml`'s `semantics.commit`, and each model commit a `project.yaml` or a `harness.yaml` names, is on a branch or tag of the model's public repository, and each static-asan commit the build records name is on one of `theorem-labs/static-asan`; each finding names a file that pins the commit | a release (`release.yml`, the publishing workflow) |

`./oft lint` runs each rule over the whole tree, or in two modes that give, together, the findings of the whole run,
each one time. The per-project mode (`--project P --inputs DIR`) runs, for each project it names, each part of a rule
whose findings read that one project's files: the rules on its paths, its facts, its build records and its text files.
What those parts read of the rest of the tree and of the flags comes from `DIR/P.json`, which `./oft lint-inputs`
writes, and none of them reads the clock. The cross-project mode (`--cross-project`) runs every other part: the schemas
and the rules between facts (`facts.load` and `rules.check`), the parts that read more than one project (such as the
case and layout rules of `paths`, `check_private_harnesses`, the one static-asan commit of `records`, and `model-field`
and `model-import`, which read the models of `release.yaml`, of every project and of every harness), `model`,
`pins`, the comparison with the trusted base, the text rules on each file outside `projects/`, and the two rules
of a `licence-pending` entry of
[`lint-exceptions.yaml`](lint-exceptions.yaml) that read the date, for every project's entries: an entry past its due
date is a finding, and so, after that date, is an entry whose series is `#<number>` and whose fuzz target has no
licence finding (the whole run reads that verdict from its own findings; the cross-project mode runs the text rules
over that fuzz target's files for it, and reports none of their findings, which are its project's). It also runs the
per-project parts for each project that `facts.load` loads, or that a proof folder or a build record names, and that is
no subject of the tree, such as a `projects/<p>` that is a symbolic link or that git's exclude files leave out of
`walk`, so their findings are in the cross-project part. A folder that git's exclude files leave out of `walk` is
read too, by `facts.load` and by those
per-project parts. `lint.rule_files` gives W4's path rule for each project: every path whose change can change the
per-project mode's findings for it, written as what it leaves out.

The per-file text rules (`private-data`, `links` and `proofs`) read a path only this repository has (`INTERNAL` of
[`paths.py`](paths.py), but its `INTERNAL_DIRS`, and `LINT_ONLY_INTERNAL` of [`lint.py`](lint.py), the enrollment
scripts' `dev/enroll/`, `.github/rekey-window`, the file that opens a re-key window, `dev/gateway-model/`, the
folder of the model that a whole program's dependency file may name, `repo-pairs/`, the parts of the
repository pair, and the nine workflows of the move of the export to the public repository
(`.github/workflows/repo-pair-export.yml`, `.github/workflows/repo-pair-import.yml`,
`.github/workflows/repo-pair-preview.yml`, `.github/workflows/repo-pair-scan.yml`,
`.github/workflows/maintainer-holds.yml`, `.github/workflows/repo-pairs-ready.yml`,
`.github/workflows/public-projection.yml`, `.github/workflows/public-scan.yml` and
`.github/workflows/release-pull-request.yml`), `.public/`, the public text of files that the export publishes at other
paths,
`.github/workflows/platform-release.yml`, the release workflow of this repository, which makes each platform release,
`.github/workflows/held-refscan.yml`, the daily scan of the public refs for held fuzz targets,
`.github/workflows/held-content-private.yml`, the scan of the public repository's pull requests with the private
rows, which no release carries (Dispatch issue OSSV-898),
`.github/workflows/rocq-dev.yml`, the weekly check of every unit on a checker built from upstream Rocq's dev, which
gates nothing, `.github/workflows/dequeued.yml`, which cancels the pr.yml and ci.yml runs of the merge queue groups a
pull request left, `.github/workflows/enroll-push.yml`, which starts a project's image build on a push to its enrollment
branch,
`.github/README.md`, the page GitHub shows on this repository's front page,
`.github/workflows/ossv-maintainer.yml`, the maintainer workflow: through a broker identity bound to this repository's
protected `main`, it checks that the App's installation exposes one named repository, and it makes the label and issue
writes it admits (it adds and removes the rehearsal labels, marks a rehearsal pull request ready, and opens and closes
a rehearsal's held issue),
`.github/actions/arc-check/action.yml` and `.github/actions/arc-check/arc-check.sh`, the internal local action that
runs a proof check on agent-infra's ARC runner scale set `linux-14cpu-ephemeral`, which no release carries,
`.github/workflows/candidate.yml`, the workflow that runs the release checks of a pull request into this repository's
main, `.github/facts-review/`, the facts review's fresh reader and the fixtures of its tests,
`.github/actions/check-route/action.yml`, the internal local action that holds the route of the proof checks
of a pull request and calls agent-infra's action, which no release carries,
`.github/workflows/branch-references.yml`, the internal workflow that scans every branch and cross-repository pull
request head for OSSV branch cleanup, the internal files of the Buck2 build (Buck2's local configuration, the name
`.buckconfig` with the suffix `.local`, which the build service's instance and pools are in, `buck2/internal/`, the
CI workflow's commands, reports and token route, `buck2/rules/lint/`, `buck2/rules/release/` and `buck2/rules/base/`,
the rules of the lint, of the release checks and of the checks of the pins and the archives, `buck2/rules/checks.bzl`,
which loads them, `buck2/rules/run-inputs.tsv`, whose rows name internal paths, `.github/workflows/ci.yml`,
`.github/workflows/native-merge-group.yml` and `.github/workflows/ci-reentry.yml`),
`.github/workflows/gate-job-containers.yml`, which runs gate-job's job publicci in real containers for a change of it,
`tools/oft/tests/test_zlib_shared.py`, the test that compares the zlib fuzz targets' copies of the shared contract
files, the five test files of pr.yml's jobs and of what those call
(`tools/oft/tests/test_failed_test_summary.py`, `tools/oft/tests/test_made_from_records.py`,
`tools/oft/tests/test_pr_archive_check.py`, `tools/oft/tests/test_shellcheck_cache.py` and
`tools/oft/tests/test_unread_tables_job.py`), and `.legion/`, Legion's role files for this repository's work)
for a private key or an access token alone, which is as bad there as in a shipped file: no release carries such a path,
and `dev/stream/bin/` holds the publishing scanner's needles, host paths and addresses on purpose.

`private-data` and `links` say what a release may publish, so under
`dev/stream/`, the OSS Verify stream's operational tools, `links` reads nothing
and `private-data` reads credentials alone: `./oft release-tree`
cuts that directory whole ([`release_tree.py`](release_tree.py), `INTERNAL`),
and those tools have to name the boxes they run on, the paths they live at and
the packages their lock file pins by URL.  A private key, an access token or
a URL's user information there is still a finding, since a committed
credential is a live credential whether or not it ships, and user information
names no place; a reviewed entry in
[`lint-exceptions.yaml`](lint-exceptions.yaml) clears a stand-in one.

The tests in
[`tests/`](tests/)
plant a positive for each rule and require it to fail, and require the
fixture tree and this repository itself to pass.  `pr.yml` runs the test of
this repository, with the change's own tools, in every run that starts its slow
jobs: a merge queue group, a push to main that no merge queue run checked, and
every pull request of theorem-labs/oss-verify-proofs, whose main has no merge
queue ("What runs where", below).  Where it does not run, `pr.yml`'s lint job
has read the tree with the base's tools: over the whole tree or, with
`--changed-only`, over the changed files with every other file's verdict as at
the base.  The test runs in the `whole_tree_lint` job.  On a pull request of
this repository it runs by its path rule, and its merge queue group runs it again.  The plants test the paths that
their writer thought of, and the tree's files reach other paths.  So before a push that changes a per-file rule
(`private-data`, `links` or `proofs`), run the rule's own scan function where the change is made (an agent's pod,
say) for about a minute over a seeded sample of the tree, such as a seeded shuffle of `git ls-files '*.v'`, with the
previous head as its control.  The sample is a screen and not a proof: where 2 of 16,725 files show a defect, such a
sample misses it about one time in eight.  Then lint the whole tree: before the push, in the four parts of the
`whole_tree_lint` job run as Jobs of the build cluster ("whole_tree_lint", below), or, where the bundle of the whole
tree does not fit the limits of the machine that sends it, in the `whole_tree_lint` job of the pull request's own run
at its pushed head.

Whoever writes a file that a rule reads controls that rule's input, so a reader that reads the file again for each
item it finds can turn a few kilobytes into minutes of CI.  Time a changed reader on one construct repeated n times
and 2n times: a ratio near 2 is linear, and a ratio near 4 is quadratic.  Replace each reread that one pass in the
text's order can do, and add the worst shape as a test with a time bound, as the tests of
[`tests/test_lint.py`](tests/test_lint.py) whose names end in `_read_in_linear_time` do.  Where a shape stays slower
than linear, give its time on the largest file that the rule reads, and say why that time is acceptable.  A finding
offers a fix, such as an entry of an exception list or a pinned SHA-256, only where that fix clears that finding at
that place, and a test plants the fix there and shows that it clears the finding; a control that offers the fix
everywhere fails that test.

`--changed-only BASE` compares with a commit at the root of a Git checkout
or an internal Jujutsu workspace. In Jujutsu it takes a working-copy snapshot
before listing the changes, including new files that the ignore rules allow.

With `--changed-only` every path keeps the name checks of `paths` (a name with
a `"`, a `\` or a control character, pattern, project, fuzz target, statement,
a symbol fact's build, the patches entry, `NOTICE`, a `.gitattributes` below
the top, a left-out link, and a derived file, on each path that is a regular
file), but its byte checks (a symbolic link, a file that is not regular, the
size cap, an ELF file, an LFS pointer, the lines of the top
`.gitattributes`, a classifier program's SHA-256) read only the files the
per-file rules read and each path under the `classifier/` folder of a
directory whose `proof.yaml` they read (one the change deletes too), since
that file says whether the path is the program it pins, whose SHA-256 it then
checks, or an ELF file no proof pins.
An unchanged file's bytes keep the verdict a lint of the whole tree gave them,
which is sound because such a lint reads every byte in every merge group
(`pr.yml`'s `whole_tree_lint` job, pull request #2869, which its `required`
job judges; decision 3 of Dispatch issue OSSV-1029).

In a sparse checkout lint reads the files on disk: a tracked file the
checkout leaves out (git's skip-worktree bit) has its name judged by `paths`
(pattern, project, fuzz target, case, layout; a symbolic link left out is a
finding), and only the rules `held` and `provenance-path` read its bytes, from
git's objects, when they need them; lint says so on stderr.  With
`--changed-only BASE`, a left-out file that differs from BASE is a finding:
check it out.  `provenance-path` reads a left-out file only as a source of
another file, and gives no finding on a line of the file itself.  Lint concludes
nothing else from such a file: an exception that names one is not called
unused, and a `licence-pending` entry whose fuzz target has one is not called
stale.  A lint of the whole tree judges those entries and those bytes.
`pr.yml`'s lint job checks out a pull request whose lint reads only the changed
files, whose change deletes or renames no proof file
(`lint.deleted_proof_files`), and that edits no line that a verdict on another
file can read in a proof file that the base holds
(`lint.head_altered_proof_files`), without the proof libraries (but their
`dune` files and `Instances/`), then checks out each left-out file that
changed.  A
pull request that deletes or renames a proof file, or edits such a line, gets
the whole tree (`provenance-path` then reads the provenance lines of every proof
file).  A merge queue group takes the same checkout under the same clauses, and
the whole_tree_lint job reads every file in every group (decision 3 of Dispatch
issue OSSV-1029, `.github/scripts/pr/plan-lint-gate.sh`); a push to main checks
the tree out whole.  enroll.yml's facts job, which lints a
checkout without the proof libraries
([`tools/enroll/check.sh`](../enroll/check.sh)), leaves those entries to it.

## The Rocq namespace (`./oft rename-namespace`)

A text that holds neither the old namespace nor `rocq-<old stem>` is left as it
is.  Any file but a `.v` file takes the word rule: the namespace with no letter,
digit or `_` on either side, and `rocq-<stem>` before `-`, a blank, `"`, `)` or
the end, which renames opam names and never a schema tag or an image name.  A
`.v` file is read as Rocq lexes it: outside string literals it takes Rocq's
word rule (no `'` after the name either, and no primes before it that follow an
identifier character: `x'Name` is one identifier); a literal of a stored
encoding is renamed by its codec (below); any other literal that holds the
namespace is renamed component by component when its whole body is a dotted
name (`@?ident(.ident)*.?`, which no encoding can be, since their alphabets
have no `.`), and the file is refused otherwise.  A doubled quote inside a
literal is one quote, as Rocq reads it.
A word rule inside an encoded literal would rename the name and leave its
length byte, which is no word character for a next component of 10 to 16
characters.  In a tree whose `release.yaml` names another namespace, lint
names each file that still holds the old one, with the command that fixes it.

A proof stores its terms in three encodings whose decoders are in the tree it
belongs to.  All three hold a global's module path as length-prefixed text, and
two of them reach a table entry by its byte offset, so renaming the Rocq
namespace in them is not a text substitution:

| encoding | where | how the rename rewrites it |
|---|---|---|
| KReplay table | `kr_t_<unit> ()`, plain or behind `KReplay.lz_vm` | the entry is renamed in place and padded back to its old length, so every offset a stream names still lands on it |
| KReplay stream | `KReplay.run1`, `run`, their `_chk` forms and LZ-compressed in `run1z`, in the proof or in a `kr_b_<nnn> ()` side file | the two inline-global opcodes are rewritten from an opcode-level parse of the stream, which has no internal offsets and may shrink. boost-beast/http_request's `Common/KReplay.run`, a different format whose names are plain text, is left to the text rename |
| CDef table | the first argument of `CDef.cdeft` | the directory records the `zQ` streams' headers name are renamed in place and padded back |

An LZ blob is inflated by a port of the Rocq decoder that keeps its step
limits, rewritten, and compressed again; what is written is inflated once more
and compared with the text it was built from.  Before it changes anything the
command requires every table and stream to parse to its exact end, to
re-serialise byte-identically from what the parse decoded (a CDef identifier
stored in pieces keeps its pieces); afterwards it parses each rewritten blob
again and requires the old name to be gone from it.  A plain (not LZ) KReplay
table or stream whose bytes do not hold the old name is neither parsed nor
changed, and is listed as left unparsed; a CDef or LZ blob is always parsed.
CDef table bytes that no stream's header reaches are never read; those that
hold the old name are overwritten with padding.  Lengths count bytes: a blob is
read as the UTF-8 bytes Rocq sees, and a compressed blob never splits a
character.

## CI

The workflows in `.github/workflows/` run these tools from the base branch,
never from the pull request (`pr.yml`); [`ci/check-units.sh`](ci/check-units.sh)
is the part every check job shares: fetch by SHA-256, the facts and the rules
of the whole tree once, then each part of each harness in a container of its
own whose `/work` holds only that part's view ([`unitpaths.py`](unitpaths.py)):
the build in its checker image with no network (release.yaml's, or the one its
harness's `harness.yaml` names, else its project's `project.yaml`, as
[`unitmodel.py`](unitmodel.py) reads it),
and the counterexamples and the findings in the runner image. A job checks the
build of each unit of its `lemma_units` (`LEMMA_UNITS`) on its top lemmas too.
Before it makes the views, check-units.sh writes the dune file of each
dependency that a unit of the job names (`dev/gateway-model/theories/dune`),
and the build view of such a unit holds that dependency's folder. In `pr.yml` and
`release-check.yml`, `fetch-drafts`, and in `pr.yml` `archive-drafts` too, are
the only jobs with repository write access, each by a call of
`fetch-drafts.yml`: each reads draft releases' binaries only, and the jobs
after it read them from its artifacts.  (`corpus_rows` holds `id-token: write`,
for its sign-in to Google Cloud, and no write access to the repository.)
(`release.yml`'s publish job has write access too.)  `pr.yml`'s jobs and what
each one covers are described in the section "pr.yml's jobs, and why they run
as they do", below, under "What each job does".

[`ci/pr-steps.sh`](ci/pr-steps.sh) rehearses a pull request's `pr.yml` run on
a full clone, before GitHub runs it: it checks out the merge commit GitHub
builds for the pull request (for a push, the pushed commit) and runs the steps
of the plan, lint, lint_records, rekey and required jobs that need no
container, each taken from that commit's own `pr.yml` and run as GitHub runs
it (the one GitHub API call among them, the plan job's compare of the base, is
answered by a stand-in), with one summary line per step.  It starts each job as the job's
`if:` says, and reads a job's outputs through its `outputs:` block. The full
rehearsal keeps every tracked file and initializes sparse-checkout metadata
so trusted workflow steps can add selected inputs. It runs
no slow job and no test-suite job, and no job that needs the checker image,
the pinned models, a release or the runs bucket: when GitHub would start
`tests`, `whole_tree_lint`, `enroll_publish_tests`, `controls`, `lps_pin`,
`check`, `fetch-drafts`, `draft_ids`, `stream_check`, `stream_tools`,
`stream_outside_tests`, `stream_whole_tree_tests`,
`cluster_tests`, `made_from`, `corpus_rows`, `public_rows`,
`private_ids`, `archive_head`, `archive_facts`, `archive-drafts`,
`archive_check`, `outside_inputs` or `gateway_scripts`,
it records that job as not run, never as passed, and fails
with no verdict of `required` to rehearse; of those, `fetch-drafts`,
`draft_ids`, `archive_head`, `archive_facts` and `archive-drafts` are then recorded as passed,
so that the `if:` of each job that needs one of them reads it as GitHub would,
had it passed, and `gateway_scripts` too, whose result no
step it runs reads (`gateway_scripts`' summary line points to the paths that
`pr.yml`'s reach step lists, not the plan's answer).  It takes
`archive_join` as passed, where GitHub would start it, with stand-in outputs
that list no binary archive, and says in its summary that the archive route
is not rehearsed.
It records `release_window` as not run too, and says so; that job takes no
verdict away, since the collecting step of `required` reads nothing of it.
It does not run `unread_tables` either, whose `if:` holds on every pull
request and merge queue group of this repository: where GitHub would start
it, it records that job as not run, as `release_window`, and judges the
collecting step of `required` as if it had passed, an assumption its summary
and its output name on a line of their own (`not rehearsed: unread_tables;
required/collect is judged as if it passed`), so that the collecting step
still has a verdict to rehearse; elsewhere it records the job as skipped.
With `--plan-only`, it runs the plan job's steps alone, on
the plan job's checkout, and its summary says, for each job after the plan,
whether GitHub would start it; it reads only the plan job's steps, so it
rehearses a `pr.yml` of any layout that has them.  With `--workflow
release-check`, it runs the plan step of `release-check.yml` for a push or a
dispatch.  Its header says what it runs, what it changes in each step, and what
it leaves out.

[`ci/pin-digests.sh COMMIT`](ci/pin-digests.sh) prints the two digests
[`migration-pin.yaml`](migration-pin.yaml) names for the change whose tree is
`COMMIT`'s, as `pr.yml`'s plan step computes them: `digest`, of `tools/` and
`theories/` with their checkout attributes, and `tree`, of the whole tree; both
leave the pin file out.  The change that sets the pin takes them from it;
with `check: deferred` the pin also defers that one tree's proof check to the
check of record it names, so `pr.yml` plans every part and runs no check job,
where `dev/stream/data/corpus-checks.tsv` at the base holds a `pass` row for
each planned part at its key in that tree, among the rows the `corpus_rows`
job recomputed (the pin's own line, prose, defers nothing).  On
theorem-labs/oss-verify-proofs, whose tree lists no such table, the pin's own
line defers the check, and `release-check.yml` plans nothing for the push of
that tree (the comment in the pin file says how).  While such a pin stands, a
merge queue group at another tree, whose `tools/` and `theories/` are the
base's and `main`'s, leaves out of its plan each build part with such a row at
the key it has in the group, and checks the rest (`oft plan --corpus-checks`,
above).

### `theorem prove` on a pull request

[`.github/workflows/prove.yml`](../../.github/workflows/prove.yml) runs on
each pull request (pull_request_target, so GitHub runs main's copy of the
file), in two jobs that run main's tools alone. The `plan` job holds no secret
and can get none (contents: read, no environment, no id-token): it fetches the
pull request's head and its merge base with the base branch as git objects,
checks the head's tree out as data with no symbolic link
(`core.symlinks=false`), and has main's `oft plan --pr-kind release --base`
name the units the change touches by the head's own facts (a change to a
symbol fact alone or to a project's own file alone reaches its units); each
unit must be `<project>/<harness>` of letters, digits and `. _ + -`, and what
git and `oft plan` say goes to the log inside `stop-commands`. It then names,
of those units, the ones with a symbol fact at either commit (main's
`prove.with_symbol_facts`, the call `prove-pr run` makes). The `prove` job
(contents: read, checks: write) runs one leg for each unit with a symbol fact,
and none when there is none. It never checks out the head; it takes the
`plan` job's units and, for its legs, `plan`'s list of the units with a
symbol fact. It finds the head (the event's) and the merge base itself, as
`plan` does, checks that `plan` ran on those same commits and that each unit
is a unit name (`prove-pr check`), checks that the leg's unit is one of
`plan`'s units, and runs [`ci/prove-pr`](ci/prove-pr) `run` over it, which
prints the command
`./theorem prove --base BASE --head HEAD --post-check OWNER/REPO@HEAD -- UNIT`
it runs, whose report and check-run link follow in the log. The job posts the
check `theorem/prove: UNIT` on the pull request's head with the workflow's own
token, which writes check runs of this repository alone. Its `output.text` is
for a program, the theorem CLI's `prove` plug-in: the line
`<!-- theorem-prove-json -->`, then `oft prove --json`'s data alone in one
fenced `json` block, or, when that would pass GitHub's 65,535 characters,
`{"schema": "oss-verify/prove/1", "truncated": true}` in its place, never a
cut JSON. So each leg, after it posts, also writes the unit's full report, the
JSON of a second `./theorem prove --base BASE --head HEAD --json -- UNIT`, and
uploads it, on the run that posts the check run, as the artifact
`theorem-prove-PROJECT-HARNESS` (the unit with its `/` as `-`), stored
(compression level 0) and kept 30 days: the zip holds the report as one
entry. Two units that would give one name (`a-b/c` and `a/b-c`) fail the
`plan` job, before anything is posted. A name of the head's facts stays text
in the check: each is code whose fence is longer than any backtick run in it,
and each control character in it is shown as U+FFFD.
No checkout keeps a token in its git config: each step that fetches gives git
the job's token through its environment. The check reports and blocks nothing:
no rule requires it, and `pr.yml` waits for none of it. An edit of the pull
request's title or body runs no job, and a change of its base runs both jobs.
`oft release-tree` removes the workflow, its script and their tests.

### A base that moved under a run

A pull request's run judges the merge commit GitHub built when the run
started, and takes from that merge's first parent — the base as it was then —
the tools that plan, lint and check it, the `.github/actions/` its jobs run,
and the statements its proofs are checked against. (`pr.yml` itself is the
merge commit's copy, as GitHub runs a pull request's workflow; a base change
to it is in the merge that lands. A release's run on theorem-labs/oss-verify-proofs
takes them from its own base, which starts at that first parent: "The base of a
pull request's run". The step below compares the first parent for a release
too.) When the base then takes such a change,
the run's green is about a base that is gone, and nothing re-checks it: a pull
request into a branch with no merge queue merges on the verdict of its own
run (#438 passed its tools' tests on the base before #416 and failed on the
line after it). So `pr.yml`'s `required` job, on a pull request of
theorem-labs/oss-verify-proofs, whose main has no merge queue (a pull request
of this repository goes to main through the merge queue, whatever its base,
and its queue group judges it again on the base as it is then: "What runs
where"), runs the **base's** copy of
[`tests/stale_base.py`](tests/stale_base.py) (`PYTHONPATH=base/tools python3
-m oft.tests.stale_base`), as every other judging step of that workflow runs
the base's tools: a change's own copy must not decide whether that change may
merge (a GitHub App can change `tools/` with the Contents permission alone,
and `pr.yml` only with the Workflows permission as well), and like the shared
actions it must land on the base before the step that calls it, which says so
when it has not. It reads the tip of the base branch
(`repos/<owner/name>/git/ref/heads/<branch>`), compares the two trees, and
fails when they differ in a path the checks read from the base: `tools/`,
`.github/`, `workflow_steps/`, `.claude/`, `toolchain/`, `theories/`, `tests/`, `lean-proofs/ci/integrity/`
(the integrity tool of the `lean/libreac` branch, whose own copy of this step names it, so that a port of `main`'s
`tools/` keeps it; `main` has no `lean-proofs/`), `release.yaml`, every dune file and every `.gitattributes`. A base
that moved only by the files another change brings ([`layout.py`](layout.py) `is_change`: its proofs,
counterexamples, findings and unpatched pins, in both layouts, for fuzz
targets this change does not touch) or by the pages `oft generate` renders is
in no key of this change's parts, and passes. `common/` is such a file too, but
the key of each fuzz target whose proofs use it reads it, and its path does not
say which fuzz targets those are, so a base that moved in it fails.

A fuzz target's own facts (`Statements.v`, `Characterise.v`, `Distribution.v`,
`Images.v`, `Symbols.v`, `source/`, `symbols/`, `lines/`) and a project's files
(`project.yaml`, every fuzz target's `harness.yaml`, `unpatched.yaml`,
`patches/`) are read more narrowly, because the check of fuzz target X reads
X's own facts and its project's files, and nothing of fuzz target Y but Y's
`harness.yaml`, less Y's own model when it names one. They fail a run only
when

- they belong to a fuzz target or a project this change itself touches — a
  part's key holds a fuzz target's facts and its proofs folder together (all
  of that folder but its build record's prose, its licence evidence and the
  index of its evidence directory,
  [`unitpaths.py`](unitpaths.py) `PROOFS_DROP`),
  so a base that took another change to a fuzz target this one also changes,
  through its proofs or through its `Statements.v` or `source/`, leaves the
  merged tree with a key neither run checked. A project's files are read by
  every fuzz target of it: [`keys.py`](keys.py) `_project` digests
  `project.yaml` with every `harness.yaml` of the project into one id, and
  that id is a component of every part of every unit, so a sibling fuzz
  target's `harness.yaml` moves this one's key too. A `harness.yaml` whose
  bytes hold `semantics` or `images` is in that id by its text less its two
  model blocks and the comment and blank lines directly above them
  ([`unitmodel.py`](unitmodel.py) `strip_model`), as every other unit's view
  holds it (`python3 -m oft.unitpaths --siblings-to`), so a fuzz target's own
  model moves its own key alone, by its statement folder, which holds its
  `harness.yaml` whole (OSSV-775); a `harness.yaml` that holds neither word
  is in that id by its object id, as `project.yaml` is; or
- this run read the whole tree: the tools' tests ran, the whole-tree lint among
  them where the `whole_tree_lint` job started (`pr.yml`'s reach step,
  `repository_lint` and `tests`, which the step passes as `--whole-tree`), and
  then a change anywhere in the base's facts can change what the run found.

Read by every run instead, one statements pull request would fail `required`
on every open pull request: #427 brought five projects' statements and failed
#455's own run, and #461 is to touch 159 fuzz targets.

The base is read again after the comparison, so a pass rests on a
tip the base still had when the comparison ended. A call that fails, or a base
branch that no longer holds the commit the run was built on, fails too: a run
that cannot tell cannot be trusted.

It lives under `tests/`, beside [`parallel.py`](tests/parallel.py), which is a
runner and no test either, because `keys.NOT_THE_CHECKER` names `oft/tests/`: a
file anywhere else under `tools/` is the checker, whose id is in every unit's
key, and a new file under `.github/` needs a row in
[`paths.py`](paths.py), which is the checker too, or an exact entry in
`LINT_ONLY_HAND` of [`lint.py`](lint.py), which is not. That entry is on
`main` one pull request before the file, because `pr.yml` lints a change with
the tools of its base. So adding it, and changing it, re-check no fuzz target.
A file under `.github/review/` needs no row and no entry of its own: the
pattern `.github/review/**` of `LINT_ONLY_HAND` admits it, as
`.github/workflows/review*` admits each file of such a name directly in
`.github/workflows/`, of any type. An exact entry for such a file gives it two
classes, so lint gives the finding
`matches 2 path patterns`. `stale_base.py` imports `layout.py` and nothing
else of the package: it cannot import `keys.py`, which imports `yaml`, because
the `required` job installs no dependency.

### The shared generated files

`README.md`, `index/STATUS.md`, `index/PROOFS.md`, `index/*.tsv`,
`analyses/harness-checks/checks.tsv`, `analyses/known-issues.md` and each
`projects/<p>/README.md` are the *shared generated files*
([`paths.py`](paths.py) `SHARED`). They are rendered from the whole tree, so
every proof pull request would change them and conflict with the one that
merged before it. So the internal repository's `main` holds none of them: its
`.gitignore` lists them. No pull request of the internal repository carries
one, a release included (lint refuses it in a tree that has `tools/publish/`).
In the public repository, a release pull request carries each one exactly as
`./oft generate` renders it from its own tree (lint refuses any other bytes),
and no other pull request carries one (lint refuses it). A pull request of
either repository may delete one.
pr.yml's lint compares every other generated file (`oft generate --check
--skip-shared`). The shared files are in no check key ([`keys.py`](keys.py)),
so a render of them voids no check.

To read them, render them in a complete checkout:

    ./oft generate --shared-only

This takes about 30 s. A sparse checkout that lacks proof libraries is
refused, and the refusal names the commands that add them. Each release
renders its cut whole and commits its own copy of the files, so the public
repository's `main` holds them.

## pr.yml's jobs, and why they run as they do

Each comment in `.github/workflows/pr.yml`, which a release leaves out, states its rule. Where
a comment names a sub-heading, of this section or, on a `# why:` line, of
[docs/checking.md](../../docs/checking.md), that place holds the reasons, the measurements and the
history behind the rule. They left pr.yml because GitHub starts no run of a workflow file larger
than about 512,000 bytes: pr.yml padded to 511,865 bytes ran, and padded to 512,183 bytes it was
refused; a file of 513,432 bytes was refused, and the same file cut to 510,926 bytes ran (scratch
commits of Dispatch issue OSSV-737, 2026-11-18). Past the limit a push shows one failed run named
`.github/workflows/pr.yml` and no job starts. The plan job's step `no workflow file is over 490,000
bytes, so GitHub still starts its runs` and its twin in
[`.github/workflows/workflow-size.yml`](../../.github/workflows/workflow-size.yml) hold every
workflow file to 490,000 bytes ("The size of pr.yml", below). In the text below, "above", "below",
"this job" and "this step" are places in pr.yml, unless they follow a sub-heading's name in quotes.

### The six whole-tree jobs' checkout inputs

The base's `plan-lint-gate.sh` reports `checkout_filter=blob:none` and the sparse sets for `check`,
`controls`, `made_from` and `enroll_publish_tests` only when the base's `tools/publish/checkout_inputs.py` guard implements `checkout-inputs/1`, the
interface the script names (`--narrowing checkout-inputs/1`). The guard and its `pr_checkout.py`
helper ship together. An older base, or a public release's base without the guard, keeps today's
checkouts. A present guard that fails, implements another interface or gives any answer but
`true` stops the plan.

With that capability, `check` keeps the lint metadata projection, including every library's
`lib/dune`, `lib/Instances/`, `lib/proof.yaml`, `top-lemmas.txt` and `dependencies.yaml`, and adds
complete libraries only for its selected build units, in head and base. The base's preparation verifies both sets
before the overlay or rendering.
The overlay still keeps base statements and head proofs, counterexamples, findings and unpatched
records, including deletions. `controls` keeps tests, theories, toolchain, oft code/data, tracked
Dune configurations and their includes. Both images get the same control files. Under that
capability neither job, nor `made_from`, restores main's object store (the `git-objects-v1-` Actions
cache, 3.4 GB): each checkout is blobless and fetches the blobs of its own sparse set alone. Each
restores the store only on a base without the guard, whose checkout is the whole tree.

`made_from` discovers its selected units' inputs and cross-unit records, candidate copies and
origins from committed blobs, using the base generator's parser. It fetches and verifies that
set before the generator decides. `lint` keeps its full-scope checkout and existing changed-only
arm; the latter verifies the projection and changed files after its additions. Full-scope lint
and `whole_tree_lint` require every tracked file before their readers. `whole_tree_lint` obtains
only the guard from the base, separate from the head's lint code. `private_ids` still keeps its
complete source subject and its separate bare ref repository.

### A whole program in pr.yml

A whole program (`whole_program: true` in its `harness.yaml`) has a proof library that may list
its top lemmas in `top-lemmas.txt` and name the model in `dependencies.yaml` ("Where a fuzz
target's files live"). pr.yml reads those files, or the plan's `lemma_units` made from them, in
the places below.

`oft plan` runs in the keys job, whose checkout holds the lines of `pr_checkout.py patterns plan`
("plan: the runner and the checkout"), which leave out the proof libraries, 4.56 GB of the tree's
4.66 GB. Whether a whole program's library lists its top lemmas (the plan's `lemma_units`) is read
from the commit's git tree (`plan.lemma_units`, by `git ls-tree`), which reads no blob: the
checkout's `blob:none` filter fetches none for it, and the answer is the one a whole checkout gives.
An until-stopped statement's fingerprint hashes its unit's shape files and the model's theories
(`facts.until_stopped_lines`), which `patterns plan` leaves out: the base's `pr_checkout.py plan`
adds them to head/ where the tree holds a shape file (`UNTIL_STOPPED_READS`), and the K/N legs'
set lists them ("enroll_publish_tests", THE CHECKOUT AND ITS HISTORY).

The legs step gives a route entry the field `lemma_units`: the group's whole programs whose proof
library lists top lemmas, which the entry's Job checks on those lemmas too. The field is cut to the
checker's units, as `proof_units` is, and the entry holds it only when it names a unit. The base's
reader of the entries, main's from before OSSV-980, refuses a field it does not know, so in that
change's own merge group an entry with the field would fail every route job. No unit of main is a
whole program, so no entry of that run names a unit with top lemmas. A group of a drafted plan from
tools older than the field has no `lemma_units`, which the step reads as `""` (`// ""`). Each
hosted leg of `plan` holds `lemma_units: ""`, as it has no build unit: the check job's step `check`
passes the field to check-units.sh as `LEMMA_UNITS` through `toJSON`, which gives `null` for a leg
without the field, and check-units.sh refuses `null` (`json_units`). `LEMMA_UNITS` is JSON for the
reason `PROOF_UNITS` is: a plan without the field (`null`) is told from a job with no such unit
(`""`).

The lint job's sparse set, for a lint of the changed files alone, keeps each whole program's
`top-lemmas.txt` and `dependencies.yaml` beside the libraries' `dune` files and `Instances/`,
because lint's `top-lemmas` rule parses the list and its `dependencies` rule
(`check_dependencies`) parses the dependency file where it is on disk. The check job's set holds the
same and each library's own `lib/proof.yaml`, and check_route's preparation adds those two files of each library outside its entry: `oft
generate` and `oft check --facts-to` check the rules of the whole tree, and `rules._until_stopped`
refuses an until-stopped statement of any unit, checked or not, whose `dependencies.yaml` is not on
disk. A unit's view still holds the model only when its own dependency file names it.

The check job's work step lays the change's `dev/gateway-model/theories/` over the base, as it lays
the change's proofs, counterexamples, findings and `common/`. A whole program's proof library may name the
model ([`dependencies.py`](dependencies.py)), and the key of a unit that names it holds the change's
model, so that unit's check reads the change's model. The step refuses a symbolic link at `dev/` or
at `dev/gateway-model/` for the reason it refuses a link on the way to a folder under `projects/`:
the copy would take what the link points at.

### plan: the runner and the checkout

The plan and keys jobs' checkouts hold the lines of `pr_checkout.py patterns plan`, written into
pr.yml in their order (keys' checkout is a copy of plan's). The base's `pr_checkout.py plan` adds
each library's identity to head/, and the until-stopped reads: each unit's shape files, and the
model's theories only where a shape file exists (`UNTIL_STOPPED_READS`). It then verifies that
declared read set of head/ with those additions, in `paths` mode. `patterns plan` prints the set's
non-cone sparse patterns:
`PLAN_READS` in tools/publish/pr_checkout.py, whose comments name each group's reader, and
`PLAN_LEFT_OUT`, the library files it leaves out. plan.sh runs the guard first, so it runs in
both jobs: in the plan job's plan step before PLAN_TOOLS_ONLY stops it, and in the keys job's
before `oft plan`.

The guard refuses a checkout missing a tracked path of this set, or an addition after the step
adds them, and names the path. A wider sparse checkout passes, with the same additions. Its
base/ check is tools/ and .github/scripts/pr/ and, in a run that is not a release (`KIND`), the
tracked paths of `PLAN_READS`, in `paths` mode: base/ holds the base's own `patterns plan` lines
(THE BASE WORKTREE, under "plan: the runner and the base worktree" below).
The plan checkout runs before the base exists, so no base step can hand it patterns: pr.yml holds
the lines of `patterns plan`, so a line added to `PLAN_READS` is added to both checkouts in pr.yml.
A read that only some trees need is
added to head/ by the base's `plan` step instead, as the identities and the until-stopped reads
are: plan and keys fetch the model's files only in a run whose tree holds a shape file.

No inline reader of pr.yml's plan job reads a path of head/ outside this set from the disk. The
paths step asks the commit's tree (`git ls-tree HEAD`) whether it holds tools/publish/ and each
changed shared generated file, and the reach step asks it for the cluster-suite files under
dev/stream/bin/ that pr.yml's cluster suites table names, as for its other suites (`git ls-tree` and
`git show` of HEAD and of the base). So no queue window covers their read, and no static coverage
row of test_checkout_inputs.py names them: #4211's merge ends the plan-guard window of Dispatch
issue OSSV-276's queue holds page. The base step's diff still lists every changed path (WHAT THE
HEAD TREE HOLDS, THE COMMIT SAYS, under "plan: the runner and the base worktree" below).

### The trust boundary

The rules come from the base branch, never from the pull request.  The lint, the generator, the plan
and the check all run from a worktree of the base, and the statements they check are the base's: a
pull request contributes only its proofs, counterexamples and findings (proofs/, counterexamples/
and findings/, or in the per-project layout projects/<p>/<h>/proofs/, counterexamples/ and findings/
and projects/<p>/unpatched.yaml) and, for a release pull request, its facts.  For any other pull
request, the check renders the generated files of that tree again, with the base's tools.  One
change is judged by the tools it brings instead, and only where the base itself names it:
tools/oft/migration-pin.yaml, on the base, carries the digest of the named change's tools/ and
theories/, and the plan job compares it with this tree before anything of the change runs (see that
step, and that file).  The same file may defer a proof check to a check of record outside this
workflow, for the one tree it names, whichever tools judge that tree, where the base's
dev/stream/data/corpus-checks.tsv records a pass of every planned part at the key it has in that tree,
or on the pin's line where the base lists no such table (theorem-labs/oss-verify-proofs, where a pin
counts only in a release that the base step found, "The base of a pull request's run"; the keys
job's elsewhere step): then no check job runs, and required passes with 'checks not run here: ...'
and names those rows' runs or the pin's line. In a merge queue group at another tree whose tools/ and
theories/ are the base's and main's, each build part with such a pass row at its own key is left
out of the plan, and every other part is checked (the plan step says when). No repository secret
is used.  The untrusted compile runs in
the checker image: on a hosted runner with no network, or, in the internal repository, in a Job of
the build cluster whose pod holds no GitHub token and keeps its network, since the pod cannot take
the network away from one process (Dispatch issue OSSV-1011).  No job but
fetch-drafts and archive-drafts has more than read access to the repository's contents.  No job of
this workflow can cancel a run: none holds actions: write.  The
merge queue's cancels are .github/workflows/dequeued.yml's, whose copy on the default branch GitHub
runs ("Concurrency, and the cancel of a dropped merge queue group" says why they exist), so no text
of a change runs with that scope.  On a hosted runner the checker's containers have no network, so no token is of use
there.  draft_ids reads this run's jobs, logs and artifacts with actions: read, and checks out
nothing.  The made_from job runs the change's made_from.py files on the runner, with the base's shared
generator in place.  The runner's processes hold the job's token in every event, and the runner's
user has passwordless sudo on GitHub's hosted runners, so that code can reach the token.  The lint
job had the same exposure when it ran the made-from checks, before the made_from job.  A token with
contents: read cannot see a draft release, and a release pull request's new binaries stay drafts
until release.yml publishes them.  So fetch-drafts and archive-drafts alone have contents: write,
each calling fetch-drafts.yml, which checks out nothing and runs no script
from the tree, only a download of each of its pins, from the public address of the release that holds the file and else
with `gh release download` from the draft, and a SHA-256 check of each. Its YAML is the
pull request's own copy of fetch-drafts.yml, as pr.yml is (GitHub reads a pull request's workflows
from its merge commit). That is the boundary: only a branch of this repository gets a write token,
and its author already has write access; a pull request from a fork gets a read-only token, so
neither can read a draft for it; keys (its fork step) and archive_join say so. No job of this workflow saves a cache of anything a draft release
holds: the entries it writes, all of them in the cache_in_main job on a push to main ("cache_in_main"), are the pinned
shellcheck tarball the stream_tools job fetches ("The shellcheck tarball in the Actions cache"), whose key is that
tarball's own SHA-256; and the PyPI wheels of each hash-pinned `pip install` on required's path ("The wheels in the
Actions cache" says how), whose key is the hash of the requirements that pin each
wheel by its SHA-256: an entry for each text of tools/oft/requirements.txt a job installs, and one
for each uv pin with dev/stream/uv.lock and pyproject.toml, whose `ci` group the stream jobs
install. The cache_in_main job is the one job of this workflow that saves a cache entry: it sets cache-mode write, and
its `if:` starts it on a push to main alone. The workflow's top sets cache-mode read, so every other job reads the cache
at most. The other workflow files also set read or none at their top, but review.lock.yml, which gh-aw writes with no
top-level cache-mode, and a job of theirs sets write only where its `if:` runs it on a push, a schedule or a run by hand
(workflow_dispatch), on no merge queue branch. tools/oft/tests/test_cache_mode.py holds every workflow file to this rule
and names its two exceptions. review.lock.yml's top is one, since gh-aw has no key for it. The other, which exists in
the internal repository alone, is facts-review.yml's keep job. So, under these workflow files, no job
of a pull request's run or of a merge queue group's run saves a cache entry but facts-review.yml's keep job, which
keeps a review's conversation under facts-review/<pull request>/..., a key no job of pr.yml restores. Nothing
compiled is cached, and the
release assets are cached only by release-check.yml,
never from a job that read a draft, so a draft binary's bytes do not outlive the draft's one-day
artifact that way. The artifact widens who can read a draft binary, for one day: a draft release is
visible only with write access, an artifact to anyone who can read the repository, which for a
public repository is anyone signed in to GitHub. That is accepted: the facts already publish each
archive's SHA-256, a project held by its status pins no asset and a findings-<project> release holds
only the project a finding holds back (tools/oft/rules.py), the publishing check outside this
repository refuses any asset of a project it holds back, and the files are the ones the release is
to publish; if publishing is refused, they were still readable for that day.

Each leg of fetch-drafts is a call of fetch-drafts.yml, which GitHub runs from pr.yml's own commit
(for a pull request, its merge commit: the boundary above); a called workflow runs with the token the
calling job grants, here contents: write and nothing else.  It waits for lint: a draft binary is
downloaded, and kept as an artifact, only for facts that lint accepted (no GPL binary without its
source).  archive-drafts waits for archive_facts instead, which holds that rule without lint (Dispatch
issue OSSV-1029, P3): with contents: read and the tools the plan names for lint (its output `tools`:
the base's, or, for the change the base's migration pin names, the change's own, as lint takes
them), it runs the schema rule's clauses of rules.py's _project over each project the plan's
archive_names lists and of its _release, and fails on every error they record, copyleft or not:
_project's on each listed project and _release's on any project, harness or release.yaml, among
them those that leave unknown whether a binary is copyleft (an included fuzz target with no
harness.yaml, a library of the build image that release.yaml's image_libraries does not list); on
each fault facts.py's load recorded on a facts file it reads (release.yaml, and the
project.yaml, harness.yaml and build records of each project archive_names lists), a schema fault
among them; and on lint.py's bundle_problems over those projects' build records.  Its checkout
holds every file those clauses read (notes/ too) and tools/oft, which it runs where the plan's tools
are the head's.  A failed or skipped archive_facts stops the download.  archive-drafts and the
archive checks after it wait for no lint, and skip a draft by their own `if:`.

### What each job does

In the internal repository the Buck2 build makes the checks of these jobs too: those of `lint`,
`lint_records`, `whole_tree_lint`, `check`, `check_route`, `archive_head`, `archive_facts`,
`archive_join`, `archive_check`, `controls`, `lps_pin`, `stream_check`, `made_from`, `public_rows`,
`private_ids` and `outside_inputs`, and those of the tools' tests ("Tests", below).
No label, plan or path rule chooses one there: each run asks for every check, and takes the result of
one whose inputs did not change from the build's cache. The jobs below still decide the merge. The page
that "Tests" names for the test targets gives the target of each check.

- `plan`: the base, which tools judge this change (the pin, above; its plan step stops at that
  answer, PLAN_TOOLS_ONLY), whether the change can alter what `oft lint` finds when run with the
  change's own tools, whether it touches an input of the controls, whether it touches what the
  tools' tests read, and the paths under dev/stream/ it touches
- `keys`: the parts of harnesses to check (oft plan, from the plan job's tools, for this change's
  kind): each part whose content key (tools/oft/keys.py) differs from its key at the base (none for
  a push to main on theorem-labs/oss-verify-proofs, which release-check.yml checks); the planned
  binaries in a release that a read-only token cannot see (a draft), and which group needs each;
  the legs of check and of the route jobs ("keys")
- `lint`: the repository's rules (tools/oft/README.md), from the tools the plan job named: every
  rule over every file of the change's tree for a pull request into a base other than main and for a
  push with no base to compare with (the base step says which); for a change into main (a pull
  request into main, a merge queue group, a push to main) the same, except that the per-file text
  rules read only the files the change touches (--changed-only), or every file when it touches a
  fact (but CHANGELOG.md), a finding's finding.yaml, a build record, a project's NOTICE, a
  .gitattributes, tools/oft/lint-exceptions.yaml, tools/oft/third-party-proofs.yaml or a licence
  text lint pins (LICENSES/anthropic-proofs-LICENSE, -LICENSE-MIT and -NOTICE, and
  LICENSES/coq-community-huffman-LICENSE); and a proof file of a
  unit with a licence record keeps Anthropic's copyright line (the strip check, Dispatch issue
  OSSV-451).  These two each run after a failed one of them, so each reports its own result.  A
  pull request or a merge queue group whose lint reads every file lints in four legs, each a part
  of the lint, and the strip check runs in the first ("lint: each check's own result", THE PARTS)
- `lint_records`: lint's other checks, beside it, so that each job holds at most 180 s of work: the
  findings ledger over the change's history (oft ledger; the tip's whole history for a push with no
  base to compare with); in a pull request's run and a merge queue group of the internal
  repository, the base's name scan over every file whose bytes in the release this change changes,
  by the release gate's scanner and the table beside it (dev/stream/bin/ossv-binscan) and the
  release cut's own plan of each side (tools/oft/release_tree.py), which fails where this change
  needs either and the base lacks it, takes the 1-second path in a pull request's run (no cut and
  no scan) for a change whose every path the release cut's plan neither carries nor reads, fetches
  a blob the checkout lacks in one request, and on a push ends at its test of the event, after its
  clock (OSSV-276's architect, 2026-11-27, and Dispatch issue OSSV-998) (these two each run after
  a failed one of them); and last, generated files equal their rendering, except the shared ones
  (tools/oft/paths.py SHARED), which no pull request carries: `./oft generate --shared-only` renders
  them in a checkout, and a release renders its own copy; and the public review workflow's generated
  files: the step holds .github/aw/actions-lock.json, which gh-aw reads as its cache of each action's
  commit SHA and writes back unchanged, to the bytes whose SHA-256 lint-render.sh pins, downloads
  gh-aw v1.4.8 pinned by its SHA-256, compiles .github/workflows/review.md with `--strict` in a copy
  of the change's .github folder, and fails unless review.lock.yml and .github/aw/actions-lock.json
  equal what it writes and it writes no other file (the step runs the base's copy of lint-render.sh
  where that copy holds the pin of actions-lock.json, and the head's copy where it holds none, as
  main's copy before the compile: so the pull request that brings the compile checks itself, and once
  main holds it a change cannot move a pin with the file the pin guards; a move to another gh-aw
  version or another action SHA changes the pins in one pull request and the compiled files in the
  next)
- `tests`: the tools' own tests (tools/oft/tests), at this change, on 16 CPUs in three legs of one pool of
  processes, one per group of a module's test classes, part of a heavy class or class alone
  (tools/oft/tests/parallel.py, by tools/oft/tests/class-times.tsv), on every file but the proof
  libraries, of which it keeps zlib's shared contracts ("tests", THE CHECKOUT), the whole-tree lint
  test skipped.  It is a slow test job, which no pull request of this repository starts ("What runs
  where", and THE TOOLS' TESTS under its path rules)
- `whole_tree_lint`: the whole-tree lint test (test_this_repository_is_clean) alone, in four parts
  (the cross-project part and three groups of projects), each on the whole tree and 16 cores, in
  every run that starts the slow jobs whole: a merge queue group, a push to main that no merge queue
  run checked, and every pull request of theorem-labs/oss-verify-proofs; tests and
  enroll_publish_tests run beside it there.  On a pull request of this repository it starts by its
  path rule
- `enroll_publish_tests`: the enrolment and the publishing tools' tests, tools/enroll/tests and
  tools/publish/tests (where the tree has them), in one pool dealt to 28 ordinary sixteen-CPU legs and one
  hosted four-core capability leg by the classes' measured seconds, beside the tests job. It is a slow test job too,
  where the tree has either folder ("What runs where")
- `fetch-drafts`: each draft binary once, checked against its pin, as an artifact of its own, after
  lint passed (skipped when there is none)
- `draft_ids`: when fetch-drafts ran, each draft binary's artifact id, from the log of the
  fetch-drafts leg of this attempt, whose artifact may be of an earlier attempt of the run, checked against the run's artifacts, for
  the check jobs.  While a leg's success is not listed yet, it reads this attempt's jobs list again,
  10 s apart, at most 6 more times: the last read is the first that begins 60 s or more after the
  first one began.  A fast job, on the check's path.  Its 5 minutes hold the reads of the logs of 256
  legs, about 46 s, or, for an error's text, those of every attempt's jobs: 210 s for 343 jobs in each
  of two attempts
- `check`: the planned parts in up to 20 jobs, 20 at once, on a hosted runner (in the internal
  repository the counterexamples and findings alone: there the route jobs, named check <n>, check
  each job's build parts as Jobs of the build cluster, and this job is named runner <n>): fetch (a
  draft from the artifact of its id), build, every proof through its wrapper with its assumptions
  against the allowlist, counterexamples, findings on the unpatched binaries.  A change that is not
  a release is checked on a worktree of the base that takes only the change's proofs,
  counterexamples and findings (in either layout), its projects' `unpatched.yaml`, its `common/` and
  its `dev/gateway-model/theories/`, with its generated files rendered again by the base's tools, and
  the base's tools run the check, so only those can change a key.  Its limit, 345 minutes, is its
  longest finished run of 30 days, 341.52 minutes, rounded up to the next 5, which an answered ask of
  Dispatch issue OSSV-276 approved (b2d75625-e070-47d7-9e71-06b61668320a).  A route job's limit, 430
  minutes, is 60 for the queue, 345 for the Job and 25 more (comment bb8eff6c on Dispatch issue
  OSSV-1099): 350 would leave the queue and the Job 325, less than the longest run, 347.93 minutes
- the archive jobs (archive_head, archive_facts, archive_join, archive-drafts, archive_check):
  archive_check, one job a leg, gives the base's tools' verdict first where archive_base is true,
  then the judging tools', which can add a failure and never remove one:
  tools/enroll/README.md, "Which job runs which code"
- `controls`: tests/: positive controls pass and negative controls fail, in one hosted four-core
  job. Three no-network containers run `tests/check.sh --part build+controls`, `--part mutate:0/1`
  and the scripted halts controls side by side. Both pinned checker images pull beside setup.
  The reach step starts the job by one input rule in both a pull request and its merge group ("controls").
- `lps_pin`: a change to release.yaml, toolchain/, theories/, Buck2's local configuration (.buckconfig
  with the suffix .local) or buck2/python/image/, against the model and the checker, runner and test
  images this repository pins: release.yaml's semantics.commit, cut to
  toolchain/lps-core.paths and hashed as the image build hashes it, is
  toolchain/checker.Dockerfile's LPS_TREE_SHA256; the checker and runner images release.yaml names,
  and the test image that tests_image of Buck2's local configuration names, were built and attested
  by images.yml on main; a change that moves the checker image (a repin)
  moves it to one built from this change's build definition (the rollback rule), holding the opam
  packages and the model it pins, one that moves the runner image, in which every
  counterexample and finding runs, to one built from this change's toolchain/runner.Dockerfile and
  tests/toy/, and one that moves tests_image to one built from this change's buck2/python/image/;
  and this change's theories/, when it or the checker image moves, compiles in that
  image.  It holds tools/oft/model.yaml and a project's or a harness's own model too
  (docs/checking.md, "A project or a harness at its own model").  It waits for the plan alone and
  reads no hold, where the controls skip a draft, so a draft
  runs it too: a theories/ change no job compiled is a failure, never a pass with everything
  skipped (Dispatch issue OSSV-440).  Each image's attestation step runs `gh attestation verify`,
  with three tries, and fails the job on its own; the job pulls the checker image only in the
  steps that need it, after the manifest step ("lps_pin")
- `stream_check`: dev/stream/, the OSS Verify stream's operational tools (dev/stream/README.md),
  once a run, in two legs: leg check their own check (the stream tools' own checker with
  --require-tools, over the paths under dev/stream/ this change touches, which plan found), and leg
  collection the collection of the change's tests, the count of bin/ and the entry
  points ("stream_check").  It starts in every run but a draft where the base's tree lists
  dev/stream/, on the plan's answer stream_tools.  It deploys nothing: a box takes a
  merged commit itself.  dev/stream/ is in no part's key (keys.checker reads tools/ alone), so such
  a change plans no proof
- `stream_tools`: the tests of dev/stream/tests, but the files that read the whole tree
  (stream_whole_tree_tests'), in thirteen legs on the 4-core runner, each leg the share of the cases
  that the pytest plugin leg_share deals it, leg 0 the groups LEG_GROUPS names alone
  ("stream_tools: the tests step").  A slow test job, on the plan's answer stream_tests
- `rekey`: rule D11, on a pull request and a merge queue group, after the plan: keys.checker of the base
  (by its tools) and of the head (by the base's tools and by the change's own), all in the job
  summary; when a head id differs from the base's, a merge into main here fails unless the file
  .github/rekey-window in the base's tree reads `open` (an announced re-key window; a missing file
  is closed), and a change that also adds, edits or deletes that file fails whatever it reads
- `release_window`: the release window (OSSV-122), on a pull request and a merge queue group, after
  the plan alone (so a draft runs it too): while the tag ossv/release-window exists, a merge into
  main here fails when it changes a path that only a platform release may change (the base's
  tools/publish/overlay.py platform_drift) or when its head's .github/rekey-window reads `open` (the
  two windows must not be open together); it prints the state of both windows on every run
- `stream_outside_tests`: the test files of dev/stream/bin/, dev/stream/branch-refs/ and
  dev/stream/budgetwit-layer2/ (dev/stream/tests/outside_tests.tsv), in seven two-CPU legs, beside
  stream_tools and with its condition: a slow test job
- `stream_whole_tree_tests`: the test files of dev/stream/tests that read the whole tree
  (STREAM_WHOLE_TREE_TESTS), on ubuntu-24.04, with stream_outside_tests' condition (plan's
  `stream_tests`), since one of them reads every code file of the repository ("stream_whole_tree_tests")
- `cluster_tests`: the test files of dev/stream/bin/ that stream_outside_tests
  leaves out: the build-cluster runner's and the Lean build's (one process of each can take more than
  900 s) and the N6 driver's, each split by test over its own legs of a matrix, each leg's share over 4
  processes on the 4-core runner but for two cases that run alone.  A slow test job: every leg of
  every file the head tree holds, where the slow test jobs run
- `made_from`: made_from.py --check, each made-from record against its generator, after the plan, on the
  matching four-CPU pool or hosted fallback in a leg a unit, each on its unit's committed input closure described above, and a
  leg for the tests of dev/licence/ ("made_from").  A slow test job: where those
  jobs run, it checks every unit whose head tree holds a made-from.tsv under its proofs/provenance/,
  each strict where the change touches its proofs/provenance/ or its images/dune, or can move every
  record, and proofs only otherwise ("The reach step: the made-from records").  A strict unit
  fails on exit 3 (the record names no path twice, and every row that differs is one a run gives
  again, for a file that the record holds in no row of another kind), as on exit 1.  For a
  proofs-only unit exit 3 is a warning, and the job checks such a unit only when the plan's hold is
  none.  Exit 7 (the unit's build record states a count of its Rocq files that the tree does not hold) fails
  every unit, proofs only too: a pull request that adds or removes a .v file in such a unit edits the count in
  the same pull request
- `corpus_rows`: dev/stream/data/corpus-checks.tsv, rule 8's table of whole-corpus checks: every
  row this change adds is recomputed by the BASE's copy of the stream's rows check (the key at the
  commit the row names, by that commit's own tools, and the build-cluster job of each `pass` and
  `fail` row, whose outputs must read as the row's result, with that job's own request
  saying which unit it checked and which run staged the tree it was given), and a row the base
  already has may not be changed, reordered or removed.  It runs when plan says the change touches
  that one file and only then, on a pull request and a merge queue group alike (it checks the
  change's own files, so the fast filter leaves its routing as it is: "What runs where"), waits for
  the plan alone (a draft runs it), and signs in through Workload Identity as the rows check's own
  account
- `public_rows`: the base's tools/oft/tests/public_before_hold_rows.py, after the plan, with this commit's whole
  history and the job's token: each row of tools/publish/public-before-hold.tsv (the fuzz targets a
  public release carried before their project's hold) against the public repository's release and
  the hold's merge into main, when the change touches that file and the head tree holds it, and only
  then
- `private_ids`: the private-commit rule on the real refs, after the plan, in a merge queue group alone,
  when the change touches a file of the rule, the job or its route, and the head tree holds
  tools/publish/fetch-refs (tools/publish/README.md, "The private_ids job")
- `unread_tables`: the numeral-table ratchet of dev/stream/bin/ and its baseline test, by the base's
  copies (R6 of Dispatch issue OSSV-299); after the plan, on every pull request that is no draft and every
  merge queue group of the internal repository (docs/checking.md, "unread_tables").  It checks the change's own fuzz
  targets, so it is a fast job, and the fast filter does not stop it ("What runs where")
- `outside_inputs`: the base's tools/enroll/ci/ledger-pins (each none row of
  analyses/failure-handlers/failure_handlers.tsv names its project's library pin), after the plan,
  on a sparse checkout of what it reads, and no code of the change, when the change touches a
  projects/<p>/project.yaml, a file of analyses/failure-handlers/ or ledger-pins, or runs in full
  (the reach step), and in every run that starts the slow jobs, where the head tree holds
  tools/publish/, and only then (it checks the change's own inputs, so the fast filter leaves its
  routing as it is: "What runs where"; tools/enroll/README.md, "pr.yml's outside_inputs job",
  gives what it reads).  enroll_publish_tests runs the tools' tests that read those files
- `gateway_scripts`: the model gateway's scripts, after the plan, on a sparse checkout of what they
  read: changes/gateway-proofs/hand_copies.py check of the unit's hand-kept copies, and the tests of
  changes/gateway-proofs/ and changes/gateway-premise/, when the change touches what they read or
  the job (the reach step), and only then (it checks the change's own files, so the fast filter
  leaves its routing as it is: "What runs where")
- `required`: fails if anything failed, or if the plan named harnesses and none was checked, or
  named the controls, the LPS pin check, the stream tools' check, the cluster_tests
  job's tests, the made-from records' check, the public-before-hold rows' check, the corpus table's
  rows check, the private-commit rule's check on the real refs (private_ids), the outside inputs'
  check (ledger-pins), the gateway's scripts or the archive jobs and
  they did not pass, or if
  whole_tree_lint, enroll_publish_tests, stream_outside_tests or
  stream_whole_tree_tests did not pass where its condition started it or ran where it did not, or,
  on a pull request or a merge queue group, if rekey or release_window did not pass, or if the
  numeral-table ratchet did not pass on a pull request or merge queue group of the internal
  repository, or, on a pull request of theorem-labs/oss-verify-proofs, whose main has no merge
  queue, if the base branch has moved, since this run was built, in a path
  the checks read from it (tools/oft/tests/stale_base.py); on theorem-labs/oss-verify-proofs, where
  it is the status main's ruleset requires, also when a pull request's base is not main.  When it
  fails it names each failed test and its job, from the logs of this run's failed jobs, where the
  test jobs write them (actions: read, for this run attempt's list of jobs and those logs, and no
  other run's)
- `main-gate`: the status a main that merges through a merge queue requires, of a pull request into
  main, of each queue group and of a push to main: required passed (skipped, under another name, on
  a pull request into any other base, where required is the verdict)
- `queue_run`: a push to main only: the merge queue runs of this workflow that passed main-gate on
  the very commits pushed, each made on that commit's parent, if every commit has one (below)
- `cache_in_main`: on each push to main, whatever files it changes, once lint has passed or where
  queue_run found that the merge queue checked the push: the PyPI wheels the jobs' installs take out
  of the Actions cache and the shellcheck tarball stream_tools takes out of it, each saved in main's
  scope where main has no entry under its key, so that the runs after the push find them; and in
  that run the case of dev/stream/bin/test_ossv_n6.py that installs tools/oft/requirements.txt from
  PyPI for each image's Python.  It is the one job of this workflow that saves a cache entry
  (cache-mode write).  It judges nothing, and required does not wait for it.  It starts on no pull
  request and in no merge queue group: in a group cluster_tests runs the case, and required judges it

### The order of the jobs

After queue_run (which a pull request and a merge queue group skip at once), plan runs first: it is
the router, which decides once, for every job, the base the change is judged against, whether the
change is routed by its paths, which tools judge it, and which jobs its paths reach; every other job
waits for it, and lint takes its base.  keys, which runs oft plan, waits for plan alone, and only
check, check_route, check_route_restarts, fetch-drafts, draft_ids, archive_join and required wait
for keys ("keys").  check (which compiles the change's proofs) and fetch-drafts
wait for lint as well, so a proof is compiled, and a draft binary downloaded, only for facts lint
accepted, and check waits for draft_ids when a group needs a draft.  The other jobs that run the
change's code (tests, whole_tree_lint, enroll_publish_tests and controls, which run its tools' tests
and its tests/check.sh, lint_records, whose render runs the change's generator, the stream jobs,
cluster_tests, made_from, public_rows, gateway_scripts, rekey,
unread_tables) wait for the plan alone and start beside lint, as outside_inputs, which runs no code
of the change, does; archive_check,
whose legs give the base's tools' verdict too, waits for the plan and its chain, archive_join and
archive-drafts, which runs no code of the change and waits for the plan, archive_join and
archive_facts.  None waits for lint (Dispatch issue OSSV-1029, P1 to P6): no code of a pull request
that is no draft runs before the plan job's step `each changed path is one this kind of change may
touch (lint's paths rule, by the plan's tools)` has accepted every path it changes,
except, for the change the base pins, the tools the pin names, which the plan job runs to count what
they read of this tree, and the keys job to plan it.  That step applies lint.check_changes' clauses on each path
of changed.txt (its kind, theories/ and toolchain/, the shared files) for the run's KIND, with its
messages and the tools the plan step names for lint (its output `tools`: the base's, or the pinned
change's own, as lint takes them), right after the plan step, and fails plan on a refusal, so that
no job after plan starts.  A draft skips it: after the plan it runs only the jobs that run on
drafts (keys, lps_pin, corpus_rows, release_window, archive_head, archive_facts and archive_join), which
never waited for lint, and required (`if: always()`) and main-gate, which judge it; every other job
skips a draft by its own `if:` ("Drafts, the label check and do-not-merge").  check_changes' clauses
on a deleted finding and its unpatched pins, and _fixed_evidence, stay lint's alone.  Whether a
release's shared generated file is its render stays lint's alone too: plan's checkout leaves out the
proof libraries, and nothing renders without them.  archive_facts holds the copyleft rule for
archive-drafts, by the plan's tools as well ("The trust boundary").  A change lint refuses still
runs those jobs, at the cost of their runner minutes, and fails required, whose collecting step
judges lint after them; required's verdict steps after that step run after a failed lint too
(`!cancelled()`), so a red run still names each of their jobs that did not pass; after a failed
plan they skip, and required names the plan's failure.  pr.yml runs as the change has it, as GitHub
runs any pull request's workflows (a pull request from a fork gets a read-only token whatever it
says), so a change to it needs a reviewer's eye before its run is trusted; the local actions it uses
and the scripts its steps run (.github/scripts/pr/) come from the base, as the tools do: a GitHub
App can change .github/actions/ and .github/scripts/ with the Contents permission alone, and pr.yml
only with the Workflows permission as well, so a pull request's own copy of an action or a script
would decide its own verdict.  So a change to an action or a script takes effect for the pull
requests after it lands; lint-render.sh alone runs the head's copy while the base's copy holds no
pin of actions-lock.json (`lint_records` above).  Until a change lands, a step still gives the base's copy
the variables that copy reads.  A push to main is decided by its own
change, as every other run is (below), unless merge queue runs of this workflow already passed each
commit it pushed, when the push reuses those runs instead (queue_run, below); weekly.yml checks
every committed proof and finding after each release.  On theorem-labs/oss-verify-proofs a push to
main checks no harness, since release-check.yml, whose jobs run in that repository alone, checks
there what that push changes, on that commit alone, and a second check of the same parts would say
nothing more.  A merge queue group is the commit main becomes, and is checked as a push to main is
in any other repository: its harnesses too.

### A push to main that merge queue runs checked

A main that takes commits through a merge queue moves, when a group passes, to the very commit that
group's run tested: the same SHA (measured on one pull request: its merge queue run tested a commit,
which main then became, and main's push run checked the same commit again for 77 billable minutes).
That merge queue run is that commit's CI, and it judged exactly that commit's change: a group
commit's one parent is the queue's base. So when every commit the push brings, from main before the
push to the pushed commit by one parent each, has a merge queue run of this workflow that passed
main-gate on that commit and was made on that commit's parent (queue_run finds them all), the push
run checks nothing again: queue_run skips plan, lint and every job after them, while required and
main-gate still run, as they always do, and pass by naming those merge queue runs (required's step
for it).  A queue that merges several groups in one push (the ruleset's max_entries_to_merge) brings
one such commit per group, each on the one before it.  What this repository's CI says of such a
commit is then queue_run's conditions alone: never loosen them.  Publishing is decided elsewhere:
release.yml publishes any tag on a commit of main, whoever pushed it, and reads no pull request,
review, CODEOWNERS or check run, while the public repository's tag rulesets decide who may create a
v* tag; neither is a run of this workflow.
Any other push (one with a commit no merge queue run passed on its parent, as a push past the queue,
or one to a main with no queue, as on theorem-labs/oss-verify-proofs) is checked by its own diff, as
below; on theorem-labs/oss-verify-proofs its harnesses are left to release-check.yml (above).

queue_run's comment in pr.yml states the rule.  The rest of that comment, moved here word for word
so that pr.yml stays under its size limit ("The size of pr.yml"): `checked` is true only when every
commit the push brings to main, walked back from the pushed commit by its one parent until main
before the push, has a merge queue run of this workflow for that very commit that ended with
main-gate passed and whose group was made on that commit's parent in main's own queue (the queue
names its branch gh-readonly-queue/main/pr-<n>-<base>, with the group's base at its end).  A queue
merges up to max_entries_to_merge groups in one push, each group's commit on the one before it
(measured: one push brought the commits of two groups, each passed by its own merge queue run), so
together the runs judged everything the push changed.  A push with a commit no merge queue run
passed on that commit's parent (one past the queue), a merge commit, or a call that fails leaves
`checked` false, and the push is checked by its own diff; so does a walk that has not reached main
before the push after 20 commits, more than a queue merges in one push (it also stops a push whose
`before` is no ancestor of the pushed commit, a rewind or a force push, which only a ruleset bypass
can make).  A merge queue run still running is waited for: when no run of a commit counts and one
of them has not completed (queued, in progress, waiting, requested or pending), the step lists that
commit's runs again every QUEUE_EVERY seconds (30), at most QUEUE_WAIT_READS times (6) for the
whole push, so 180 s at most.  A run still running then counts as none.  A read that fails while
the step waits gives no answer, and the wait goes on.  GitHub marks a group's run completed a
second or so after its last job, main-gate, ends (run 45063856269: main-gate at 20:54:32Z, the run
at 20:54:33Z), and a push whose step read the list before that was checked again in full.  The
180 s fit this job's 5 minutes: over its 58 attempts in the last 60 push runs (read 2026-11-22) it
took at most 13 s, median 6 s (Dispatch issue OSSV-909).

### What a run is judged by

Every other run is decided by its own change: a pull request by the diff from its base, a merge
queue group by the diff from the queue's base, and a push to main for which queue_run found no merge
queue run by the diff from its base ("The base of a pull request's run").  So such a push that
changes only CHANGELOG.md plans no harness and lints that one file by the per-file rules (and the
tree by the rest).  The jobs that run whole suites run whatever the change in a run that starts the
slow test jobs whole, except controls: an internal merge group uses its input rule. A pull request
of this repository starts none of them ("What runs where"). A push with no base to compare
with (one that made main, or whose base cannot be fetched: the base step) is a change of every path,
which also plans every part.  A run's verdict
rests on its own checks of its own change against the base it names, with one exception, which
queue_run bounds: in a push run whose jobs queue_run skips, required passes on the merge queue runs
that checked each commit of that push, once, against that commit's own parent.  It is the only run
whose success rests on other runs' checks. Such a push's diff from main before it is everything that
push changed, whether it came through the merge queue or not; a push whose base's run failed is
still judged on its own change, and that failed run stays failed. On theorem-labs/oss-verify-proofs,
which has no merge queue, release-check.yml checks what each push to main changes
(its header says which); weekly.yml checks every committed proof and finding from nothing after each release.

The job `required` has no condition that skips it, and main-gate none but a pull request into a base other
than main, since a skipped job reports success: there main-gate is skipped under another name (its
job says why).

### The pull request events

A pull request runs on opened, synchronize, reopened and ready_for_review, and not on `edited`.
GitHub sends `edited` for a new title or description, which changes nothing a job reads, as well as
for a new base, and a workflow's `on:` cannot tell them apart, so every edit started a run.  That
run could only restate the verdict of the run that checked the head; when that run was still
checking, the restate ended cancelled, and the merge queue then read the head's newest run, which
had no main-gate verdict ('Required status check "main-gate" is expected'), until someone re-ran it
(twice, on 2026-10-26 and 27).  A new base starts no run either, and that fails closed: main-gate
judges the base the run's event named, so a pull request made green against another branch and then
retargeted at main has no main-gate on its head ('Required status check "main-gate" is expected')
until a push, or closing and reopening it, runs it against main (the base step then also requires
the merge commit to be on main).  A pull request retargeted from main to another branch keeps the
verdicts it earned against main; that branch's own rules decide what they are worth there.

The `pull_request` trigger takes the default list of event types and `ready_for_review`; not `edited`
(the paragraph above) and not `labeled`.

### Drafts, the label check and do-not-merge

A pull request's check jobs, the matrix of proof checks (on 16-core hosted runners; in the internal
repository the counterexamples and findings there and the build parts as Jobs of the build
cluster), and the fetch-drafts legs that feed them run only when the pull request is not a draft
and carries the label `check`: the plan job's hold step reads both from the pull request as it is
when the step runs, and answers `draft`, `label` or
`none`.  On a draft (`draft`) lint and lint_records do not run either, and neither does any job that
waited for lint before Dispatch issue OSSV-1029 (tests, whole_tree_lint, enroll_publish_tests,
controls, stream_tools, stream_outside_tests, stream_whole_tree_tests,
cluster_tests, made_from, public_rows, private_ids, archive-drafts, archive_check, outside_inputs,
gateway_scripts,
unread_tables, rekey), nor stream_check: each waits for the plan (archive-drafts and
archive_check for their chain as well) and skips a draft by its own `if:`, which holds
`needs.plan.outputs.hold != 'draft'`, and required judges each as skipped, but rekey: its step
passes a rekey that succeeded as well.  keys runs on a draft, as its steps did in the plan job, so a
draft's plan and drafts are known.  A draft's pushes are not the head that merges, and marking it
ready for review runs this workflow again in full.  Without the label (`label`), a proofs-only unit
(made_from_proofs) starts no made_from job either.  Of the two repositories' pull requests, those of
theorem-labs/oss-verify-proofs alone start that job; their base has no checkout guard, so the
dev/licence leg starts in every run, and the job then runs with its held legs ("The reach step: the
made-from records").  The
author adds `check` when the head is final and then re-runs the head's run (gh
run rerun) or pushes. When the plan named harnesses and check was held, required passes on a pull
request into this repository's main with the summary 'checks skipped: ...', since the merge queue
group, never held, checks the change in full before it merges; into any other base, and on
theorem-labs/oss-verify-proofs (no queue), it fails ('planned checks not run at this head: add the
label `check` and re-run all jobs').  A draft is read the same way: required passes on a draft into
this repository's main ('lint skipped: a draft ...'), since a draft cannot enter the merge queue and
the group lints it (and runs every other job) before it merges, and fails into any other base ('a
draft: ... mark it ready for review').  Re-running only the failed jobs does not re-run plan, whose
hold step reads the label.  There one route accepts a check held for the label (never a draft):
the queue check's evidence comment.  The queue check posts it as its App's bot
account only after every one of its checks passed for this head; its first line is exactly `<!--
vm-evidence head=<the head's full sha> mode=checklog -->` (required also takes the modes `pvc` and
`xh` there, which the queue check does not post).  A re-run of this job then
passes and names that comment.  required checks the comment, not the VM check it reports.
Because the comment is posted only after those checks passed, a marker left by an earlier attempt at
the same head still counts.  A marker for another commit, by anyone else, or not on the first line,
counts for nothing.  Measured over 21-27 October: 79865 16-core check minutes, 46332 of them on runs
later cancelled, and 8904 on draft pull requests into main.  The label `do-not-merge` (a rehearsal's
or a pipeline test's facts pull request: enroll.yml's publish job puts it on) makes required fail
while the pull request has it, into any base, and with it main-gate: the same hold step reads it
(`do_not_merge`), and required's last step fails on it, after every check of the other jobs'
results, so a failed job still shows as its own failure first.  A draft marked ready for review runs
this workflow again, and the label still fails it.  The label only makes a pull request safer;
enroll.yml puts it on only for the label statements-rehearsal on the oss-verify pull request, which
only a member of theorem-labs or one of its Apps can put there.  A merge queue group and a push are
never held and carry no label.  A label, `check` or `do-not-merge`, starts no run of this workflow:
a run for a label would be the head's newest run, and the merge queue reads that run's main-gate,
which a run that checks nothing cannot honestly give (the paragraph above).  So a label put on or
taken off counts from the pull request's next run, whose hold step reads it: re-run all jobs of the
head's newest run, or push.

### Checks of record outside this run

The same evidence answers for a merge queue group, which is never held, when four things are
measured, not assumed (the keys job's elsewhere step).  First, every path of the group's diff from
its base is one whose change the parts' keys already hold or that no check opens
(plan.paths_a_check_reads says which, and is the authority); a statement, theories/, toolchain/,
.github/, release.yaml, dune-project, a counterexample, a finding and a projects/<p>/unpatched.yaml
are not among them, and each leaves the group its checks.  Second, every pull request of the group
carries that marker for its own head now, changed since by nobody but the App. Third, every part the
plan marks for checking is a unit's build whose content key at this group head, by the base's tools,
is the build key the pull request's comment recorded for that unit at its check of record (`<!--
vm-evidence-key unit=<project>/<harness> key=<64 hex> -->`); a key holds everything that part's
check reads, its proofs folder included, so equal keys say that nothing it reads moved between the
two trees -- that, not the paths, is what makes the skip safe.  Fourth, every marker names the
checker its check of record ran under, on its own `<!-- vm-evidence-checker id=<64 hex> -->` line,
and that id is keys.checker of the tree this run checks: a key says nothing about the tools that
computed it, and on 2026-11-06 a lane posted markers whose keys were computed with main's tools
while its build-cluster runs had executed the pull request heads' older tools, from before #2109 moved
keys.checker, so the keys matched although no run had used main's checker (the OSS Verify lead,
2026-11-06 18:10Z).  Then the check jobs would compile the same proofs against the same statements
with the same checker, for the same answer: no check job and no fetch-drafts leg runs, and required
passes with 'checks not run here: ...', naming a comment per pull request (the OSS Verify lead,
2026-11-01: a re-check of unchanged proofs is forbidden).  Anything else -- another path, a pull
request without the marker or with an edit by someone else, a planned counterexamples or findings
part, a unit with no key line, a marker with no checker line or with another checker's id, a read
that fails -- leaves the group its checks.  A unit whose key moved is the one answer that leaves the
group nothing: when the pull request that recorded it is the entry this group's branch names, the
plan job fails, so the queue takes that entry out for its owner to measure it again, rather than
hold every entry behind it for a check of a tree nobody measured; an earlier entry's moved key
leaves this group its checks, since a failing group takes out the entry its branch names and no
other.  A pull request that is no draft is judged by the same four, as a group whose one entry it
is: its own comments for the head its merge commit merges, and the plan's keys over that merge
commit; a key that moved there leaves it its checks (no queue entry to take out), and a draft is
left as it was.  A change that moves keys.checker leaves the group its checks.  When the markers do
not stand, a planned unit of the plan's `cluster`, which no hosted job can check in time, fails a
group's keys job before any check job starts; a queued pull request's run leaves it to its group.
required reads one pair for both changes whose checks are of record elsewhere, this one and the
pinned tree's deferred check: keys' `checked_elsewhere` and its note.  The elsewhere step's text is in
`.github/scripts/pr/plan-elsewhere.sh`.

Two more conditions hold beside those four.  The group is routed by its paths, so changed.txt is its
diff from its base (github.event.merge_group.base_sha, or the first parent of a pull request's merge
commit).  And keys.checker of the tree this run checks is its base's, both by the base's tools: a
change is not judged by its own checker, the one its markers name, so its route is the migration
pin.  plan.paths_a_check_reads runs by the base's tools and its docstring is the list; the key
comparison catches any change to a path whose id a key holds.  The step reads a group's entries
from the queue branch, which names the last one (gh-readonly-queue/main/pr-<n>-<base>), and from the
commits from the base to the group's head, each of which names its own, `(#n)` at the end of its
first line: the commits must name as many pull requests as the group has commits, and the last
must name the branch's.  That is two API calls for a group, where the association API takes one for
each commit.  One text, between `# vm evidence` and `# end of vm evidence`, reads every marker; the
elsewhere step and required's acceptance of a check held for the label hold it word for word.
plan.vm_evidence_keys compares the keys, with the base's tools.  A content key holds the unit's own
files, every proof library its check may read, theories/, toolchain/allowed-axioms.txt, its
project's rows, the images and the checker.  plan.vm_evidence_checker reads the checker id with the
base's tools, from the checkout the plan keyed; a marker with no checker line, with more than one,
or with another id leaves the group its checks.

A pull request's run reads its markers too: #1478 was proved on the build cluster, and its run otherwise
checked it again for two hours.  A full check of an entry whose key moved would hold the queue for
every entry behind it: #613 held six approved pull requests for three hours on 2026-11-01, and the
OSS Verify lead ruled that day that the entry's owner measures it again at its new head and queues
it again.  A group that fails takes out the entry its branch names and no other (GitHub's "Managing
a merge queue").  A unit of the plan's `cluster` is one that pack.cluster_units says no hosted job
can check in time: a queued pull request's run moves it out of plan.json (plan.drop_units) into
`cluster_skipped`, with its route, and in any other run the check jobs check it. The pinned tree's
deferred check stands on the pass rows of the base's dev/stream/data/corpus-checks.tsv, each
recomputed by the corpus_rows job before it merged, and not on the pin's own line. Where the base
lists no such table (theorem-labs/oss-verify-proofs), the pin's line is the check of record, for the
release that the pin came with and for no other change ("The base of a pull request's run"). A change
to the pin alone does not require a code owner's approval.

### Concurrency, and the cancel of a dropped merge queue group

A pull request's runs share one group, `pr-<number>`.  A push (`synchronize`, and `opened` for the
first) cancels the run in progress there, which checks a head nobody will merge.  A reopen and a
mark of ready for review carry no new head commit, so cancel-in-progress is false for them: the new
run waits for the run in progress instead of killing it (GitHub keeps at most one pending run per
group, and a later push replaces the one that waits). Measured on this repository over 2026-10-24 to
31: of the 28 runs cancelled on their own head (221 runner-minutes), a reopen or a mark of ready for
review cancelled 17, 175 of those minutes, and 8 of the 17 were the run the merge needed, the pull
request having merged at that same head; one of the 8 lost 47.9 minutes of check (pull request
#245). Waiting costs runner time rather than saving it: the waiting run checks the head again from
the start, and while it waits the base may move (which its own stale base step refuses on a pull
request of theorem-labs/oss-verify-proofs). What it buys is the verdict and the wall clock: in that week, the run
that was cancelled was the one the merge was waiting for.  A reopen can bring a new merge commit,
though, and then the run in progress is the one that cannot merge: on #2872 the run of a second close
and reopen, on a merge commit on main's tip, waited 9 minutes behind the run of the first, which
checked an old merge commit ("The base of a pull request's run", below); the plan job's base step
fails such a run before its lint starts.  One case this does not cover: a pull
request pushed to while it was closed gets no `synchronize`, so its reopen is the first event of a
new head and waits behind a run of the older head. A push to main and a merge queue group each have
a run of their own that no other run cancels, keyed by the branch and the commit, so a commit of
main keeps the verdict its own run reached. A merge queue group's run outlives its group, though:
when the queue drops a group (an entry ahead of it failed or left and the queue rebuilt the groups
behind it on a new base, or its own entry was taken out, or a later group merged it), GitHub deletes
the group's branch and nothing stops the run.  Measured over 2026-10-28 to 11-04: 24 merge queue
runs went on for 1208 runner-minutes after their group was gone, 1035 of them on 16 cores (about
US$68); 771 minutes followed an entry taken out of the queue, 437 a rebuild.  One check job (run
41293385792) ran 4.8 hours past its group's removal, to its timeout.  Until Dispatch issue
INFRA-5358 the lint, check and made_from jobs started a watch of the group's branch, which cancelled
the run once the branch was gone; it polled every 120 s, and only while one of those three jobs ran.
Measured over 2026-11-19 to 11-23 (BigQuery agent_spend.github_actions_runs and GitHub's jobs): 60
of 220 merge queue group heads never landed, their runs billed 7,257 minutes, 487 of them after the
group was dropped (stream_tools 205, tests 171, check about 53, cluster_tests 28, lint 11, controls 7,
made_from 7), and the watch cancelled 23 of the 60.  Two jobs of .github/workflows/dequeued.yml
replace it, which GitHub runs from the default branch's copy of that file, so no change's text runs
with the scope that cancels a run.  A dropped group whose pull request stays in the queue is rebuilt
as a new group of that pull request: when GitHub requests the new group's run of this workflow or of
ci.yml (workflow_run), one job there cancels both workflows' runs of that pull request's older groups
(its comment says how it tells them apart).  A pull request taken out of the queue builds no new
group: on GitHub's `dequeued` event, the other job ends with no read when the event's reason is
MERGE, the merge itself; for any other reason, or none, it reads the removal from the pull request's
timeline and, unless the timeline's reason is `merged`, cancels both workflows' runs of that pull
request's groups made before the removal.  Neither cancels a group whose branch still stands at its
head, a group that merged, nor a newer group of the same pull request.  Their cancel skips this
workflow's always() jobs too, so a cancelled run posts no required or main-gate, which no one would
read: the queue judges a group by its own head commit, and a rebuilt group is a new commit with a
run of its own; queue_run counts only a run that passed.  A check job's concurrency keyed by the
pull request's number (a job's concurrency may read `needs`,
so plan could output it) was measured and refused: it fires only when the rebuilt group's own check
job starts, after its plan and lint, never for an entry taken out or a group whose plan checks
nothing, and would have stopped 94 of the 1035 16-core minutes; and it cancels whichever job of the
key came first, so a dropped group's check that started after the live group's would cancel the live
one.

### The base of a pull request's run

The commit the change is judged against, for a merge queue group its base and for a push main before
the push (all zeros when the push made the branch: then the pushed commit itself).  A pull request
has none here: its base is the first parent of the merge commit GitHub built for this run
(refs/pull/<n>/merge, which actions/checkout checks out), read in the jobs' base steps, which also
make sure that commit is on the base branch the pull request names now.  The event's base.sha can be
older than that commit: a pull request reopened right after its base moved was sent the base before
the move, and the moved base's own commits were then judged as the change's. And the merge commit
can be older than the base branch (#2872's, in the next paragraph): the plan job's base step fails a
run whose base branch had moved past its merge commit's base by the time of the run's event (the
next paragraph says how it reads when).

The first parent of the merge commit checked out must be on the base branch the pull request names now, as the API gives it: not the
event's base.ref, which for the top pull request of a stack names the stack's trunk (measured: the
events of #714, #724 and #765 named main while each pull request's base was the branch below it, and
their plan jobs failed here); the base branch is that commit or after it (after it: the next
paragraph).  Or, for a pull request of a stack, GitHub builds the merge commit on the merge commit
of the pull request below it, the base branch merged into all that is below it (measured on stack
#873: #864's merge commit was built on 6ed2b55805cf, #562's merge commit, whose parents are main and
#562's head): that commit then holds the base branch's tip as its second parent, and the compare
says the base branch is behind it. Its first parent must then pass the same rule against the base
branch of the open pull request whose head is the base branch, and so on down the stack: a merge
whose first parent is the base branch and one more commit, with the base branch's tip as its second
parent, would hide that commit from the change while its tools judge it (#864's base 6ed2b55805cf
has main as its first parent, and #562's base is main). A base branch after that commit (the
compare's `ahead`, at any level of a stack) is either GitHub's merge commit left on an old base or a
base branch that moved after GitHub built it.  GitHub kept #2872's merge commit on main's render of
the shared generated files after #2814 for about 2 hours after main moved past that commit (to its
merge of #2855, at 02:52:06Z on 2026-11-18), and reads of the pull request did not rebuild it: the
run of a close and reopen at 04:48:44Z checked it and judged the change against that old base; a
re-run checks the same commit, and a second close and reopen, 3 minutes later, got a new merge
commit.  Yet
a push at T has GitHub build the merge commit on the base branch's tip then, and the merge queue
(572 commits to main in two weeks, one about every 35 minutes) may move main at T+30 s, before this
step reads the compare: that run's merge commit was current at its event.  So the step fails only
when the base branch moved past that commit at or before this run's event (EVENT_TIME), and
otherwise says it moved after the event and goes on.  When it moved is the time GitHub lists for
that move of the branch ("List repository activities", GET repos/<r>/activity?ref=, which the
Contents permission reads; newest first, each move with its `before`, `after` and `timestamp`): the
move whose `before` is that commit.  Not a commit's date: GitHub dates a merge queue commit when it
builds the queue's group, not when main moves to it (measured on main's 31 moves of 2026-11-17 and
18: the 27 merge queue moves came 487-3645 s after their commit's committer date, the 4 pushes 50-74
s after; the merge of #2855 is dated 02:05:16Z), so by that date a merge queue move up to 487 s
after the event (a push, 50 s) would read as one before it.  Nor the pull request's `base.sha`,
which is not its base now: on #2895-#2898 (about 11:40Z, 2026-11-18) the pulls API gave main's merge
of #2865 (committed 05:04Z) while their merge commits' first parents were its merges of #2899
(05:40Z) and #2883 (06:07Z), and main was at its merge of #2621.  The list holds the newest 100
moves.  When it is current (its newest move is
to the base branch's tip) and no move in it leaves that commit, the branch left it before the oldest
move listed, and the step fails.  When its newest move is not to the tip, the list lags behind the
branch: when the branch moved cannot be read, and the step goes on, saying so. What each read gives:
the compare (GitHub's "Compare two commits", one call for each level of a stack) the status and the
merge base, and no step reads its list of commits, which unpaged "is limited to 250 commits, and the
last commit in the list is the most recent of the entire comparison" (GitHub's docs), not the
branch's tip; the branch's reference (GitHub's "Get a reference", git/ref/heads/<branch>) its tip,
read once, on `ahead` alone; and the list of moves, on `ahead` too, the moves.  `identical` reads
neither of the last two.

**`ci.yml` in a pull request into another branch than `main`** takes two commits for this. The programs that judge are
those of the merge base of the merge commit's first parent and `main`, since the other branch can lack them, or hold a
copy that no one has judged yet. What the change is compared with is the first parent, so that the run reports the
pull request's own commits and not those of the branch below it: the run's inputs (`run_inputs.py`), and the rule on
the paths that a change of its kind may touch (`release_files.py`), which fetches that commit. A read of either commit
that fails ends the step, which never takes the other one in its place. The comparison of the generated files, the
choice of the second build and the addresses of new pins start at the merge base, so they check the commits of the
branch below again too. A change of the pull request's base starts no run: its next push does.

**A release of theorem-labs/oss-verify-proofs** is judged against another commit: the one directly below the
release's own commit P.  A release's pull request holds, on main, a commit that sets the migration pin, then, where
the tools changed, a commit of the tools, then P.  So the commit below P holds the tools that judge the release and
the pin that defers its proofs to their check of record.  After the rule above has held the merge commit's first
parent to main, the plan job's base step runs `workflow_steps/release_base.py` (the workflow's `RELEASE_BASE`), and so
does the step `base` of release-check.yml's plan job on the push of the merge.  No other repository runs it.  Its
four points:

1. the pull request is into main, from a branch `release/v*` of the repository itself, and its author is the
   publisher App, by the App's account id; a pull request's run reads its event, and a push asks GitHub for the pull
   requests of P, the merge commit's second parent;
2. that App alone moved the branch, and its newest move is to P (the list of moves above);
3. a rule limits who creates, who updates and who deletes the branch;
4. the one or two commits below P start at the merge commit's first parent, which is main before the merge.

A change that is no release by point 1 keeps the base above, and for it a pin on public main counts for nothing: the
pin stays there after its release.  A run of release-check.yml by hand has no base: it plans every part, and its job
lps_pin compares with the commit's first parent.  A release that fails one of the other points fails the step, which
names each point that failed, and so does a question to GitHub that has no answer after 6 tries, or 5 of a fetch: with
main as the base instead, the run would check proofs that no hosted job can check in time and say nothing of the
reason.  Main's
copy of the program decides where main holds one, so that a pull request does not change the rule that judges it; the
run's own copy decides in the release that brings the program.  `RELEASE_BASE` reads main and the program from GitHub
with 5 tries each, and then fails the step, for a release and for any other change.  The plan and keys jobs' plan steps
read the pin where the base step answered `pin=true` (`RELEASE_PIN`), and each later job takes the plan job's base.

### cache_in_main

The cache entries that the runs of pull requests and of merge queue groups read, saved in main's scope: the wheels the
jobs' `pip install`s take out of the Actions cache ("The wheels in the Actions cache", below), and the pinned
shellcheck tarball the stream_tools job takes out of it ("The shellcheck tarball in the Actions
cache", WHY IT IS CACHED), and jj's pinned checkout-test tarball ("jj for checkout tests"). A cache entry belongs to
the ref of the run that saved it, and a run reads
its own ref's entries, then its base branch's, then the default branch's (ONE ENTRY, IN MAIN'S SCOPE,
under the same sub-heading).
This job is the one writer of these entries.  It sets cache-mode write, and the workflow's top sets cache-mode read,
so every other job of the workflow reads the cache at most.  cache-mode takes no expression, so the job's `if:` holds
it to a push to main (`github.event_name == 'push' && github.ref == 'refs/heads/main'`), and
tools/oft/tests/test_cache_mode.py holds every workflow file to that rule ("The trust boundary").  So no run of a pull
request or of a merge queue group saves one of these entries, and those runs find them only where main holds them.
Before this job, the jobs that restore an entry also saved it on a miss, and a push whose jobs queue_run
skipped saved nothing: 29 of the 30 push runs of this workflow on main from 2026-11-17T10:27Z to 2026-11-18T09:33Z
skipped the plan job and every job after it (Dispatch issue OSSV-737, its efficiency review).  So after a change to
what a key is made of, each group's first jobs to ask for that entry (the plan job for the tools' wheels; every stream
job for the stream's, since they start together; stream_tools for the tarball) missed until a push run on main ran
its own jobs, and downloaded from PyPI or from github.com, the outside services the cache is there to remove.
This job saves each entry in main's scope where main has none under its key, on each push
to main, after lint accepted the push, or where the plan did not run because queue_run found that the merge queue
checked it (its `if:`: lint's result is success, or the plan's is skipped).  The case is the change's own code, so
this job starts only after lint accepted it (Dispatch issue OSSV-737, R3); the other jobs that run a change's code
wait for the plan job's paths step, and check for lint as well ("The order of the jobs").  So a push that the merge
queue checked saves its entries at once; a push that queue_run did not check saves them once lint has passed, and a
push whose plan failed or whose lint failed or was cancelled saves none.  It runs on an event and not on a schedule,
as the architect decided on 2026-11-18: Dispatch issue OSSV-276's rules keep the scheduled jobs to a named list.

Which pushes: each push to main that reaches the job, whatever files it changes.  GitHub evicts an entry that no run
read for 7 days, and the oldest entries once the repository's caches pass their limit (docs.github.com, "Dependency
caching reference", "Usage limits and eviction policy").  No other job saves these entries, so this job runs on each
push, and it saves again an entry that GitHub evicted.  Until Dispatch issue OSSV-944, the job started only on a push
whose commits, as the push event lists them, added or modified a file a key is made of or a file the case reads.
Each of the 33 push runs of this workflow on main from the first after #2869's merge (run 47162790549,
2026-12-03T17:28:32Z) to 2026-12-04 skipped the job, and on 2026-12-04 main's scope held no pip-wheels-v1- entry.

Which runners: the internal workflow uses both GitHub's `ubuntu-slim` and the `linux-16cpu-microvm` runner
in our cluster. This keeps the hosted cache available to hosted readers while the in-cluster writer fills
the in-cluster cache once routing is enabled. The public workflow uses only `ubuntu-slim`. The wheels'
path, `~/.cache/pip-wheels`, names no work folder. `actions/cache` versions an entry by its path string
and compression as well as its key.

What it does on a push, for each of the three entries: the key that the jobs that restore it ask
for, at the pushed commit, under the same path; a restore, which asks main's scope (this run's own)
for the key; and on a miss, the pinned download and a save under that key and path.
The restores of the tools' wheels and of the tarball are lookup-only: they download nothing, so that a hit
ends that entry's work.  The stream's restore takes the wheels into `~/.cache/pip-wheels`, since the
case's pytest is installed from them.  The tools' key is the hashFiles of the pushed
tools/oft/requirements.txt: the next group's plan job reads that file as its base's, and its other jobs
as their base's or their head's (hashFiles hashes the files' bytes, not their paths).
The stream's key hashes uv's pin and the pushed lock and pyproject.toml; a tree with no
dev/stream/uv.lock (the public repository's, which a release cuts without dev/stream/) saves neither
the stream entry nor the tarball and runs no case.

Each wheel set has one restore and one save at `~/.cache/pip-wheels`, under its own key.  Each
download and save runs on its own restore's miss, independent of the other set's hit.  Before each
download the job empties that folder, so each saved entry holds its own wheels alone.  The tools'
save finishes before the stream's restore or download uses the folder.  On a stream hit or miss,
the case's pytest install reads `~/.cache/pip-wheels` directly, with the same pins, hashes and
`--no-index` as the stream jobs.

THE CASE.  dev/stream/bin/test_ossv_n6.py's
test_the_wheels_the_pins_name_install_for_every_image_s_python installs tools/oft/requirements.txt
from PyPI as the N6 driver's `stage` does, once for the CPython of each row of that file's
IMAGE_PYTHON table, and fails when an image's wheels carry another Python's tag: a pin with no wheel
for an image's Python would leave that image's jobs unable to import PyYAML.  It skips where pip
cannot install the pins ("pip could not reach an index", whatever pip's reason, a pin with no wheel
for an image's Python among them), or has not installed them for an image within 240 s.  cluster_tests
runs it: its checkout holds tools/oft/requirements.txt, and its leg of bin/test_ossv_n6.py that
holds the case runs it in every merge queue group (a group runs every cluster leg, a pull request
none), where required judges it.  So an image's wheels with another Python's tag, or with no
compiled extension, fail required in the group, before the merge.  A skip passes there: PyPI can
skip the case but cannot fail a job required reads, and a pin with no wheel for an image's Python
skips and passes.  That install from PyPI, pinned by hash, is one that a job required reads makes
("The wheels in the Actions cache"): rule A of dev/stream/docs/ci-rules.md allows a download pinned by
its SHA-256.  This job runs the case too, from dev/stream under the `ci` group's pytest, as
cluster_tests runs that file, in every push run of this job, where a skip passes as it does there.  It
judges nothing: required does
not wait for it.  It runs on no pull request and in no merge queue group: OSSV-276's architect
ruled, on 2026-11-28, that required judges the case wherever it runs for a pull request or a merge
queue group, and a pull request runs it nowhere, since it runs no cluster leg.

### The case of the pins for each image's Python

THE CASE ("cache_in_main", above) runs last in that job, so that a failed case leaves no entry
unsaved, under pytest as the stream jobs install it, out of the directory the stream's restore or
download filled.

The case reads tools/oft/requirements.txt (the pins), the N6 driver's cluster script (its IMAGE_PYTHON
table: each image's Python) and its own file. When pytest imports that file, it reads
dev/stream/bin/ossv_tools_fixture.py and the build cluster's entry, core and decision module and the modules they
import from beside them (`cluster_files`), and the core's default `BUCKET` for its runs bucket. Its setUpModule copies
into its tools checkout the driver and the programs it runs, the build cluster's files and
dev/stream/submission-tools.txt (N6_TOOLS and the list). Pytest reads dev/stream/conftest.py and
pyproject.toml, with the pytest dev/stream/uv.lock pins, as the cluster suites' rows say.  cache_in_main runs the case
on each push to main that starts it, whatever the push changes, where the pushed tree holds that test file
("cache_in_main", "Which pushes").  A merge queue group runs the case in cluster_tests' leg whatever it
changes, where the head tree holds that test file (the public repository's has no dev/stream/); a
pull request runs it nowhere.

### The wheels in the Actions cache

THE WHEELS ARE CACHED.  Every `pip install` of a job whose result required reads takes its wheels
out of the Actions cache, and only a miss reaches PyPI.  The requirements pin every file by its
hash, so PyPI could never change what is installed, but it had to answer: a third-party host that
fails takes a merge group out of the queue before anything is judged, as github.com did for
shellcheck on 2026-11-09 (WHY IT IS CACHED, under "The shellcheck tarball in the Actions cache"), and
a required check depends only on the change's code and on pinned inputs, never on a runner setting
or on a live mirror with no pin (rule A of dev/stream/docs/ci-rules.md).  All but
lps_pin's: that job is held to one text with release-check.yml's copy of it
(test_workflow_verdicts.py, LpsPinTest), a workflow Dispatch issue OSSV-119 holds, so it installs
from PyPI until both copies change together; and release_window's (OSSV-122): its install runs only
while the release window's tag exists, as every step after that job's window step does
(test_workflow_verdicts.py, ReleaseWindowTest, holds that step's text), so it reaches PyPI only
then; and check's (Dispatch issue OSSV-909): that job runs the change's code, and its one Actions cache step is the
restore of main's object store before its checkout (test_check_job_isolation.py), so its install reaches PyPI in
every run; and outside_inputs' (Dispatch issue OSSV-716): the base's tools/oft/requirements.txt, for
the base's ledger-pins, from PyPI by hash in every run of it, a few seconds (test_workflow_verdicts.py,
OutsideInputsJobTest, holds the step's text); and unread_tables' (R6 of Dispatch issue OSSV-299): its
install step runs the base's .github/scripts/pr/unread-tables-install.sh, which installs uv and the
`ci` group from PyPI, and a step runs the base's copy of each script, so a cache of it takes effect
only once the base holds a script that installs out of one (docs/checking.md, "unread_tables: the
step install"); and archive_head's and archive_check's (Dispatch issue OSSV-717; each verdict of
archive_check installs its own tools' pins), and archive_facts' (Dispatch issue OSSV-1029, P3), each
of tools/oft/requirements.txt from PyPI by hash: each sets cache-mode none, so it reads and writes no
cache; and lint_records' (Dispatch issue OSSV-1029, W5), of the same file from PyPI by hash: it saves
no cache entry of its own; and gateway_scripts' (Dispatch issue
OSSV-976), of PyYAML, capstone and pyelftools from PyPI by hash: the job runs the change's code, so
it reads and writes no cache (its cache-mode is none); and check_route's and
check_route_restarts' (Dispatch issue OSSV-1011), the internal repository's route jobs of main's
#4146, kept as main has them, each of the base's tools/oft/requirements.txt from PyPI by hash: check_route reads and
writes no cache (its cache-mode is none), and check_route_restarts installs in a step with a 1-minute limit, in a job
held under ubuntu-slim's 15 minutes with continue-on-error, which is no leg and whose failure required passes, though
not its cancellation; and cluster_tests' case of the pins
for each image's Python, whose install of tools/oft/requirements.txt from PyPI by hash, as the N6 driver's
`stage` does, is what it checks (THE CASE, under "cache_in_main", says what a PyPI failure does to
it and why a required job may make that install).  The steps follow
stream_tools' shellcheck steps ("The shellcheck tarball in the Actions cache" gives each reason at
length).
Each job that installs has these three, which point here: the restore of `~/.cache/pip-wheels`
under the key pip-wheels-v1-py3.12-<what is installed>, here the
hashFiles of the requirements file, which names each wheel by its SHA-256: a raised pin asks for an
entry that does not exist yet.  No restore-keys, since a near match is the wrong set.  One path in
every job, since another path would be another entry (actions/cache versions an entry by its path as
well as its key).  A cache that cannot be read is a miss, never a failure ("The shellcheck tarball
in the Actions cache", A MISS IS NO FAILURE, says why).  A miss leaves the restore's cache-hit
empty, not 'false', so the step after it runs
where it is not 'true'; on a miss, `pip download --only-binary=:all:` of the same requirements into
that directory: wheels, fetched and hashed, none of whose code runs.  A pin with no wheel for this
runner would fail here, where an install from PyPI without --only-binary would build it; no pin of
tools/oft/requirements.txt or of the `ci` group is one; the install, with `--no-index --find-links` that directory
and every flag it had before, on a hit as on a miss: --require-hashes takes only the bytes the
requirements pin, so an entry that holds any other fails the install, pip naming the hash, rather
than being downloaded over (WHY A HIT IS STILL HASHED); and with --no-index pip reads no index and
skips its own version check, so a hit reaches no host outside GitHub.  None of these jobs saves an entry.  The
cache_in_main job saves each entry in main's scope, on each push to main ("cache_in_main" says why no other run does),
and a pull request's run or a merge queue group's run of this workflow only reads the cache (ONE ENTRY, IN MAIN'S
SCOPE).  So a run that asks for a key that main does not hold yet, as each run of a change that raises a pin does,
misses and downloads from PyPI, by hash, until cache_in_main keeps the entry on the next push to main.  Measured in
a pod for tools/oft/requirements.txt (Python 3.12, pip 26.3, one CPU, three runs of each): the install from
PyPI took 4.6-10.2 s, the same install out of the directory with the network off 3.6-3.7 s, and a
miss 3.5-3.8 s of download before an install of 2.6-3.1 s.  Its two wheels are 877,453 B.  A
runner's restore of the entry adds its own time, which the pod cannot measure.

The wheels of stream_tools' install come out of the Actions cache the same way (the paragraph
above), with two differences.  What it installs is uv, by the pin the first of its three wheel steps
writes, and the `ci` group uv exports from the base's dev/stream/uv.lock (a package installed there
runs in every later step of the job, the base's checker among them), so the key is the SHA-256 of
that pin's text and the hashFiles of the lock and the pyproject.toml whose group it exports;
stream_outside_tests, stream_whole_tree_tests and cluster_tests install the same
by the same steps over the change's own lock, beside which no step of theirs runs the base's code,
and so share the entry when the two locks are the same, and the cache_in_main job keeps it in main's
scope under the same key on each push to main.  And a
miss downloads uv's wheel first and installs uv out of it, since uv is what exports, from the lock and
pyproject.toml, the group whose wheels it downloads next.  An
entry is keyed by those two files, and every wheel installed out of it is checked against the pin
here or the hashes that lock writes, so whatever a run put in it can serve no run but one of that
same lock, and only with the pinned bytes.  Measured in a pod (Python 3.12, pip 26.3, one CPU, two
runs of each), for 27 wheels of 43,226,510 B: the install step out of the directory, with the
network off and no uv cache, so that its `uv export` reached no host either, took 29.5-29.9 s, the
same install from PyPI 31.8-44.4 s, and a miss's download step 19.3-21.1 s.  stream_tools' install
step's text is in `.github/scripts/pr/stream-tools-pins.sh`, the base's copy, which exports the
base's lock itself; the three test jobs run dev/stream/ci/install-ci-group.sh of the change's
checkout.

Both sets restore at `~/.cache/pip-wheels`.  The ten jobs that install tools/oft/requirements.txt
download and install there directly, with no link at `$RUNNER_TEMP/pip-wheels`: their inline
scripts come from the pull request's own pr.yml.  The five jobs of the uv and `ci` set instead make
`$RUNNER_TEMP/pip-wheels` a link to that folder in their key step, before the restore.  The key step
makes the folder first, so a miss leaves no dangling link, and it fails on an occupied link name
rather than replacing what is there.  Their downloads and installs reach the restored wheels through
the link.  The link is needed because a run takes stream-tools-pins.sh from its base, and that
script reads `$RUNNER_TEMP/pip-wheels`.  No base script reads the tools set from that path.

### Python's bytecode

THE TEST JOBS KEEP IT, OUT OF THE TREE.  Each step of a test job that runs Python tests or tools
(tests, whole_tree_lint, enroll_publish_tests, made_from, stream_check, stream_tools,
stream_outside_tests, stream_whole_tree_tests, cluster_tests and cache_in_main's
case) sets PYTHONPYCACHEPREFIX to `${{ runner.temp }}/pycache`, and none of them runs `python -B`.
Python then writes the bytecode of each module it compiles under that folder, at the module's own
path, never beside the source, and each later process of the job that imports the module reads it
there and does not compile it again.  Before, the workflow's `env:` gave every job
PYTHONDONTWRITEBYTECODE=1 and the test steps ran `python -B`, so every process compiled every module
it imported.  Measured
in Dispatch issue INFRA-5358 (its chain P4): an import of oft took 0.77 s, 0.36 s of it to compile;
stream_tools' n6_peaks tests took 36.5 s of wall time with a cache folder of their own run, against
49.8 s without; one case of test_verify used 19% less CPU.  The folder is the job's own and starts
empty, so the first process to import a module compiles it, the standard library's modules too:
once the prefix is set, Python no longer reads the bytecode under `__pycache__/` that the runner's
Python came with.  Python never caches the script a process runs as `python FILE`, only what it
imports.  The setting is in each step's `env:`, as a job's `env:` cannot read `runner.temp`; pip
compiles what it installs whatever the setting, so the install steps have none.

The tree stays as it was checked out: no `__pycache__/` lands in a checkout, where oft lint would
report a derived file in a tree that is no git checkout, and where a tool that lists or hashes the
files of the checkout would read it.  `tools/oft/tests/parallel.py` starts each test class's process
with -B when it runs under -B itself, since a process does not inherit -B with the environment.

WHAT A CACHE CAN GET WRONG.  Python takes a cached module as current while its source has the size
and the modification second the cache recorded.  So a test that rewrites a module at one path and
imports it again in a new process within that second must give it another size, or remove the
cached file where importlib.util.cache_from_source puts it: under the prefix, once one is set, not
in `__pycache__/` beside the module.

THE OTHER JOBS.  plan, lint, check, check_route, corpus_rows and rekey set PYTHONDONTWRITEBYTECODE=1
in their own `env:` and write no bytecode, as every job did before: they run the base's tools or
the change's from their checkouts, and their steps read those checkouts as files (lint lints its
tree; check builds the view it mounts into the checker; plan plans and renders the tree;
check_route runs the plan's tools from the copy of tools/ it makes, and pack_common of
dev/stream/bin/ossv-verdicts packs that copy into its Job's tree-common.tar.gz).
The other jobs set neither, since no step of theirs reads a file their Python could write: lps_pin
runs the base's tools from its verifier/ checkout, which no step reads as files (and the job is
held to one text with release-check.yml's copy); the two Pythons of release_window that read a
checkout run with -I, which reads no PYTHON variable; required runs the base's stale_base.py from
base/, which nothing reads after it; check_route_restarts runs the base's ossv-verdicts pr-restarts
from base/ in its last step, which reads the route jobs' logs from GitHub, and nothing reads base/
after it; public_rows runs its one process with -B; the controls run in
the checker container, whose environment is its `docker run` line's; and queue_run and main-gate
run no Python.

THE TESTS OF NO BYTECODE BESIDE A TOOL.  A test that checks that a tool keeps its bytecode out of a
tree removes PYTHONPYCACHEPREFIX, with PYTHONDONTWRITEBYTECODE, from the environment of the process
it checks: with the prefix there, a tool that wrote bytecode would write it under the prefix, and
the test could not fail.  One does: tools/enroll/tests/test_facts.py, for the Python processes facts.py starts
(run_whole).

### rekey: the image's Python

rekey runs on the python3 of its runner's image, in a venv, and no step of it sets up a Python.  The
step after its checkout, `the runner image's own python3, in a venv`, takes the python3 on PATH,
whatever its version, and falls back to no setup-python; where the image has no python3 it stops
with the shell's "command not found".  It prints the interpreter's version, makes the venv
`$RUNNER_TEMP/venv` with it and writes the venv's bin/ to `$GITHUB_PATH`, so `python` in each later
step (the wheels' download and install, and both verdict steps) is the venv's.  The venv's pip is the
one the image's Python carries: the step upgrades nothing and reaches no host.  The wheels the next
steps install are pinned by hash, to every file PyPI publishes for each pinned version
(tools/oft/requirements.txt), so the pins accept another CPython, 3.13 among them, and hold the job
to no version: an image of another version downloads and installs its own wheels on a miss of the
cache, and only a hit, whose entry holds the wheels for 3.12 that cache_in_main saved, leaves its
install without a wheel for its version, which fails the job there.  pr.yml goes to the public
repository as it is, where the job runs on the same runner label.
tools/oft/ci/pr-steps.sh does not run it: the venv that script makes with python3.12 stands in for
it.

WHY THE IMAGE'S INTERPRETER.  A required check depends only on the change's code and on pinned
inputs ("The wheels in the Actions cache").  Every setup-python step
of pr.yml pins `python-version: "3.12"` and no more: the action takes the patch release that the
runner's tool cache holds, or downloads the newest 3.12 release where the cache holds none, so no
job's patch release was ever pinned.  The image's interpreter is pinned to no version: the step takes
whatever python3 the image holds.  The wheels stay pinned by hash, under the key
pip-wheels-v1-py3.12-, and the install uses `--no-index --find-links ~/.cache/pip-wheels
--require-hashes`, so each package the job installs is pinned by hash.
OSSV-1029's architect allowed it on 2026-12-11 (comment d7a1177a on Dispatch issue OSSV-1029), for
rekey: no other job's setup-python step changed.

WHAT IT SAVES.  On ubuntu-slim, in the job read (150276258555 of run 48867649355, 2026-12-11),
setup-python set up CPython 3.12.16 and then upgraded pip from PyPI, 16 s of the step by its log's
times.  Over 92 rekey jobs (runs 48183439616 to 48869886893, read
2026-12-11T20:43:44Z) the job took 42 s at the median and 70 s at p90, and its setup-python step
18 s and 35 s.  Run 48873252389 (job 150295104342) ran the job once with this step in
setup-python's place, on ubuntu-slim: the job took 23 s and the venv step 5 s, the image gave
Python 3.12.3 and pip 24.0, the wheels came out of the cache and installed with `--no-index
--require-hashes`, and the three ids of keys.checker equalled the ones computed in a pod before
the run.  One run gives no p90; and it restored the wheels, so a miss's `pip download` under the
image's pip was not measured.

### plan: the runner and the base worktree

Every job but queue_run waits for plan, so plan's time is part of every job's.  Dispatch issue
OSSV-1029 gives a run's required jobs 300 s, and plan the first 75 s of them.  The job's checkout is
set for that, and its runner is the one main gave it (THE RUNNER).  In run 48323249819 plan ended
116 s after the run's
start, 57 s of it the plan step's `oft plan`, whose answers only the check jobs, archive_join and
required read; so
the plan job's plan step now runs the base's plan.sh with PLAN_TOOLS_ONLY, which stops once it
wrote `tools`, and the keys job runs plan.sh whole and the steps that read its plan ("keys").

THE RUNNER.  ubuntu-24.04.  Never ubuntu-slim (1 CPU in a container, which GitHub ends at 15
minutes whatever timeout-minutes says).  #2663 had moved the job there, and now and then a slim
container ran every step of it several times slower, and the job reached that limit: of the plan
jobs of the pr.yml runs created 2026-11-19 11:30Z to 2026-11-21 12:10Z, 14 of 935 on ubuntu-slim
reached it, and none of 150 on ubuntu-24.04 (2 cores, a virtual machine), whose longest plan step
took 44 s (most of those 150 were runs of pull requests into other base branches).  Dispatch issue
OSSV-878 moved the job to ubuntu-24.04, at about $2.4 to $3 a day more, and bounded its `oft plan`
call at 600 s, so the job's other steps keep more than 18 of its 30 minutes.  Dispatch issue
OSSV-1029's probe P-plan then ran main's plan job (at main of 2026-11-30), copied whole, on both runners, each
on the checkout of that time (every file but the proof libraries) and on one narrowed to what the
job reads, three legs each (pull request #4201, run 46349389994; seconds, leg 1/2/3):

| runner | checkout | head checkout | base step | plan step | after the plan step | job |
| --- | --- | --- | --- | --- | --- | --- |
| ubuntu-24.04 | every file but the libraries | 23.0/23.7/22.6 | 9.0/8.1/9.0 | 28.3/32.3/38.6 | 10.9/11.5/15.2 | 74.7/79.4/93.0 |
| ubuntu-24.04 | narrowed | 4.0/4.7/4.4 | 5.1/5.7/4.5 | 42.1/46.2/46.7 | 15.8/17.2/17.5 | 71.2/78.3/76.6 |
| ubuntu-24.04-4core | every file but the libraries | 20.8/23.2/21.6 | 6.4/7.1/6.6 | 25.2/38.3/26.3 | 9.4/12.4/9.1 | 66.5/83.4/68.2 |
| ubuntu-24.04-4core | narrowed | 3.9/4.7/3.7 | 5.7/6.1/6.2 | 31.5/39.5/24.2 | 16.2/14.8/11.1 | 62.5/67.8/47.1 |

The narrowed checkout took about 18 s less.  On 2 cores the plan step was slower on it (42 to 47 s
against 28 to 39 s), and on 4 cores about as fast (24 to 40 s against 25 to 38 s), so the job moved
to 4 cores.  It is back on ubuntu-24.04, the runner main gave it: R7 of Dispatch issue OSSV-1029
keeps that runner for a job that is not split, and adds no hosted CPUs for faster work; only a
replay of the job's own queue waits could move it to the pool's smallest set, and OSSV-1029's
architect took no such exception for plan, required or main-gate (comment 28468f64 on that issue).
It takes a narrowed checkout again, the lines of `patterns plan` (THE CHECKOUT).

THE CHECKOUT.  head/ is one commit, blobless (`filter: blob:none`), by sparse patterns that are not
a cone: the lines of `pr_checkout.py patterns plan` in their order, `PLAN_READS` and then
`PLAN_LEFT_OUT`, which leaves every file of a proof library out in both layouts ("plan: the runner
and the checkout", above).  The base's guard (Dispatch issue OSSV-1252, #4971) verifies that set in
`paths` mode: where the base's guard implements checkout-inputs/1 (Dispatch issue OSSV-1091), the
base's plan.sh first runs the base's `tools/publish/pr_checkout.py plan`, which adds each library's
`lib/dune` and `lib/Instances/`, the identities facts.load reads, and, where the tree holds a shape
file, the shape files and the model's theories that an until-stopped statement's fingerprint hashes
(`UNTIL_STOPPED_READS`), and stops the job, naming each path, where head/ lacks a tracked file of
that set or of those it adds, or base/ one of its tools/ and
.github/scripts/pr/ or, in a run that is not a release, of `PLAN_READS`.  It does so in the plan
job and in the keys job, whose checkouts are the same.  A wider set passes.  Before OSSV-1252 the
guard checked lint's metadata
projection instead, and no narrower set passed: at the merge of main into #4211 on 2026-12-08 the set
that Dispatch issue OSSV-1029 had narrowed to what the job reads left out 32 such inputs
(README.md, analyses/, index/, patches/, each project's README.md, a fuzz target's Images.v,
Statements.v and source/), and the job took main's set, every file but the proof libraries, until
that guard declared the set.  In the probe the narrowed set (its base worktree's; its head left
tools/ out, at 11,669 files and 31 MB) was 12,165 files and 52 MB, where every file but the proof
libraries was 41,839 files and 599 MB.

THE CHECKOUT'S TIME.  main's set took 30 and 31 s to check out in main's plan job (ubuntu-24.04,
merge queue group runs 48151154973 and 48169964303), against 7 s for the narrowed set, of the 75 s
the job has.  git's parallel checkout on the 4 cores the job then had, as whole_tree_lint sets it
("whole_tree_lint", THE CHECKOUT), did not shorten it: with it the head checkout took 29 s (run
48197955366 of #4211), and OSSV-1029's architect took the step out again (comment
cb4d1727 on Dispatch issue OSSV-1029, 2026-12-09, point 2).

THE BASE WORKTREE.  For a change that is not a release, base/ takes the base's own `patterns plan`
lines, read from the base commit and never from head/: the base step checks out /tools/publish/
alone, runs the base's `pr_checkout.py patterns plan` with the runner's python3 (the script needs
the standard library and its own folder alone), and sets base/'s sparse patterns to those lines,
which hold the base's facts that the keys job's drafts step reads its pins from.  The guard then
holds base/ to the same set.  The step had taken every file but the proof libraries: once head/
was narrowed, base/'s checkout fetched about 530 MB of blobs itself, 22.3 s of the 27-s step before
git's `HEAD is now at` line (run 48323249819, job 148371268610), where the step took 12 s before the
narrowing.  A base whose pr_checkout.py is not there or has no `patterns plan` (its usage error,
exit 2) keeps that old set, and the step says so in one `::notice::`; any other failure of the
command stops the step.  The keys job's base step makes base/ the same way.  A release reads its
own facts, and its base worktree takes the files at the top of the tree, tools/, .github/actions/,
.github/scripts/ and dev/stream/data/, and the tools bootstrap, its decision module and the list
it reads (dev/stream/bin/ossv_tools_bootstrap.py, ossv_tools_decision.py and
dev/stream/submission-tools.txt), through which the archive step's run of the base's
archive_check.py starts.  `patterns plan` holds the same three files for a change that is not a
release (PLAN_READS).

WHAT THE HEAD TREE HOLDS, THE COMMIT SAYS.  A sparse checkout cannot say whether the tree holds a
path it left out, so no step asks it.  The paths step (Dispatch issue OSSV-1029, P2; "The order of
the jobs") and the reach step ask the head commit, `git -C head ls-tree HEAD -- <path>`, whose trees
a blobless clone holds: whether the tree holds tools/publish/, a shared generated file,
tools/enroll/tests or tools/publish/tests, dev/stream/, a cluster suite's file, and
tools/publish/public-before-hold.tsv.
The two paths the base's plan.sh tests on disk, head/release.yaml and head/tools/oft/ci/launch, are
in the set, as are the workflow files the size step measures.  The base step's diff reads the two
commits' trees, so changed.txt lists every changed path, one under a proof library too.

EQUAL ANSWERS, AND NO LATER FETCH, ON THE FIRST NARROWED SET (before OSSV-1252).  The probe's
compare job held every leg's 49 outputs,
plan.json, stream-changed.txt and eight intermediate files byte-equal, on both runners.  Its
narrowed legs fetched three more packs after the plan step: that main's reach step ran `git grep`
over the changed files at both commits, and so read each changed file the set left out.  Dispatch
issue OSSV-737's change took that block out with the read sets ("What runs where").  For this
change the job's steps, from the size step to lint_gate, were run in a pod (2026-12-01) over a
blobless clone of the commit before it, whose origin serves a missing blob as GitHub does, three
ways: the steps before this change on every file but the libraries, and this change's steps on
that checkout and on the narrowed one, for a pull request that changes docs/checking.md alone and
for one that changes two Proof.v files and a proof library file of one unit, the reach step
both as a pull request runs it and with every slow job whole.  The three gave the same bytes: each
step's outputs (76 lines), summary and log, plan.json, changed.txt and the other files the steps
leave.  Every path under head/ and base/ that the job's Python opened, listed or tested on the
whole checkout (30,831) was the same kind of thing, a file, a folder or not there, on the narrowed
one.  And head/.git held as many promisor packs after the job's last step as after its base step,
so no later step fetched a blob.

A CHANGE TO WHAT THE JOB READS.  The set is `patterns plan`, so a step of this job that comes to
read another file of head/ from the disk needs a line of `PLAN_READS` and the same line in pr.yml's
checkout, or asks the commit's tree (`git ls-tree`, `git show`) as the paths and reach steps do; one
that reads a library's file beyond its lib/dune and lib/Instances/, or a file that only some trees
need, needs the base's pr_checkout.py to add it, as it adds the until-stopped reads.
test_workflow_verdicts.py's FastFilterRouteTest runs the reach step on this
checkout of a tree that holds each suite and holds its outputs to those on every file;
test_lint.py's PlanPathsStep does so for the paths step.  `pr-steps.sh --plan-only` rehearses the
plan and keys jobs on the checkout of the pr.yml it rehearses: it takes that file's patterns and
keeps no copy.

### keys

The keys job runs `oft plan` and the steps that read its plan, which the plan job ran until Dispatch
issue OSSV-1029 moved them (its A4), for the jobs that read them alone: check, check_route,
check_route_restarts, fetch-drafts, draft_ids, archive_join and required.  Every other job needs the
plan job alone, so none waits for `oft plan` ("plan: the runner and the base worktree").  keys needs
plan and runs wherever plan passed, a draft too, as its steps ran in the plan job; it runs on
the pool's two-CPU set through runner_2cpu, with ubuntu-24.04 where that output is empty, and its 30 minutes are plan's.

THE STEPS.  The plan job's checkout of head/ (a copy of its lines), a base step, setup-python, the
two wheels steps and the tools' dependencies, then the moved steps, unchanged: plan, elsewhere,
units, drafts, legs and fork.  The base step makes base/ from the plan job's base and routed
(`needs.plan.outputs`): it refuses a base that is no commit id, fetches the base one commit deep
when the change is routed, makes the worktree as the plan job's base step does (THE BASE WORKTREE,
above), and writes `$RUNNER_TEMP/changed.txt` as that step does (`git diff --no-renames --name-only`
of the base and HEAD, with core.quotePath=false, or every path of the tree when the change is not
routed).  It holds no routing: the moved steps read base/ and changed.txt alone.  The plan step runs
the base's plan.sh whole (its guard, the migration pin, `oft plan` and count-units.py); the
elsewhere step the base's plan-elsewhere.sh; the drafts step the base's plan-drafts action, as the
tools are ("The order of the jobs"), with the tools the plan step named; the fork step the base's
plan-fork-drafts.sh.

THE OUTPUTS.  `plan` and `route`: the matrix of check, and that of the internal repository's route
jobs (THE LEGS).  `units`: the units left to the check jobs (the units step: the elsewhere step's
count, or the plan step's where a base plan-elsewhere.sh older than `units` wrote none); `planned`:
the units the plan step planned.  `checked_elsewhere` and `checked_elsewhere_note`: the parts this
run plans and does not check here, because a check of record outside it checked them (the elsewhere
step says which, and when), `true` or `false` and a note of one line that names that check of
record; required reads the pair, check and fetch-drafts `checked_elsewhere` alone.
`cluster_skipped`: one `<unit><TAB><route>` line for each unit of the `cluster` a queued run left
to its group.  `deferred_note`: how many build parts the plan step deferred by key, and their rows'
runs, one line, empty when none; required prints it.  `draft_legs`: the drafts step's legs of
fetch-drafts.  `fork`: the fork step's answer, which archive_join reads.

THE TOOLS STAY THE PLAN JOB'S.  The plan job's plan step runs the same plan.sh with
PLAN_TOOLS_ONLY, which exits once the script wrote `tools`, `deferred` and `check_of_record` (its
early exits write `tools=base`), after the guard and before `oft plan`; the keys job's run of the
script writes the rest.

THE NEEDS.  Each job that reads an output of keys needs keys and starts only where
`needs.keys.result == 'success'`, beside its test of plan's result; required's collecting step
fails a keys job that failed or was cancelled (KEYS_RESULT), as it fails a failed plan.

THE LEGS.  The legs of check and of the internal repository's route jobs come from the drafted
plan, which the drafts step also wrote to a file: a plan of every harness is longer than one string
of a step's environment may be (131,072 bytes on Linux), and a value written into run: would be
read as shell.  In theorem-labs/oss-verify-proofs `plan` is that plan less each group's checkers,
byte for byte, and `route` is [].  Here every build unit goes to `route`, which holds one entry for
each group and each of its checkers (index, image_index, image, image_units, and proof_units,
lemma_units where the group has any, projects and drafts cut to those units).  `plan` holds the
groups with counterexamples or findings alone (check_units, proof_units and lemma_units "", cpus 0,
projects and drafts cut to the counterexamples' projects).  A group with check_units and no checkers
fails, so does one whose checkers do not name each check_unit once and no other, and a plan with
units left and no file; with no unit left and no file there is nothing to check.

### What runs where

The plan job's reach step answers which jobs a run starts.  Its FAST_FILTER is the one place this
workflow writes the rule for the eight slow test jobs: tests, enroll_publish_tests, made_from,
controls, cluster_tests, stream_tools, stream_outside_tests and stream_whole_tree_tests.

- A pull request of this repository, whatever its base, is a fast filter: it starts none of the eight,
  whatever it changes.  It starts the fast jobs (plan, lint, lint_records and lps_pin), each by the
  rule it has at main, stream_check whatever it changes, and whole_tree_lint by its path rule ("What
  runs where: the path rules of a pull request").  So a fault that only a slow test job finds shows
  first in the merge queue group, whose job summary names the failed test and the command that runs
  it alone ("A failed test in the job's summary").  For a slow suite's result before the queue, run
  the job by the route that its row of dev/stream/docs/ci-jobs.md gives.
- A merge queue group starts each of the eight whole where the head tree holds its suite, except
  controls, which starts by its input rule against the group's own base
  (`merge_group.base_sha`, the entry ahead in the queue).
- A push to main that no merge queue run checked, and a pull request of theorem-labs/oss-verify-proofs,
  whose main merges with no queue, start all eight whole, including controls.
- A push to main whose every commit a merge queue run checked starts nothing: queue_run skips the
  plan job and every job after it ("A push to main that merge queue runs checked").

Whether the head tree holds a suite (tools/enroll/tests or tools/publish/tests, dev/stream/, a cluster
suite's file, tools/publish/), the step asks the head commit, never the plan job's checkout, which
holds the lines of `patterns plan` alone ("plan: the runner and the checkout"):
`git ls-tree HEAD -- <path>` prints `<mode> tree <id>` for a folder, `<mode> blob <id>` for a file
and nothing for no such path.

The slow jobs are the test jobs over 5 billed minutes at p90 on pull requests, with that p90:
whole_tree_lint (168), tests (147), made_from (63), stream_tools (49), enroll_publish_tests (28),
cluster_tests (22 a leg), controls (20) and stream_outside_tests (15).  All of them but
whole_tree_lint are slow test jobs, and so is stream_whole_tree_tests, whose
tests belong to the same suites.  The plan answers for the stream jobs twice: stream_tools starts
stream_check, the checker and the steps around it in two legs, and stream_tests starts stream_tools,
the legs of the tests ("stream_check", "stream_tools: the tests step"), with stream_outside_tests and
stream_whole_tree_tests.
stream_outside_tests runs in legs ("stream_outside_tests"), controls in three containers of one
job and made_from in a leg a unit with one for the tests of dev/licence/ ("controls",
"made_from").  The jobs that check the change's
own files keep their routing by what the change touches: public_rows, corpus_rows, outside_inputs,
gateway_scripts, check, check_route and check_route_restarts (with fetch-drafts and draft_ids, which
feed check and check_route), lps_pin and the archive jobs
(archive_head, archive_join, archive-drafts and archive_check, by the plan's archive step and
archive_join's answers), except archive_facts, which runs in every run whose plan passed, over every
project (tools/enroll/README.md, "Which job runs which code"); cache_in_main runs on each push to main
alone, once lint passed or the plan was skipped; and private_ids in a merge queue group alone, by the files of
the private-commit rule, its job and its route that the change touches (tools/publish/README.md, "The
private_ids job").  outside_inputs, which runs ledger-pins over the
projects/<p>/project.yaml files and analyses/failure-handlers/ when the change touches one of them,
also starts in every run that starts the slow test jobs, where enroll_publish_tests
runs the tools' tests that read those files.  unread_tables, the numeral-table ratchet of the fuzz
targets the change touches, is a
fast job too: it runs after the plan on every pull request that is no draft and every merge queue
group of the internal repository, and the fast filter does not stop it.  rekey, release_window, required and main-gate keep their routing.

THE TOOLS' TESTS.  Where the slow test jobs run whole, three jobs run the tests of tools/ side by side,
each on its own answer of the plan: whole_tree_lint the whole-tree lint test alone, in four parts on
16 cores, each on the whole tree; tests every other test of tools/oft/tests, in three legs on 16 CPUs;
and enroll_publish_tests the enrolment and publishing tests, in 28 ordinary sixteen-CPU legs and one
hosted four-core capability leg ("tests", LEGS; "enroll_publish_tests", THE LEGS; "whole_tree_lint"). So every commit
that reaches main was read by a whole-tree lint with the change's own tools, and by every suite of
the tools, before it landed.  The group's longest job is no longer the tools' pool run whole on 16
cores, whose time was that of its longest test set (test_verify.Platform, 1,266 s in run
45027889926).  In merge queue group run 45861170747, at a head of #2869, whole_tree_lint took 11.8
minutes, tests 10.2 minutes, and enroll_publish_tests, then in two legs, 5.8 and 7.7 minutes
(each job from its start to its end).

WHY, AND WHY NO READ SETS.  The root spec says that the jobs of a run are routed by path rules in the
plan job, not by measured read sets, and that the merge group's run of every required suite keeps
main green (Dispatch issue OSSV-276's spec, R46).  The platform's owner found a queue that runs
only the tests a diff selects insufficient, and INFRA's controller agreed: if the guess misses an
input (a config file, a generated file, a tool version), a test runs nowhere and main can go red.
So no job starts by a measured set of the files its tests open, and no step watches what a test
opens: each fast job, and whole_tree_lint on a pull request, starts by its written rule.  A pull
request of this repository is a filter, not the check of record: the merge queue group of its change,
or of the pull request into main that brings its base there, runs every slow test job on the merged
tree, whole except controls, which runs when that group's own change reaches an input. The queue
takes out a change that fails a job.

THE LEAN BASES.  A pull request into a base that carries its own pr.yml, such as the lean/* bases,
runs that file, which routes its own jobs: nothing in this section holds of such a run.

#### What runs where: the path rules of a pull request

Each rule reads the paths changed.txt lists and names the files a suite reads, so a change that
touches none of them would run the same tests over the same bytes as its base.  What a rule decides
differs by job:

- whole_tree_lint: whether it starts on a pull request of this repository.
- controls: whether they start in a merge queue group.
- cluster_tests and made_from: nothing starts by their rules on a pull request of this repository.
  The plan's log says there which of the suites and records the change reaches, so that its author can
  run those before the queue.  In every other run made_from's rule says which units are strict.

The other slow test jobs have no rule (THE TOOLS' TESTS, THE STREAM TOOLS).  The comments at the
reach step are short and point here.

FULL. In a merge queue group the controls run whatever the paths for a change under `.github/`, whose workflows run as the
change has them; to a .gitattributes file, which changes how git checks out any file (line ends,
encoding); for a path git still quotes (one with a '"', a '\' or a control character), which no
pattern can read; and for a run with no base to compare with (the base step's routed false), whose
every path counts as changed.

THE WHOLE-TREE LINT (repository_lint: the whole_tree_lint job).  lint runs the base's tools over the
change's tree.  If the change touches under tools/ only data under tools/oft/tests/ (fixtures,
which both runs read as files of the tree; test_lint also reads the fixture tree's
projects/zlib/project.yaml when it loads, so a broken copy of it fails the tests job too; no Python
file, since a test module runs in the same process as that test and could change what it sees),
tools/oft/ci/ (the jobs' scripts and model-projects.py, which the test does not import) or
tools/oft/README.md, the two runs are the same code, and lint's run covers the test's: over the
whole tree, or, with --changed-only, over the changed files with each other file's verdict as at
the base.  Anything else under tools/ runs that test.  So does a .gitattributes, which can change
the bytes checkout writes for the change's tools; a path git quotes; and a run with no base.  A
change to .github/ alone does not, unlike FULL: the workflows are no code of the tools that lint,
so the test would run the base's lint over the same tree a second time, on a whole checkout and a
16-core runner, where the lint job has read it already.  Before 2026-11-03 it did: 7 of the 44
changes to main of 1-3 November that ran this test changed .github/ and no tool.

THE TOOLS' TESTS (tests: the tests job, and enroll_publish_tests where the head tree holds
tools/enroll/tests or tools/publish/tests).  Both start wherever the slow test jobs run whole, and on
no pull request of this repository.  No path rule can say which pull requests reach them, because
their tests read nearly every path of the repository.  Four reads frames of Dispatch issue OSSV-1029 (runs
50441611902, 50444319312, 50445752290 and 50448804610) ran each job's legs with an audit hook that
logged, for each test class, each file of the checkout it opened or listed; the last also gave each
class a process of its own, wrote no bytecode and logged each git command.  Beside tools/ and
.github/, the tests job read projects/, docs/, dev/stream/, dev/evals/, dev/gateway-model/,
theories/, toolchain/, tests/, repo-pairs/, changes/, approvals.yaml, CHANGELOG.md, NOTICE and
.gitignore.  enroll_publish_tests read projects/, analyses/, dev/stream/bin/,
dev/stream/tests/, dev/evals/, dev/gateway-model/, theories/, toolchain/, tests/, repo-pairs/,
approvals.yaml, CHANGELOG.md and every YAML file.  One class lists every path through git
(tools/publish/tests/test_checkout_inputs.py's CheckoutInputs), and one lists the top-level
entries (test_job_setup_staging.Staging), so a
path added or removed anywhere is a read too.  Over main's last 400 merges before 2026-12-19, a
rule of those paths would have started the tests job for 397 and enroll_publish_tests for 388: it
would have saved 3 and 12 runs, and it would have been a list of paths to keep true by hand.

THE CONTROLS.  `dune build @theories/default @tests/default` and tests/check.sh in the checker image
release.yaml names read theories/, tests/, toolchain/ and that image, and dune reads every dune,
dune-project and dune-workspace file of the tree, so those paths start them in a merge queue group,
and so does a change
of release.yaml's images.checker or images.runner (the reach step's repin, which also counts a
release.yaml either side that cannot be read).  A proof directory's dune file
(projects/<p>/<h>/proofs/<s>/dune and projects/<p>/<h>/proofs/lib/dune, the barrier dune files
projects/<p>/<h>/proofs/dune and projects/<p>/<h>/counterexamples/dune, and the old layout's
proofs/<p>/<h>/<s>/dune; tools/oft/layout.py) is generated: lint's `oft generate --check` holds it
equal to its rendering, which declares that proof's own theory (or, for a barrier, shuts the folder
out of the statement theory above it) and nothing the controls build, so it leaves their outcome as
the base's and does not count.  Measured on
release/pau-projects-recipes: every proof pull request ran the controls for this file alone, about
8 minutes each.  proofs/lib/ is hand-written: its dune files always count.  Each file of tools/oft/
counts too, but its tests and its guides (tools/oft/tests/, *.md): the controls run oft check and
render a tree for it. The job's base-selected preparation scripts,
`tools/publish/pr_checkout.py` and its import `checkout_inputs.py`, count too. Any `.github/`
change, including the controls job and the reach step in pr.yml, runs controls through FULL, as
FULL's other cases do.

THE STREAM TOOLS (stream_tools: the stream_check job; stream_tests: the stream_tools,
stream_outside_tests and stream_whole_tree_tests jobs).
Where the base's tree lists dev/stream/, stream_check starts in every run but a draft, and the others
where the slow test jobs run whole.  A release's
base lists none, so there none of them runs.  stream_check stays on a pull request because it is the
stream tools' lint: in two legs it judges the lines the change wrote.  Neither answer has a path
rule.  The tests read far more than dev/stream/: tools/oft/,
which they import, copy and read; five files of tools/publish/ (bin/test_held_match.py runs every
row of held-match-cases.tsv, reads withheld.yaml and loads release_pins.py, and other tests read
private-harnesses.txt and gate-job); tools/budgetwit/, which layer 2 of its group census imports;
pr.yml, release-check.yml, rocq-dev.yml and the scripts of .github/scripts/pr/; and the files of the
tree at large, which test_ossv_submission_tools.py reads for a CronJob
declaration, but for projects/ and the Rocq sources; in CI that scan runs in
stream_whole_tree_tests, over its sparse checkout (pr.yml's cone, the top-level files and what
ci/code-files.sh writes: each code file, and each file that one sources, runs, imports or loads), and
NoScheduledJob skips each tracked file that is not on disk.  So no rule of their reads can be
complete.  R7 of Dispatch issue OSSV-1029 asks that the stream legs
run on the self-hosted runner pool, where they cost node time.

THE CLUSTER SUITES (cluster_tests).  Each row of the reach step's table names the file, its legs and the
paths its tests run or read, as an ERE over changed.txt: the scripts of dev/stream/bin/ the tests
run as subprocesses or load with importlib, the files they read as data and what those run with
`$here/...`, the module the build-cluster runner imports from beside itself for the one definition of a
Cloud Storage object's key (bin/gcs_key.py), the docs the cases read, the Lean build's fixtures of
bin/testdata/lean-split/ and the two modules of src/ossv/ its cases copy, the N6 driver's
src/ossv/__init__.py and src/ossv/strict_tar.py, which its queue check imports, and, for every file,
the leg's own script ci/cluster-leg.sh and the pytest plugin ci/leg_share.py it loads, and the
dev/stream/conftest.py, pyproject.toml and uv.lock that every pytest run reads.  The N6 driver's row
also takes every file of tools/oft but those of tools/oft/tests/, which its cases stage and import
(`grep -qE` has no lookahead, so the row names them as the paths under tools/oft/ that do not start
with `tests/`).  A change to the cluster_tests job, or to this table, reaches every row: the step
compares the job, parsed, and the table's lines at the head with the base's pr.yml, so a comment
elsewhere or another job's change does not, and a read that fails counts as a change.  A change to
.github/ alone does not: pr.yml changed in 152 of main's 1,265 merges of 2026-10-21 to 11-04, and
none of those could reach these tests unless it changed this job.

THE MADE-FROM RECORDS (made_from).  The strict units are each unit with a changed path under its
proofs/provenance/ or at its images/dune, whose head tree holds a made_from.py or a made-from.tsv
there, or every unit with a record when the change can move every record ("The reach step: the
made-from records").  The proofs-only units are each other unit with a record and a changed path
under its proofs/ outside proofs/provenance/ (Dispatch issue OSSV-348); where the slow test jobs
run whole they are every other unit with a record.

### The reach step: the controls and lps_pin

The controls are a slow test job: `dune build @theories/default @tests/default` and tests/check.sh in
the checker image that release.yaml's images.checker names. An internal pull request does not start
them, and its merge group starts them by an input rule ("What runs where: the path rules of a pull
request", THE CONTROLS).
There the reach step reads the base step's changed.txt: the group's head
against `merge_group.base_sha`, the entry ahead in the queue. It fetches no additional base.
Under the queue's `ALLGREEN` grouping, that earlier entry must pass its own group before this
one merges; the group that last changed a controls input therefore checked those same inputs.
If an earlier entry fails or leaves, GitHub rebuilds the later groups against their new bases.
A change to that grouping requires this rule to be reviewed again. An unchecked push to main,
a public-repository pull request and a run with no base still run controls whole.

The model and the checker image every proof is checked against, and the change's theories/ written
against them: the lps_pin job.  It holds release.yaml's semantics.commit and
toolchain/checker.Dockerfile's LPS_TREE_SHA256 to one hash of the model's files, verifies the build
attestation of the image release.yaml's images.checker names, and compiles theories/ in that image;
it verifies the attestation of the image images.runner names too, which every counterexample and
finding runs in, and of the test image that tests_image of Buck2's local configuration names, which the Python
tools' Buck2 test actions and the shared pool's other actions run in.  theories/ is the statement core
(OSSVerify.Core) every harness and every proof
requires, and the controls, the one other job that compiles it, skip a draft, as lint does, so
lps_pin runs on a draft ("lps_pin", A DRAFT RUNS IT, gives the draft that passed with nothing having
compiled its theories/).  release.yaml, toolchain/, Buck2's local configuration and buck2/python/image/ hold the
pins and the build definitions: a change to them
moves the model, an image a check runs in, or the build definition that image is reviewed as, and no
other job compares the image with that definition.  lps_pin is a fast job, so these answers are the
paths alone, in every kind of run, and the job that reads them waits for the plan and for nothing
else. `^"?theories/`: git quotes a path holding a '"', a '\' or a control character whatever
core.quotePath says, as the stream rows below say, and a quoted line that did not match would skip
the job.

A repin: release.yaml's images.checker, its fork build's record images.checker_build or its rocq.version (each a
checker repin), or its images.runner, is not the base's.  The lps_pin job then holds that image to this change's
build definition: the checker by the rollback rule, and to the opam packages and the model that definition pins, or
to a fork build record's packages, with the image's rocq labels naming the record's release and its digest one image
manifest's; the runner to toolchain/runner.Dockerfile and tests/toy/.  No lps_pin step reads rocq.version: lint's
rule `release` holds it to the record's rocq.opam_version.  Where the digest is the base's, that digest was held so
when it was set, and the job verifies its attestation alone: toolchain/ changes on main before the image built from
it is pinned (images.yml builds on main alone), so a change between the two must not compare the image with a
definition it cannot yet have been built from.  A run with no base to compare with, and a release.yaml either side
that cannot be read for the image's key, count as a repin.  Either repin changes release.yaml, or has no base, whose
every path counts as changed: lps_pin above is true whenever one is, and the job runs.

The test image's pin, tests_image in [ossv_platforms] of Buck2's local configuration (.buckconfig with the suffix
.local), is read from each commit's tree by the base's tools/oft/ci/project-models/tests-image.py, in the reach
step's block "the test image's pin"; the script's docstring says how it reads the file, what it refuses and what is
a move (tests_repin).  tests_image is the test image that the pin names, or none before the first pin.  The lps_pin
job verifies its attestation whenever it names one, and on a move holds each commit the attestation names to this
change's buck2/python/image/ by git tree id.  A change under buck2/python/image/ that leaves the pin is no move:
images.yml builds on main alone, so an image of the new folder can be pinned only once the change has landed.  A base
without the script holds no pin, and fails a change whose file names the package.

### The reach step: the cluster suites

The test files of dev/stream/bin/ that the stream_outside_tests job leaves
out because one process of them takes too long or once failed there
(dev/stream/tests/outside_tests.tsv), which the cluster_tests job runs instead, each in its own legs.
It is a slow test job: where those jobs run whole ("What runs where"), every leg of every file the
head tree holds runs.  A pull request of this repository runs none, and the step's log names each
file that its change reaches by the file's row (THE CLUSTER SUITES there).  pr.yml's table names each file, its legs and its
paths; dev/stream/tests/test_repo_checks.py holds the table to the rows of outside_tests.tsv that
leave their file to this job, and, in test_the_cluster_tests_router_names_every_file_each_suite_reads,
holds each row's ERE, matched by `grep -E` as the step matches changed.txt, to every file under
dev/stream/ that its suite runs or reads: the files the tests and the tools they reach join to
their own directory or name as `$here/...`, the modules of bin/ and of src/ those tools import,
the leg's own ci/cluster-leg.sh and the plugin ci/leg_share.py it loads with `-p leg_share` (a
script's `-p NAME` of a NAME.py beside it), conftest.py, pyproject.toml and uv.lock.  An import
outside the standard library that resolves to no such file fails it, but pytest in the test files
and an import that falls back on ImportError.  A path outside dev/stream/ that a row names, such
as the N6 driver's tools/oft, is named by hand.  So is a path a suite joins through the directory
above its own, and a directory: the captures under dev/stream/tests/data/ that two rows name.
Every pytest run also reads dev/stream/conftest.py and pyproject.toml, with the pytest
dev/stream/uv.lock pins. Each of the four rows names bin/ossv-vcs, the checkout helper that the
scripts under test source, so a change to that helper alone selects every suite that reads it.
The submission-tool list also names the helper, so the tools bootstrap holds its sourced bytes in
each run's bundle. The Python twin, src/ossv/vcs.py, is named in those rows and in the list too.
The tools decision and its bootstrap use it for a jj-only tools checkout: the same member-byte,
mode, origin/main and deadline checks still refuse dirty or unproven copies. A .jj marker is a
checkout to read, never a deployed-tree exemption.
A row whose file is not in the tree runs nothing
(theorem-labs/oss-verify-proofs: the release cut removes dev/stream/).

THE LEGS.  test_ossv_job_cluster.py, the build-cluster runner's, runs the job tool and the
build-cluster runner of bin/ as subprocesses and loads both with importlib.  One case reads
dev/stream's copy of the pin of Theorem's Rocq fork, bin/testdata/fork-pin-images.yaml (#3071), as
one case of the N6 driver's does.  ManagerRoute's cases read the manager's captures, the files of
dev/stream/tests/data/manager/ itself, and SharedInputs' those of dev/stream/tests/data/content-store/,
each through the directory above bin/: the walk follows no such join, so the row names both by
hand, and not manager/node-logs/, which no case of this file reads.  One process of it took
over 900 s, 79 of 119 cases done when CI stopped it on 2026-11-03 (the run of pull request 961).  In
run 41810453064 of pull request
1758 main's 213 cases took 3,145 s on the standard runner, 639, 769, 802 and 934 s in 4 legs (the
slowest 15.6 min), and in run 41814246039, 6 legs, 676, 549, 487, 675, 290 and 506 s (11.3 min, 58
billed minutes as for 4).  7 legs, the count pull request 2673 set: a case's leg was then its place in
pytest's collection order (the file's classes in order, each class's cases by name) modulo the legs,
with places counted after cluster-leg.sh's `alone` cases are deselected (they run apart:
"cluster_tests"),
so slow cases could meet in one leg.  At 840 cases (pull request 2673 merged into main), 6 legs took
1,012, 1,714, 1,005, 880, 860 and 981 s of tests (the second leg in run 44467170290, the others in
run 44476267972, where the second passed the job's time-out, then 30 minutes, and was cancelled);
those runs' case times put the slowest of 7 legs at 1,047 s.  Those legs ran one process each on the
2-core runner, as the job did before Dispatch issue OSSV-737; each leg now runs its share over 4
processes on the 4-core runner (the cluster_tests job's `runs-on` says what that measured).  10 legs
after Dispatch issue OSSV-1029's refresh from run 48197955366 and the split of CopyIdentity's
lake-cache export case into two tests, each within 60 s alone; by that refresh's seconds,
the slowest ended its work at 113.5 s, 160.1 s on a runner 1.41 times slower.
The earlier refresh from runs 47146227957, 47151685586 and 47166067363 used 9 legs; run
47106821910's seconds before that gave 13 ("cluster_tests").  22 legs after Dispatch issue OSSV-1113's
refresh of the cluster files' rows (dev/stream/tests/case-times.tsv's header says from which runs),
whose cases start their programs through the tools bootstrap, and Dispatch issue INFRA-9602's removal of 13
of its cases.  Each file's cases are dealt by their seconds ("cluster_tests").  The table retains
main's measurements where it changed a case and OSSV-1396's measurements otherwise.  7 legs now, since most of
its cases were deleted.  Cases
of ClusterRoute that came later have no row and are dealt at the median, so measure the time of a leg and
do not model it.
test_ossv_job_cluster_logs.py runs the build cluster's manager-route node-log recovery cases in 2 legs.
It loads test_ossv_job_cluster.py's fixtures by path without collecting its tests again, serves captured kubelet and
container-runtime answers through a loopback Logging API, and uses controlled clocks for the 90 s read budget.
Its row names its own file, and test_ossv_job_cluster.py with each file under dev/stream/ that the
walk reaches from it: the walk follows the file's `HERE / "test_ossv_job_cluster.py"`, so
test_the_cluster_tests_router_names_every_file_each_suite_reads holds those names.  The row names
by hand every file of tests/data/manager/, which the file reaches through the directory above
bin/: the manager's captures that the fixtures read and, in node-logs/, the captures that its
Logging API serves.  It names neither tests/data/content-store/, which SharedInputs alone reads and
the file does not inherit, nor the two scripts of bin/ that test_ossv_job_cluster.py's row names
though no file the walk reaches names them.
1 leg: in the merge queue run 48931942127 of pull request 5159 (job 150496634555, on
ubuntu-24.04-4core, 4 processes) the call lines of its 21 cases sum to 147.3 s, the slowest 22.0 s,
and pytest ran them in 43.9 s.  Those are pooled seconds: no run has timed a case alone.  By them,
as dev/stream/tests/case-times.tsv held them, by calculation the leg's work ended at 40.1 s,
56.5 s on a runner 1.41 times slower.  By the seconds of OSSV-1113's refresh (test_ossv_job_cluster.py's
paragraph above), still 1 leg: its work ends at 71.3 s, 100.5 s on a runner 1.41 times slower.
2 legs since most of the later cases were deleted.  A new case deals all of them again.  Measure the time of a
leg then, and do not model it: two long cases that follow each other in one process set it.
test_ossv_n6.py, the N6 driver's, runs the N6 driver's cluster, pod and shard scripts, and the
build-cluster runner through a wrapper the driver takes as $OSSV_JOB (every case points that at a
stand-in, so the job tool is not read).  The driver runs the peaks reader for a unit's memory peak.
One case (RunnerImage) reads bin/testdata/fork-pin-images.yaml.  3 legs
then: its 425 cases took 631 s in one process on a loaded dev box;
on ubuntu-24.04 (run 45355675650 of pull request 3691, #3631's change into a branch at main's merge
of pull request 3486) the 3 legs' jobs took 222, 203 and 167 s, their test steps 200, 182 and 146 s.
2 legs since W12, and by the seconds of run 48197955366 still 2: the
slower ended its work at 117.5 s, 165.7 s on a runner 1.41 times slower.  10 legs after OSSV-1113's
refresh (test_ossv_job_cluster.py's paragraph above): by those seconds the slowest ends its work at
116.1 s, 163.7 s on a runner 1.41 times slower.  2 legs since most of its cases were deleted.
QueueCheckStage loads the queue check as a module, whose build cluster stage it runs.
Its cases stage files of tools/oft in the trees they build and import modules of oft, which import
and read others of the package when they are imported; no case reads tools/oft/tests/.
test_ossv_lean_build.py, the Lean build's, runs the Lean build script and the scripts of its jobs B
and C, loads its table of projects (bin/ossv_lean_projects.py) with importlib and runs it with
python3, and reads the Lean program of job C.  The build script runs $OSSV_JOB, by default the job
tool, and every case points that at a stand-in, so the job tool is not read; the build script loads
the build-cluster runner beside $OSSV_JOB for the limit of JOB_DEADLINE, so the cases copy the
build-cluster runner and its key module (bin/gcs_key.py) beside the stand-in.  The test file
imports the standard library and pytest, and one case imports ossv.rendered from src/ossv.  Its
cases read the six
fixtures of bin/testdata/lean-split/ (the split of job C, Dispatch issue OSSV-800).  In one process
it ran past the 900 s that tests/run_outside_tests.py gives one file (tests/outside_tests.tsv).  4
legs then: with 3, one leg ran over the 600 s for one leg that round 9 of Dispatch issue OSSV-571
asks for, in pull request 3361 (Dispatch issue OSSV-800).  8 legs on main from pull request 3923
(Dispatch issue OSSV-917), whose 1,218 cases took 511, 747 and 392 s in 3 legs on the build
cluster at a test commit of legion/OSSV-917 on 2026-11-27; their merge held 1,553 cases, and its
6 legs took 612, 487, 639, 523, 557 and 714 s of tests at the merge of main into legion/OSSV-917 on
2026-11-28 (3,532 s in all), so 8 legs gave each about 440 s.  18 legs after Dispatch issue OSSV-1029's refresh
from run 48197955366; the earlier refresh used 13, and run 47106821910's seconds before it gave 10.
By dev/stream/tests/case-times.tsv's refreshed seconds, the slowest
ended its work at 115.8 s, 163.3 s on a runner 1.41 times slower, within the 180 s work budget.
36 legs after OSSV-1113's refresh (test_ossv_job_cluster.py's paragraph above): by those seconds the slowest
ended its work at 122.5 s, 172.8 s on a runner 1.41 times slower.  After Dispatch issue INFRA-9602 deleted 11 of
its cases, the deal by index put the slowest of 36 legs at 137.1 s, 193.4 s on a runner 1.41 times slower, over the
budget; 39 legs end the slowest at 119.5 s, 168.4 s.  15 legs since half of its cases were deleted.
Its real-Lean cases skip here, as CI
has no OSSV_TEST_LEAN.  The table's shared-file imports src/ossv/rendered.py and its
package file src/ossv/__init__.py (Dispatch issue OSSV-668), which the cases copy beside their
bin/.

### The reach step: the made-from records

The made-from records, which the made_from job checks: that job runs the head's made_from.py --check
of each unit that this block names.  It is a slow test job ("What runs where").  The block puts units
whose head tree holds a made-from.tsv under its proofs/provenance/ in one of two lists: strict where
the change touches the unit's proofs/provenance/ or its images/dune, or can move every record, and
proofs only otherwise, which is every other unit with a record.  On a pull request of this repository
both lists are empty and no leg starts, and the block's line names the units that the change reaches:
the strict ones, and each other one whose proofs/ it touches.  So exit 3
fails a merge queue group for the same units as before Dispatch issue OSSV-737, and the group
still checks every unit.

- made_from_units, the strict units, a list of the reach step alone (its summary line names it; the
  plan job gives it to no job, since each leg of made_from takes its units from its matrix,
  made_from_legs, below): exit 3 of --check (the record names no path twice, and every
  row that differs is one a run gives again, for a file that the record holds in no row of another
  kind) fails such a unit.  When the change can move every record (below), the list is every unit
  with a record.  Otherwise it is each unit with a changed path under its proofs/provenance/, or at
  its images/dune (the generator reads it), whose head tree holds a made_from.py or a made-from.tsv
  there.  No other file under images/ names a unit.
- made_from_proofs, the proofs-only units: each other unit with a record, whether the change
  touches its proofs/ outside proofs/provenance/ (Dispatch issue OSSV-348) or does not touch it.
  Exit 3 of such a unit is a warning, exit 7 fails it.  The job checks it only when the plan's hold is none (the
  job's if: and its records step), which a merge queue group and a push always have.

The changes that can move every record (made_from_why, which the block's line names):

- a run with no base to compare with (ROUTED is not true);
- a path that git quotes, or a .gitattributes;
- a path of MADE_FROM_READS, a path outside the units that a generator reads.  A word that ends in
  / names a directory and each path under it, and any other word names one file.  The shared
  generator of Dispatch issue OSSV-400, dev/licence/made_from.py, reads tools/oft/rocq.py (its
  READS), and each unit's made_from.py calls it;
- a change of the made_from job or of the MADE_FROM_READS line.  The block compares the parsed
  made_from job and the text of the line in the head's pr.yml with the base's.  The parser drops
  every YAML comment, so no YAML comment counts: not the job's comment above it, and not one among
  its keys or steps.  A comment inside a run: script of the job is part of that script, and it
  counts, and so does a comment on the MADE_FROM_READS line.  A change to another job counts only
  when it changes that line.  A step of the job whose run: is the call of a script of
  .github/scripts/pr/ is compared as that script's text, read from head/ and from the base
  (Dispatch issue OSSV-841), so a change to the script alone counts as the same change made in the
  job's own text would.  A base that git cannot show, or that has no such job, line or script,
  counts as a change.

made_from is true when made_from_units names a unit, or when the change starts the leg of the
tests of dev/licence/ alone.  That leg starts on a change to a path of the made_from job's
checkout list, which the block reads from the base's `tools/publish/pr_checkout.py patterns
made_from`: the list that the job checks out, and that the tests read.  On a base with no checkout
guard (no tools/publish/checkout_inputs.py) the job checks out the whole tree, so every change
starts the leg.  Where no unit is strict or proofs only, the block's line names that path, or that
reason.  The job runs on made_from true, or on a made_from_proofs that is not empty when the plan's
hold is none: so in a merge queue group and on a push it runs whenever a unit has a record.  The
base of a pull request of theorem-labs/oss-verify-proofs has no checkout guard, so every run there
starts the dev/licence leg, and the job starts under the label hold too, with the held legs: the
strict units' and the tests'.
Wherever it runs, a leg of it runs the tests of dev/licence/.  changed.txt lists both sides of a rename
and the path of a deletion, so a move between two units touches both.  A unit that the change
deletes, or whose two files it deletes, has nothing to check: the head tree holds no record of it,
so the block does not name it.

The job's matrix is one of two more answers, which the block writes from the two lists:
made_from_legs, a leg for each unit of either list and one for the tests of dev/licence/, and
made_from_held_legs, the same without the proofs-only units. Each leg has `dir`, `units` and `proofs`, with no
CPU selector ("made_from", THE LEGS); all use runner_4cpu or its matching hosted fallback (THE RUNNER).

The block reads only changed.txt, ROUTED, BASE, whole, head/ and the base's tools/publish/, so
tools/oft/tests/test_workflow_verdicts.py (MadeFromReachTest) runs its text alone.  It makes its
JSON with python, so that test needs no jq.

### stream_tools: the paths and lines of the change

The paths under dev/stream/ this change touches go to the stream_check job, in this run's artifact
`stream-changed`, which the reach step writes whenever it answers stream_tools true; a change that
touches no path under dev/stream/ writes an empty list, which the checker reads as a change that
names no path of the tools tree (in a run that starts every slow job for a change elsewhere, it then
reads this repository's own code whole, and an imported file only on the lines that differ from its
import).  The job's download step fails on a missing artifact, which never reads as "everything".
An artifact and no job output: a change that brings dev/stream/
whole writes a row per file, and as an output that list became the environment of the job's step,
which failed to start ("Argument list too long", run 41439353720 of pull request 496, the first into
main).  `^"?dev/stream/` in the grep of the list: git quotes a path holding a '"', a '\' or a control
character whatever core.quotePath says, and a quoted line that did not match '^dev/stream/' used to
skip this job altogether while `required` stayed satisfied, which was widest for the worst names.

The stream_check job then adds the lines: a `dev/stream/<path>:<start>-<end>` row per run of lines
the change wrote since the base the plan resolved, after the plan's rows.  Its checker reads an
imported file against the bytes it was imported with: one whose bytes still hash to its manifest.d/
entry carries nothing anybody here wrote, and one whose bytes moved away is read on the lines that
differ from that import, together with the lines named here (dev/stream/src/ossv/tools_check.py, its
lint_scope).  So the hunks are what make a tool this pull request rewrites answer for the lines it
rewrote; without them the measured debt could never fall.  A file this change ADDS carries no hunk
row: for this repository's own code that costs nothing (it is read whole), and an imported file is
judged against its row, not against a base that never held it.

The lines come from the checker's own parser of `git diff --unified=0`
(dev/stream/src/ossv/tools_check.py, parse_diff, through `--write-changed`), the base's copy of the
checker, as the check below is, run over the change's tree (`--root dev/stream` of head/): the plan
job's answers decide which judging jobs run and what `required` demands of them, so no code of the
change runs on its runner (the change the base pins aside, above), and this step runs in the
stream_check job instead.  Code that runs in the plan job could rewrite that job's outputs, which
GitHub reads from a file under RUNNER_TEMP when a step ends, and the base's tools that the steps
after it run, whatever variables are taken out of its environment (a stand-in did both:
tools/oft/tests/test_workflow_verdicts.py, PlanRunsNoChangeCodeTest).  The stream_check job runs
the base's checker over the change's tree, so it works the lines out, from the base the plan
resolved, with that same one parser.  Its history holds the base (a pull request's merge commit has
it as its first parent, a merge queue group's base is main below the group, a push's `before` is
main below it); a base it does not hold, as after a force push, is fetched as that history was.  A
run with no base to compare with has no lines to write.  These two steps (the lines and the check),
the last of the job's leg check, and every step before them, run no code of the change: the
collection does, in the job's leg collection, on another runner ("stream_check"), and the legs of
stream_tools run its tests.

### lint: each check's own result

Four steps judge the change on their own: the strip check and lint by the base's rules (the lint
job), and the findings ledger and the name scan of the files of the release tree the change adds or
changes (the base's ossv-binscan; in a pull request's run and a merge queue group), in the
lint_records job beside it.
Each runs after a failed one of its job, so each reports its own result in one
run (Dispatch issue OSSV-737, R7), and neither job needs the other: each holds at most 180 s of
work (Dispatch issue OSSV-1029, W5).  Before, each had GitHub's implicit
success(), and the first failure skipped the rest: on pull request #3207 the scan step of run
44800748646 failed at 19:32:47Z on 54 zlib proof files, and the next three runs (44805092439,
44809036886 and 44816946864) failed "lint, by the base's rules" first and skipped the scan, which
hid its failure for hours.

lint_records uses the pool's two-CPU set through the plan's runner_2cpu, with ubuntu-24.04 where that output is
empty.

Their `if:` is `!cancelled()` and their job's base step's success, and for those after a left-out
step also that step's not failing; the strip check's also names the job's first leg (THE PARTS).
Without the base a step can read nothing and pass: the ledger
exits 0 when base/ holds no tools/oft/ledger.py.  Lint's `if:` names the left-out step because lint
reads each changed file from the checkout: without that step, lint reads none of the changed files
that the checkout leaves out.  lint_records always takes lint's checkout without the proof
libraries, so it runs lint's left-out step, the base's lint-left-out.sh, in every run whose base
step passed, before the name scan and the render, as lint does on that checkout: the step checks
out each changed file that the checkout leaves out, and the base's guard at its end
(`pr_checkout.py lint`, where the base's tools/publish/checkout_inputs.py answers `--narrowing
checkout-inputs/1` true; Dispatch issue OSSV-1091) stops the job, naming each path, where head/
lacks an input of lint's metadata projection: every file but the proof libraries' bodies, each
library's lib/dune and lib/Instances/, and every changed file.  So the render reads no checkout
that no guard checked.  The scan does not pass a file unread: it reads every blob it scans from
head/'s objects, the changed files that the left-out step checked out among them; a base's scan
that has the fetch (Dispatch issue OSSV-998) fetches from origin, in one request with no retry,
each such blob that lint_records' checkout still does not hold (such as a proof library file of a
project the change makes public); and a blob still missing, or one whose fetch failed (a
`::warning::`), is UNKNOWN (exit 3), never a pass.  A base's scan without the fetch reads only
the blobs head/ holds.  The ledger comes before the left-out step, so its `if:` does not name it:
GitHub gives no outcome for a step that has not run yet, and actionlint refuses the id of a later
step.

The left-out step fetches the blobs that the checkout lacks in one request, since the lazy fetch of a
checkout asks for one blob a request.  The 15,549 left-out files of #2815 used the job's 90 minutes
with a fetch per blob, and this step took 121 s for them.  500 of them took 372 s in 500 fetches and
13.9 s in one.

Over #2869's change, on a hosted 4-core
runner, the scan took 31 s of choosing the files and 31 to 33 s in all, as choosing grows with the
tree and not with the change (run 46137471141).  A pull request's run takes the 1-second path
instead, with no cut and no scan,
for a change whose every path the release cut's plan neither carries nor reads; the merge group
never takes it (Dispatch issue OSSV-998).  The scan fails itself at 180 s, under its own 15
minutes, so the work cannot grow quietly; the cap's clock starts after the 1-second program, which
runs under a timeout of its own (10 s, BINSCAN_PATHS_SECONDS), so a pull request's run whose
1-second program times out can take about 190 s.  A base without the scanner is UNKNOWN and exit
3, but in the public repository.

The step "generated files equal their rendering" keeps the implicit success(), since it runs the
change's own tools for a maintainer's change to tools/: it runs only when every step before it in
lint_records passed.  Each job still fails when any of its steps fails; required fails on either,
and the check jobs need lint's success, so no proof check starts for a change that lint refuses.

THE VERDICT OF LINT BY THE BASE'S RULES.  The step lints by the tools the plan names (its `tools`
output, `base` or `head`, and the reason is in its log), so that a run has one answer; `head` is
only for the change the base's migration pin names ("The trust boundary"; tools/oft/migration-pin.yaml
says why).  For a `head` answer the base's rules still run and their exit status is reported, and
the change's own tools, the same ones its check jobs run, give the verdict over every file.  Nothing
goes unchecked: the tools that judge the tree are the tools that land with it, and the
whole_tree_lint job runs the whole-tree lint with them too, in every run that starts it (on a pull
request of the internal repository, by its path rule; "whole_tree_lint" says why).

THE MERGE QUEUE GROUP'S LINT.  A group's lint by the base's rules takes the checkout without the
proof libraries, as a pull request's does, and reads every file (on 16 CPUs, the whole tree) only
where a pull request's does: a changed file that lint.read_by_every_verdict names, or the change the
base pins (Dispatch issue OSSV-1029, decision 3; the plan job's lint_gate step,
.github/scripts/pr/plan-lint-gate.sh, and lint.sh).  That holds only while
whole_tree_lint runs in every merge queue group and required judges it: that job reads every file with the
change's own tools, so nothing reaches main that a whole-tree lint did not read.  For the same change
lint's step took 41 s in that checkout and 189 s in the whole tree (lint jobs 141550913445 and
140052902239).  A group whose change touches tools/oft/ is judged by the same rule: in CI the
base's tools run, so a change to the head's tools/oft/ changes no verdict on another file (comment
787a3f1e on Dispatch issue OSSV-1029 took out the clause that gave such a group every file).  A
push to main keeps the whole tree.

THE PARTS.  A pull request or a merge queue group whose lint reads every file (the every-file arm
above: one that changes a file every verdict reads, and the change the base pins) lints in four
legs of the lint job, each on the whole tree and 16 CPUs as the one leg is (THE RUNNER): `cross`,
`0/3`, `1/3` and `2/3`, the four parts the whole_tree_lint job lints the whole tree in
("whole_tree_lint", THE PARTS).  A pull request took them after the merge queue group, by comments
d3b4dbc8 and c682f984 on Dispatch issue OSSV-1029 (Why, below).  Every other run, a push to main
among them, keeps one leg, `all`, the one lint of before.  The plan's lint_gate step writes the
legs (plan-lint-gate.sh, `lint_parts`), the job's matrix takes them (`part`, and `all` where the
plan wrote none, as on a base from before the parts), and the lint step gives lint.sh its leg's
part as LINT_PART:

- `all`, or no LINT_PART: one `oft lint`, with the flags of before the parts;
- `cross`: lint's cross-project mode, the same command with `--cross-project`, so with every flag
  of the one lint;
- `K/N`: its per-project mode over group K of N of the tree's projects.  `oft lint-inputs` writes
  the group's input files from the whole tree, with the flags of the one lint that it takes
  (`--changed`, `--pr-kind`, `--pending-base` and, where the one lint takes it, `--changed-only`),
  and `oft lint --project P ... --inputs DIR` lints the group from them.  The per-project mode
  takes none of those flags itself; the ledger's `--base` and `--skeleton` change only what the
  cross-project mode finds, and go to it alone.  A group with no project lints nothing and passes.

Together the four parts find what the one lint finds with the same flags, each finding once, and a
leg fails exactly when its part has a finding (tests/test_lint.py, LintJobParts, runs lint.sh by
each part over a tree with a finding planted in each part, as a pull request's run and as a merge
queue group's, each with its kind; tests/test_workflow_verdicts.py, LintPartsTest, holds the flags
of each command and the gate's legs).  Where the plan
names the change's own tools (`head`), they lint the same part after the base's, with their own
flags.  For a project part the base's grouping helper uses their oft, selected by PYTHONPATH.

The groups are [`tests/lint_part.py`](tests/lint_part.py)'s (project_groups), one source for both
jobs: whole_tree_lint's test imports it, and lint.sh runs the base's copy by its path, as every lint
script reads the base.  It lives under tests/ so that it is in no key: keys.NOT_THE_CHECKER leaves
tools/oft/tests/ out whole, where a new file of tools/oft/ci/ would be the checker and re-key every
unit (rule D11), and the gates' proof split hashes no file of tests/.  The input directory is
temporary and removed on success, an empty group, or failure.

The strip check reads the whole change and no part of the tree, so it runs once a run, in the job's
first leg, `all` or `cross`: its `if:` reads `strategy.job-index == 0`, which is also true in a job
with no matrix.  The checkout, the base step and the base's guard of the checkout run in every leg,
since each leg lints its own checkout.  The one leg `all` is named `lint`, as the job with no
matrix is, and a part's leg `lint (<part>)`.

TIME-OUT.  45 minutes: the larger of 45 and the job's longest finished run of 7 days, 20.52 minutes,
rounded up to the next 5.

THE RUNNER.  The job's runs-on follows the plan's two answers: the standard runner, ubuntu-24.04,
for the checkout without the proof libraries; 4 CPUs for a lint that reads only the changed files;
16 for one that reads every file, the four parts and the one leg alike (docs/checking.md, "lint: the
runner", says why each arm takes its size).  Here the 4- and 16-CPU arms take the self-hosted pool's sets of
those sizes, by the plan's runner_4cpu and runner_16cpu, and in the public repository, where those
outputs are empty, ubuntu-24.04-4core and ubuntu-24.04-16core (Dispatch issue OSSV-1029, R7, and
its comment d3b4dbc8).  The standard runner stays hosted in both.

THE BASE'S FETCH. Both full-head arms start the base's one-commit, blob:none fetch in the existing
checkout-setup step, after the restore and before checkout writes the disk. Only the every-file arm
configures parallel checkout. The fetch uses a bare store of its own; the base step waits for its
exit status, then makes the same sparse worktree. Head and that store read each other's objects
through objects/info/alternates. A failed fetch or missing result stops the base step before lint.
The left-out arm and lint_records keep their in-place fetch, without the full object-cache rewrite.
Lint keeps the job's token in the store's config as its checkout keeps it in head/'s.
[The base-fetch contract](../../docs/checking.md#lint-the-bases-fetch) explains the store, failure
propagation and head's lazy reads of blobs neither store holds.

Why.  In run 48655769055, a merge queue group that changed tools/oft/ (such a group then read every
file), the every-file arm was one hosted 16-core job of 255 s: the restore of main's object store
21 s, the checkout 36 s, the base step 24 s, the tools' dependencies 3 s and "lint, by the base's
rules" 168 s; it ended at 302 s of the run.  Without the clause for tools/oft/, 10 of the 100 merge
groups the issue froze take this arm, in a replay of their saved inputs (comment 787a3f1e).  In
parts each leg holds the same restore, checkout, base step and dependencies, and its part of the
lint in place of the whole.  In run 48997931738, on the pool's 16-CPU set, the one leg `all` took
300 s, over a job's 225 s, and each of the four parts 211 to 222 s, the lint step 57 to 59 s of
them.  24 of the 100 pull-request runs the issue froze take this arm, so a pull request whose lint
reads every file takes the parts too (comments d3b4dbc8 and c682f984).  The whole_tree_lint job,
which lints the same tree in the same four parts with the change's own tools, took at most 154 s a
part on ubuntu-24.04-16core and 209 s on the pool's 16-CPU set, in three runs of each part on each
before the base's fetch moved into the background.  With that fetch in the background both jobs'
parts took 170 to 184 s on the pool in run 49006883582, and 175 to 184 s in run 49012726542, where
the same fetch in its old place with git's fsync off (`core.fsync=none`) gave a longest part of
193 s, the whole 193 s a part has (Dispatch issue OSSV-1029, comment 7911399d).

What it costs.  Here the legs run on the pool's 16-CPU set: whole_tree_lint's four parts took 645
to 745 s of node time there, US$0.065 to 0.075 a run, against 10 to 11 billed minutes, US$0.42 to
0.46, on the hosted 16-core runner (the earlier three runs of each part,
"whole_tree_lint", WHERE IT RUNS). A run of one leg starts one job, as before the parts.

### tests

The tools' own tests, tools/oft/tests, and the Buck2 tests, buck2/internal/ci/tests,
buck2/internal/proxy/tests and buck2/rules/rocq/tests where the tree has them and buck2/gen/tests where it
has that folder and buck2/internal/ci/tests too, in three legs (LEGS, below) of one pool of processes,
one per group of a module's test classes, part of a heavy class or class alone
(tools/oft/tests/parallel.py; PARTS and GROUPS, below), on every file but the proof libraries (THE CHECKOUT,
below).  The pool leaves out one class by name (parallel.py's LEFT_OUT_CLASSES): test_rocq_dep's
RealRocqDep, whose tests run the checker image's own rocq dep (Rocq 9.2), which this job has not, and fail
where it is missing, and the whole build of ci.yml runs them in the checker image.  The tools' test of
this whole repository (test_this_repository_is_clean, which set this job's floor and its runner
while it ran here) is the whole_tree_lint job's, and the pool here lists it as skipped.  The
enrolment tests, and the publishing tools' tests, which ran here after the pool in one process, are
the enroll_publish_tests job's, in a pool of the same kind.  This job
starts in every run that starts the slow test jobs, beside the whole_tree_lint job, which runs the one
test the pool here skips, and beside enroll_publish_tests ("What runs where"); the required job's
collecting step wants it passed wherever the plan answers tests.

PARTS.  Each leg runs by the seconds pooled of tools/oft/tests/class-times.tsv (`--weights`), as each
leg of enroll_publish_tests runs by its own file ("enroll_publish_tests", THE HEAVIEST CLASSES IN
PARTS, says how a class runs in parts, and when its row says `whole`; THE WEIGHTS, what each column
of seconds holds): it starts the heaviest class first, and runs each class that weighs more than
parallel.py's CAP, 100 s, in parts of a process each (its step passes no --cap: THE CAP, below).
No row of the file weighs more than the 100 s cap, so the pool
runs no class in parts (the file's header says how its rows are measured).  A weight
decides only the order in which the pool starts
the classes, how many parts a class runs in and which classes share a process, never whether it
runs; a tree without the file runs the pool with each class whole and alone, and says so on the
pool's first line.  The file is refreshed from the logs of this job as "enroll_publish_tests",
THE WEIGHTS, says for that job's file.

PRIVATE-DATA FIXTURE.  `test_lint.PrivateData` renders its initial fixture once per class process.
Each fixture use receives its own `TreeCopy`, so mutations reach no other test.  Deliberate renders
after a test changes its input still run.  The class retains all 48 tests and their assertions.

GROUPS.  By the same weights the pool runs the classes of a module in groups of 100 s (parallel.py's
CAP) or less, a process each, as each leg of enroll_publish_tests does at its own cap
("enroll_publish_tests", THE CLASSES OF A MODULE IN GROUPS, says how, and what keeps a class out
of a group).  Why: each process
pays Python's start, the imports and its module's setUpModule, and a group pays them once for all
its classes.  Measured in a development pod (Dispatch issue OSSV-737), test_generate's 22 small
classes took 76.1 s in a process each and 59.4 s in one process, and test_disclosure's 12 took 30.0
and 20.4 s.  OSSV-276's architect approved groups as a departure of the same kind as the parts: the
same tests run, with the same outcomes, and only the unit of the pool changes.  At first a group held
only classes under 10 s.  On 2026-11-22 the architect chose this layout, groups of every class that
can be in one (Dispatch issue OSSV-737).  Dealt over the tree of pull request #2869 that made that
change, with no test run, the pool's 424 classes and parts (422 classes) are 72 units, where groups
of only the classes under 10 s made 110: 54 groups of 406 classes (1,951.9 s), 15 classes alone and
three parts of one class (269.3 s each), which are still the longest units.  The heaviest
group is test_workflow_verdicts' 47 classes (248.9 s).  Measured on CI (Dispatch issue OSSV-737): in
five scratch runs on 2026-11-22 of a change into main that starts this job and enroll_publish_tests
(runs 45036283727, 45036283893, 45036285143, 45036285527 and 45036291967), at p90, with the waits
for a runner left out, this job ended 13.20 minutes after lint.  In each of the five runs this job
failed only on test_parallel's checks of the 10 s rule, which this change replaces.  Those runs
billed about what runs of the groups of only the classes under 10 s billed: five runs a side cannot
tell the two apart, since the runners' speed moves a run's billed minutes more than the layout does.

THE CAP.  300 s until Dispatch issue OSSV-1029's W12, then 120 s, which OSSV-1029's architect
accepted on 2026-12-03: a process's group must fit in one leg's 127.7 s of work (LEGS), and by run
47106821910's seconds 4 groups of this pool and 9 of enroll_publish_tests' weighed more than that at
300 s.  The more, smaller groups each pay their module's import and setUpModule, which that run, at
300 s, did not measure: the issue's c1 runs at its final head do.  Dealt over the tree of that
change, with no test run, by the seconds pooled of runs 47146227957 and 47151685586 (LEGS), the
pool's 614 classes (151 with no row, each weighing the median of the rows, 1.5 s) are 88 units: 72
groups of 598 classes and 16 classes alone, 2,313.5 s in all.  The heaviest is test_held_content's
group of 13 classes, 119.6 s.  Then 100 s, which OSSV-1395's architect set: at 120 s, in attempt 2 of scratch
run 51635912656, on the pool's 16-CPU set, the legs' test steps took 119 to 129 s, 181.9 s on a runner
1.41 times slower, past the 180 s of LEGS; at 100 s, in scratch run 51667579300, they took 100 to 106 s.
This job's step passes no --cap, so its legs keep parallel.py's CAP.  On 2026-12-10 OSSV-1029's
architect gave enroll_publish_tests' legs K/N `--cap 60`, and its hosted leg keeps parallel.py's
HOSTED_CAP, 231.1 s, whatever --cap says ("enroll_publish_tests", THE LEGS and THE HOSTED LEG).
In the earlier three-leg, sixteen-CPU
model, the rows refreshed from the four pool runs above ended work at 115.6 to 119.1 s at 120 s, at most 167.9 s on
a runner 1.41 times slower. Before that refresh, test_review's rows measured on
hosted 16-core under-weighed its groups on the pool: leg 1's group weighed 116 s and ran 161 s.
Replaying the deal against those measured seconds after the refresh gives 119.1 / 113.1 / 115.4 s,
where the old deal gave 135.2 / 161.1 / 135.4 s (Dispatch issue OSSV-1029).

LEGS. The job is a matrix of three legs, on 16 CPUs, and each leg runs its share of the one pool
(`--leg "$LEG/$LEGS"`: matrix.leg, and strategy.job-total, the matrix's size), dealt by the
file's seconds pooled as the legs of enroll_publish_tests deal
theirs ("enroll_publish_tests", THE LEGS), so that the legs together run each class, part of one
and group of classes exactly once.  required reads the matrix's one result, a success only when
each leg passed, and its failed-tests step names a failed leg `tests (<K>)`.

The historical sizing rule held each leg to 180 s of work on a runner 1.41 times slower than the ones its times were
measured on (the architect's slow-runner margin): its units' seconds pooled over its processes, one
a CPU, as its pool starts them, times 1.41, are 180 s or less, so a leg's work ends by 127.7 s at the
speed measured.  Run
47106821910 (Dispatch issue OSSV-1029's W12, scratch pull request #4563) ran this job's legs on
each runner, as many processes as the runner has CPUs, and by its seconds one leg on 16 cores ended
its work at 119.9 s.  One leg ran slower: its test step took 196 s in run 47146227957 and 168 s in
run 47151685586 (2026-12-03), whose seconds pooled, 1.4 times run 47106821910's, are now the
file's (its header says which jobs).  By them one leg ends its work at 145.0 s, 204 s on a runner
1.41 times slower, and two legs at 119.6 and 118.8 s: 2 legs on ubuntu-24.04-16core, about
US$0.25 a run.  OSSV-1029's architect chose the layout's runners on 2026-12-03 by the spec's R6,
the cheapest runner whose legs fit.
The earlier three-leg sixteen-CPU layout dated from 2026-12-09 (comment 1d7abfcf on Dispatch issue OSSV-1029, C): at two legs on the
pool's 16-CPU set the tests step took 155 and 170 s (run 48323249819), so three should take about
110 s, besides 36 s of checkout and the released units' 15 s in the one leg that runs their tests.
By the file's rows the pool is 103 units, 3,211.8 s, and three legs hold 1,070.5 to 1,070.7 s
each, where two held 1,605.9 s each.  The three legs end their work at
119.3, 119.2 and 117.5 s, 168.2 s at most on a runner 1.41 times slower: as at two legs, each leg
ends with its heaviest unit.
The released units that tools/budgetwit's released-unit tests read, RELEASED_UNITS at RELEASED_PIN,
which dev/stream/budgetwit-layer2/released.py holds and says why (a release has no dev/stream/), are checked out
(13 to 15 s, by the issue's plan) only in the leg that runs those tests: a step before them asks
parallel.py which leg that is (`--holds oft.tests.test_budgetwit_tools.BudgetwitReleased`), which
discovers and deals as the leg does and runs no test (about 2 s in a 4-CPU development pod).

RUNNER. Sixteen CPUs, a process a CPU
(`--jobs "$(nproc)"`, which the step `holds` passes too, so its ask uses the pool's own command):
nproc counts a hosted runner's CPUs, and on a runner of the self-hosted pool its pod's CPU quota,
where the affinity set counts the node's (Dispatch issue OSSV-1029).  oft lint's pools, and the tests' loads
of the whole tree (helpers.load_whole), take the same count from tools/oft/lint.py's pool_cpus: facts.load's
own default, facts.cpus, stays the affinity set, since keys.checker hashes facts.py and a change there moves
every proof unit's key.  The whole-tree lint test stays whole_tree_lint's, with the whole tree; this job
checks out every file but the proof libraries, of which it keeps zlib's shared contracts (THE CHECKOUT).
On the pool's 4-CPU set the legs' test steps, bound by the CPU, took 145-162 s (scratch run
51626860823), 204-228 s on a runner 1.41 times slower, past the 180 s of LEGS; on its 16-CPU set, with the
rows of tools/oft/tests/class-times.tsv and parallel.py's CAP of 100 s, they took 94-110 s (scratch run
52751821281), 133-155 s on such a runner. Each leg used 4.2-5.2 of the 16 CPUs in scratch run 52240942665.
So in this repository the job takes the pool's 16-CPU set through runner_16cpu, and in the public
repository ubuntu-24.04-16core (Dispatch issue OSSV-1029, R7, decision D), as whole_tree_lint does.
The reach step writes each pool label only in its internal marked block,
which the release cut removes. An empty runner_2cpu, runner_4cpu or runner_16cpu then selects its matching
hosted fallback; no public release requires access to the internal pool.

TIME-OUT. 30 minutes, over twice the slowest run of this job on 4 cores, as one pool before its legs
(11.3 minutes after lint, in Dispatch issue OSSV-737's scratch runs).

THE CHECKOUT.  Every file but the proof libraries, of which it keeps only the files that ZLIB'S SHARED
CONTRACTS, below, names: proofs/<p>/<h>/lib/ (in the per-project
layout projects/<p>/<h>/proofs/lib/) is 14.54 GB of the tree's 15.12 GB (2026-11-30), and with the whole-tree lint
test skipped (the whole_tree_lint job runs it, on the whole tree) one test reads under it, ZLIB'S SHARED
CONTRACTS, below ("What runs where", THE TOOLS' TESTS, lists what the others read). Measured before that test:
the same 653 tests run and pass either way, and the checkout takes 3-4 s (95 MB, 12,074 files) against 89-116 s for the
whole tree (4.5 GB, 71,119 files), or 5-7 s against 8.2-8.9 minutes for a proofs/ branch's.  Any other
file under lib/ is not on disk, so a test that opened one would fail, not pass on bytes it never read.

ZLIB'S SHARED CONTRACTS.  test_zlib_shared.py runs the unit tests of tests/zlib and its shared.py.  That
script names a zlib fuzz target as the source of each shared contract file, and checks that each other copy,
of a library in the old form, agrees with its source's.  A library in the old form holds Framework/Spatial.v
or Checksum/Spec.v in `Contracts/`.  The script names each other library on stderr and compares none of its
files.  (Adler/Spec.v and Crc/Spec.v have two sources, one for each form of the checksum
model, and it does not compare the two.)  A change of one library can make the copies differ, and no proof
check compares them.  For shared.py the checkout keeps two things of each zlib proof library that has them: the
folder `Contracts/` (1,181 files, 3.4 MB in all) and the `dune` file (14 files; 2026-12-22).  It also keeps the
folder `Instances/`, which no zlib library has today: `oft generate` reads it where a library's `dune` file is
there, and without it would render another README than on the whole tree.
tests/zlib/check.sh runs shared.py too, but needs a part of one zlib proof library built (its first lines say
which), so it does not run here.
No release carries test_zlib_shared.py (release_tree.INTERNAL).  A release can hold back the fuzz target that is
the source of copies it keeps, or keep public main's older files for one (platform-release.yml's
`exclude-units`), whose copies then differ.  The test would fail there on a tree that is right.  The release's
pr.yml still names the three paths, and no test there reads them.

### whole_tree_lint

The tools' test of this whole repository, test_this_repository_is_clean
(tools/oft/tests/test_lint.py, Clean), which lints the tree with the change's own tools, over one
process per CPU, and no other test: the job runs it by its id from tools/ of the whole checkout,
head/, the one checkout the test reads (`python
oft/tests/outcome_record.py oft.tests.test_lint.Clean.test_this_repository_is_clean`, with
OFT_SKIP_REPOSITORY_LINT=0, where the tests job's pool sets it to 1 and so skips the test,
OFT_REPOSITORY_LINT_PART the leg's part (THE PARTS) and its bytecode
under PYTHONPYCACHEPREFIX: "Python's bytecode").  The runner is outcome_record.py's, which the tests
job's pool runs each class with, so that the log gives the test's outcome and its seconds, as the
pool's log gives them for every other test.  A job of its own, so that no other test of the tools
takes the whole checkout with it.

THE PARTS.  The job is a matrix of four legs, `part` `cross`, `0/3`, `1/3` and `2/3`, none
cancelled by another's failure, and the test lints the part its leg names (test_lint.py,
lint_part): `cross` is lint's cross-project mode (`lint.run(cross=True)`), and `K/N` its
per-project mode over group K of N, from the input files `lint.write_inputs` writes for that group.
The groups (tests/lint_part.py, project_groups, which the lint job's parts read too: "lint: each
check's own result", THE PARTS) hold each subject of the tree (`lint.subjects`, over the files git
lists and those a sparse checkout leaves out) once: by the count of its own files
(`lint.project_of`), the most first and by name on a tie, each goes to the group that holds the
fewest files so far, the first of them on a tie.  A group with no project finds nothing.  Together
the four parts find what the whole run finds, each finding once (test_lint.Clean,
test_the_parts_find_what_the_whole_run_finds, with a finding planted in each part: in a file of
docs/ for the cross part, and in a file of each project, so that each group's part has one).  With
OFT_REPOSITORY_LINT_PART unset, as in every run of the test outside this job (the release gate's J3
step, which runs it with the tools' tests, among them), it lints the whole tree in one run.  In
Dispatch issue OSSV-1029's probe on 16 CPUs and 64 GiB (comment 0427f2c5, which comment aa51058c
approved), the groups held 1, 695 and 697 of the tree's 1,393 subjects, with 148,500, 146,157 and
146,156 files; the cross part's lint took 41.73 s, and the three groups' input files and lint
37.41, 40.31 and 38.02 s, with 4.14 s to compute the groups, against 86.86 s for the whole run's
step in the same Job; the parts' findings and donor lines were the whole run's, part by part, and
each input file was byte for byte the whole write's.  These are the lint's own times, not a leg's:
the restore and the checkout come on top in each leg.

TIME-OUT.  45 minutes a part.  A part needs twice its slowest time on the pool (Dispatch issue
OSSV-1029, comment 1ee6a4e9-830f-41d1-9849-d67e8b64183b: a slow pool runner gives a slow pass, not
a failure): a restore of main's object store at the slowest rate seen and the slowest work after
it.  In run 50483863655 parts 1/3
and 2/3 read the 3,401,926,764-byte `git-objects-v1-` cache at 5.4 to 5.5 MB/s, 630 s at 5.4 MB/s,
and the job's 10 minutes then ended them at 99.9% and 98.5% of it, where the same restore takes 45
to 72 s.  In 18 legs of runs 50460053450, 50462624071, 50472885266, 50481508359 and 50483863655 on
the pool's 16-CPU set, a leg's work beside its restore took at most 133 s and a whole leg at most
201 s, and in runs 50542649537, 50537863275, 50556716394, 50553634886 and 50561017203 the steps
after the restore took at most 215 s (job 155955214749 of run 50542649537): 2 x (630 + 215) =
1,690 s, 28.2 minutes, past the 20 the job had.  So the job's limit is the larger of 45 minutes and
its longest finished run in the 7 days 2026-12-13 to 2026-12-19,
7.22 minutes (run 49925134954), rounded up to the next 5 (comment
0fa09203-e112-4e09-b81a-d32bab1dfbe5).  On ubuntu-24.04-16core the slowest whole leg took
154 s in three runs of each part (runs 48421964103, 48443832243 and 48449348587 of scratch pull
request #5038, 2026-12-09 and 10).  The release gate's J3 step that runs the tools' tests whole
takes the job's 45 minutes once per part, 4 x 45 = 180, beside the tests job's 7 x 30
(tools/publish/tests/test_gate_job_publicci.py).  The rule this job had, a restore at 630 s plus
three times the slowest work beside it, to the next 5 minutes, holds at their limits for pr.yml's
other jobs that restore this cache: lint, controls, made_from and check, by their slowest work in
main's 30 merge groups before 2026-12-19 12:10.  private_ids keeps main's 40 minutes: it reads the
cache on the hosted ubuntu-24.04-16core, where its restore took 15 to 20 s, so the pool's
5.4 MB/s does not reach it (Dispatch issue OSSV-1029, comment b41fcbdc).

WHERE IT RUNS.  In every run that starts the slow jobs (plan's `repository_lint`; "What runs
where"): a merge queue group, a push to main that no merge queue run checked, and every pull
request of theorem-labs/oss-verify-proofs, whose main merges with no queue.  So every commit
that reaches a main is read by a whole-tree lint with the change's own tools, which is the check of
record, before it lands there.  On a pull request of this repository it runs by its path rule
("What runs where: the path rules of a pull request", THE WHOLE-TREE LINT), and the group's own
run is the check of record: a change that breaks the whole-tree lint fails the group and takes
the head out of the queue.  Run on every one of
those pull requests, it took the 16-core runner in 69 of the 74 `tests` jobs of the 284
pull-request runs created 2026-11-03 17:00-20:42Z, US$61.03 of that job's US$61.32, a median of 24.5
minutes against 9.5 on the standard runner; job 126172236153 spent 813 s of its 28.2 minutes in the
whole-tree checkout and 871 s in the tests.  The runner: 16 cores, as the lint job takes for a
whole-tree lint, since the test lints over one process per CPU (test_lint.Clean took 718 s on 16
cores in job 134244165864).  Here it is the pool's 16-CPU set, by the plan's `runner_16cpu`, and
ubuntu-24.04-16core where that output is empty, as in the public repository, whose runs the pool's
runner group refuses (tests/test_release_tree.py, POOL_JOBS). This job itself has a sixteen-core base at R7's
comparison commit B; its size does not come from the tests job. A faster hosted runner is no reason
R7 admits (comments 6836b650 and 7911399d on that issue). From
2026-12-09 until that decision it ran on ubuntu-24.04-16core in both repositories (comment 1d7abfcf
on Dispatch issue OSSV-1029, B): the spec's R6 takes the cheapest runner on which a job fits its
225 s, and of the two only the hosted runner fitted the job in one leg, before the parts.  On the
pool it took 244 s in run 48323249819 (restore 50 s, checkout 54 s, lint 122 s), and its three
steps 215 s (run 48230015300: 37, 53 and 125 s); on ubuntu-24.04-16core they took 15, 25 and 99 s
(run 48197955366).  With the parts both 16-CPU runners fitted, and the job stayed on the hosted one
(comment 84b2e3ba on Dispatch issue OSSV-1029).  In three runs of each part on each runner (#5038:
the runs of TIME-OUT, and pool runs 48423160049, 48446173190 and 48447798062) the slowest part took
154 s on ubuntu-24.04-16core and 209 s on the pool, and on the pool only on an idle runner: a pool
job whose node must start waits 85 to 202 s (agent-infra's cluster-grants/cirunners.go,
ci16CPUMinimum).  A run of the four parts took 10 to 11 billed minutes on the hosted runner, US$0.42
to 0.46 at US$0.042 a minute, and 645 to 745 s of node time on the pool, each part on a
c3d-standard-30 Spot node of its own, US$0.065 to 0.075 at cirunners.go's US$0.3621 a pod-hour.  An
idle runner for each part would take three more idle runners on the pool all day, US$26.07 a day,
about what the pool would save at the 66 merge groups a day that cirunners.go counts.  On 4 cores
the slowest run of a part took 329 to 406 s (runs 48420075146, 48446768792 and 48448389615).  With
the base's fetch started before the checkout writes the disk (THE BASE'S GUARD), each part of this
job took 170 to 177 s on the pool in run 49006883582 and 175 to 183 s in run 49012726542, under the
193 s a part has; in those runs a part waited 2 to 100 s for its runner.

THE CHECKOUT.  Each part takes main's object store, then the whole tree, as the job took them in
one leg before the parts, written by git's parallel checkout.  A project part reads only its own
projects' proof libraries, but #5038 measured that narrower checkout: with no object store,
fetching the libraries of parts 1/3 and 2/3 took 388 to 549 s in its runs of 2026-12-09, over a
part's 225 s budget, where the whole tree fits (WHERE IT RUNS).  A step
before the checkout sets `checkout.workers "$(nproc)"` (a process per CPU that nproc counts) and
`checkout.thresholdForParallelism 100`, and so does lint's on its every-file arm, the one lint on 16
cores.  In Dispatch issue OSSV-1029's probe P-tree (run 46348474315) the store, the checkout and the
setup took at most 44.1 s with it on 16 cores, against 70 to 95 s without; on 4 cores it did not
help (55 to 108 s), so no 4-core job sets it.  The probe set `checkout.workers 0`, which git reads
as the CPUs online.  Here this job and lint's every-file arm run on the pool's 16-CPU set ("lint:
each check's own result", THE RUNNER), where git's own count is the node's CPUs, not the pod's
quota of 16 that nproc answers; in the public repository both run on ubuntu-24.04-16core, where
nproc counts the same 16 CPUs.  On the pool neither count made the checkout as fast as the hosted
runner's: with 0 this job's restore took 37 s and its checkout 55 s (run 48210567144, job
147986378587), and with nproc's count 50 and 54 s (run 48323249819), against 15 and 25 s on
ubuntu-24.04-16core (run 48197955366, job 147943645897).  The probe chose its plan's W6's first
branch, one job on 16 cores for this lint and for lint's every-file arm; this job now runs that
lint in four parts, each on 16 cores (THE PARTS), and so does lint's every-file arm here in a pull
request or a merge queue group ("lint: each check's own result", THE PARTS).

THE GIT CACHE.  On a runner of the pool that has the route of the cluster's git cache
(`/etc/git-cache/routes.gitconfig`, which agent-infra's admission mounts into the runner's
container), each part takes main's object store from the cache, not from the Actions cache, whose
restore reads 3.4 GB through the cluster's NAT gateway (Dispatch issue INFRA-9305).  The cache
builds that store itself: for this repository each of its serving pods builds `main.tar` again each
time main moves, to the contract of images.yml's git_objects (the git cache's own documentation, "The
store of main"): the contents of a .git with main one commit deep at the base ref that images.yml
names, `.git/shallow` that one line, origin `https://github.com/<owner>/<repo>`, `gc.auto 0`, no
credential, and HEAD on a commit of the empty tree.  On the unborn HEAD of a new repository
actions/checkout's `git reset --hard HEAD` fails and the action clones again, and on main's commit
it would write the whole tree first (images.yml's comment).  The step before the restore reads
origin's address through the route's file alone, as git reads it with no other configuration (a
longer `insteadOf` of the runner's own configuration wins where git reads that too).  It goes on
only where that address is another one that ends in the repository's name, the cache's address
before it (the git cache's own documentation, "How readers reach it"), and where the route's file gives a
certificate authority for the cache, the one authority curl then trusts (`--cacert`, and `--capath
/dev/null` for none of the system's).  With the route's header for the cache, from the same file, it
downloads `<cache>/_store/$GITHUB_REPOSITORY/main.tar` with curl (`-q`: no .curlrc), through tar
into head.git-route/.git.  The cache serves that file behind the check it makes of a reader of git,
so the job's token goes with it, as HTTP basic `x-access-token`, on curl's stdin: no file and no
argument holds it, and no server gets it but one at the address the route's file names, with a
certificate of the authority it names.  actions/checkout and every later git command reach
github.com.  A routed `git fetch --depth=1` of main, which this step ran first, made the cache
build a 3.59 GB pack for 369 to
382 s and send it in 67 to 83 s more, past the step's 600 s (measured on theorem-us-central1,
Dispatch issue INFRA-9305).  From a pod of a reader namespace on that cluster, on 2026-12-30 at
06:26Z, the download and extraction of the store, 3,610,265,600 bytes, took 13.4 to 13.7 s, and four
at once 12 to 23.5 s each; in the 52 parts of this job that passed with the restore, in 13 runs that
started between 04:00Z and 07:00Z that day, the restore took 13 to 41 s, median 18 s, and the parts
141 to 212 s, median 157 s.  In run 52702131831 the step served the store, 3.4 GB, in 10 to 14 s in
each of the four parts, the restore did not run, and the parts took 132 to 143 s.  curl ends a
transfer slower than 1 MiB/s for 20 s or longer than 120 s, and timeout sends SIGTERM to the inner
bash and each command of its pipeline at 130 s, and SIGKILL 10 s later where the inner bash still
runs: no command of the pipeline ignores SIGTERM, so that no stalled extraction holds the job.  The
step takes the store only where curl, tee and both tars exit 0 and the cache answered HTTP 200: a
redirect or a part of the file (206) is no store, whatever tar makes of its body.  tee gives the
same stream to a second tar, which writes the SHA-1 of the pack's bytes but its last 20 as they
come; the inner bash waits for it once the extraction ends.  Before it moves the store to head/, the
step checks it: one pack and its index; the pack's last 20 bytes the SHA-1 that came with it, and
each other file of the pack (its index and reverse index) whole, its last 20 bytes the SHA-1 of the
bytes before them, as git wrote each; the base ref a commit, `.git/shallow` that one line, origin
exactly `$GITHUB_SERVER_URL/$GITHUB_REPOSITORY` (actions/checkout deletes a store whose origin
differs), no extraheader or authorization in .git/config, HEAD on a commit of the empty tree; no
loose object but HEAD's commit and the empty tree, the two the cache writes after its fetch; and
each object of main's commit and tree in the store (`git rev-list --objects --no-walk`, within
60 s).  That last check reads no blob, so a
blob changed on the way would fail the checkout after the restore was skipped: the checksums find a
change in the pack, git hashes HEAD's loose commit again where the HEAD check reads it ("hash
mismatch"), and git reads no file for the empty tree, so a changed one stays in the store, where
only `git fsck` would report it.  A whole check of each object costs minutes: over main on 30
December 2026 at 17:55Z (481,880 objects, a pack of 3,595,824,904 bytes), on a development pod
under a load of 41 to 56 on 16 CPUs, `git fsck` took 350 s and `git verify-pack` 497 s, against
9.3 s for the pack's SHA-1 read back after extraction and 2.1 to 3.6 s for its index's; the hash as
the pack streams adds no read of it, and the step's log gives the seconds of the checks after it.
The checkout's depth-1 fetch of the pull request's merge commit counts every object of main as had,
so a store that lacks one fails that fetch ("remote did not send all necessary objects") after the
restore was skipped.
Main on 30 December 2026 at 06:38Z held 483,987 objects: its commit, 18,857 trees and 465,129 blobs.
Over a store of 484,002 objects in one pack the check of each object of main took 0.89 to 0.94 s on
a development pod, and the step's log gives its seconds in each part.  Then it sets `gc.auto 0`.
Where the route gives origin no address of the cache or the cache no certificate authority, the
cache answers with an error or any status but 200, curl, tee or either tar fails, a bound passes,
the store fails a check, or mktemp, base64, mkdir, mv or the write of its output fails, it removes
head.git-route/ (head/ too where it could not write its output), warns, and the restore runs as it
did.  It fails the job only where it cannot remove that folder, which then holds a store it did not
take.  On a runner with no route it does nothing else.  The restore and the step that prints its
store run only where the step wrote no `routed=true`.  Its log gives the cache's address, the
seconds it took, main's commit and the store's size; the cache's access log gives the
downloads.  made_from takes the store the same way where it restores ("made_from",
THE CHECKOUT).

THE BASE'S GUARD.  Where the plan writes a checkout_filter (the base's guard,
tools/publish/checkout_inputs.py, implements checkout-inputs/1), the job checks its whole checkout
with the base's guard before any code of the change runs.  Under that condition alone, git's
parallel-checkout step starts the base's fetch in the background into a bare store of its own, as
lint's does, and the same background process then reads the guard file's blob from origin.  The
job's token is in that process's environment alone, so no file keeps it, and the process has ended
before any code of the change runs.  The step that runs the guard waits for the process and its
exit status, fails on any but 0 or none with lint's line of a base it cannot fetch, and reads the
guard from the store with GIT_NO_LAZY_FETCH=1: no fetch and no token.  The job has no checkout of
the base, and never runs head/'s copy of the guard in place of the base's.  With no checkout_filter
no fetch starts, and the step says that it has no base guard.  [docs/checking.md, "lint: the base's
fetch"](../../docs/checking.md#lint-the-bases-fetch) gives the measured reason.

BESIDE IT.  The tests and enroll_publish_tests jobs start on their own answers of the plan, which
the reach step gives wherever it starts this job, so in every run that starts the slow jobs the
three run side by side, and the required job wants each of them passed there.  This is step 1 of
Dispatch issue OSSV-737's design, which OSSV-276's architect chose on 2026-11-23: 16 cores for the
whole-tree lint alone, and every other test of the tools on 4 cores. The tests job's legs take 16
CPUs ("tests", RUNNER), and so do enroll_publish_tests' legs K/N ("enroll_publish_tests", THE LEGS).
Apart from the base's guard blob, this job takes only the whole subject tree.
The base's tools/oft is the publishing tools' tests', which run in enroll_publish_tests alone.

BEFORE.  This job ran every other test of the tools in one pool with the whole-tree lint test,
tools/enroll/tests and tools/publish/tests among them, and where it started the tests and
enroll_publish_tests jobs did not.  Measured on a pull request into another branch whose change is
one comment line of tools/oft/lint.py, three scratch runs of each layout (Dispatch issue OSSV-737):
main at its merge of #2849, 32.0 raw runner minutes (range 5.7) and 219 billed minutes (range 42);
this job, the tests job and the enroll_publish_tests job as three 16-core jobs, 25.0 raw and 177
billed, 42 billed minutes fewer, which is no more than that range; the two test jobs on 4 cores,
36-38 raw minutes, more than main's; this job running Clean and every other test of the tools in one
pool (scratch pull request 2894, where this job took 21.9, 16.4 and 21.9 minutes), 23.5 raw minutes
(range 5.6) and 156 billed minutes (range 35), lint's counted, fewer than main's by more than either
range.  OSSV-276's architect approved that layout then (Envoy message 1638e552, 2026-11-18T05:14Z).
That pool was the merge queue group's longest job, and its longest test set gave its time:
test_verify.Platform, of the publishing tools' tests, took 1,266 s in run 45027889926, all of it on
16 cores.  The group's longest job is no longer that pool ("What runs where" gives this job's time
in merge queue group run 45861170747).

### enroll_publish_tests

The enrolment and the publishing tools' tests, tools/enroll/tests and tools/publish/tests: the
internal repository's alone (the release cut, tools/oft/release_tree.py, leaves both folders out of
theorem-labs/oss-verify-proofs).  One pool runs them, each test class in a process of its own
(tools/oft/tests/parallel.py) but the heaviest, which run in parts (THE HEAVIEST CLASSES IN PARTS,
below), and the other classes of a module, which run in groups of a process each (THE CLASSES OF A
MODULE IN GROUPS, below), dealt to 28 ordinary legs and a hosted leg (THE LEGS and THE HOSTED LEG,
below).  A job of its own beside the tests job, so that each pool fills
its runner (the tools' own tests and these are about 28 and 27 core-minutes: Dispatch issue
OSSV-737).  It is a slow test job: where the tree has either folder it starts beside the tests job,
and on no pull request of this repository ("What runs where").

One pool over the folders the tree has, run from the repository root: the pool runs each folder
from its own working directory, as `python -m unittest discover -s tools/<folder>/tests` runs from
there, and PYTHONPATH lets -m find tools/oft/tests/parallel.py. The checkout of the base's
tools/oft stays on every leg where tools/publish/tests exists (THE BASE'S OFT). A tree with
neither folder names none, and the pool runs its default folder, oft/tests.

THE HOLDS. After installing the dependencies, that existing step (`holds`) asks parallel.py
whether this leg runs a test that reads old commits. The ask is the test step's own command, from head/, with the same
folders, `--jobs "$(nproc)" --leg "$LEG" --weights tools/publish/tests/class-times.tsv --cap 60`,
then `--holds CLASS...`, true where the leg runs one of those classes. It runs no test. A failed ask
fails the step before it publishes its output. No fixed leg number chooses the fetch: a weight
change can move a reader. `history` is true for test_checkout_inputs.CheckoutInputs. A class held in
a group or in parts is found by `--holds` too.

THE BASE'S OFT. test_dry_run's scan baseline and test_public_defects' base rows.
Every ordinary leg reads base-oft: test_dry_run's setUpModule copies tools/oft on every leg. This
checkout and its existing directory guard stay unchanged.

THE CHECKOUT AND ITS HISTORY. On pool legs K/N, head/ takes a non-cone sparse set through the
plan's output `checkout_enroll_publish_tests`: the union of the base's set, `pr_checkout.py patterns
enroll_publish_tests`, and the set the head's copy of pr_checkout.py gives (`patterns
enroll_publish_tests --head head`). The base reads the head's set from the head commit's blob without
running it, evaluates only the plain assignments that reach it, and checks each line; it adds each
head line it does not hold before its library exclusions, and drops the head's `!` lines, so no
head removes a base line, and a change that adds a read of an enroll or publish test sees it in its
own run. A head copy it cannot read (absent, a link, no Python, any other construct on that path,
or a line that is no pattern this base takes) leaves the base's set, with one `::warning::` line. The
set is PLAN_READS plus UNTIL_STOPPED_READS (each unit's shape files and the model's theories, which
an until-stopped statement's fingerprint hashes), ENROLL_PUBLISH_READS and the two library
exclusions; the tuples' comments name every group's reader. The step adds `dev/stream/submission-tools.txt` on
every leg, whatever set the base gives: each tool the tests run in place reads it at its start, and a base's set
older than PLAN_READS' line for it lacks it. The base of the set is the read set of
T1 run 48606690303 (attempt 2), 13,602 files and about 99 MB. Six groups extend it for main's tests:
`/repo-pairs/` (291 files) for leak-check's tests, which read its lock and copy its files; the source
file that test_leak_job's capture script checks; every YAML file, whose blobs test_verify.YamlSame
reads with `git cat-file --batch`, which would fetch a missing one from github.com one at a time;
`dev/stream/tests/blob_batch.py` with the two `ossv` modules it imports, which test_gate_job_publicci
loads as it is imported, to read old commits' blobs in one fetch; `dev/stream/tests/planted_scan.py`,
with which test_checkout_inputs and test_verify hold each scan
that they declare for their test actions to their own walk; and `buck2/python/workflow_yaml.py`,
the one loader of workflow files, through which a moved reader loads ci.yml, whose anchors yamlio
refuses.
Its whole-tree directory walk was outside the tests, not a test input: file reads and Python
listings showed no test using the omitted bodies. The provenance glob retains only PROVENANCE.yaml
and PROVENANCE.md. test_workflows.programs' top-level listing also takes tracked names from `git ls-tree HEAD`, so
a program added under an omitted top-level folder is found and fails loudly if it is absent.
test_checkout_inputs' inventory checks the narrowed set against the reads its rows name; a reader that
no row names is found by the K/N legs' own run and by d-base, not by the inventory. The
narrowed checkout step of the 23 legs took 11 to 20 s (median 14 s) in run 50410936235 and 5 to 22 s
(median 15 s, one leg 308 s in a stalled fetch) in run 50410937617, both on the four-CPU pool, against
26 to 41 s (median 37 s) for `/*` in run 50399759848.

Hosted keeps every file but the proof libraries: `/*`, `!/proofs/*/*/lib/`,
`!/projects/*/*/proofs/lib/`. Staging deliberately hard-links the checkout's top-level entries
into J3's view and runs real-tree oft tests there; narrowing its inputs would change their
coverage. A base whose lint_gate script writes no checkout_enroll_publish_tests keeps that same
tree on every leg. The checkout's filter stays blob:none and its token stays persisted.

Only a leg holding one of `history`'s readers (THE HOLDS) fetches this commit's whole history,
and no other branch's, after the install. CheckoutInputs' consumer-inventory case lists every tree
of RELEASED_PIN from dev/stream/budgetwit-layer2/released.py with GIT_NO_LAZY_FETCH. The history step
keeps the failure when its clone remains shallow. Every other leg reads old objects through
git's token-backed lazy fetch: test_assets' packer_at reads older assets.py files, including a
commit outside main's history.
test_facts and test_go instead read blob-id-checked vendored facts.py copies
under tools/enroll/tests/fixtures/facts-at/, not history.
The grant remains contents: read on this repository alone. GIT_TERMINAL_PROMPT=0 makes a fetch
with no usable credential fail rather than wait. The change's own tests run here and can use
that token, as in stream_tools; no grant or credential scope changes.

THE LEGS. The job is a matrix of 28 legs K/N, each on 16 CPUs, and one hosted four-core capability
leg (THE HOSTED LEG). Each leg runs its share of the one pool (`--leg "$LEG"`, the matrix's value as it is,
`0/28` to `27/28` or `hosted`; parallel.py says how): each leg K/N discovers the same classes and
deals them, but the classes of the hosted rows, by weight,
the heaviest first, each to the leg whose share weighs least so far, so that the legs K/N and the
hosted leg together run each class, part of one and group of classes exactly once.  Each leg's
log starts with a line that says its share, a leg K/N's second line names the classes it leaves to
the hosted leg, and a line names each class the leg runs in parts and one each group.
required reads the matrix's one result, a success only when each leg passed, and its failed-tests
step names a failed leg `enroll_publish_tests (<K>/28)` or `enroll_publish_tests (hosted)`.

TIME-OUT.  30 minutes, over twice the slowest run of the one pool before the legs, 13.8 minutes on 4
cores.

Ordinary legs use cap 60 in both holds and work; the hosted leg uses HOSTED_CAP, 231.1 s (THE HOSTED LEG).
With 28 legs K/N the slowest ends, by calculation, at 175.7 s on a runner 1.41 times slower, which leaves
a margin of 4.3 s under the 180 s bound. 27 legs would fit too, at 176.9 s, and 26 would not, at 180.6 s. 171 s, 5 %
under the bound, is a target, which 29 legs would meet, at 170.4 s.
A leg more adds its setup, a median of 38 s outside the test step in run 50967079663, and about 2 s of discovery; the
legs' work together does not change.  The hosted leg's modeled end is 325.9 s, an unmet part of R1 (THE HOSTED LEG).  The
following measurements describe the earlier layouts.

Why two legs at first: Dispatch
issue OSSV-737 holds each routed test job but whole_tree_lint to 14 minutes from lint's end at p90,
and in six runs of that issue's change the one pool on 4 cores ended 13.33, 17.02, 14.38, 12.85,
13.32 and 10.77 minutes after lint (p90 17.02).  The pool is bound by the CPU: in run 44567945243
its test step took 954 s while its 232 classes summed 3,654 s, and the two longest are
test_verify.Project (51 tests, a median of 532 s) and test_verify.Platform (42 tests, 485 s).
OSSV-276's architect chose two legs on 4 cores, the classes dealt by their measured seconds, as the
cluster_tests job's legs share out their files' cases. Why the intermediate four-leg sixteen-CPU layout: Dispatch issue
OSSV-1029 holds each leg to 180 s of work, as it holds the tests job's ("tests", LEGS).  Run
47106821910 (the issue's W12) ran this job's legs on each runner, as many processes as the runner
has CPUs, and by its seconds two legs on 16 cores ended their work at 119.9 and 119.4 s.  Two legs
ran slower: their units took 1.6 and 2.1 times those seconds, and the legs' test steps 185 to 260 s,
in runs 47146227957 and 47151685586 (2026-12-03), whose seconds were the file's seconds pooled
until 2026-12-05.  By them two legs end their work at 187.1 and 185.3 s, three at 147.6 s, and four at
119.9 s, which is 169 s on a runner 1.41 times slower: 4 legs on ubuntu-24.04-16core.  OSSV-1029's architect chose the layout's
runners on 2026-12-03 by the spec's R6, the cheapest runner whose legs fit.  Before it the job ran
four legs on 4 cores.  Four legs dealt by those seconds still ran over: leg 0's test step took 234 s
in run 47484566264 (#4211) and 151 s in run 47481844771 (2026-12-05), as its longest
unit, test_verify's group of 14 classes, took 231.1 and 149.4 s where its rows weighed 109.7 s: 7 of
its classes, added since, had no row and weighed the median of the rows, 2.6 s each, while their
tests took 124 and 79 s.  Those runs' seconds, at four legs of 16 processes each, were the file's
seconds pooled from 2026-12-05, with a row for each of the 29 classes that had none.  By them two
legs end their work at 221.5 and 223.2 s, three at 171.9 s, and four at 119.8 s, 169 s on a runner
1.41 times slower: still 4 legs.  Four legs dealt by them ran over again after #4211's merge of main
with #3579: in run 47605584394 (#4211) leg 3's test step took 204 s and leg 2's 170 s.
Leg 3's longest unit, test_verify's group of 6 classes, took 200.7 s where its rows weighed 79.5 s:
its class test_verify.PrivateRefs, which #3579 added (Dispatch issue OSSV-636), had no row and
weighed the median of the rows, 2.1 s, while its tests took 129.5 s.  Leg 2's longest, test_verify's
group of 11 classes, took 166.7 s where its rows weighed 109.7 s.  The seconds of that run and of
run 47561350489 (#4211), at four legs of 16 processes each, are now the file's seconds
pooled, with a row for each of the 28 classes that had none, of which the four that
test_verify.PrivateRefs was split into have their seconds in run 47611581239 (#4211; THE
WEIGHTS).  By them two legs end their work at 211.1 and 213.1 s, three at 163.1 s, and four at
120.0 s, 169 s on a runner 1.41 times slower: still 4 legs.
Main's #3311 (Dispatch issue OSSV-892) adds about 1,640 s of test work to this job (its run
47727418144, against run 47727397682 of main's tip), for which main's job took a third leg on 4
cores; the four diagnostic legs K/N took it, by main's seconds of its classes (THE WEIGHTS).
The seconds of runs 48458792629 and 48455105204 (2026-12-10; THE WEIGHTS), the legs K/N on the
pool's 16-CPU set, are now the file's seconds pooled.  By them, at parallel.py's CAP of 120 s, four
legs end their work at 136.9 to 145.7 s, 193 to 205 s on a runner 1.41 times slower, over the 180 s;
at a cap of 60 s they end it at 126.2 to 126.7 s, 178 to 179 s.  Scratch run 48469133571
(#5047) ran this job at both caps: at 120 s the legs K/N took 194, 215, 203 and 192 s from start to
end, checkout included, and at 60 s 198, 195, 202 and 194 s.  At 60 s the hosted leg, then on the
2-core ubuntu-24.04, ran test_gate_job_publicci_mounts.ChainsInRealContainers in 2 parts side by
side on its 2 CPUs, and one of its timing-bound tests, the 5 s limit, failed; at 120 s its module's
two container classes ran in one group, and the leg passed in 170 s.  So OSSV-1029's architect
chose a cap of 60 s for the four
legs K/N, the step's `--cap 60`, and 120 s for the hosted leg, parallel.py's HOSTED_CAP, which
--cap does not move: one value for each leg in parallel.py, the smallest change that keeps the
container classes in one process (comment b6c92888 on Dispatch issue OSSV-1029); HOSTED_CAP is now
231.1 s (THE HOSTED LEG).  The tests job keeps parallel.py's CAP, 100 s ("tests", THE CAP).
Each ordinary leg takes the pool's 16-CPU set through runner_16cpu, with ubuntu-24.04-16core where the
output is empty (the reach step's marked block: "tests", RUNNER), and its pool runs 16 processes (`nproc`). That
set holds one pod a node: on the four-CPU set
14 pods share a node's boot disk, and the legs there waited on its I/O, at 1.8 to 3.9 times their modeled seconds
(scratch runs 51062466661 and 51088631006); on the 16-CPU set each leg's tests took 48 to 113 s (scratch run
51094988350; comment 5a7bd52a on Dispatch issue OSSV-1395). Those legs used 3.9 to 7.4 of the 16 CPUs.
The single hosted capability leg never takes a pool label.

One attempt failed and gives no time: leg 1's first try in run 52361265786 hung.  14 of its 15 units ended within 50 s;
part 4 of test_verify.YamlSame had not when the try was cancelled, 433 s into its test step, and a git process was still
there.  The defect is open.  The second try took 53 s.

THE HOSTED LEG.  main's #4915 (Dispatch issue OSSV-1097) added
tools/publish/tests/test_gate_job_publicci_mounts.py, whose classes ChainsInRealContainers and
SharedMountsReadOnly start real containers with sudo docker: each of their tests fails, and none
skips, where either is missing, and a pod of the self-hosted runner pool has neither.  So, by
OSSV-1029's architect (R7), they run in a leg of their own on a GitHub-hosted runner,
ubuntu-24.04-4core, and no leg K/N holds them: their rows of the weights file say `hosted` (THE WEIGHTS),
`--leg hosted` runs the classes of those rows and no other, split, grouped and started as any leg's
(parallel.py), and every `--leg K/N` deals every other class.  A hosted row of a class that
discovery does not find fails every leg before it runs a test; a module that could not be imported
stands for its hosted classes in the hosted leg.  The two classes took 85.6 and 18.1 s in one
process on the 2-core ubuntu-24.04 (job 147840760655 of scratch run 48168779925, their module
alone), 103.7 s together, under the hosted leg's cap, then 120 s (parallel.py's HOSTED_CAP, which --cap
does not move: THE LEGS): one group of their module in one process, 146 s on a runner 1.41 times
slower, within the leg's 180 s.  By the rows of 2026-12-10 (THE WEIGHTS) they
weighed 102.2 and 17.7 s pooled, 119.9 s together, still one group, and the leg ended its work at
119.9 s, 169 s on a runner 1.41 times slower.  SharedMountsReadOnly's row is now main's, 231.1 s
(THE WEIGHTS).  At a cap of 120 s the leg ran it in 2 parts, and in job 156290727946
ChainsInRealContainers failed its test of the 5 s step limit beside them, so HOSTED_CAP is that row's
seconds pooled, 231.1 s, and the leg runs each class whole.  Its modeled end is then 231.1 s, 325.9 s
on a runner 1.41 times slower, over the 180 s,
an unmet part of R1 of Dispatch issue OSSV-1029.  The job's timeout-minutes, 30,
holds it.
On 2026-12-11 the architect moved the leg from
ubuntu-24.04 to ubuntu-24.04-4core, still a GitHub-hosted runner, for docker and sudo (comment
85f0cca2 on Dispatch issue OSSV-1029): over 199 runs GitHub's standard runners waited 42 s at p90
for a job to start, its larger runners 8 s, and two such waits on jobs that end a run take the
whole margin of its 300 s.  It runs the common setup and
base-oft checkout; the holds leave the history and reviewed fetches to their readers' legs.
Its runs-on is `matrix.leg == 'hosted' && 'ubuntu-24.04-4core'` before the plan's output, so it takes the hosted runner in
both repositories; in the public one the job never starts (the cut leaves out both folders).  J3 of
the release gate counts each of the matrix's legs in the limit it gives the publishing tools' tests
(tools/publish/plan.py, public_ci_limits: the job's timeout-minutes once per leg).
main's #3311 (Dispatch issue OSSV-892) added test_job_setup_staging.Staging, whose test of J3's
tool steps hard-links the checkout's top-level entries into its temporary folder (`cp -al`): a pool
pod keeps /tmp on another filesystem than the checkout, so the link fails there (`Invalid
cross-device link`, run 48375470093 of #4211), and its row says `hosted` too.  It took
32.2 s alone on main, in a process of its own beside the container classes on the leg's 4 CPUs.

THE HEAVIEST CLASSES IN PARTS.  A leg cannot end before its longest process.  After main's #3207,
test_verify.Platform (55 tests) took 796.3 and 906.6 s in runs 44887666045 and 44900606059, and the
leg that ran it took 14.5 and 16.45 minutes, while each leg's classes summed 1,219-2,176 s over its
4 processes.  So a leg runs each class that weighs more than its cap (a leg K/N's the step's --cap,
60 s since 2026-12-10, before it parallel.py's CAP, 120 s, and 300 s until Dispatch issue
OSSV-1029's W12: "tests", THE CAP; the hosted leg's HOSTED_CAP, 231.1 s: THE HOSTED LEG) in
ceil(weight / cap) parts
(never more parts than tests), each in a process of its own: the class's
test names, sorted, go round the parts; each part weighs its share of the class's weight and is
dealt as a class of its own; and each part's process loads only its own tests, by their ids, so the
module's and the class's fixtures (setUpModule, setUpClass and their teardowns) run in each part's
process, and each test sees what it saw in the class's one process.  OSSV-276's architect approved
this departure from one process per test class.  The rows of this job's weights file (THE WEIGHTS,
below) were refreshed on 2026-11-22 from runs 45002038704, 45003739489 and 45003745021, after main's
merge of #2907 (its header says which rows, and why).  By those rows test_verify.Platform ran in 5
parts of 247.6 s and test_verify.Project in 3 of 253.9 s; dealt over the tree of pull request #2869
that refreshed them, with no test run, the legs held 129 and 128 classes and parts of 2,133.5 and
2,133.4 s, their longest units test_verify.Cut (290.7 s) and test_dry_run.DryRun (286.9 s).  Since
main's merge of #4397 (Dispatch issue OSSV-1034) split the longest classes into classes that each
end within 60 s alone, and Dispatch issue OSSV-1029's W12 took every row from runs 47146227957 and
47151685586, one row weighed more than the cap: test_platform_release.PublicWrites, 129.6 s, which
a leg ran in 2 parts until #4582 split the class.  By the rows of runs 47484566264 and 47481844771
none did (the heaviest, test_platform_release_runs.Rerun2, 89.0 s).  By the rows of runs 47605584394
and 47561350489 one did: test_verify.PrivateRefs, #3579's (34 tests, 132.0 s), which a leg ran in 2
parts of 66.0 s until it was split into four classes, PrivateRefs to PrivateRefs4 (43.8 to 53.1 s in
run 47611581239: THE WEIGHTS), and by those rows none did (the heaviest,
test_platform_release.PublicWrites, 87.2 s).  By the rows of 2026-12-10 none weighed more than 120 s
(the heaviest, test_gate_job_publicci_mounts.ChainsInRealContainers, 102.2 s, a hosted row, then
test_gate_job.LocalImage, 97.8 s), but 9 rows of the legs K/N weighed more than their cap of 60 s,
so the legs K/N ran 9 classes in 2 parts each, 18 parts of 30.3 to 48.9 s dealt as classes of their
own, among them test_gate_job.LocalImage, test_candidate_forms.VerifyCandidate (67.1 s),
test_candidate_answers.Offline (70.5 s), test_platform_release_runs' Order (64.7 s) and Order2
(62.6 s), test_pr_sparse_checkout.PrSparseReaders (62.0 s) and test_platform_release.PublicWrites
(60.5 s).  main's #3289 (Dispatch issue OSSV-837) split test_candidate_forms.ScanPlants into
ScanPlants, ScanPlantCases and ScanPlantControls, whose rows are main's, 217.4, 196.5 and 38.3 s
(THE WEIGHTS), so a leg K/N runs ScanPlants and ScanPlantCases in parts.  The
hosted leg runs each class whole, SharedMountsReadOnly and
ChainsInRealContainers among them, under its HOSTED_CAP of 231.1 s (THE HOSTED LEG, above).  A class
whose tests read what another of its tests
writes (a class attribute, a
module global other than what setUpModule builds for every test to read, a file outside each test's
own folder) must keep its one process: the fourth field `whole` of its row keeps it whole, whatever
it weighs, and each leg's log names it, and why.  Neither test_verify.Platform nor
test_verify.Project needs it: each test builds its own case in its own folder (Base.make copies
setUpModule's P0 and S0 before it changes them), and neither class has a setUpClass.  Nor do
PrivateRefs and PrivateRefs2 to PrivateRefs4, whose setUpClass shares one default case and one B in
each class, built by the first test that needs it: the tests that take them only read them
(PrivateRefsFixture's make and verify say why), so a test sees the same case and B in any process,
part or group that runs it.  The tests job's pool runs a class over the cap in parts the same way,
by a file of its own ("tests", PARTS).

THE CLASSES OF A MODULE IN GROUPS.  Each process pays Python's start, the imports and its module's
setUpModule (the tools' own tests' measure: "tests", GROUPS).  So a leg runs the classes of a module
of one folder in groups of its cap or less by the weights (60 s on a leg K/N, 231.1 s on the hosted
leg: THE LEGS), a process each, and the
module's import and setUpModule run once a group.  A group weighs the sum of its classes' weights
and is dealt and started as a class of its own, and its process loads its tests by their ids, as a
part's does, so the module's setUpModule and tearDownModule run once in it and each class's
setUpClass and tearDownClass once.  A module unittest could not import, a class whose row says
`whole`, a part of a class and a class over the cap kept whole are never in a group.  A module with only
one class that can be in a group has no group: that class runs alone.  Where a module's classes that
can be in a group weigh more than the cap together, they form groups of the cap or less, in the order of
their names.  A group's header and progress line name it
`<module> (a group of n classes: <class>, ...)`; each of its tests still prints its own line with
its outcome, a failed test is named by its id, a group whose process wrote no report or ran fewer
tests than discovery found is named as a class is, and the closing line counts each class of a
group.  A class whose tests need a
process of their own (they read what another class of the module left in the process, or must not
share one) needs the `whole` row, which keeps it out of a group too.  OSSV-276's architect approved
this departure, of the same kind as the parts: the same tests run, with the same outcomes, and only
the unit of the pool changes.  At first a group held only classes under 10 s.  On 2026-11-22 the
architect chose groups of every class that can be in one ("tests", GROUPS).  Dealt over the tree of
pull request #2869 that made that change, with no test run, the pool's 257 classes and parts (251
classes) are 51 units, where groups of only the classes under 10 s made 72: 34 groups of 240
classes (2,193.5 s), 9 classes alone and the 8 parts of test_verify's Platform and Project.  The
legs hold 25 and 26 units, of 2,133.4 and 2,133.5 s.  Each leg's longest unit was then a group: on
leg 0, test_verify's 7 other classes (299.7 s), and on leg 1, test_overlay's 6 classes (297.7 s).
Measured on CI in the same runs as the tests job's ("tests", GROUPS): at p90, with the waits for a
runner left out, the legs ended 10.48 minutes after lint.  At CAP 120 and by run 47106821910's rows
(THE LEGS), dealt over the tree of that change with no test run, the pool's 548 classes (5 with no
row) are 76 units: 64 groups of 536 classes and 12 classes alone, 3,438.5 s in all, and the two legs
hold 1,719.3 and 1,719.2 s.  By the rows of runs 47484566264 and 47481844771, dealt over the tree of
run 47484566264 (#4211) with no test run, the pool's 583 classes (each with a row) were 107 units: 92
groups of 568 classes and 15 classes alone, 6,662.6 s in all, and the four legs held 1,665.4 to
1,665.9 s; leg 0's group of 14 test_verify classes in those runs (231.1 and 149.4 s) became three
groups: 8 of its classes (119.8 s, the heaviest unit), 5 with test_verify.Unported (86.4 s), and
Project8 with Project6 and Project7 (106.8 s).  By the rows of runs 47605584394 and 47561350489 and
those of run 47611581239 for the four classes test_verify.PrivateRefs was split into (THE WEIGHTS),
dealt over the tree of run 47611581239 (#4211) with no test run, the pool's 609 classes (each with a row)
were 113 units: 96 groups of 592 classes and 17 classes alone, 6,416.7 s in all, and the four legs
held 1,603.9 to 1,604.4 s.  Leg 3's group of 6 test_verify classes in run 47605584394 (200.7 s) was
then in three groups: Platform9, PlatformNotGenerated, PlatformRemoves and PrivateCommitPlaces with
PrivateRefs (83.3 s), PrivateRefs2 with PrivateRefs3 (96.9 s), and PrivateRefs4 with Project and
Project10 (110.1 s); and leg 2's group of 11 (166.7 s) was then in two groups, of 106.1 and 117.4 s.
In run 47611581239, dealt by the estimated rows, the four classes ran in two groups: PrivateRefs and
PrivateRefs2 with Platform9, PlatformNotGenerated, PlatformRemoves and PrivateCommitPlaces on leg 0
(142.1 s), and PrivateRefs3 and PrivateRefs4 with Project on leg 1 (126.4 s); the same three groups
then held those 9 classes, with test_verify.Project10.  By the rows of 2026-12-10 (THE WEIGHTS),
dealt over #4211's tree of that day with no test run, the legs K/N's 719 classes (each with a row)
are 224 units at their cap of 60 s: 116 groups of 620 classes, 90 classes alone and the 18 parts of
9 classes (THE HEAVIEST CLASSES IN PARTS), 7,617.3 s in all, the heaviest unit test_gate_job_scan's
group of 5 classes (60.0 s), and the four-leg diagnostic deal held 1,904.2 to 1,904.4 s; at 120 s they were 136
units, 111 groups of 694 classes and 25 classes alone, the heaviest test_verify's group of 5 classes
(120.0 s).  At the hosted leg's cap then, 120 s, its 3 classes were 2 units: test_gate_job_publicci_mounts'
group of ChainsInRealContainers and SharedMountsReadOnly (119.9 s), and test_job_setup_staging.Staging
alone (46.5 s).

THE WEIGHTS.  tools/publish/tests/class-times.tsv, which the step passes as `--weights`: a row a
class, with two columns of seconds (OSSV-1029's architect chose them, choice A, on 2026-11-30).  Its
seconds pooled are its seconds in this job's legs, measured at a leg's number of processes on a
leg's runner; the file's are its legs' in runs 48458792629 and 48455105204 (2026-12-10, both at one
tools tree of #4211), the four legs K/N on the self-hosted pool's 16-CPU set (linux-16cpu-ephemeral)
at 16 processes each and the hosted leg on ubuntu-24.04 at 2, in place of those of runs 47605584394
and 47561350489 on ubuntu-24.04-16core and of rows added since, measured on other runners or
estimated (its header says which jobs, and how a class run in a group got its seconds), and by them alone the
legs deal, split, group and start the classes. Those measurements used sixteen processes on ordinary legs,
where the job now uses four. Since the merge of main of 2026-12-18 the 142 classes whose row main changed in its
seconds after main's commit that #4211 merged before (Dispatch issue OSSV-1029's spec v48, "Budget data from main"),
or added, have main's figure in both columns (its header names main's runs:
three attempts of one run on ubuntu-24.04-4core and the class runs of OSSV-1097, which leave setUpClass and
setUpModule out), with this file's fourth field where its row had one; every other row is as this paragraph says. Its seconds alone are its run alone in one
process, which each child issue of OSSV-1029 brings to 60 s or less;
no run of a leg reads them.  The issue's W12 measured them: each row's are the median
of its class's runs alone in Dispatch issue OSSV-1034's c1 runs, or, for 5 classes those runs did
not time, its seconds pooled, an upper bound (the header says which runs); the rows added on
2026-12-05 (28 left of 29) and on 2026-12-06 (28), of classes that had none, have there the seconds
pooled of the refresh that added them, no run having timed them alone, but for the four classes that
test_verify.PrivateRefs (132.0 s, over the 60 s) was split into, whose rows have there their seconds
pooled in run 47611581239, no run having timed them alone either (the header says which); the two
rows added on 2026-12-07, of the classes main's #3071 added, have there their seconds pooled in run
47811619934, no run having timed them alone either.  It is
under tools/publish/, which no release carries (it names the publishing tools' classes) and which
keys.NOT_THE_CHECKER leaves out of the checker key.  A class with no row (a new one) weighs the
median of the rows' seconds pooled, 2.3 s, as tools/oft/proof-times.tsv counts a unit it does not
list, and a tree without the file deals every class one weight; a row of one column of seconds, the
form before the seconds alone, fails every leg, naming the line.  A weight decides only which leg
runs a class, in how many parts and which classes share a process, never whether it runs, so a
stale file costs time and no test.  Measured on a merge of main at its merge of #3118, the pool had
235 classes, 15 of them with no row, and the legs held 118 and 117 classes of 1,310.5 s each.  To
refresh the seconds pooled: from the logs of every leg of a few runs at one commit, take each
class's line `ok <seconds>s <class>`, which the pool prints as the class ends (`FAIL` in place of
`ok` for one that failed), and write the median of its seconds over the runs in its row's third
column, and the commit and the runs in the header.  A class run in parts has a line `ok <seconds>s
<class> (part i of n)` for each part, on any leg: its seconds in a run are the sum of its parts'
seconds (or its seconds run whole, where a run ran it whole).  A class run in a group has no line
of its own: the group's line, `ok <seconds>s <module> (a group of n classes: <class>, ...)`, gives
its classes' seconds together, so share them out over the group's classes in proportion to the
seconds of each class's tests in the group's own output (its lines under `Slowest test durations`,
unittest's `--durations 0`), and so share the rest of the group's seconds, its process's start, its
import and setUpModule, in the same proportion.  Until 2026-12-05 the refreshes shared them in
proportion to the classes' rows, which put 15 % of the seconds of runs 47484566264 and
47481844771's groups whose classes all had rows (1,516 of 10,267 s) on other classes than their
tests' seconds did (test_workflows.PrNameScan: 19.1 s of its group's 88.6 s by the rows, 62.0 s by
its tests, in run 47484566264), and gave a class with no row the median's share.  To measure the
seconds alone: run the class alone in one process,
`python3 -B -m unittest <class>` from its folder's working directory on the legs' runner, and write
the median of its runs in the row's second column, or keep `-` where no such run measured it.  Keep
the fourth field, `whole` or `hosted`, of a row that has it.

### stream_check

The stream tools' own check of dev/stream/ and the steps around it, once a run, in two legs of one
job: leg `check` the lines of the change and the checker ("stream_tools: the paths and lines of the
change"), and leg `collection` the collection of the change's tests, the count of bin/
("stream_tools: the tests bin/ collects") and the entry points ("stream_tools: the deployed
layout"); those sections keep the names the job's comments (below) give them.  The tests
run in stream_tools' legs ("stream_tools: the tests step"), beside this job, which runs no test.
stream_check starts on the plan's answer stream_tools, and stream_tools' legs on stream_tests.  It has
stream_tools' time-out, token and env, in both its legs the runner of
stream_tools' legs but leg 0 ("stream_tools: the runner and the time-out"), and its steps up to the
install, the same text ("stream_tools: the checkout": the checker reads the history of manifest.d/;
"The shellcheck tarball in the Actions cache": the checker's shell check runs shellcheck) but for
the checkout of the base and the `if:` of the three shellcheck steps: stream_check's checkout takes
all of dev/stream/, for the base's checker, and a leg of stream_tools takes of the base only
.github/scripts/pr/ and the two files `uv export` reads, dev/stream/uv.lock and
dev/stream/pyproject.toml (a sparse set out of cone mode); and the shellcheck steps run in leg
check alone (`if: ${{ matrix.leg == 'check' }}`), since no step of leg collection runs shellcheck.

TWO LEGS.  In run 48546989563 (Dispatch issue OSSV-1029) this job, then a single job, ended at
308 s, over the 300 s that OSSV-1029 gives a pull request's required jobs: the steps before the
lines took 76 s, the lines 2 s and the check 92 s, and after it, one after another, the collection
22 s, the counts 37 s and the entry points 9 s (the steps' times of the jobs
API).  OSSV-1029's architect chose on 2026-12-10 to split the job into these two legs, on the 4-CPU
pool as before, to be measured in a profile run: a leg of a job that is there adds no job.  By
those times leg check holds about 170 s of steps and leg collection about 145 s.  Each leg runs the
steps both need: the two checkouts, the history step, whose guard checks the head's and the base's
checkouts before any reader of either runs, setup-python, the wheels and the install, and the
download of the paths; each step only one leg needs has an `if:` that names its leg: the three
shellcheck steps, the lines and the check `${{ matrix.leg == 'check' }}`, and the collection, the
counts and the entry points `${{ !cancelled() && matrix.leg == 'collection' }}`.
fail-fast is off, so a failed leg cancels no other.

THE CHECK, AND THE COLLECTION IN A LEG OF ITS OWN.  The deciding step, `the stream tools' check`,
names every check of the checker but `tests-collect`, whose `pytest --collect-only` imports the
change's tests: inside that step a test module's import could rewrite a file a later check of the
same run reads (verdict-tests reads the test files).  So the collection is a step of its own, and
no deciding step comes after it.  Until the split it was a step after the check, in one job, and
the order kept the check from it: no step up to the check ran the change's code.  Now it runs in
leg collection, on another runner than leg check, so it can touch no file the check reads at all.
Leg check runs no step of the change's code: every step up to its check, its last, runs the base's
code or pr.yml's own (tools/oft/tests/test_workflow_verdicts.py, StreamChangedRowsTest, and
dev/stream/tests/test_repo_checks.py hold that).  Keep it so: a step that runs the change's code
goes in leg collection.  The two lists together are the checker's default checks
(dev/stream/tests/test_repo_checks.py holds that, and a test module that rewrites a file).

!cancelled().  The collection, the counts after it and the entry points run
whatever a step before them concluded: a failure of one of them must not hide the others' answers.
Until the split they ran after the checker, whose failure must not hide them either; none of them
read what the checker writes, and none runs on its runner now.  The checker and `pytest
dev/stream/tests` were one `set -e` script until run 41359875763 (pull request 682): the checker
failed on 254 findings of its own, and the tests, which no run on this branch had yet reached, did
not run either.  One red with one cause hid a check with another purpose.  The job still fails when
a step of either leg fails -- a failed step fails its leg whatever runs after it, and a failed leg
the job -- so this shows each answer and lets none excuse another; the tests are in another job,
which runs no checker.

required judges the two jobs apart, since a pull request of this repository starts stream_check
alone: STREAM_CHECK_RESULT by the plan's stream_tools, and STREAM_TOOLS_RESULT by its stream_tests.
A matrix job's result is its legs' together, success only where each
leg succeeded (pr.yml says so at CLUSTER_TESTS_RESULT), so stream_check's is success only where both
its legs passed.  An answer true needs its job to pass, false needs it not to have failed, and the
step's error names the job and its result.

THE COMMENTS.  stream_check's comment in pr.yml states its rule.  Its other comments, moved here
word for word so that pr.yml stays under its size limit ("The size of pr.yml"):

- above the job: The stream tools' own check of dev/stream/ (dev/stream/README.md), the
  collection, the counts and the entry points; stream_tools runs the tests.  It deploys nothing
  (tools/oft/README.md, "stream_check").
- above its needs: stream_tools' needs and condition (that job and the tests job say why)
- above its runs-on: stream_tools' runner but leg 0's, time-out, token and env
  (that job says why), then its steps up to its install, the same text but base/'s checkout, which
  takes all of dev/stream/ for the base's checker
- above the download of the paths: The changed paths under dev/stream/, from the plan job; a
  missing artifact fails here, never reads as "everything" (tools/oft/README.md, "stream_tools: the
  paths and lines of the change")
- above the lines: and the lines it wrote, by the base's checker over the change's tree; no step up
  to the check runs its code
- above the check: Every check of the checker but `tests-collect`, whose `pytest --collect-only`
  imports the change's tests, which could rewrite a file a check reads: so that is a step of its
  own after it (tools/oft/README.md, "stream_check").
- above the collection: !cancelled() here and below, so a failed checker hides no answer (that
  section)
- above the entry points: each entry point of bin/ that names the ossv package, from the package
  root with only src/ on the path, as deployed (tools/oft/README.md, "stream_tools: the deployed
  layout")

Since the split the shellcheck steps also carry their leg's `if:` (above), the collection is a step
of leg collection and not after the check, and a failed checker hides no answer because it runs in
the other leg (THE CHECK, AND THE COLLECTION IN A LEG OF ITS OWN; !cancelled()).

### stream_tools: the runner and the time-out

4 cores, a worker on each CPU, in thirteen legs: run 47106821910 (Dispatch issue OSSV-1029's W12) ran
this job's legs on each runner, as many workers as the runner has CPUs, and
dev/stream/tests/case-times.tsv held its legs' seconds on ubuntu-24.04-4core (jobs 144255617934,
144255617927 and 144255617572).  By them the slowest of four legs ended its work at 123.5 s;
ubuntu-24.04 took 10 legs (109.7 s of work, US$0.180 a run) and ubuntu-24.04-16core 2 (72.8 s,
US$0.252).  OSSV-1029's architect chose this layout on 2026-12-03 by the spec's R6, the cheapest
runner whose legs fit.  In runs 47146227957 and 47166067363 the four legs' test steps took 138 to
179 s, 1.15 to 1.47 times their ends by those seconds, and the file's rows of this job are now run
47106821910's seconds times 1.292, the median, but for the cases a leg's durations block times
(its header says how).  By them the slowest of four legs ends its work at 151.6 s, 213.8 s on a
runner 1.41 times slower, and of five at 127.8 s (180.2 s); of six at 106.0 s, and its job at
157 s with those runs' slowest setup, 51 s: 18 billed minutes, US$0.216 a run.  But six legs left
leg 0 its pinned groups (below) and a sixth of the other cases: its span was 247 s in run
48499448641, which ended at 313 s, past R1's 300 s.  So leg 0 runs those groups alone: OSSV-1029's
architect chose seven legs on 2026-12-10, legs 1 to 6 a sixth of the other cases each, from run
48502310146, which dealt them so, leg 0's span 84 s and legs 1 to 6's 138 to 162 s.  The file's
refresh from run 48549062943 came before the fix of the waste of the driver tests of a proof search
tool's rows, so its seconds of those tests were an
upper bound.  Run 48568803883 (Dispatch issue OSSV-1029's M9) then
ran 1 + 6, 1 + 7 and 1 + 8 legs (leg 0 and that many on the pool) at once, 24 pool runners
together: its cases' seconds summed to 1.23 to 1.34 times run 48549062943's, and the slowest pool
leg's span of each count was 271, 250 and 220 s, so it was no profile with no other load.  So
scratch pull request #5089 ran each count alone, one run after another (OSSV-1029's M9b): 1 + 6 in
run 48570625491, its pool legs' spans 164 to 195 s and their test steps 118 to 151 s; 1 + 7 in run
48571711504, 141 to 180 s and 102 to 134 s; 1 + 8 in run 48572627231, 134 to 169 s and 93 to 125 s;
leg 0's spans 89 to 92 s.  Each pool leg's span held 4 to 7 s of the step that takes the wheels
from PyPI, since the scratch base had no cache: without it the slowest were 190, 176 and 164 s.
dev/stream/tests/case-times.tsv's rows of those driver tests were then set to those
three runs' medians (its header says how).  By
those seconds, dealt by them ("stream_tools: the tests step", THE LEGS), the slowest of six legs
after leg 0 ended its work at 118.4 s, 166.9 s on a runner 1.41 times slower, of seven at 102.7 s
(144.9 s) and of eight at 89.4 s (126.0 s), each within 180 s.  But
an earlier rule of OSSV-1029's architect counted the legs by the spans measured: the fewest pool
legs whose slowest leg's span is 180 s or less in a profile with no other load (2026-12-10,
Dispatch issue OSSV-1029).
1 + 7 met that only at its edge, 180 s in one run, so the architect chose 1 + 8 on 2026-12-10, for
its 11 s of margin, at the cost of one more pool job a run.  Then run 48643446702, a whole run of
pr.yml (OSSV-1029's check c1, of R1's 300 s), ran 1 + 8 beside the other jobs: its pool legs' test
steps took 100 to 176 s, 1,162 s together, its slowest leg ended at 289 s and its `required` job at
305 s.  The same leg's test step took 107 s in run 48642080502 and 176 s in run 48643446702 at
nearly the same deal, so a leg's seconds vary from run to run.  The pod a leg gets, or the load
beside it, may cause that: an inference, not a measurement.  More legs make each leg's share
smaller, so a slow runner moves its leg's end less.  So OSSV-1029's architect chose 1 + 10 on
2026-12-10 (Dispatch issue OSSV-1029) from whole run 48643446702's result, not by the earlier
rule: leg 0 the pinned groups alone, and legs 1 to 10 a tenth of the other cases each.  By the
file's seconds then the slowest of ten legs after leg 0 ended its work at 73.2 s, 103.2 s on a runner
1.41 times slower; the two more pool jobs a run cost their own setup, about 50 s each: an
estimate, not a measurement.  Then OSSV-1029's reading of c1's runs 48730664472, 48735506442 and 48738003147
found pool leg 10's time to be work, not waste: its pytest ran the same 784 cases in 100.65, 137.80
and 175.03 s, the whole leg slower, by up to 1.74 times run 1's, not one case.  So OSSV-1029's architect
chose 1 + 12 on 2026-12-11 (Dispatch issue OSSV-1029), dealt by the file's seconds as before.  By
the file's seconds now, over its 7,723 rows of the cases these legs run, legs 1 to 12 weigh 245.8 s
each (295.0 s in 1 + 10), and the slowest of twelve legs after leg 0 ends its work at 116.5 s,
164.3 s on a runner 1.41 times slower (125.2 s and 176.6 s in 1 + 10), the leg of the file's
heaviest case of these legs, 92.6 s of tests/test_ossv_strict_tar.py; each of the two more pool
jobs a run costs its own setup, about 20 to 30 s by that reading: an estimate.

In this repository legs 1 to 12 run on the self-hosted pool's 4-CPU set and leg 0 on
ubuntu-24.04-4core, and in the public repository every leg on ubuntu-24.04-4core, by the plan's
constant output runner_4cpu (the reach step's marked block: "tests", RUNNER).  Leg 0 runs the cases
that a pool pod cannot run: the tests step's LEG_GROUPS=systemd=0 img_overlap_inputs=0 disk_timing=0
deals it the `systemd` xdist_group, tests/test_unit_mask_rule.py's cases that call systemctl, which a
pool pod does not have; the `img_overlap_inputs` one, the 13 cases of
tests/test_ossv_img_overlap.py whose fixtures need docker and the hosted runner image's
llvm-objdump-18, which fail in GitHub Actions where either is missing (Dispatch issue OSSV-1110);
and the `disk_timing` one, the 2 cases of tests/test_ossv_strict_tar.py's global header control at
tree_archive and tar_files, whose tar_files case bounds the wall time of its 10,000 file writes by
the time of none, which a pool pod's boot disk, written by other pods too, varies by more than that
bound (pool run 50481508359, job 155764827546: 5.31 s with the header, 2.20 s without, bound
3.80 s; four hosted runs, of main and of OSSV-1110, took 1.1 to 2.1 s each way).
leg_share would put a group in a leg its deal chooses, a leg that moves as
tests are added or their seconds change (Dispatch issue OSSV-1029, R7), and a leg that a group of
LEG_GROUPS holds takes no other case ("stream_tools: the tests step"), so these groups are all leg 0
runs: its work ends at 103.7 s by dev/stream/tests/case-times.tsv's seconds, 146.2 s on a runner 1.41
times slower, most of it the group `img_overlap_inputs` on one worker (K1's 83.3 s with its pull),
beside which `disk_timing`'s 62.7 s pooled runs on another.

Before, 4 cores were measured in Dispatch issue OSSV-737's scratch runs of a change to
the bin/ archive-dirs tool: the job ended 7.3-10.4 minutes after lint, at 16-22 billed
minutes; on the 2-core runner it took 11-18 minutes, at fewer billed minutes, but one of its three
runs of that change then ended 21.7 minutes after it started, past the 20 minutes at p90 that the
issue holds a run to; `-n 8` on 4 cores and `-n 6` on 2 were no faster than `-n auto` (one worker
per CPU: the tests are bound by the CPU).  With stream_outside_tests on 2 cores, that change's run
cost 31-37 billed minutes (38-39 at main's merge of #2849) and ended 16.2-17.9 minutes after it
started.

TIME-OUT.  30 minutes, about three times the slowest of those runs (10.4 minutes).  It was 75 while
the job held the outside tests (bin/'s and, until Dispatch issue OSSV-665, lane/'s),
from its times on ubuntu-24.04 with one process: 35.5 minutes at
the median and 45.0 at p90 (pull requests into main, 2026-11-16 to 17), and on 2026-11-08 a merge
group's run (#2210, run 42429602984) hit the 45 minutes that were then the bound and was cancelled
while the same job ran in 25-34 minutes in the other groups of the night.

### stream_tools: the checkout

The checker reads an imported file against the bytes it was imported with: the history of
manifest.d/, and of MANIFEST.tsv before it, for the commit that wrote the file's row and the path
the tools tree had at it, then `git show <commit>:<path>` for the file there
(dev/stream/src/ossv/tools_check.py).  That blob is in git whether or not the box the bytes came
off, or the VM that ran the import, can still be reached, which is why this is the baseline; one
commit deep there is no row history to read and the run fails naming the file.  So this job needs
the whole history OF THIS BRANCH, and of nothing else.

`fetch-depth: 0` is not that: actions/checkout then fetches +refs/heads/*, every branch of the
repository.  This one is 11.5 GB (`gh api repos/$GITHUB_REPOSITORY --jq .size`, 11,764,990 KB) over
26,090 branches (`git ls-remote --heads`), most of them `cold/*` lane snapshots, and `filter:
blob:none` does not save it: the commits and trees of 26,090 branches are themselves gigabytes.
Three runs of this job on pull request 581 died with `System.IO.IOException: No space left on
device` in the runner's own _diag writer, while `tests` (16 min) and `lint` (16 min) passed on the
same pool.

So: check out one commit, then deepen THIS COMMIT alone, naming it in the refspec as the ledger step
of the lint job does (`git -C head fetch ... origin "$BASE" "$(git -C head rev-parse HEAD)"`).  A
bare `git fetch --unshallow` is not that either: actions/checkout configures the default
`+refs/heads/*:refs/remotes/origin/*` on the remote it adds, so the bare form walks every branch,
and in run 41288971566 it printed 26,265 `[new branch]` lines (pull request 581, round 1, F2).  The
step's text is in `.github/scripts/pr/stream-tools-history.sh`.  Its first try has 60 s and
a second try follows one that did not bring the whole history, since a fetch can crawl for minutes
where a new connection takes seconds; so has each step "this commit's whole history, and no other
branch's" in pr.yml's own text.

And it checks out directories, not the tree: the working tree of this repository is 251,126
files, and writing it is what filled the runner in the run after the one above (`cannot create
directory at 'projects/spirv-tools/.../provenance': No space left on device`, in actions/checkout
itself).  This job reads dev/stream/ and nothing else, except for the files that its tests and tools
read:

- dev/stream/tests/test_repo_checks.py reads .github/workflows/pr.yml (this job's text among it);
- the counts step below imports each test file of dev/stream/bin/ that the stream_outside_tests
  job runs, and dev/stream/bin/test_held_match.py loads
  tools/publish/release_pins.py as it is imported;
- dev/stream/tests/test_ossv_tools_bootstrap.py reads buck2/gen/generators.bzl and the code of each generator that it
  registers, to compare them with the sources that dev/stream/bin/ossv_tools_bootstrap.py selects;
- dev/stream/budgetwit-layer2/, layer 2 of tools/budgetwit's group census, and its tests import the
  census and the generator they test, tools/budgetwit (as the package tools.budgetwit, from the
  checkout's root); stream_outside_tests runs those tests, and its checkout takes tools/budgetwit too;
- the tests that submit with the build-cluster runner of this checkout (dev/stream/tests/, and the
  tests of bin/ that stream_outside_tests runs) go through its tools decision,
  which compares each file that dev/stream/submission-tools.txt lists with HEAD's blob.  A listed
  file that is not on disk costs the decision a read of the whole index (`git ls-files -t`, about
  453,000 entries), which takes seconds on a loaded runner, where a checkout with every listed file
  on disk reads no index.
  tools/enroll/ci (cone mode takes the files of tools/enroll/ itself with it, the listed ones among
  them) holds the listed files outside the cone's other directories, and
  dev/stream/tests/test_ossv_submission_tools.py fails where a checkout of a job that runs the
  build-cluster runner leaves one out;
- the census of dev/stream/tests/test_ossv_manager_route.py, which this job's tests step runs, and the
  list test of dev/stream/tests/test_ossv_submission_tools.py, which stream_whole_tree_tests runs,
  read every tracked code file of the repository (a .py, .sh or .bash suffix, or mode 100755), and
  every tracked file of any name and mode that one of them sources or runs as `bash FILE` or `sh
  FILE` (a Python one by a list such as `["bash", FILE]`), and fail, naming it, on one that is not
  on disk (dev/stream/docs/tests.md, "The list test and the census read every code file of the
  repository").  The tests step puts the files the cone leaves out on disk, and the
  files they source or run so;
- the copy check takes its lexer (load_lexer, ROCQ), its opening-comment reader (opening_comments), its record
  row check (copy_sources_row_ok) and its constants (ADDRESS, the one mask of the hex addresses of a derived
  copy, SCRUB_LINE, WORD_KINDS, COMMENT_KIND, LISTING_KIND, SEPARATORS, COPY_SOURCES_HEADER, MODULE, PROGRAM,
  BUNDLE_TAG, APACHE_TAG, ANTHROPIC, LICENCE, PRINTED_ID, WHO, IMPORTS) from dev/licence/made_from.py, never a
  second copy of any, and its tests run the check on
  derived copies and load made_from.py to read the record the check writes; without dev/licence/
  each of those tests fails with FileNotFoundError.

Where one of these files is not there, its test fails, or its check stops in silence.  The files of
tools/oft/ and tools/publish/ that the tests of dev/stream/bin/ read as they run are in
stream_outside_tests' checkout, which names them.  So the cone is those directories: at
internal pull request 2621, tools/oft is 192
files, 6.1 MB, tools/publish 61 files, 2.6 MB, and tools/enroll/ci 22 files, 0.5 MB; at internal
pull request 2632, tools/budgetwit is 51 files, 0.9 MB; the files of
tools/enroll/ itself are 35, 1.4 MB (tools/enroll whole is 168 files, 7.0 MB).
The checker's baselines are objects, read by `git show`,
and need no file in the working tree.

Each job's tests step first runs dev/stream/ci/code-files.sh, the change's own script, one text for
the two jobs that run it.  It lists each entry of the index that the cone left off disk (tag `S`
of `git ls-files -s -t`) and that is code, fetches their blobs in one `git fetch --stdin` of a file
of their ids with no `have` line (dev/stream/ci/code-files.sh says why),
and writes them with `git checkout-index --ignore-skip-worktree-bits`, each with HEAD's mode, so
git reads the checkout as clean; with no such entry it fetches nothing (a `--stdin` with no id
would fetch every branch).  Then dev/stream/tests/ossv_shell_reach.py, the census's own finder,
writes the same way each file that a code file sources or runs as `bash FILE` or `sh FILE` and the
cone left off disk, and in turn each that such a file does, with one fetch for each round whose
blobs the clone lacks.

The call is inline in each existing tests step, not in a script run from base/: the pull request
that adds the call and its merge group must run it too, while their base's script would lack it.
In stream_tools' legs, which run no checker (stream_check does), it is the first command of the
tests step, after the install.  Both steps use `set -euo pipefail`, so a failed code-files.sh fails
the step before pytest starts; the tests never read an incomplete checkout as a pass.  In both jobs
its fetches take the token that the checkout keeps.

The filter makes this a promisor clone: every commit and tree of this branch, and only the blobs of
the directories and of the code files that step writes.  Before any check runs, the checker
fetches the blobs it will read and this clone has not got (and the tag, when the step below could
not fetch it) in one step, in batches of 1,000 ids, with the token the checkout persisted, and
`contents: read` above is the whole of what
that token can do.  Its other git reads fetch nothing (git 2.45.0 and later, or a security build of
May 2024).  A check whose blobs it cannot fetch says DID NOT RUN, and the report names the file that
lists them and the command that fetches them.  The blobs are one per commit that wrote a
MANIFEST.tsv row (29 on this branch), one per manifest.d/ entry the record's history holds, and the
revisions of each imported file whose bytes differ from its row (39 such files on this branch, none
in a change that imports nothing).

The change's own code runs in this job and can use that token: `contents: read`, on the repository
the change is already in (the plan job runs this code with contents: read and pull-requests: read).
A fetch with no usable credential must fail rather than wait for an askpass helper or terminal.
The job sets GIT_TERMINAL_PROMPT=0; the checker sets it for its fetch step, and the job's
other fetches and the tests' Git reads inherit it.

### jj for checkout tests

Checkout-history tests install jj 0.46.0 from its pinned Linux x86_64 musl release tarball. The inline workflow
steps restore `runner.temp/jj-cache` by version and SHA-256, download only on a miss, and hash on hits and misses
before consumers extract only `./jj`. A restored entry missing its tarball is a miss.
Only `cache_in_main` saves that entry, without extracting or running jj, before its final pytest install and
image-wheel case. Other test jobs install jj after their Python dependencies and before running tests. In `tests`, `enroll_publish_tests`, `stream_tools`,
`stream_outside_tests` and `cluster_tests`, "whether this leg runs jj checkout tests" first runs the change's dealer
or collection code. Those selectors use the test steps' external bytecode cache, so imports do not write into the
checkout. The inline jj installer runs no local action; the trusted dependency-install prefix is unchanged.
The unittest pools ask their existing dealer which leg holds a jj class; outside tests use their row dealer, and
cluster tests collect their file to select the leg holding a jj case. `stream_tools` collects its weighted share
and installs jj only where that share has a jj case; leg 0, which runs the pinned groups alone, needs none. `stream_check` and
`stream_whole_tree_tests` install none.
`tests/test_shellcheck_cache.py` exercises good and corrupt hits, a miss, an incomplete hit and a corrupt download;
refused bytes are neither extracted nor executed.

### The shellcheck tarball in the Actions cache

The tool shellcheck, one of the four tools stream_check and stream_tools need (stream_check's
checker runs it in its shell check, and stream_tools' legs run the cases of
dev/stream/tests/test_repo_checks.py that run that check and skip where no shellcheck is on PATH),
is pinned as the other three are (the pins step, after these three steps and the three wheel
steps), by version and by the hash of the file that is unpacked, except that it is not a Python
package and so cannot come out of the lock: the official release tarball, checked against its
sha256 and put on PATH.  What stood here was `apt-get install -y -qq shellcheck`, so the version was
whatever the runner image carried -- 0.9.0 on ubuntu-24.04, while every box runs 0.11.0 (mise), and
the two do not number the same code the same way. Measured over the 239 shell files this check
holds, at the commit this pin was written against: 0.9.0 and 0.10.0 each report 1,547 findings, of
which 786 are SC2317 and none SC2329; 0.11.0 reports 760, of which 4 are SC2317 and 71 SC2329, and
SC2015 falls from 153 to 77.  No other code moves, and 0.11.0 raises no class 0.9.0 does not.  So a
`# shellcheck disable=SC2317` that works in CI today is read by a box as a disable of nothing, a
`disable=SC2329` is the other way about (the stream's gate-suite script), and the day the runner
image moves every one of them changes meaning at once with no commit here -- 1 finding by hand
against 90 in CI on pull request 1918.  The pin is the boxes' version, so one answer is given in
both places.  Raise it by editing the two lines below; the hash is `sha256sum` of the tarball the
release page names.

WHY IT IS CACHED.  Unlike the three after it, this one comes from github.com, not PyPI:
github.com/koalaman/shellcheck/releases is neither the Actions cache nor a GitHub API this run's
token reaches -- it redirects to objects.githubusercontent.com and fails like any other third-party
fetch.  On 2026-11-09 at 05:50Z it answered HTTP 504 four times in a row inside one step,
`curl --retry 3` gave up on the fourth, and the merge group of pull request 2426 failed and left the
queue (run 42568205325, job 129003351013) before the job had judged anything: the failure was a
tool install.  So the tarball is kept in the Actions cache under a key that names the version AND
the hash, and a run that finds it downloads nothing.

These three steps are written in stream_tools and copied into stream_check, whose steps up to the
install are stream_tools', with the `if:` of leg check alone on these three (shellcheck runs in no
step of leg collection: "stream_check"), and not in a composite action, because a new file is dearer than it looks:
a path under .github/actions/ fails the lint of every pull request that adds it, since a pull
request is judged by the base's rules and the base's tools/oft/paths.py does not know that path; a
run takes each action from the base's checkout (`uses: ./base/.github/actions/...`), so the pull
request that adds one runs without it; and a path under tools/ moves keys.checker, which re-keys
every unit and may merge only in an announced re-key window (rule D11, the rekey job).  The
cache_in_main job keeps this entry in main's scope with copies of the key step and of the step
after the restore, which it runs on a miss alone and needs no shellcheck from, and it saves the entry.

WHY THEY COME FIRST.  The three steps run before any code of the change runs in either job, so the
tarball is hashed, and shellcheck is on PATH, before the change can touch them.
The install after them (and after the
three steps that bring its wheels) installs the `ci` group of the base's dev/stream/uv.lock
(.github/scripts/pr/stream-tools-pins.sh exports it with `uv export --project base/dev/stream`), and
the lines and the check after it run the base's checker, under base/dev/stream/bin/, over the
change's tree: the change's own code first runs at the collection of its tests (stream_check's leg
collection, which runs no shellcheck), and then in stream_tools' tests step, which runs
dev/stream/ci/code-files.sh before pytest ("stream_tools: the paths and lines of the change").  No
step of either job saves a cache entry: cache_in_main saves this one, and there the entry is the one
tarball that the step before the save hashed.

WHY A HIT IS STILL HASHED.  Anyone with read access to the repository can read a cache entry.  Only the
workflow files' cache-mode keeps a run of a pull request from saving one into that pull request's scope,
and a change can edit a workflow file, so a cache entry is not evidence of anything by itself.  The
sha256 is checked on every run, on a hit exactly as on a miss, and a hit whose bytes
do not match fails the job naming the entry rather than quietly downloading over it: the entry is
the only thing that could have put those bytes there, and a job that passed over it would hide a
cache nobody can trust.

A MISS IS NO FAILURE.  A cache that cannot be read is a miss, which costs one download, never a
failed job: actions/cache's own restoreCache catches everything but a ValidationError (a key or a
path pr.yml got wrong) and warns, so the restore passes with no hit.  For the same reason the
restore has no `fail-on-cache-miss`, and no `restore-keys` either: a near match is another file.

ONE ENTRY, IN MAIN'S SCOPE.  A cache entry belongs to the ref that saved it, and a run reads its own
ref's scope, then its base branch's, then the default branch's. So the entry main keeps is the one
every pull request and every merge queue group restores.  Only the cache_in_main job saves it, in main's
scope, on each push to main ("cache_in_main" says why).  These jobs, as every other job of this workflow,
may only read the cache ("The trust boundary" says which jobs of which workflows may write it).  So after a
change to the pin, each run that asks for the new key misses and downloads the tarball from github.com,
until cache_in_main keeps the entry on the next push to main.  The entry is 2,560,674 B as GitHub stored
it (run 42599253138), against the repository's 10 GiB cap and the 2.43 GiB that pull request 2380's object
store leaves free, and GitHub drops an entry no run has read for 7 days, which cache_in_main then saves
again on the next push.

### stream_tools: the tests step

THE LEGS.  The tests run in a matrix of legs, each a job on a 4-core runner, leg 0 a hosted one
("stream_tools: the runner and the time-out" says why), with stream_check's steps up to the install,
but the checkout of the base and stream_check's `if:` of its leg check on the shellcheck steps
("stream_check" says what each takes).
Each leg collects dev/stream/tests (but STREAM_WHOLE_TREE_TESTS, below), and the pytest plugin
leg_share, dev/stream/ci/leg_share.py, loaded by `-p leg_share` from the step's PYTHONPATH, keeps the
leg's share by the LEG and LEGS the step takes from the matrix (strategy.job-index and job-total):
a case of a group the step's LEG_GROUPS names is the leg's it names (`systemd=0
img_overlap_inputs=0 disk_timing=0`: "stream_tools: the runner and the time-out"), and a leg such a group of the collection
holds takes no other case.  Every other case is dealt over the other legs, the free ones, by the
seconds of the file the step's LEG_WEIGHTS names, dev/stream/tests/case-times.tsv (its path from the
step's working directory, head/): a case, or the cases of another `xdist_group` together, weighs its
seconds pooled there (leg_share's case_id names a collected case as the file does; a case with no
row weighs the median row), and the heaviest goes first, each to the free leg whose cases weigh
least so far, the lower leg on a tie, as enroll_publish_tests deals its classes
("enroll_publish_tests", THE WEIGHTS).  So each group runs whole in one leg, and there on one
worker.  A file that cannot be read, or a line of it that is no row, fails the leg.  OSSV-1029's
architect chose this deal on 2026-12-10 (Dispatch issue OSSV-1029) in place of the deal by index,
case i to the free leg at place i % (their count): by the file's seconds since its refresh of
2026-12-10 (its header says how), over its 7,723 rows of the cases these legs run (a case with no
row left out), legs 1 to 10 then weighed
268.2 s each by them and 238.0 to 301.0 s by index.  cluster_tests' legs deal by the same file's
seconds ("cluster_tests").  A group LEG_GROUPS names that the collection does not hold
frees its leg, as in a run that inherits the step's LEG_GROUPS over other cases; where no leg is
free (one leg, or a held group in every leg), the other cases are dealt over every leg so.  Every
leg collects the same cases in the same order and so deals them the same: the legs together run
each case once, and a leg left with no case fails.  Thirteen
legs, leg 0 the pinned groups alone and legs 1 to 12 a twelfth of the other cases' seconds each, since
a pool leg of 1 + 10 ran the same 784 cases in 100.65 to 175.03 s in c1's runs 48730664472, 48735506442 and 48738003147
("stream_tools: the runner and the time-out"); eleven before, since the slowest pool leg of 1 + 8
ended at 289 s in run 48643446702, a whole run of pr.yml; nine before, since the slowest pool leg
of 1 + 7 spanned 180 s, the edge of the architect's bound, in run 48571711504, and that of 1 + 8
169 s in run 48572627231; seven before, since leg 0 of six took 247 s in run 48499448641; six
before that, the count the times of dev/stream's tests set since their refresh from runs
47146227957 and 47166067363; four before that, by run 47106821910's, and three before that, the
count the split chose from #2869's times.
The tests step's comment in pr.yml states its rule.  The rest of that comment, moved here word for
word so that pr.yml stays under its size limit ("The size of pr.yml"): a worker per CPU, an
xdist_group's tests on one, the groups LEG_GROUPS names alone in leg 0 (runs-on says why).
fail-fast is off, so a failed leg cancels no other, which runs other cases; each leg's
concurrency group names the leg (`stream-tools-<leg>-...`), so that a pull request's new push
cancels each leg and the legs of one run cancel none of each other.  No step of a leg runs the
checker ("stream_check", !cancelled()).  The step reads what the install step put there: without
pytest, pytest-xdist and the rest of the `ci` group the run fails on its imports or its arguments,
not on the tree.

Before pytest starts, this step runs the change's dev/stream/ci/code-files.sh to put every tracked
code file and the files they source or run on disk ("stream_tools: the checkout"), and a failure
stops the tests step.

THE SERIAL TAIL. The workflow's STREAM_SERIAL_CASES is shared scheduling metadata for this step.
leg_share validates each requested ID against the full
collected set before pytest's ordinary selection and the weighted deal. A missing ID fails the
run with exit 4 and its name; collected cases still run. After the deal, its
`--leg-alone ID --leg-alone-to FILE` writes only the leg's assigned untar comparison to FILE and
leaves it out of the parallel run.
Once parallel pytest has exited, the same step runs those IDs in plain pytest, without the
partition plugin. An empty file starts no tail. Both commands keep their failures, including
collection failures. The other strict-tar cases keep their ordinary share. This isolates the
comparison from its job's other tests, not from other pods on its node, and grants no timing pass:
the complete job, including collection, setup and the tail, still has to meet 225 seconds and R1.
[The scheduling contract and behavioral controls](../../dev/stream/docs/tests.md#the-untar-comparison-runs-after-its-legs-parallel-tests)
give the case and unchanged oracle. The workflow and plugin are the head's
on both an ordinary pull request into main and a candidate-as-base run; the base's install and
history scripts select no cases.
The budget model deals by the same pooled weights before separating the tail. It computes each
leg's parallel pool end, then adds its serial cases' measured seconds alone in full (pooled
seconds only where no alone measurement exists), before applying the slow-runner margin.
No serial second is divided by the worker count; grouping and case assignment are unchanged.

--continue-on-collection-errors: ONE file that cannot be imported must not take the whole
directory's answer with it.  Without it pytest stops the session at collection -- `Interrupted: 1
error during collection` -- and runs nothing: 0 of 2,011 tests on 2026-11-09 (pull request 2422, run
42560175158) and 0 of 2,123 the next day (pull request 2434, run 42602367205), both for a test file
that imported numpy, which the `ci` group does not install.  The job was red both times, and the red
named the import, so the suite's own answer was given by nobody and every guard that lives in that
directory (test_repo_checks.py, test_launchers.py, test_tree_root.py)
was silent while the job failed for another reason.  With the flag pytest reports the error, runs
the rest, prints both counts and exits 1, so the step is still red: a collection error is a failure
here, never a file quietly left out.  Under -n the controller goes on past a worker's collection
error by itself: measured in the pod with the lock's pytest 9.1.1 and pytest-xdist 3.8.0, `-n 2
--dist loadgroup`, one planted file importing a module that is not installed beside two small files
that pass, the two ran, the error was named in the summary and the run exited 1, with the flag and
without it; with neither the flag nor -n the same three gave `Interrupted: 1 error during
collection` and ran nothing (Dispatch issue OSSV-737).  The flag stays, so the rule holds for this
line run without -n.

--durations=50: this step is the largest and the fastest-growing part of this job -- 260 s on
2026-11-03 against a median of 921 s on 2026-11-11, from the jobs API over 42 runs -- and until this
flag no run recorded which TEST that time went to.  The step's progress rows do place a file
roughly, between the row that first names it and the row that first names the next -- approximate at
either end, since the row that names this file already carries 35 of its tests -- and that is how it
is put at about 500 s of run 42980491140 against about 1,030 s of 42985586929.  But a file is as
fine as the log gets, and this one holds over 250 tests.  With the flag pytest ranks the 50 slowest
phases -- setup, call and teardown, not 50 distinct tests -- from durations it records anyway, and
the report itself is one sort and fifty printed lines at the end of the run.  That ranked list is
what a later change to how this suite runs has to be argued from (Dispatch issue OSSV-276).  Under
-n the workers' durations are ranked together.

-n "$(nproc)" --dist loadgroup: one worker per CPU of the runner, as nproc counts them: a hosted
runner's CPUs, and on a runner of the self-hosted pool its pod's CPU quota, where `-n logical`
(pytest-xdist's count of the CPUs this process may run on, as the `ci` group installs no psutil)
counts the node's (a leg on a 4-CPU pod started 60 workers so: Dispatch issue
OSSV-1029; `-n auto` would count physical cores, fewer than a runner's CPUs, once psutil came in),
each test sent to whichever worker is free, except that the tests of one `xdist_group` all go to
one worker, one after another.  Five groups.  `whole_tree_run`: the tests of
test_repo_checks_whole_tree.py that read its session fixture of that name, one run of every check
but tests-collect over the whole repository, which each worker that ran one of them would
run again; the file is one of STREAM_WHOLE_TREE_TESTS (below), so this step leaves it out, and the
group holds wherever the directory runs over more than one worker.  `systemd`: test_unit_mask_rule.py's test_systemctl_reads_shape, a case for each shape but the FIFO,
which run systemctl; LEG_GROUPS deals it to leg 0, the hosted one, since a pool pod has no systemd,
and a box with no systemctl skips them.  `tree_walk`: the two tests of
test_live_path_defaults.py that walk every Python file of
the tree, whose parse test_live_path_defaults.py's parsed() keeps for its process (parsed() says
why), so that each worker that ran one of them would parse the tree again; LEG_GROUPS does not name
it, so leg_share deals its two cases as one unit, by their seconds summed (THE LEGS, above), to one
of legs 1 to 12.  `img_overlap_inputs`: the 13 tests of test_ossv_img_overlap.py that read one of its
two module fixtures, each a run of the overlap harness: `run`, one whole run on the runner's
llvm-objdump-18, and `image_k1`, one run of K1 alone on the pinned toolchain image (with its pull),
each of which a worker that ran one of them would make again; LEG_GROUPS deals it to leg 0, the
hosted one, since a pool pod has no docker and in GitHub Actions a missing input fails these cases
(dev/stream/docs/tests.md, "A test file makes the inputs of its docker cases ready").  `disk_timing`: the 2
cases of test_ossv_strict_tar.py's
test_tree_archive_and_tar_files_take_a_global_header_of_4_kib_before_10000_members_whole_within_5_s, whose tar_files
case bounds its wall time by the time of none; LEG_GROUPS deals it to leg 0, the hosted one, since on a pool pod
the writes of its 10,000 files vary by more than that bound ("stream_tools: the runner and the time-out").  The groups hold only
under the pytest bound of dev/stream/pyproject.toml (its `dev` group says why).  Each worker has a
TMPDIR of its own (conftest.py's own_tmpdir, under the controller's: measured in the pod, and gone
after the run). One process ran this step in 1,172 s at the median and 1,804 s at p90 (pull requests
into main, 2026-11-16 to 17, Dispatch issue OSSV-737).

-o faulthandler_timeout=300 -o faulthandler_exit_on_timeout=1: a guard that brings the evidence of
a hang, not a fix.  Job 149078364782 of run 48525016387, stream_tools (0) of this layout, hung in this
step until the job's 30-minute limit and left no word of where, and 584 later runs did not show the
hang again; Dispatch issue OSSV-1029's architect chose this guard on 2026-12-10.  A case whose
setup, call and teardown pass 300 s makes pytest's faulthandler print the stack of every thread of
its xdist worker and end that worker.  The worker's end alone does not end the leg when the case
forked a child: the controller reports the crash only when that child, which holds the file
descriptors it inherited from the worker, exits.  Job 149455782923 of run 48631124942 (Dispatch issue OSSV-1029's c1)
printed the stacks at 120 s, the guard's time then, the forked shard searches of a test of a proof
search tool waiting, and then ran on until it was
cancelled at 994 s.  Measured in the pod
with the lock's pytest 9.1.1 and pytest-xdist 3.8.0, `-n 2` with the timeout at 2 s, a case that
forks a child that sleeps 40 s: the log held `Timeout (0:00:02)!`, but the run ended only after
40.7 s, when the child exited, with the case failed (`worker 'gw1' crashed`).  So the step has
`timeout-minutes: 13`, which ends such a leg 13 minutes after the step starts in place of the job's
30-minute limit.  A case that hangs without a child still fails at 300 s and lets the leg go on.
Both limits follow Dispatch issue OSSV-1029's architect's rule of 2026-12-19 (comment
1ee6a4e9-830f-41d1-9849-d67e8b64183b): a slow pool runner gives a slow pass, not a failure.  In
run 50468830511, of #4211, five pool legs ran their cases at 3.2 to 4.9 times their
seconds in dev/stream/tests/case-times.tsv, the median over the cases their durations blocks time,
where the other pool legs ran at 1.2 to 2.0 times.  Leg 1's step needed 363 s, its pool and then
its case run alone, past the 6 minutes it then had; in leg 6, test_ossv_release_reads.py's
ImportCheck case of a sys.path change, 26 to 76 s in four earlier runs, passed the 120 s the guard
then had.  BUILD found the cause (comment 356ec864-9d72-47e0-933a-27d93be25413): the pool's 4-CPU
runner pods share their node's boot disk, whose 64 MiB journal caps the file creates and deletes
of every pod on it, and one node held 14 of them.  Leg 6's step (job 155725559577) reached the
6 minutes it then had at 98% of its 1,769 cases, 373 s, so 381 s for the leg, and 13 minutes is
twice that, rounded up.  Under the stall guard ("The stall guard") a stall of github.com ends
within about 90 s, so 300 s still ends a hang.  The slowest case of this step in
dev/stream/tests/case-times.tsv takes 83.26 s pooled, test_ossv_img_overlap.py's
test_a_known_answer_still_comes_out_as_recorded, a case of the group img_overlap_inputs; the step's
one serial case, the pod untar of 10,000 members, takes 51.41 s, its seconds alone, since it runs
after the pool; its pooled column reads 92.62.  `1` is pytest's true for this
bool option, as `true` is, and three bytes shorter ("The size of pr.yml").  With the same pod and
versions, a case that sleeps 5 s beside one that passes, with no child, the log held `Timeout
(0:00:02)!` and the stacks of both threads of the worker, the one case failed and the other
passed, and the run exited 1 in 3.0 s; with `faulthandler_exit_on_timeout=0` the log held the
stacks and both passed, in 5.4 s.

Both pytest commands are assembled in pr.yml and share these guard options, not held in a script with a
test-only deadline.
The cluster leg's controls exercise the same two pytest options over a blocked case at one
second, on both its shared and alone paths ("cluster_tests"); no test pins these options'
command text.

-rA: pytest's short summary names every case with its outcome, whatever worker ran it (PASSED,
SKIPPED with its reason, XFAIL, XPASS, ERROR and FAILED, and a subtest's SUBSKIPPED, SUBXFAIL and
SUBFAILED), and above it -rA prints what each passed case wrote, as pytest prints a failed case's.
So the log of each run is the record of each test's result, which Dispatch issue OSSV-737's check
c3 reads test by test (OSSV-276's architect made this part of that change on 2026-11-23).  A skip
is named with its reason: a case that skips is named in the log rather than counted alone (Dispatch
issue OSSV-686, R5).  -rA folds the skips into one line per location and reason (`SKIPPED [6]
<file>:<line>: <reason>`); --no-fold-skipped names each skipped test on a line of its own.
required names each failed test from the FAILED, ERROR and SUBFAILED lines
("required: each failed test").  Every pytest step of this workflow takes -rA, and so do cluster_tests' legs
(dev/stream/ci/cluster-leg.sh) and the pytest rows of dev/stream/tests/run_outside_tests.py.  The log
grows.  Measured in the pod with the lock's pytest 9.1.1: five files of this directory, 53 tests,
printed 5,447 bytes under -rfEs, the flags before, and 12,068 under -rA, about 125 bytes more a
test.  In a scratch run with -rA (run 45050484743), the lines -rA adds (a line for each passed case,
and what passed cases printed) were 817,601 of the 992,799 bytes of this job's log, for its 4,113
passed tests.

STREAM_WHOLE_TREE_TESTS: the step leaves out (`--ignore`) each file the workflow's value of that name
lists, the test files of this directory that read the whole tree, which the stream_whole_tree_tests
job runs instead ("stream_whole_tree_tests").

### stream_tools: the tests bin/ collects

stream_check's step `the tests each counted directory collects` runs dev/stream/tests/collected_counts.py
over the change's tree: it prints what bin/ collects, as stream_outside_tests runs
it (the rows of tests/outside_tests.tsv), and fails a file of it that will not import, naming the
module, and a tree that lacks the directory; a tree with no pyproject.toml, and a collection that
pytest cannot answer, stop it with exit 2 (its docstring says what it reads and why).  tests/ has the
same refusals in the stream tools' tests-collect check ("stream_check").

### stream_tools: the deployed layout

The defect no test of dev/stream/tests can hold: an entry point whose import form works where its
tests run and not in the layout it is deployed into.  A commit of #496 copied three files off the
box whole, and the box's copies use flat imports (such as `import ossv_statements`) of modules this
directory keeps in the package `ossv` (src/ossv/).  Every one of those files passed its tests,
because pytest reads `pythonpath = ["src"]` AND prepends each test file's own directory, so bin/ is
on the path there; and `python -m pytest dev/stream/tests` in stream_tools' legs never runs an entry
point at all.
The breakage lives in the relationship between an entry point's import form and the package root it
runs from, so only an entry point run from that root can see it.
`--help` is the cheapest thing that forces a file's module-level imports, and on every one of the 11
subjects it touches nothing else: no subprocess, no socket, no file opened for writing, about a
quarter of a second a file.  That is measured, not assumed -- a `sys.addaudithook` sitecustomize
over `subprocess.Popen`, `socket.*`, `os.system` and write-mode `open` reports zero events for all
11.  It was NOT true when this step was written: the stream-numbers tool scanned sys.argv by hand
with no parser on its default path, so `--help` fell into the measurement and made two `git fetch`
calls to github.com, a `git init --bare` and 12 git subprocesses in 12.5 s, under this very comment
saying it touched nothing (the review of pull request 667, finding 3d).  That tool now has a parser.
A subject that acquires such a path again must be given a line of its own here, never a skip;
`timeout 60` is what makes it fail the job rather than hang it, and note that a tool's own timeout
may be longer than 60 s (`statements.GIT_TIMEOUT` is 300), so the step's timeout is a backstop and
not that tool's.  The step's text is in `.github/scripts/pr/stream-tools-entry-points.sh`.

!cancelled(): a failure of a step above it in stream_check's leg collection (the collection, the
counts) must not hide this answer, as a failure of the checker, which runs in the
other leg and writes nothing this step reads, must not ("stream_check").  It does read what the
install step above put there: without `pyyaml` four subjects fail on `import yaml` inside
src/ossv/statements.py, so a failed install is read here as four layout failures.  The install step
is pinned and hashed and fails loudly of itself.

What this step does NOT cover: it runs each entry point from the source tree with src/ on the path,
so the package resolves at dev/stream/src/ossv.  On a box the package is installed into the tree's
own .venv (src/ossv/tools.py, install_package), and a module that finds files relative to its own
`__file__` resolves them inside site-packages there.  That defect killed the work-events loop for
31 hours on 2026-11-07..08 with this step green; dev/stream/tests/test_tree_root.py builds that
layout and is what holds it.

### stream_outside_tests

The test files of dev/stream/bin/, dev/stream/branch-refs/ and dev/stream/budgetwit-layer2/
(dev/stream/tests/outside_tests.tsv), in
legs of their own beside stream_tools, which ran them after its own tests until Dispatch issue OSSV-737: the
step took 700 s at the median and 805 s at
p90 there (pull requests into main, 2026-11-16 to 17).  They read dev/stream/, .github/ and the
files of tools/oft/ and tools/publish/ that its checkout names, of this commit, and the `ci`
group, which holds ruff; no row that runs
names shellcheck (a grep of the rows on 2026-11-18), so it is not fetched here.

The job uses two CPUs, two files at once (the step's `--jobs "$(nproc)"`, a file a CPU; an `xdist` row's
file gets max(4, that count) processes), in seven legs.
The following measurements describe the earlier four-CPU layout: run 47106821910
(Dispatch issue OSSV-1029's W12) ran this job's legs on each runner, as many files at once as the
runner has CPUs, and dev/stream/tests/case-times.tsv held its legs' seconds on ubuntu-24.04-4core
(jobs 144255616916, 144255616531, 144255616696, 144255616706 and 144255616726).  By them, with the
two split rows dealt as each leg runs them (THE LEGS), the slowest of five legs ended its work at
123.4 s; ubuntu-24.04 took 9 legs (123.8 s of work, US$0.216 a run) and ubuntu-24.04-16core 2
(102.1 s, US$0.252).  OSSV-1029's architect chose this layout on 2026-12-03 by the spec's R6, the
cheapest runner whose legs fit.  In runs 47146227957 and 47166067363 the five legs' test steps took
73 to 111 s, 0.84 to 1.19 times their ends by those seconds, and the file's rows of this job are
now run 47106821910's seconds times 1.045, the median (its header says how).  By them the slowest
of five legs ends its work at 128.4 s, 181.0 s on a runner 1.41 times slower; of six at 102.9 s,
and its job at 161 s with those runs' slowest setup, 58 s: 18 billed minutes, US$0.216 a run.
Before, the job took the standard 2-core runner with six files at once
(--jobs 6), measured in Dispatch issue OSSV-737's scratch runs of a change to the bin/ archive-dirs
tool: the job ended 10.6-12.6 minutes after lint, at 11-13 billed minutes; with two at once there
(one per CPU) 17.6-18.1 minutes; on 4 cores with four at once 10.4-10.9 minutes at 22 billed minutes.
Many of these files wait on real time, not on a CPU, so three files per CPU filled that runner.

In this repository the legs run on the pool's two-CPU set through runner_2cpu. Its public
fallback is ubuntu-24.04. The weights that deal the rows were measured on four CPUs.

THE LEGS. A matrix of seven legs, each running `tests/run_outside_tests.py --leg K/7`, K from 0 (the
matrix's value): the script deals the rows a run without --leg runs (not
the `exclude` rows) by their seconds in dev/stream/tests/case-times.tsv, a row weighing its cases'
seconds pooled summed, a row the file does not time the median row, and every row 1 where the file
times none or is not there; heaviest first, each to the leg whose rows weigh least so far
(tools/oft/tests/parallel.py's deal, as the tests job deals its classes).  So every leg deals the
same, and the legs together run each row once; a leg that holds no row fails. But a row marked `split` or `split-xdist`, a file
whose cases are short and whose whole run is over a leg's work, runs in every K/7 leg: today, since
decision d9e995a1 of Dispatch issue OSSV-1029, which deals the outside files by case,
dev/stream/budgetwit-layer2/test_groups_layer2.py (`split`, 86.7 s alone on 2
CPUs).  For such a row the script adds
`-p leg_share` with LEG and LEGS for the leg (dev/stream/ci/leg_share.py, which deals
stream_tools' legs), so that each leg runs its share of the file's cases and a leg whose share is
empty passes.
fail-fast is off, as in stream_tools' legs: a failed leg cancels no other, which runs other rows. Each leg lasts as long as its slowest
file (below).

The job lasts as long as its slowest file.  A file whose cases wait on real time and share no state
can run over more processes for that: tests/run_outside_tests.py runs an `xdist` or a `split-xdist`
row as a `pytest` row with `-n P --dist load` added, P the runner's CPUs and 4 at least, in the same
pool (one of the four).  No row is of either kind now.

The checkout: this commit's dev/stream/, which holds the rows and their runner, .github/,
tools/budgetwit/ (above) and tools/enroll/, which with tools/oft/ and
tools/publish/ hold the files of the submission-tool set that a test's submit compares with HEAD's
blobs ("stream_tools: the checkout"), and two directories of tools/ for the files that the tests of
dev/stream/bin/ read out of the checkout:

- tools/publish/: bin/test_held_match.py reads all four of held-match-cases.tsv, withheld.yaml,
  private-harnesses.txt (these two through read_held) and release_pins.py, and
  bin/test_ossv_binscan_held.py reads held-match-cases.tsv (held_cases).  Without the table both
  fail, and without tools/publish/, 4 of the tests of test_held_match.py failed and 2 skipped (run
  42460746706 of internal pull request 2283, Dispatch issue OSSV-424);
- tools/oft/: tests/parallel.py, whose deal run_outside_tests.py takes, and the modules that
  bin/test_ossv_binscan_exceptions.py reads.

The head checkout keeps its token (`persist-credentials: true`, as stream_tools' and public_rows'
do), `contents: read` on this repository, for the blobs git fetches as a test reads them.  The filter and the cone fetch the blobs of the directories at
this commit alone ("stream_tools: the checkout" says why the whole tree is not checked out, and what
tools/oft and tools/publish weigh).  The change's own code runs in this job, so it can use the
token: the grant is stream_tools'.  No row runs git in this checkout: each makes repositories of its
own.

The test files outside dev/stream/tests: bin/ holds more than fifty, which nothing ran until Dispatch
issue OSSV-276, and one of them failed 23 of 24 on main after two changes of the tool it tests (#496
and #575) that nothing saw; budgetwit-layer2/ holds the tests of layer 2 of tools/budgetwit's group census.
dev/stream/tests/outside_tests.tsv names every one of them and says how it runs, or why it does
not.  A case that needs gcloud skips, and -rA prints each case with its outcome and the place and
reason of each skip, and a file that collects nothing fails.  One process per file, two at once (an `xdist` or `split-xdist`
row's file over max(4, CPUs) more, its pytest-xdist processes, above): one per CPU of the runner.
The script gives each the git identity a commit in a
scratch repository needs, which a runner has not got.

No concurrency group of its own: the workflow's group (`pr-<number>`) already cancels a pull
request's run when a newer push comes, and this job with it; stream_tools' group
(`stream-tools-<leg>-<number>`, cancel-in-progress) would make these legs and stream_tools' of one
run cancel each other.

### stream_whole_tree_tests

The test files of dev/stream/tests that read the whole tree, which the workflow's
STREAM_WHOLE_TREE_TESTS names and stream_tools' tests step leaves out: test_ossv_unread_tables.py,
which reads git's index of every unit's proofs/ and dev/stream/data/unread-tables,
test_repo_checks_whole_tree.py, four of whose tests share one run of every check of the stream
tools' checker but tests-collect over dev/stream/ (its whole_tree_run; Dispatch issue OSSV-1035;
the run of every check was 119 to 128 s of work in
stream_tools' legs of run 47025976614, most of a leg: Dispatch issue OSSV-1029), and
test_ossv_submission_tools.py, which reads every tracked code file of the repository for the
submitters and walks them to hold
dev/stream/submission-tools.txt to its rule, and every tracked file outside projects/ and the
Rocq sources for a CronJob declaration, of which NoScheduledJob reads those this job's sparse
checkout holds (the cone, the top-level files, each code file and each file that a code file sources,
runs, imports or loads) and skips each one that is not on disk.  They run in a job of their own, with
stream_outside_tests' condition, the plan's `stream_tests`: where the slow test jobs run whole and
the base lists dev/stream/, a draft skipped by the job's `if:` (THE STREAM TOOLS).  So a change to a
member of the list outside dev/stream/, or a new submitter outside it, runs the test that holds the list to its rule
in its merge queue group.  Dispatch issue OSSV-737's
R10 asks for this job.  In ten runs at #2869's head of 2026-11-22 11:05Z (attempt 1), with the
first two files alone, it took 0.47 to 0.67 minutes, median 0.58, and billed 1 minute each.

The job uses ubuntu-24.04 in both repositories, with no pool arm, after the plan as the other stream jobs.
The 119 to 128 s readings above were on the four-core runner. The setup steps
(setup-python, the three wheel steps and the install) took 16 s on a cache hit in run 44966065209;
10 minutes holds them all, the history step and a miss's
download.  Its checkout is stream_tools' directories, so that these tests read what they read
there ("stream_tools: the checkout": every file the submission-tool list names is on disk),
one commit, which its history step then deepens to this commit's whole history,
with the token kept: the checker reads each imported file against the bytes manifest.d/'s history
recorded, one commit deep it fails naming the file, and it fetches with that token the blobs and
the history tag it reads and this clone has not got ("stream_tools: the checkout").  Nothing else of
stream_tools' setup is needed here: no case of these files reads the `dev` group or leg_share; and the checker's shell check
counts its files, which test_repo_checks_whole_tree.py reads, before it looks for shellcheck, while
no case reads its findings, so the job has no pinned shellcheck.  The tests step first runs the
change's dev/stream/ci/code-files.sh, with that token ("stream_tools: the checkout"); if it fails,
pytest does not run and the step fails.  One pytest process over the files,
with -rA --no-fold-skipped, as stream_tools' tests step: the log names each test with its outcome, a
skipped one on a line of its own, and required names each failed one.  A file that
STREAM_WHOLE_TREE_TESTS names and the tree does not hold fails here (pytest finds no such file),
while stream_tools' `--ignore` of it is silent.  required judges it by the answer that starts it
("required: the jobs it judges by their conditions").

### cluster_tests

The test files of dev/stream/bin/ that stream_outside_tests leaves out
(dev/stream/tests/outside_tests.tsv): the build-cluster runner's and the Lean build's (one process of
each can take more than 900 s), the N6 driver's, and the build cluster's node-log recovery file (2 legs).
Until this job nothing in CI ran the build-cluster runner's or the N6 driver's, and authors ran the
build-cluster runner's by hand in 6 build-cluster shards (pull request
1713); the stream_tools job ran the Lean build's until its one process took over 900 s.  The plan's
reach step names the legs, one {file, index,
count} each, from its cluster suites table (which says what each file reads, and why its count): only
the files whose paths, or this job, changed.  Every leg of a file collects the same cases, in
pytest's collection order, once, and keeps its share of them, dealt by their seconds in
dev/stream/tests/case-times.tsv (a case with no row at the median row), so the legs together run each
case exactly once, whatever cases the file holds.
The leg's step says how it picks them inside its pytest run, how many processes run them
(PROCESSES), and which two cases run after them in a pytest process of their own, in one leg each.

4 cores, with the leg's cases over 4 processes (its step's PROCESSES), measured in three scratch
runs each of a change to dev/stream/bin/gcs_key.py, which starts every leg (Dispatch issue
OSSV-737): one process on the 2-core runner took 9.7-19.3 minutes a leg of the build-cluster runner's
file and 4.3-5.0 for the N6 driver's, 101-103 billed minutes for the seven legs then (the
build-cluster runner's file had 6); four on 4 cores 2.7-6.5 and 1.8-1.9 minutes, 66-70 billed.  Run
47106821910 (Dispatch issue OSSV-1029's W12) ran each file's legs on each runner, as many processes
as the runner has
CPUs, and dev/stream/tests/case-times.tsv held its legs' seconds on ubuntu-24.04-4core.  By them 25
legs ended their work at 126.5 s at most and their jobs at 178 s; ubuntu-24.04 took 53 legs
(US$0.954 a run) and ubuntu-24.04-16core 8 (US$0.966).  OSSV-1029's architect chose this layout on
2026-12-03 by the spec's R6, the cheapest runner whose legs fit.  The 25 cluster_tests legs of each of runs
47146227957, 47151685586 and 47166067363 gave the cluster files' rows (the file's header says how).
By them the 24 legs then ("The reach step: the cluster suites" gives each file's count) ended their
work at 120.3 s at most and their jobs at 153 s, with each file's slowest setup in those runs
(30 to 34 s): 72 billed minutes, US$0.864 a run.  After the refresh from run 48197955366 and the
lake-cache export test's split, there are 30 legs: 10 for the build-cluster runner, 2 for N6 and 18 for the
Lean build.  By calculation the slowest ends at 117.5 s, 165.7 s on a runner 1.41 times
slower, within its 180 s work budget.  The node-log file of pull request 5159 adds 1 leg, 31 in
all.  Dispatch issue OSSV-1113's refresh of the four files' rows, whose cases start their programs
through the tools bootstrap, sets 20, 10 and 36 legs and keeps the node-log file's 1, 67 in all
("The reach step: the cluster suites" gives each file's model); the build-cluster runner's 22 legs and the Lean
build's 39 since Dispatch issue INFRA-9602 make 72, and the node-log file's 18 make 89.  The build-cluster
runner's 23 since Dispatch issue OSSV-276's split of a case make 90.  26 since most of the four files' cases were
deleted: 7, 2, 2 and 15.  Each leg takes the
pool's 4-CPU set in this repository
and ubuntu-24.04-4core in the public one, by the plan's constant output runner_4cpu (the reach step's marked block:
"tests", RUNNER).

From dev/stream, as tests/run_outside_tests.py runs a pytest row, so conftest.py points every
live-path default at /nonexistent/, with a git identity (the N6 cases commit in scratch
repositories, and a runner has none): GitHub Actions' own bot's, whose noreply address is the one
shape of address lint's private-data rule takes. One collection of the file a leg: cluster-leg.sh loads
the pytest plugin leg_share, dev/stream/ci/leg_share.py beside it (that directory on PYTHONPATH, then
-p), which keeps the leg's cases in the pytest run that runs them, as each leg of stream_tools does
("stream_tools: the tests step"), and by the same seconds: the script sets LEG_WEIGHTS to
tests/case-times.tsv, whatever run it is in, so a case added to a file moves the others only by its
weight, where a deal by index would move each case after it to another leg.  The plugin's hook wraps the
others (wrapper, tryfirst), so after they return it sees the order `--collect-only -q` prints, after pytest's own
reordering of parametrized cases and after --deselect (dev/stream/conftest.py has no hook, and
pytest-xdist, the one plugin the `ci` group adds, only renames ids, under --dist loadgroup); it
deals each case, or an `xdist_group`'s cases together (no cluster file marks one today), by its
seconds pooled there, the heaviest first to the leg whose cases weigh least so far, keeps its own
share, reports the others to pytest as
deselected and prints how many it keeps. PROCESSES is how many processes run the leg's cases: 1 runs
them in pytest's own process, with no -n; a count above 1 runs them over that many pytest-xdist
workers (-n PROCESSES --dist load; the step above installs pytest-xdist with the rest of the `ci`
group).  Each worker collects the file itself and loads the plugin (xdist gives its workers the -p
options, sys.path and the environment), and so keeps the same cases, which are a function of the
collection and the weights file alone; xdist stops a run whose workers collect different cases.  It is 4,
a worker per CPU of
the job's 4-core runner (its `runs-on` says what that measured).  The build-cluster runner's cases wait on
real time (one sleeps 3 s and expects a process still running, one expects 12 processes to pass
within 90 s), so a count above 1 was kept only once three runs of each file over it gave the same
outcomes as one process, but for two cases, which run alone. The cases that run alone (the step's
`alone`, each with why) pass in one process and fail under xdist (Dispatch issue OSSV-737's scratch
runs; OSSV-276's architect, Envoy message cbeb71d1): the xdist part deselects them by the same full
node ids (--deselect), and after it a plain pytest process (no -n) runs this leg's share of those of
its file, as the plugin keeps it over them (dealt by their seconds pooled, as the others are), so
each runs in exactly one leg; a leg whose share holds none of them
has nothing to run there (pytest's exit 5), which is no failure.  Every leg of the file names all of
that file's ids to that run, so an id that names no case (a case renamed or removed) fails each of
them: pytest exits 4 on a node id it cannot find, where a --deselect of one is silent (both measured
in the pod with the lock's pytest 9.1.1).  Both parts run, and the leg fails when either does. A
collection that fails, a weights file that cannot be read, or a leg left with no case in its xdist
part (pytest's exit 5, which the plugin names), fails the leg; -rA names each case with its outcome,
a skipped one with its reason
("stream_tools: the tests step", -rA), and --durations=0 prints each case's time, which is what the
leg counts above were measured from.

-o faulthandler_timeout=170 -o faulthandler_exit_on_timeout=1: both pytest runs of cluster-leg.sh
take this guard, as stream_tools' tests step takes its own.  In #3949's merge-group run
48868553029, leg 2 of test_ossv_lean_build.py hung until GitHub cancelled the job at its 20-minute
limit and kept no log to name the case.  Dispatch issue OSSV-1029's architect chose this guard
(comment b52c62cf-56f2-4c86-bc20-a92492b12685), not a change to any case or its leg.  A case whose
setup, call and teardown pass 170 s makes pytest's faulthandler print every thread's stack and
end its process.  In the shared run the xdist controller names the crashed case, fails it and
runs the others; in a plain process (`alone`, or PROCESSES=1), -v names each case as it starts,
before pytest exits with the case in the stack. Either fails the leg, as a hang does, and the
script still runs its other part.

170 s is three times the slowest measured case, rounded up to the next ten.  Of the cluster
files in dev/stream/tests/case-times.tsv, the slowest was a case of bin/test_ossv_lean_build.py: 51.38 s
pooled, 21.95 s alone (the build-cluster runner's slowest is 37.74 s, the node-log file's 22.02 s, N6's
13.44 s).  The logs' --durations=0
lines from #4211's pull-request runs 48867649355 and 48837212531
give a later measurement: a case's setup, call and teardown summed, which is what the guard
counts.  Each run passed all 30 legs on linux-4cpu-ephemeral.  The slowest was another case of
bin/test_ossv_lean_build.py, 56.2 s in run 48837212531's leg (test_ossv_lean_build.py, 10), and 49.6 s
in run 48867649355.
Since 56.2 s is over 40 s, the guard is 3 x 56.2 = 168.6 s, rounded up to 170, not the 120 s
default.  The guard needs the lock's pytest 9.1.1, which this job installs as stream_tools does.

LEG_GUARD_SECONDS changes the deadline only for tests; CI sets none and uses 170 s. The script
refuses a value that is not positive decimal seconds. Both pytest calls take the guard from
one array. The stand-in-file harness in dev/stream/tests/test_repo_checks.py runs the real
script and plugin with a one-second deadline on both the shared (PROCESSES=2) and alone paths.
A blocked case must name its node id and the sleep frame, print the timeout diagnostic, fail
the leg and leave none of the pids the cases recorded (their own and their parents') alive.
The other worker's normal cases must report their results. With no blocked case, passing
cases pass and false assertions fail with their own messages on both paths. These controls
exercise the guard's behaviour rather than pinning its command text or the workflow's
timeout values.

The test step has `timeout-minutes: 14`: a forked child can hold a leg open after the guard ends
its worker ("stream_tools: the tests step"), so the step ends it while the job can still write
its log.  In those 60 legs the step took 78-175 s, median 123 s, and in runs 50542649537,
50537863275, 50556716394 and 50553634886 test_ossv_n6.py's legs took 177-259 s.  On a slow pool
runner, leg (test_ossv_n6.py, 0) of run 50561017203 (job 156011617809) reached the 6 minutes the
step then had at 90% of its 396 cases, so 400 s for the leg, and 14 minutes is twice that, rounded
up (Dispatch issue OSSV-1029, comment 1ee6a4e9-830f-41d1-9849-d67e8b64183b).  The other steps
together took 17-56 s, median 27 s, so the step and the rest need 14 + 2 minutes, past the 10 the
job had: the job's limit is the larger of 45 minutes and its longest finished leg in the 7 days
2026-12-13 to 2026-12-19, 7.35 minutes (run 50419929933), rounded up
to the next 5 (comment 0fa09203-e112-4e09-b81a-d32bab1dfbe5).

The job's checkout is dev/stream/, tools/oft/, tools/enroll/, tools/publish/, buck2/internal/ci/ and
buck2/internal/proxy/, one commit, and the root's .gitignore: the last four directories hold the
files of the submission-tool set outside the first two, so that the tools decision of each submit
of the tests reads no index ("stream_tools: the checkout").  The tests read their files of bin/,
conftest.py and pyproject.toml, and no history, and bin/test_ossv_n6.py copies __init__.py,
layout.py and unitmodel.py of tools/oft into the trees it stages (OSSV-769), and unitpaths.py,
names.py and shapes.py (OSSV-775; "The reach step: the
cluster suites").  It holds tools/oft/requirements.txt too, so bin/test_ossv_n6.py's case that
installs those pins from PyPI, by hash, for each image's Python runs here, in every merge queue
group, where required judges it (THE CASE, under "cache_in_main", says what fails it, what skips
it, and why that install may reach PyPI).  The leg's step runs dev/stream/ci/cluster-leg.sh, which
loads the plugin and holds the `alone` list and the runs above ("The size of pr.yml").

### controls

tests/check.sh in the checker image release.yaml's images.checker names (the plan's `checker`): the
positive, negative and instance controls after `dune build --root . @theories/default @tests/default`, and the mutation
controls of tests/mutate.py (tests/README.md). The reach step uses the same input rule for a pull
request's own run and its merge group ("The reach step: the controls and lps_pin").

THE PARTS. Three containers run side by side in one job. Two run `tests/check.sh --part`
(tests/README.md): `build+controls`, which builds first and then runs the controls, and
`mutate:0/1`, the mutation controls, which need no build.
Each control and each mutation kind runs in exactly one part, and each part prints its own closing
line, which counts only what it ran. The third, `scripted`, runs tests/scripted/check.sh in the
checker for its registered `3de439ea` process model. The scripted halves need its native path walk,
which the release model lacks.

Each part waits only for its own image. The controls step waits for every part, even when another
fails, then prints each part's complete pull and container output in its own log group, in part
order. A part passes only when its process exits with zero. A failed or signal-terminated part
fails the job and is named.

THE IMAGES. Both pinned image pulls start in the background immediately after sign-in, beside
the checkout and installs. Each part's foreground `docker pull` waits for its own image and fails
that part if the image cannot be pulled. The job keeps dockerd's own download setting.

THE CHECKOUT. The plan supplies the sparse set and filter. Where the base supports narrowed
checkouts, its preparation adds and checks the controls' inputs before any code of the change
runs, and the job restores no object store ("The six whole-tree jobs' checkout inputs"). Each part
gets its own copy of that prepared tree, without `.git`;
the controls step compares each copy with the prepared tree before starting any part. A container
therefore sees neither the checkout's Git configuration nor another part's writes. The scripted
part's copy is mounted read-only; both other parts may write only to their own copy.

THE RUNNER. One hosted `ubuntu-24.04-4core` job, not a hosted matrix or a larger build runner.
It keeps the no-network Docker boundary. The four-core runner also has the disk for the checker
images beside the checkout: on a private repository's standard runner that pull ran out of disk.

THE CONTAINERS. Every part uses `docker run --network none` as the runner's UID and GID, with
`HOME=/tmp` and only its input tree and read-only Python dependencies mounted. The scripted
container reads its input tree read-only. No container receives a credential or the runner's
environment as a whole.

tests/check.sh checks its negative and instance controls with `python3 -m oft.check`
(tests/README.md), and oft check imports PyYAML, which the checker image lacks. The change's own
requirements, hash-pinned for CPython 3.12, go into a folder the containers read on PYTHONPATH.
The ordinary containers also get PART, their part's name.

THE TIMEOUT. The job keeps 45 minutes: the larger of 45 and its longest finished run over
2026-11-27 to 2026-12-03, 8.53 minutes (run 47151783821), rounded up to the next five (R9 of
Dispatch issue OSSV-1099, its table r9-ceilings-md).

### lps_pin

A change to release.yaml, toolchain/, theories/, tools/oft/model.yaml, Buck2's local configuration (.buckconfig
with the suffix .local), buck2/python/image/ or a project's or a harness's own model, against the models and the
checker, runner and test images this repository pins, and nothing
else.  Every proof is checked in the image release.yaml's images.checker names, or in its project's
or harness's own (docs/checking.md, "A project or a harness at its own model"), and
toolchain/checker.Dockerfile is that image's build definition: it pins the base image by digest,
Rocq and every opam package by version (OPAM_PACKAGES), and the Linux process semantics by
LPS_TREE_SHA256, the hash of the model's files which the image build refuses to differ from (for
release.yaml's, cut by toolchain/lps-core.paths from its semantics.commit).  images.yml builds the
image from these files on main alone, and attests each build.  theories/ is the statement core
(OSSVerify.Core) every harness and every proof requires, written against that model.  The job holds:

- the two pins of the model, semantics.commit and LPS_TREE_SHA256, to one hash, on this change's
  files;
- the image release.yaml names to images.yml's build attestation, made on main;
- on a repin (the plan's checker_repin: images.checker, images.checker_build or rocq.version is not
  the base's), the image to this change's build definition by the rollback rule, and it holds each
  opam package OPAM_PACKAGES pins, at its version (or a fork build record's, held to those by
  images.yml).  With a record, the rocq labels name its release; with none, there are none: a fork's
  checker is pinned with its record.  The digest is one image manifest's, not an index's or list's,
  which name an image per platform.
  Comparing with this change, not only the attestation's commit, refuses a rollback to an older
  reviewed definition's image: stock Rocq 9.2.0 accepts public proofs of False (Dispatch issue
  OSSV-644);
- when theories/ changes or the image moves, the image's own model files to LPS_TREE_SHA256, and this
  change's theories/ to compile in that image;
- each model and checker image a project or a harness names, as release.yaml's are (the base's
  project-models action);
- the runner image images.runner names, which every counterexample and finding runs in, as the
  checker image (its step says how): a passing counterexample counts as a proof does
  (tools/oft/ci/check-units.sh takes the container's exit status as the verdict), so without this a
  change could repin images.runner to an image in which a fake counterexample passes, and only
  images.yml's daily verify-pins, after the merge, would refuse it.  A change that moves
  images.runner changes release.yaml, so this job runs on every one;
- the test image that tests_image of Buck2's local configuration names (the plan reads it, "The reach step:
  the controls and lps_pin"), in which the Python tools' Buck2 test actions run, by the runner's script: its
  attestation, and on a move of the pin each attested commit's buck2/python/image/, the image's build context,
  by git tree id.  Before the first pin the value names no image of the package, and the step does not run.

An image whose pin is unchanged is not compared with this change's definition: it was compared when
pinned, and toolchain/ lands on main before an image built from it can be pinned (images.yml builds
on main alone), so that comparison would fail every change, and every push to main
(release-check.yml runs this job too), until the repin lands.  A theories/ change after a change of
the model fails until its repin lands: the image's model files must hash to this change's
LPS_TREE_SHA256.

A DRAFT RUNS IT.  It waits for the plan alone and reads no hold, where the controls, the one other
job that compiles theories/, skip a draft; and a theories/-only change plans no unit: #2360, a draft
whose one change was theories/Premises.v written against LPS 727298f3, planned 0 units, skipped
every build job, and passed required and main-gate with nothing having compiled it (run
42509915684, 2026-11-08; the red team's finding, Dispatch issue OSSV-440).  So this job runs on a
draft too, and `required` fails when the plan says it runs and it did not pass.

THE RUNNER AND THE CHECKOUT. The four-core runner of the controls job, for the same checker image
("controls", THE RUNNER), though this checkout is theories/ and what dune reads
beside it.  The build itself is four files: 7 s on 8 cores, measured on this tree in the pinned image
on 2026-11-08.  The checkout
holds theories/ with the dune-project that declares its package, release.yaml and toolchain/ for the
two pins, and each project.yaml, harness.yaml and tools/oft/model.yaml as data.  Not the tree: no
other dune file takes part in `dune build @theories/default`, and the proof libraries are gigabytes.

THE SCRIPTS.  Nine steps run a script lps-pin-*.sh of the base: in pr.yml from .github/scripts/pr/, in
release-check.yml from workflow_steps/lps-pin/, which a step first fills from .github/scripts/pr/ where
the base holds the script there.  tools/oft/tests/test_workflow_verdicts.py holds the two copies of
each script to one text, so a change to either is a change to both.

THE NETWORK READS.  Each image's attestation step runs `gh attestation verify` itself, inline, with
three tries, 10 and 20 s apart, for a passing error of the API or the registry, so each read fails
the job on its own failure, and its output is in the step that judges it.  gh 2.49 to 2.66 could
exit 0 for a digest with no attestation of the predicate type asked for (CVE-2025-25204), as
images.yml's verify steps say, so each attestation step fails on a gh older than 2.67 before it
verifies anything.  In theorem-labs/oss-verify-proofs, which holds no attestation (the attestation
steps say why), they read none.  A step that started the two verifies in the background, before the
pin step, was measured in c1 run 48654257385 (Dispatch issue OSSV-1029): at most about 7 s faster
on this job's own path, where the starting step, the pin step and the two waits took 1, 1, 4 and
0 s and the two verifies one after the other would take at most about 13 s; under the 10 s the
architect required, so the verifies run inline.  It pulls the
checker image in no step of its own: the two steps that need the image (the opam packages' and the
compile) pull it with their own `docker pull`, which fails the step when the image cannot be
pulled, after the manifest step has held a repinned checker's digest to one image manifest, so no
step before that one pulls the image or reads it with docker (R3 of Dispatch issue OSSV-135).  The
pull alone took 89 s in controls job 141567798660.

### made_from

The made-from records.  A unit's made-from record, projects/<p>/<h>/proofs/provenance/evidence/
licence/made-from.tsv, has a generator beside it, made_from.py, whose --check runs it again on the
checkout and compares the result with the record.  The script is the head's, as the record is: the
base cannot know a generator that the change brings.

WHY A JOB OF ITS OWN.  A step of the lint job ran these checks before, with 900 s for each
generator.  Under the rule of Dispatch issue OSSV-400, the --check of curl/fuzz_bufq takes about five
times as long as it did then: it took 466 s on ubuntu-24.04, after 2,288 s to restore the unit's
proofs into lint's sparse checkout (job 128779696455), and 137 s on 16 cores (job 128575304746).  Five
times 466 s does not fit in 900 s.  So the job took the whole tree, as whole_tree_lint takes it, on a
larger runner for its disk.  Not the 16-core one: made_from.py was one process then (its --check
runs two at once; since Dispatch issue OSSV-1029 each run of a unit of 200 files or more measures
them in half the runner's CPUs) and the job checked the units one after another, so 14 of the 16
cores sat idle (job 137004241128: 410 s, the four --checks 224, 18, 14 and 42 s); since lcs_len
stopped running a Python edit-distance search (pull request 3510) the four take 46 s (job
137365291329, the job 155 s).  The
4-core hosted runner has the disk (150 GB) and the cores (Dispatch issue INFRA-5358). Every leg takes
it or the matching four-CPU pool (THE RUNNER); where the base's guard narrows, a leg
checks out only the set the plan names and its preparation adds, not the whole tree
(THE CHECKOUT).

THE LEGS.  Dispatch issue OSSV-1029 runs the job as a matrix, so that each leg ends within 225 s of
its start: a leg a unit, each on the files its --check reads, and one leg for the tests of
dev/licence/ (73 s).  In its probe P-made_from (run 46348489922, 4 cores) the whole tree's checkout
took 90.6 to 100.3 s (after a restore of 19.9 to 29.0 s) and the records step of the four units 179.5
to 185.0 s; a leg of one unit took 25.9 to 33.6 s to check out and 29.5 to 91.0 s in the records
step, and printed the same --check lines for its unit as the whole tree did.  The plan's reach step
gives the legs ("The reach step: the made-from records"): made_from_legs, a leg for each unit of
made_from_units (`dir` the unit, `units` the unit's one-element list, `proofs` []) and of
made_from_proofs (`units` [], `proofs` the unit's list), then one whose `dir` is dev/licence and whose
two lists are []; made_from_held_legs is the same
without the proofs-only units.  The matrix takes the
first under the plan's hold none and the second under any other, so a proofs-only unit is checked
only under the hold none, as when one step checked the two lists, and each unit keeps its kind
(strict or proofs only) in its leg's records step.  A plan that names no unit gives [] for both, not
even the tests' leg, and the job's `if:` starts no leg, unless the change starts the tests' leg
alone ("The reach step: the made-from records"): then both are that leg alone.

THE RUNNER. Every leg takes runner_4cpu: the matching four-CPU pool here and ubuntu-24.04-4core where the
output is empty.

The largest timed unit's records step took 192 s on the four-CPU
pool (run 48210567144, job 147986378956) and 203 s on ubuntu-24.04-4core (run 48197955366, job
147943646570). In that pool run the records step took 86 s for curl/fuzz_bufq, 50 s for curl/fuzz_fnmatch
and 51 s for libreac/fuzz_scene; the tests' leg took 101 s in dev/licence tests.
None of these times holds the setup. --check starts its two runs together,
each measuring files with half the CPUs nproc counts (made_from.py's cpus and processes), two processes a
run on four CPUs.

THE CHECKOUT.  Each leg checks out head/ as the plan's checkout_filter and checkout_made_from give it
("The six whole-tree jobs' checkout inputs"): where the base's guard narrows, blobless, keeping no
token, of dev/licence/ and the files of tools/publish/pr_checkout.py's made_from patterns; on a base
with no guard, the whole tree.  The restore of main's object store (images.yml's git_objects) before
it runs only for the whole tree, where the plan writes no checkout_filter: the blobless checkout's
records step fetches each blob it reads in one `git fetch`, and before that checkout the restore took
44 to 85 s on the pool and 18 to 30 s hosted, and the checkout after it 24 to 60 s and 17 to 24 s
(runs 48210567144 and 48197955366).  Where it may run, a runner with the git cache's route takes
the store from the cache first, and the restore runs only where the cache gave none
("whole_tree_lint", THE GIT CACHE).  Then a unit's leg runs the records step, which first runs the base's
`pr_checkout.py made-from`: it adds from committed blobs what the leg's --check reads: its unit's proofs/
and images/dune, every unit's made_from.py and made-from.tsv, the .v files of other units that the unit's
files it decides name (made_from.py's far_named), and the copy and the source of each row decided by
score (RULE) of every record, fetched with the job's token in git's environment alone and checked by
the base's guard.  The tests' leg needs only what its checkout holds, and skips that step.

WHAT STARTS IT.  The plan's reach step, by its fast filter (a slow test job: no pull request of the
internal repository starts it, and the merge queue group runs it whole).  Its block between
`# made-from records` and `# end of made-from records` names the units in two lists, each unit with a
record in one of them (Dispatch issue OSSV-737):

- strict: a unit of made_from_units.  That is every unit with a record when the change can move
  every record (made_from_why: no base, a path git quotes, a .gitattributes, a path of
  MADE_FROM_READS, this job or that line).  Otherwise it is each unit with a change under its
  proofs/provenance/, or to its images/dune, whose head tree holds a made_from.py or a made-from.tsv
  under its proofs/provenance/.
- proofs only: a unit of made_from_proofs, each other unit whose head tree holds a made-from.tsv
  under its proofs/provenance/, whether the change touches its proofs/ (Dispatch issue OSSV-348) or
  not.

The job runs when made_from is true (made_from_units is not empty, or the change starts the tests'
leg alone: "The reach step: the made-from records"), or when made_from_proofs is not
empty and the plan's hold is none: in a merge queue group and on a push, whenever a unit has a
record.  Its tests' leg then runs the tests of dev/licence/.  It waits for plan's paths step and
skips a draft, as the tests job does, and a push that the merge queue checked skips it with plan.

TIME.  Each --check gets 1,800 s, each --unit-file 60 s (it reads one small file, so a call that
hangs stops after 60 s), and the tests of dev/licence/ 900 s (Dispatch issue OSSV-400's plan keeps
them under 10 minutes on 2 CPUs); a call that does not finish in its time fails its leg.  Each leg
gets 45 minutes, the larger of 45 and the job's longest finished run over 2026-11-27 to 2026-12-03,
11.23 min (run 47108859201), rounded up to the next 5 (Dispatch issue OSSV-1099's R9).  A unit's leg
fits it: the slowest whole-tree checkout of the tests job (813 s, job 126172236153), one
--unit-file's 60 s and one --check's 1,800 s make 44.55 minutes; the four --checks took 46 s in all
in job 137365291329.

WHAT THE JOB HOLDS WHILE THE CHANGE'S CODE RUNS.

- No git credential: persist-credentials: false, and the records and tests steps fail, before they
  run any code of the change, when head/.git/config holds an http extraheader.  The base's
  preparation in the records step gives its fetch the token in git's environment alone, and
  made-from-records.sh then starts again without GH_TOKEN, before any code of the change runs.
- The job's token (contents: read, and no right to cancel a run: the merge queue's cancels are
  .github/workflows/dequeued.yml's, which runs from the default branch).  The change's code can reach
  it: the runner's processes hold it, and the runner's user has passwordless sudo on GitHub's hosted
  runners.  The lint job had the same exposure when it ran these checks ("The trust boundary").
- One output guard, and no command files: what --unit-file, --check and the tests write is logged
  between ::stop-commands:: and a new random token for each block, and the three calls run without
  GITHUB_OUTPUT, GITHUB_ENV, GITHUB_PATH, GITHUB_STATE and GITHUB_STEP_SUMMARY.  The code can still
  find those files under $RUNNER_TEMP: this keeps the job's own commands out of its output, but is
  no wall.
- KIND=contributor: the job runs no code of the change (no --unit-file, no --check, no tests): code
  that an outside contributor brings runs only in the jobs that exist to run it, the tools' test jobs
  and controls.  The rule below on where the two files may be still holds, without opening a file of
  the change.

THE RECORDS STEP.  It reads UNITS, PROOFS (each a JSON list of projects/<p>/<h>; a leg gives its one
unit in one of the two) and HOLD (none, draft or label); any other value fails it before it runs any
code of the change.  It also reads KIND.  It checks a proofs-only unit only when HOLD is none.  For
any other hold, it prints one line for the unit that says so, and does nothing more with it.

A made_from.py finds the top of the checkout a fixed number of directories up, and its --check reads
proofs/provenance/evidence/licence/made-from.tsv from there, the one path lint's strip check reads
too.  So if a change moves a unit's made_from.py and record elsewhere, there is no record to compare:
its own copy only warns (exit 2), and OSSV-400's shared generator refuses the unit (exit 4).  So,
before it runs any code of the change, the step accepts the two files only at
proofs/provenance/evidence/licence/, and there only together: a unit holding either elsewhere under
proofs/provenance/ (a move) or one there without the other (a deletion) fails, naming the unit and
the file, and none of its made_from.py runs.  A unit that holds neither file passes with one line.
The reach step lists no unit that a change deletes whole, nor one whose two files a change deletes
or moves out of proofs/provenance/ (plan decision 3).

Then the step checks each other unit's made_from.py, strict units then proofs-only units, each in
sorted order, so one log shows each refusal and every other answer.  The base's
dev/licence/made_from.py (OSSV-400's shared generator) and tools/oft/rocq.py take head/'s places
first (a base with no generator fails the step).  Its --unit-file, `python3 -I`, exits 0 when the
file holds only its data and the call of the shared generator; any other exit fails the job with its
reason, and that file's --check does not run.  Each call works from the top of the checkout, with
the path from that top; the log names each unit, its file, the exit of --check, its seconds and its
reason.

THE EXITS OF --CHECK.  Which of them warn and which fail is the case list of
.github/scripts/pr/made-from-records.sh; "Exit codes" in the module docstring of
dev/licence/made_from.py says what each exit means.

WHAT THE FAILURE SAYS, AND MUST NOT SAY.  A record that differs from its generator is a question for
the unit's owner, not a file to make again.  A generator reads what two files hold in common:
evidence of a copy, not proof.  So a lane that has shown a file's content is its own declares the
file, with its reason, where the generator reads it (curl/fuzz_bufq:
provenance/evidence/licence/left-bare.tsv, one path and one reason to a row), and the check compares
the row the generator gives it like any other.  An exit 1 has one of three causes: the tree changed
and nobody made the record current, a file lost its licence lines and nothing declares it, or a
person changed a row by hand; `made_from.py --apply` must clear none of them, as it writes
Anthropic's lines onto a file whose content came from another place.  So the error names the rows,
the three causes and the declaration, says not to clear the failure with --apply, never tells a
reader to run the generator again and commit what it writes, and names dev/licence/made_from.py's
module docstring as the place that says what the record reports and what it does not.  For exit 3,
the narrower case, its error and warning say that `made_from.py --record` brings the record up to
date, as the generator's own output does.

### corpus_rows

The gate on a pull request that adds rows to dev/stream/data/corpus-checks.tsv, rule 8's table
(OSSV-463's decision 18).  Such a pull request comes from a key-moving change's own check of every
unit, or is any pull request that changes the table; no reviewer recomputes its rows by hand, and
main's rules ask for no approving review on that path.  So this job stands between the rows a run
wrote and the table every statement's check of record is read from: THE BASE'S COPY of the stream's
rows check takes the rows the head's table adds, recomputes each row's key at its commit with that
commit's own tools (if it trusts the commit: the job's checkout says how), reads each `pass` and
`fail` row's build-cluster job, whose outputs must read as the row's result, with that job's own request
naming the unit it checked and the run that staged its tree, and refuses a row the base already has
if it was changed, reordered or removed (dev/stream/docs/check-of-record.md).

It waits for the plan alone, as lps_pin does and for the same reason: lint skips a draft, and a rows
pull request opened as a draft must not pass with the one job that reads its rows skipped.  Its
identity can only read: the rows check's account in theorem-agent-infra reads objects of the bucket
theorem-ossv-runs, in a pool of its own, github-ossv-rows, so a pull request's code reaches no
identity of the github-ossv pool.

On a pull request and a merge queue group alone, as rekey runs: the provider admits this file's
tokens on those two events alone (its condition, which INFRA-4472 sets).  Every rows pull request
merges through the queue, whose group runs this job on the commit that lands; a push straight to
main is a ruleset bypass, which skips every check of record.  required's step is held to the same
two events.

THE REPOSITORY.  On this repository alone, by the last conjunct of the job's `if:`,
`github.repository_id == '1425069221'`: 1425069221 is this internal repository's id, as `gh api
repos/{owner}/{repo} --jq .id` gives it, and images.yml names it the same way.  pr.yml goes to the
public repository as it is, and no run of a pull request there may hold an identity token
(Dispatch issue OSSV-612, R35); the test of that rule (TriggerTest of test_workflow_verdicts.py) lets a job skip
it only by that exact conjunct at the top level of its `if:`.  The public repository has no
dev/stream/, so its plan answers corpus_rows false there, and required passes the skipped job.

THE RUNNER.  A standard runner, not ubuntu-slim, which GitHub ends at 15 minutes: the runs measured
below took minutes, and the job may take up to 60: the larger of 45 and the job's longest finished run
over 2026-11-27 to 2026-12-03, 58.57 min (run 46957679375), rounded up to the next 5 (Dispatch issue
OSSV-1099's R9).

COST.  The table changes when a rows pull request has rows to write, and the job is one standard
runner.  A key is a `git archive` of tools/ and one run of check_key_equal.py per commit.  A `pass` or
`fail` row reads its job's `exit_code` and `job.log`, and `in/ossv/<run>/job.json`; and each run's
`pass` rows hold their run's tree, and its `pass` rows each distinct project piece of it, to rule
8a's own file check (`_tree_problem`).  The job's account must be able to list the objects of the
bucket theorem-ossv-runs, not only read them.  Measured on 2026-11-13 in a Legion pod, in a blobless
single-branch clone, where gcloud and git run slower than on a GitHub runner (before the
whole-archive read, which reads the tree whole and each distinct project piece whole instead of a
64 KiB header; THE TIME-OUT gives that read's own cost): 2183 `not-attempted` rows, which read no
object, took 10 min 6 s; the 91 `pass` rows of the corpus run of 2026-11-07 17:42Z, added to a table
that held none of them and read against the real build bucket, took 12 min 41 s and were all
accepted (the export of tools/ at that run's commit, the keys of the 91 units, and three objects per
row) when each object was a gcloud process of its own; read in batches, the same 91 rows took 3 min
15 s with 2 gcloud processes (measured the same day in a Legion pod, in a full clone, against the
same bucket), before the tie; that run's jobs record no input_digests, so its rows would now be
refused as naming no run.

THE TIME-OUT.  A rows pull request of a corpus-size run can hold about 2,000 `pass` rows.  Their
jobs' requests and outputs are read by name, 16 at once, and no prefix of the runs buckets is listed
(the check of record's api_fetch; dev/stream/docs/check-of-record.md, "How many gcloud processes
each command makes"): measured in a pod, the 427 `job.json` of #3889's rows took 1.2 to 1.4 s and
their 854 `exit_code` and `job.log` 2.2 to 2.8 s.  Each such read waits 15 s for a connection or for
bytes (GCS_FETCH_TIMEOUT), not the 120 s of every other request, and one whose wait ran out is asked
again (GCS_TRIES, four requests in all), so an address that does not answer costs a read 15 s a try, not
120 s.  The batch's first failed read, in the order of its objects, stops the reads not yet started, so a
bucket that fails every read ends the job in a round or two of reads, not after every read with its tries
(Dispatch issue OSSV-1157).  Beside them are
whole reads of tree and project pieces (rule 8a's file check reads a piece in full, as the rows
check does).  OSSV-276's architect measured that read's rate on 2026-11-27 from a pod
near the bucket, and the inputs of every run's `pass`-row jobs (pull request 3984 gives the figures
and where they are recorded): at the 40 to 47 MB/s measured, plus 1 to 2 s an archive, the largest
run's 520 archives, 56.5 GB, read whole in about 30 to 40 minutes, inside the job's 60.  That bounds the
job's read from above: 52.6 GB of those are bins archives, which this check does not read.  A
GitHub-hosted runner reads the bucket over the internet, so its rate may differ.

### required: the jobs it judges by their conditions

The jobs the step that collects every job's result does not judge, each against the condition
that starts it: the guard each holds (the plan passed, and its hold is not `draft`: a draft skips
them all) and its own answer. lint's result is no part of it: none waits for lint, and the
collecting step fails a run whose lint failed (Dispatch issue OSSV-1029, P6).  whole_tree_lint: the
plan's `repository_lint`;
enroll_publish_tests: the plan's answer of that name, also where whole_tree_lint starts, since the
two run side by side (each job's `if:`);
stream_outside_tests and stream_whole_tree_tests: stream_tests, whose condition each has.
A job its condition started fails this step when it failed, was skipped, was cancelled or left no
result, and a job its condition did not start fails it when it ran and failed or was cancelled; the
step names each such job.
The collecting step's two exits stay its own: a draft passes here into any base (that step passes it
into this main and fails it into any other base), and so does a push the merge queue checked, whose
plan and later jobs queue_run skipped (the step for such a push names the runs).  A plan that
failed, and an answer read here that is neither true nor false, fail this step, as they fail the
collecting step.

### required: each failed test

Each failed test of this run, and its job (Dispatch issue OSSV-737): the steps above name the jobs
that did not pass, and the tests that failed are in those jobs'
logs, which this step reads so that a red run names them in one place.  No later job can read another
job's summary ("A failed test in the job's summary"), a matrix leg's job outputs overwrite each
other's, and an artifact would take a step in every test job. So this job reads this run's own jobs, with the
job's token (actions: read, above), in two reads and no other: the list of this run attempt's jobs,
every page, 30 to a page (one of the 60 newest pull request runs held 37 jobs, more than one page, and
the fetch-drafts legs alone may be 256; pages are no larger, since GitHub answers a page of 100 with
HTTP 502 for a large run of which a job ran again), and the log of each job or matrix leg of that list
that failed, by the id the list gives.  The parser is inline here, as the
runner of every judging step is the base's or pr.yml's own ("A base that moved under a run" says why): it
runs no code of the change and reads the logs as text.  In each log, its timestamps dropped, it
names: unittest's `FAIL:` and `ERROR:` lines; tools/oft/tests/parallel.py's `FAILED (n):` list (a
module that could not be imported, with its file); the `FAILED` and `ERROR` lines of pytest's short
summary, and its `SUBFAILED` lines, a failed subtest's, by its test's id (each pytest step's -rA,
which names every other case there too, with its outcome, and those lines it passes over);
dev/stream/tests/run_outside_tests.py's failed rows and the pytest lines under
each; and tests/check.sh's `FAIL` and `BROKEN` lines.  A test named twice (unittest's
block and the pool's list) is named once.  A failed job whose log names no test is named with its
failed step, from the list.  Each name read from a log is only in the data of an ::error:: line,
escaped as the strip check's escape() does: the runner reads the old `##[` form of a workflow
command anywhere in a plain line. failure(): only when a step above failed, so a green run makes no
read that could fail it.  Its exit is 1 only when a read failed, so that a list it could not
complete says so; the job has failed either way.

### A failed test in the job's summary

A failed test of a slow test job names itself in the summary of its job, on the run's page, with the
command that runs it alone from the top of a checkout.  An author sees most of these failures first
in a merge queue group ("What runs where").  A failure of no single test, such as a class whose setup
fails, a file that does not import or a process that ends with no report, is named by its class or
its file, or by its folder where nothing smaller is known.  These write the text:

- tests and enroll_publish_tests: the pool, tools/oft/tests/parallel.py;
- stream_tools, stream_whole_tree_tests, cluster_tests and the `pytest` rows of stream_outside_tests:
  dev/stream/conftest.py;
- each other failed row of stream_outside_tests, by its file: dev/stream/tests/run_outside_tests.py;
- made_from: .github/scripts/pr/made-from-records.sh, each unit that its `--unit-file` or its `--check`
  failed or that is refused for where its files are, and made-from-tests.sh beside it, each failed test
  of dev/licence/ and, of a run that was stopped, the test that it was in.  Both run from the base, so a
  change to their text shows in the runs after its merge;
- controls, by part: the job's last step.

Each writer holds these rules.  It takes GITHUB_STEP_SUMMARY out of the environment that its tests
get, since some tests start a planted failing run, which would name a test that did not fail.  It
names 100 tests at most, since GitHub drops a step's summary of more than 1 MiB.  A summary that
cannot be written changes no verdict.  The pool and pytest name there, as if it had failed, what runs
now, a class of the pool or a test of pytest, before that a folder or a file whose tests they collect,
and take each name out as it ends, so a run that is killed leaves the failures before it and the names of
what it was in.  The pool's `--holds` writes on a failure alone, by one append, since a step can ask in
several processes at once.  tests/test_failed_test_summary.py holds them over planted failures.

### main-gate

The status a main that merges through a merge queue requires, of each pull request into main, each
queue group and each push to main.  On a pull request into any other base it is skipped: required is
that run's verdict, and a main-gate that failed there for its base alone (on a pull request into
another branch, where required passed) made its red mean nothing.  A skipped job reports success, so
the skipped job takes another name and leaves its head no main-gate: a pull request made green
against another branch and then retargeted at main (which starts no run: "The pull request events") must not
carry that green into the merge queue, whose group runs as a release (KIND), where lint's paths
rules for a pull request's kind and the check on the base's statements are not applied.  GitHub
names a skipped job by its `name:` as written, unevaluated
(github.com/orgs/community/discussions/13261), which is not main-gate either.  Both conditions read
the event name first: a merge queue group and a push have no pull_request and so no base.ref
(github.base_ref is empty on both), and they run main-gate.  GitHub's == ignores case, and the base
step does not, so a pull request into a branch named Main still fails here.

A pull request's run that a later run at the same head cancels (the concurrency group: two runs of
one push, or a re-run) starts no main-gate: its `if:` runs it on a pull request into main only when
the run is not cancelled (`!cancelled()`), while a push and a merge queue group keep `always()`.
Before this rule, the cancelled run still ran required and main-gate, and its failing main-gate
stayed on the head beside the later run's pass: on #3202 at its head of 2026-11-20 18:35Z, run
44794639837's main-gate failed (check run 136491006814) and GitHub read the head as blocked for ten
hours with two approvals (Dispatch issue OSSV-737, R9).  Measured on #2869 at its head of 2026-11-21
08:07Z: run 44884050261, cancelled while its test jobs ran, ran required, which failed, and its
main-gate job ended cancelled, not skipped, as check run 136786550937, named by the `name:` as
written; the head's check runs named main-gate (`check_name=main-gate&filter=all`) were none.  So
what keeps that run out of the required check is the unevaluated name, and the `name:` stays an
expression whose text is not main-gate (test_lint.py's QueueCheckedPush holds it).  A head with no
finished run still cannot merge, since it has no main-gate that passed; a cancelled merge queue
group and a cancelled push still run main-gate, which fails at once.

### The size of pr.yml

GitHub starts no run of a workflow file larger than about 512,000 bytes (the start of this section;
GitHub's documentation says 500 KB).  The plan job's step `no workflow file is over 490,000 bytes,
so GitHub still starts its runs` fails a change in which any workflow file is over 490,000 bytes,
about 22,000 bytes below that limit.  Past the limit no step of pr.yml runs: a push shows one failed
run named `.github/workflows/pr.yml` and no job starts (the start of this section), so the required
check main-gate never reports and the merge queue cannot merge the pull request.  So
[`.github/workflows/workflow-size.yml`](../../.github/workflows/workflow-size.yml), a workflow of its
own that still starts then, runs the same step on every pull request and merge queue group, and
main's required checks name it as well as main-gate
(Dispatch issue OSSV-841).  The limit drops to 450,000 bytes once OSSV-841 moves the long run
scripts out of pr.yml, which leaves it about 290,000 bytes.

To stay under the limit, each comment of pr.yml states its rule.  Where a comment names a
sub-heading, of this README or, on a `# why:` line, of docs/checking.md, that place holds the
reasons, the measurements and the history.  Scripts hold what pr.yml would otherwise write out more
than once or at length:

- the install of the `ci` group in stream_outside_tests and stream_whole_tree_tests, one text for the
  two, is dev/stream/ci/install-ci-group.sh, which each job's install step runs, after the job's wheel
  steps;
- the script of a cluster_tests leg is dev/stream/ci/cluster-leg.sh, which the leg's step runs;
- the code files' call of stream_tools and stream_whole_tree_tests, one text for the two, is
  dev/stream/ci/code-files.sh, which each job's tests step runs from head/ before pytest
  ("stream_tools: the checkout" says why);
- the run text of each step that calls a file of .github/scripts/pr/ is that file: the step's whole
  `run:` is one call of the base's copy, `"$GITHUB_WORKSPACE/base/.github/scripts/pr/<file>"`
  (Dispatch issue OSSV-841; "The order of the jobs" says why the base's), but lint_records' step of
  the generated files, which chooses the base's or the head's copy of lint-render.sh (`lint_records`
  above);
  [`tests/test_pr_scripts.py`](tests/test_pr_scripts.py) holds each call to its shape.

The first three are under dev/stream/.  Slow test jobs alone call them, so a change to one of them runs
first in its merge queue group, in every job that calls it ("What runs where").  The steps before the
jobs' installs are pr.yml's own text or the base's copies of its scripts under .github/scripts/pr/,
so no other code of the change runs before the install.

YAML anchors and aliases, which GitHub reads in a workflow since 2025-09, are not used:
tools/oft/yamlio.py, the loader the tools and their tests read the workflows with, refuses every
alias, and it is a file of the checker (OSSV-276's architect, 2026-11-19).

### The stall guard

GitHub can leave the TLS handshake of a new connection unanswered.  libcurl, which git's https
transport uses, then waits for its connect timeout of 300 s and fails with "SSL
connection timeout".  No git setting shortens that wait: `http.lowSpeedLimit` counts only once the
handshake is over (curl's `Curl_speedcheck` runs in the transfer loop alone), git sets no
`CURLOPT_CONNECTTIMEOUT`, and actions/checkout does not retry the lazy fetch that its `git checkout`
of a blobless clone makes.

So each job that checks out or runs git, in pr.yml and in the workflows of a merge queue group, runs
the step `the stall guard of github.com` before its first such step.  The step's run, the workflow's
env `STALL_GUARD` (the same text in each workflow), first reads the API's budget at `/rate_limit`,
which counts against none, and goes on only with 3000 calls or more left this hour.  It then fetches
[`.github/workflows/stall-guard.py`](../../.github/workflows/stall-guard.py) through GitHub's contents
API with the job's token (curl's own connect and total timeouts, 3 retries in a bounded time), at the
run's commit, or at main in a job that holds id-token, which runs no file of the change, and starts
it.  The step of each job of ci.yml names main to it, since later steps of the job hold a token that the
guard could read, and the step of each job of native-merge-group.yml the workflow's own commit.  Both take
from the guard, whose processes run on beside a sign-in, the two variables by which a process asks GitHub
for the job's ID token.  The relay listens on 127.0.0.1, and git reaches it through the setting
`http.https://github.com/.proxy` in git's global configuration (below), which actions/checkout copies
into its own configuration and every later git command of the job reads, a lazy fetch included.  It
passes each CONNECT to github.com:443 through as it is, so TLS stays between git and GitHub, and keeps
the bytes the client sends before GitHub's first byte: when GitHub sends no byte within 30 s of an
attempt's start, the TCP connect included, it sends the same bytes on a new connection (another of
GitHub's addresses), at most 3 attempts in all, and then closes the client's connection, so git fails
after about 90 s rather than 300.  Once GitHub has answered, the relay copies both ways and ends a slow
connection of two fetches of actions/checkout alone, which are tried again ("The stall guard: a
connection that goes bad after the answer", below); every other fetch has no time limit.  The step
prints a line that names the include form the start took, the kernel's release and its
`kernel.pid_max`, then one line that starts `git-guard: started`, with the API's `x-ratelimit-limit`
and `x-ratelimit-remaining`; the relay's log, `$RUNNER_TEMP/git-guard.log`, has a line for each
attempt and one for the end of each connection that GitHub answered.

The setting ends with the guard's supervisor, the process that holds the relay's port.  The
supervisor writes it into a file of a private folder that it makes in the log's folder, and
`~/.gitconfig` gets one line, `include.path`, that names that file through the supervisor's `/proc`
entry.  git skips an include whose path does not exist, so once the supervisor has gone, also after a
SIGKILL of the supervisor and the relay together (by the out-of-memory killer, say), git connects
directly.  The path has two forms: `/proc/<pid>/cwd/<token>.gitconfig`, the file as one of the
supervisor's working folder (`cwd`), and `/proc/<pid>/fd/<N>`, the same file held open at descriptor
N, one under the hard `RLIMIT_NOFILE` and at most 65535, and never under 1024 (`fd`).  A process that
has exited keeps its pid until something reaps it, and for such a process Linux answers ENOENT for the
`cwd` path and EACCES for the `fd` path (its `fd` folder then belongs to root), and gVisor the other
way round; git fails on EACCES.  So before it starts the supervisor, the start probes the kernel, in
at most 1 s: a child of its own holds a file in both ways and exits, and the start reads both paths
while the child lives and again once it has exited, before it reaps it.  It takes the first form,
`cwd` before `fd`, that it read while the child lived and that answered ENOENT once it had exited;
where neither does, it names nothing and its warning gives each form's answer.  Each runner class that
starts the guard (`ubuntu-24.04`, `ubuntu-24.04-4core`, `ubuntu-24.04-16core`, `ubuntu-slim`, the
`linux-*-ephemeral` classes and `linux-16cpu-microvm`) takes `cwd`; a development pod, under gVisor,
takes `fd`.

The guard fails no job by itself.  A budget under 3000, a failed read or start, or a `NO_PROXY` that
would send github.com around it, writes a `::warning::git-guard: not started: <why>` line and names
nothing, so git reaches github.com directly; in a job that holds id-token, the reason until main
holds the guard is `main does not hold the guard yet`.  A supervisor starts the relay again on its
port when it ends, since actions/checkout's copy of the configuration still names the port.  When it
cannot (the relay ended more than 3 times in 60 s, a fork failed, or it got SIGTERM), it first
withdraws the setting: it renames an empty file over the setting's file, so that the path still
answers, with nothing in it, and for `fd` it points N at `/dev/null`; git then connects directly,
through actions/checkout's copy too.  Then it takes its include line away, within 3 s, closes its
port, says in the job's log that the guard is gone, and exits.  It waits at most 10 s for a step
that takes that line, and after a SIGTERM not at all.  It leaves the emptied file and its folder in
`$RUNNER_TEMP`, which the runner empties after the job: git checks that an include's path exists
before it opens it, and fails where the path goes missing between the two.  A start whose supervisor
does not name the relay within 10 s gives up: it ends the supervisor's session by SIGTERM, and
SIGKILL after 4 s, and takes away each include line under `/proc/<supervisor's pid>/` within 3 s.
Each `git config` of the guard that reaches its time gets SIGTERM, on which git removes its lock
file, and SIGKILL 1 s later, so no stale `~/.gitconfig.lock` fails a later `git config --global` of
the job.

A start step that gives up takes at most about 75 s: STALL_GUARD's two API reads, about 26 s each,
since a read that ends with no answer starts no guard (`--retry-max-time 12` stops curl deciding on
a new attempt after 12 s, but stops neither the back-off before that attempt, 1, 2 and then 4 s, nor
the attempt's `-m 10`); the start's read of the setting (one `git config`, within 3 s) and its 2 s
connect to a relay that the setting names; the probe, 1 s; the wait for the supervisor, 10 s; its
end, 4 s; and the take-away, 3 s; and Python's and git's starts.
[`stall-guard.py`](../../.github/workflows/stall-guard.py)'s comment above `READY_S` holds the same
sum.

Three cases fail a git where the guard should fail open, each with its bound or its condition:

- A pid that another process takes.  After a SIGKILL of the supervisor, or a take-away that did not
  finish, the include line outlives the supervisor.  If a process of another user, such as root, or
  a process of the same user that is not dumpable then takes the supervisor's pid, a git that reads
  its configuration while that process lives fails with "unable to access '/proc/…'": the kernel
  answers EACCES, and git skips only an include that answers ENOENT or ENOTDIR.  A process of the
  same user that is dumpable holds no file of that random token in its working folder and holds no
  descriptor N, so git skips the include then.  Linux reuses a freed pid only after its cyclic
  allocation wraps, from 300 (`kernel/pid.c`, `alloc_pid`), so this cannot happen in a job whose
  machine starts fewer than about `kernel.pid_max` − 300 processes after the guard's start: about
  4,194,004 on `ubuntu-24.04` and its larger classes, on the `linux-*-ephemeral` classes and on
  `linux-16cpu-microvm` (`kernel.pid_max` 4194304), and about 32,468 on `ubuntu-slim`, whose job has a pid namespace of its
  own with `kernel.pid_max` 32768.  The start's line gives each job's `kernel.pid_max`.
- The supervisor's exit itself.  A git that reads its configuration in the microseconds of the
  supervisor's exit, between the kernel's release of its memory and of its files and working folder,
  or between git's check of the path and its open, while an include line still names it (after a
  SIGKILL, or after a take-away that ran out of time), can meet EACCES or ENOENT at its open, and
  fails; after a SIGKILL it can also meet the relay's closed port.  An orderly end withdraws the
  setting first, and neither the withdrawal nor the end removes the file while the supervisor lives.
- A git of another uid, gid or user namespace.  A git that reads the job's global configuration but
  fails the kernel's ptrace read check of the live supervisor, one of another uid or gid, in a user
  namespace (`unshare -r`), or with fewer capabilities, fails every command, local ones too, while the
  guard runs.  No job runs one: the docker runs of pr.yml pass `HOME=/tmp`,
  and root, as in repo-pair-preview.yml's `jar` container, passes the check.  A step that runs such a
  git gives it a global configuration of its own, with `GIT_CONFIG_GLOBAL`.

The run's own copy runs, as the run's own pr.yml does: the file is under .github/workflows/, where a
GitHub App can change a file only with the Workflows permission, as it can pr.yml, and lint admits it
there by its exact path (LINT_ONLY_HAND).  [`tests/test_git_guard.py`](tests/test_git_guard.py)
runs it against a listener that never answers TLS, with the unguarded control that waits, and against a
git server whose first connection is silent.  Its classes of the supervisor's end run once with the form
that the probe takes and once more with the other form (`--form`), so that each kernel runs both
forms' files.  GitHub's Linux runners take the `cwd` form, so no CI job runs the `fd` form's case of a
supervisor killed and not yet reaped
(`test_a_supervisor_and_its_relay_killed_together_leave_git_a_direct_path`): a change to the `fd`
form runs `test_git_guard.py` in a development pod too.

Jobs with no step: pr.yml's `check_route_restarts` (`continue-on-error`, and its one checkout ends at
its own `timeout-minutes: 1`, under a limit of the job's steps that a test holds); and the jobs of
held-content.yml, pin-coherence.yml and statement-freeze.yml, which run only in
theorem-labs/oss-verify-proofs.  repo-pair-preview.yml's steps each
have a limit and each job's limit is their sum, so its start steps have `timeout-minutes: 2`, which
holds a start step's worst case above.
release-check.yml runs on no merge group, but its `lps_pin` has each step of pr.yml's job, start step
included, so it holds pr.yml's `STALL_GUARD` too.

A git command that reads no global configuration does not see the setting, so a tool that gives git
an environment of its own passes the setting on where it reaches github.com, each in one way: it runs
`git config --global --includes --show-origin --get http.https://github.com/.proxy` with the caller's
`HOME`, `XDG_CONFIG_HOME` and `GIT_CONFIG_GLOBAL`; where the value comes from a file under `/proc/`,
the guard's include, it passes on `include.path=<that file>`, so that the setting of its gits too ends
with the supervisor; where the value is in a file of its own, it passes on the value; and where there
is none, nothing.  `tools/publish/fetch-refs` holds the helper, `pass_guard_proxy` (with
`guard_proxy_entry`), which `fetch-refs` uses and which `checkout_env` of
`tools/publish/tests/support.py` and of `tools/enroll/tests/hermetic.py` load from its path.
`.github/scripts/pr/check-statements.sh`, which the public repository runs, whose tree holds no
`tools/publish/`, and `repo-pairs/copybara/build.sh`, which is bash, keep their own copy of the same
command and its three outcomes.  A runner whose `NO_PROXY` covers github.com gets no guard.

#### The stall guard: a connection that goes bad after the answer

GitHub can also answer at once and then send a pack at about 100 kB/s in place of 5 MB/s or more, or
stop.  A new connection cures it.  A relay that ends such a connection helps only where the fetch is
tried again: once a byte of the pack has come, git fails with `early EOF` and tries nothing itself.
So the relay ends a connection of two fetches alone, both of `actions/checkout`, and never the last
try of either:

| Fetch | Who tries it again | Ended before its pack begins | Ended once its pack has begun | Never ended |
|---|---|---|---|---|
| the lazy fetch of the `git checkout` of a clone's first checkout | git, which asks each promisor remote in turn: two extra names of the repository, then `origin` | after 60 s | under 1 MB/s over 30 s | the try from `origin`, and each fetch of that `git checkout` after it |
| the action's own `git fetch` | the action, 3 tries, 10 to 20 s apart | never: GitHub can build the pack of a whole tree for 5 minutes | under 1 MB/s over 30 s | the third, and each one after it |

The relay ends no other fetch, however slow.  Some scripts try their own fetches again, but nothing
tells the relay which, and the rest are made once.

- **The values** (the class `Limits` in the guard).  The pack counts as begun once GitHub has sent
  200,000 bytes on the connection: under 10,000 come before a pack.  A checkout with `fetch-depth: 0`
  or `fetch-tags` first gets about 2 MB of refs, which would count as its pack.
  Both limits count only the seconds in which the relay waits for GitHub and holds nothing for
  git.  After each pause in which git read nothing, they also leave out as many seconds as the pause
  had, at most 120.  In a pause the kernel can drop a piece of the pack, and GitHub's machine sends it
  again by a timer that doubles, which git's reading on does not shorten.  In 4,320 checkouts against a
  stand-in for GitHub, with pauses of 2 to 32 s, 131 waited like that, for 0.95 of the pause at most.
  The bytes that come at once after a pause were in the kernel before, so they do not end this time.
  Its price: a connection that goes bad right after a pause is ended later by as much.  Two waits of a
  healthy connection still count.  Where git pauses again and again with little read between, the piece
  can be older than the last pause, and the wait longer than it.  And where git pauses for about 29 s
  or more before it has sent the lazy fetch's request, the relay holds nothing for git.  Each costs one
  more try, and none was seen.  In a loop of 1,862 checkouts the packs that the relay ended ran at 0.01
  to 0.11 MB/s, and the slowest 30 s of one that came whole at 1.46 MB/s, so a limit much over 1 MB/s
  would end fetches that finish by themselves.  The longest healthy wait of a lazy fetch was 31 s.
- **Whose connection it is.**  Before it answers git's CONNECT, the relay reads in `/proc` which git
  holds the other end of the connection and which process started that git.  It takes a fetch for the
  action's own where the parent is the action's node process, and for the checkout's lazy one where
  the remote is one of the two extra names and the parent is a `git checkout` that the action's node
  process started.  Both marks are needed: scripts of guarded jobs start fetches with the arguments of
  git's lazy one, and some of those are made once.  It counts the action's tries as they connect, not
  as they turn slow, so that a first try that GitHub never answered counts too.  A try is one `git
  fetch`, which can take two connections: where git has no byte of an answer yet, curl repeats the
  request by itself.  Where it cannot read the owner, it ends nothing, neither that fetch nor a
  later one of a parent that ran then, since the try that it did not see is not counted.  The same
  holds for a parent that is older than the relay, as after a restart of the relay.
- **The extra names.**  The setting's file gives git two more remotes, `<repository URL>` and
  `<repository URL>.git`, each a promisor remote: git takes a remote's name for its URL where none is
  set, so all three names are the one repository, and the token goes nowhere else.  git reads them
  only while three conditions hold, by nested `includeIf`: the clone is in the job's workspace
  (`gitdir`), its remote has exactly the repository's URL (`hasconfig:remote.*.url`), and its HEAD
  names the branch that `git init` makes (`onbranch`).  The first `git checkout` leaves that branch,
  so every later command sees `origin` alone, but for the four cases below.  Where a checkout dies on
  that branch, the relay empties the file of the names, and a later checkout of the job has one try.
  It first waits for each git that the dead checkout left in the clone: the runner cancels a job by a
  signal to the action's process alone, whose git goes on, and a git that has read the names writes
  each that it no longer finds into `.git/config`.  git reads `hasconfig` from 2.36 on, so the job
  `jar` of repo-pair-preview.yml, whose container has git 2.34.1, has one try too, and the relay then
  leaves it alone.  The form `fd` carries no names.  A first checkout whose lazy fetch GitHub never
  answers fails after 3 attempts under each name, in about 4.5 minutes.

  The names can stay in a clone in four rare cases: the guard itself ends for good while `git
  checkout` fetches its files; the job is cancelled before its checkout's first connection, when the
  clone holds no files yet; a step after a cancel starts a git in the clone while the cancelled
  checkout's git still runs, and that git fetches once the names are gone; or the guard loses sight of
  a checkout that is cancelled or fails, because it could not read that checkout's processes or its
  clone, or its relay had to start again.  Each name is the job's own repository, so later commands
  still get what they ask for, but a script that batches its reads only in a clone with one promisor
  remote then reads its files one by one.

**What a person sees.**  The relay writes a line to its own log at the end of each connection that
GitHub answered.  When it ends a connection, and once a connection is open for 2 minutes and again at
that one's end, it writes the line to the job's log too, through the error output of the process that
the runner started for the step: a `::warning::` for a connection that it ended or that is slow then,
and a plain line for any other, such as a whole-tree fetch.  A line that names a connection as ended
stands beside git's own `error: RPC failed` and `fatal: early EOF`, which are red also in a checkout
that passes: the fetch is tried again if its answer was not complete.  A warning for a connection that
is still open means that nothing tries that fetch again: the job waits for it, or reaches its limit,
and a new run of the job is what helps.  The line gives GitHub's address, the bytes each way, the
rate, the wait before the pack, the slowest 30 s, the longest silence and its side, and whether
GitHub's machine still acknowledges.

Two more warnings are of the guard itself.  When its relay ended and a new one runs, the line says so,
and that a git command that was connected through it can fail.  When the guard ends, the line says why,
and that git reaches github.com directly from then on, where a connection that GitHub leaves
unanswered waits 300 s.  A guard that a SIGKILL ends writes no line.

## The comment sweep

Before a fuzz target's approval, every whole comment line of its new Rocq
files that is neither released text nor generated text is deleted, and a check
proves that nothing else changed (OSSV-134, comment-pass rulings, item 19 and
its conditions 20-25):

    cd tools && python3 -m oft.tests.comment_sweep plan  --repo GIT --unit P/H --head REV [--keep FILE] [--citations OUT]
    cd tools && python3 -m oft.tests.comment_sweep apply --repo GIT --unit P/H --head REV --worktree DIR
    cd tools && python3 -m oft.tests.comment_sweep check --repo GIT --unit P/H --head REV --swept REV

`plan` lists each line it deletes or keeps, with the reason (the header's ten
lines, `(* Modified by` notices, `timeout-ok` lines, the fuzz target's released
lines, the owner's KEEP file of generated lines, cited lines, and lines that
keep a comment closed); `apply` writes the swept files into a checkout of the
head, adds the notice `(* Modified by Theorem Labs, 2026-11: comments
removed *)` under the last licence line of each swept file that came from a
donor (a file whose last licence line is line 10 is refused and left as it
is), and re-resolves the `File.v:N` citations of the lines it keeps; `check`
compares the swept commit with the head by code of its own and exits 1 naming
each change the rule does not allow.  Only `.v` files are swept, and the
fuzz target's approval states that scope and the count of its other new files;
it also carries the rows `plan --citations` writes, each citation the sweep
re-resolved or left, marked `checked` or `deleted` by the owner.  The
module's docstring states each definition and its evidence.  The sweep changes
the swept files' object ids, so the fuzz target re-keys and takes a new check
of record; the indexes that store `path:line` are rebuilt after the merge.  It
lives under `tests/`, as `stale_base.py` does, so that it is in no key.

## Tests

    cd tools && python3 -B -m unittest discover -s oft/tests -t .

`pr.yml` runs them in a pool of processes instead, one per test class (or part
of a heavy one, or group of a module's classes), with
[`tests/parallel.py`](tests/parallel.py).  It prints every class's output
whole, unittest's verbose output (each test on a line of its own, with its
outcome), in one order whatever order the processes end in, and exits 1 naming
every test that failed:

    cd tools && python3 -B -m oft.tests.parallel [--jobs N] [--leg K/N|hosted [--holds CLASS...]] [--weights FILE]
        [--cap S] [FOLDER ...]

With `--start DIR`, it runs the tests under DIR, as `python3 -B -m unittest
discover -s DIR` does.  The top-level directory is DIR, or the directory that
`--top` gives.  A relative DIR is read from the current directory.  The tests
run in the current directory, and their PYTHONPATH starts with the top-level
directory and `tools/`.  The classes with the most tests start first, so that a
long class does not start last and make the run longer:

    PYTHONPATH=tools python3 -B -m oft.tests.parallel --start DIR [--top DIR] [--jobs N]

Each `FOLDER` is a folder of tests, and the folders named run in one pool:
`oft/tests`, and `enroll/tests` and `publish/tests`, the tests of the
enrolment scripts and of the publishing tools, which only the internal
repository has, each under `tools/`; and `buck2/internal/ci/tests`,
`buck2/internal/proxy/tests`, `buck2/rules/rocq/tests` and `buck2/gen/tests`,
the tests of the Buck2 CI, of its token route to the build service, of the
Buck2 Rocq rules and of the generator of the Buck2 build files, named from
the repository root (a release's cut removes `buck2/internal/`).  With no
`FOLDER` the pool is `oft/tests`, each of `buck2/internal/ci/tests`,
`buck2/internal/proxy/tests` and `buck2/rules/rocq/tests` that the tree has,
and `buck2/gen/tests` where the tree has it and `buck2/internal/ci/tests` too:
its `test_projects` reads the marked blocks of this repository's build files,
which a release's cut takes out.  With
`--weights FILE` the pool starts the classes by
their seconds pooled in that file (each row's third column; its second, the
seconds alone, or `-` where not measured, no run reads), the heaviest first,
runs a class that weighs more than its cap in parts of a process each, and
runs the other classes of a module in groups of the cap or less, a process
each (but none whose row says `whole`).  The cap is 100 s, or S with
`--cap S`, but `--leg hosted`'s, which is HOSTED_CAP, 231.1 s, whatever `--cap` says
(tests/parallel.py says why).  `--leg K/N` runs leg K (from 0) of N legs: each
leg discovers the same classes and deals them to the legs by those seconds, so
that the legs together run each test once; with `--holds CLASS...` it runs no
test and prints `true` where leg K runs one of those classes, else `false`.  `pr.yml`
runs the pool in two jobs, and the test of this repository in a third:

- `tests`, on 16 CPUs, in three legs (`--leg K/N`, N the matrix's size, by the weights of
  `tools/oft/tests/class-times.tsv`): no `FOLDER`, so `oft/tests`, `buck2/internal/ci/tests`,
  `buck2/internal/proxy/tests` and `buck2/rules/rocq/tests` where the tree has them, and
  `buck2/gen/tests` where the tree has it and `buck2/internal/ci/tests` too, with
  `OFT_SKIP_REPOSITORY_LINT=1`, so the pool lists the test of this repository
  (`test_this_repository_is_clean`, above) as skipped;
- `enroll_publish_tests`, in 28 legs on 16 CPUs (`--leg K/N`, N 28, the matrix's values but `hosted`, by
  the weights of `tools/publish/tests/class-times.tsv`, at `--cap 60`) and a hosted leg on
  ubuntu-24.04-4core (`--leg hosted`, at HOSTED_CAP, 231.1 s): `enroll/tests` and `publish/tests`;
- `whole_tree_lint`, on the 16-core runner with the whole tree, in four parts: the test of
  this repository alone, by its id (`python oft/tests/outcome_record.py
  oft.tests.test_lint.Clean.test_this_repository_is_clean`), with no pool, each part
  (`OFT_REPOSITORY_LINT_PART`: `cross`, `0/3`, `1/3`, `2/3`) in a leg of its own.
  Each runs without -B, with its bytecode under PYTHONPYCACHEPREFIX ("Python's
  bytecode").

The three start side by side in every run that starts `pr.yml`'s slow test jobs
whole (a merge queue group, a push to main that no merge queue run checked,
and a pull request of theorem-labs/oss-verify-proofs), each over its whole
suite (`enroll_publish_tests` where the tree has either of its folders).  On a
pull request of this repository `whole_tree_lint` alone starts, by its path
rule, and the merge queue group runs all three.  Each job's comment in `pr.yml` says when the job starts, and the job's
sub-heading of "pr.yml's jobs, and why they run as they do", above, gives the
times measured on its runner.

Each test file is also a Buck2 test target, in its folder's build file (here
`tools/oft/tests/BUCK`), which `buck2/python/gen.py` writes: an action that runs
the file, or a part of it, with pytest on the build service, over the file's
input list alone, in the environment of its group of `buck2/python/uv.lock`.
The list holds the test file, the modules that it imports, the programs that one
of them runs with `[sys.executable, "-I", ..., PATH]`, PATH built from its own
`__file__`, with the modules that those import, and the files that the test
file's declarations name.  A test file's declarations are module-level literals
that gen.py reads with `ast`: `TEST_DATA` names each file that its tests read
beyond its imports, `SKIP_REASONS` each reason that they skip for, word for
word, and the others what else they read, such as whole folders, the files that
a pattern matches and the archives of fixed commits.  A skip for a reason that
the file does not declare fails the action, and a read of a file that the list
leaves out finds no such file in the action.  A test file that the release cut
keeps names in its literals no path that the cut removes and no project's path:
its row of `buck2/python/declarations.bzl`, inside a marked block, names those.
After a new test file, or a change of a test file's imports or declarations,
`python3 -I buck2/python/gen.py --package tools/oft/tests` writes the folder's
build file again; `gen.py --scan FILE` proposes a new file's declarations, and
`gen.py --check` names each build file that differs from what gen.py would
write.  In this repository `ci.yml` builds every such target beside the jobs of
`pr.yml` above, and `dev/stream/docs/ci-jobs.md`, "The tool tests", says how an
agent builds one and what each declaration means.
