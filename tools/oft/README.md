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

| command | what it does |
|---|---|
| `./oft generate [--check] [--skip-shared \| --shared-only]` | renders every generated file from the facts; `--check` compares instead of writing, and is what CI runs. The *shared generated files* (`tools/oft/paths.py` `SHARED`: `README.md`, `index/*`, `analyses/harness-checks/checks.tsv`, `analyses/known-issues.md`, each `projects/<p>/README.md`) are rendered from the whole tree, so every proof pull request would change them. `--skip-shared` renders or compares every other generated file, and is what a pull request, a merge queue group and a push run; `--shared-only` renders the shared files alone, in a checkout that holds none of them, as the internal repository's `main` holds none. In a tree that has `tools/publish/` (the internal tree), it also renders `tools/publish/private-harnesses.txt` (`generate.PRIVATE_HARNESSES`) from the `private_harnesses` field of each project: one `<project>/<harness>` line for each name, sorted, each ended by a newline, and no byte when no project holds a fuzz target. It is no shared file, so `--skip-shared` renders and compares it too, and `--check` refuses a tree whose file is missing or gives another list. A release cut renders every file but that one, because the cut removes `tools/publish/` whole |
| `./oft lint [--release] [--changed-only BASE] [--pending-base DIR] [--list-pending] [--jobs N] [--max-rss-gib G] [--cross-project \| --project P... --inputs DIR] [--report FILE]` | the repository's rules (below); every run compares each build record with its `project.yaml`'s pins and judges the port patches of each project that ships (part of the rule `records`); `--release` adds what only a release must satisfy (no placeholder digest, the rest of the rule `records`, and the rules `model` and `pins`, the last two read from GitHub); with no mode flag the run is whole, and it runs in two modes, each with or without `--release`: `--project P` (repeat it for each project) runs the per-project mode, the rules whose findings read one project's files, for those projects alone, with what the rest of the tree and the flags give them read from `DIR/P.json` in `--inputs DIR`, which `./oft lint-inputs` writes, and takes no flag but `--release`, `--jobs`, `--max-rss-gib`, `--list-pending`, `--list-donors` and `--report`; `--cross-project` runs the cross-project mode, every other rule, among them the two rules of a `licence-pending` entry that read the date, for every project's entries, and the per-project rules of a project folder that is no subject (a symbolic link, or a folder that git's exclude files leave out of `walk`), with every other flag as the whole run takes it; the findings of the per-project mode for every project, with those of the cross-project mode, are the findings of the whole run, each one time, and `lint.mode_files` gives the files each mode reads; `--report FILE` also writes the findings, pending lines, donor lines and expired entries of each part of the run (each project's, and the cross-project one) to FILE as JSON (a FILE it cannot write is refused before the run, with exit 2, as `./oft lint-inputs` refuses an `--out` it cannot write); a licence finding of a fuzz target that [`lint-exceptions.yaml`](lint-exceptions.yaml) lists as `licence-pending` (but the finding of a file held to the pin of `LICENSES/anthropic-proofs-NOTICE`, which fails) is counted, on one line per fuzz target marked `pending` (each finding with `--list-pending`) and on the last line, and does not fail, and so is an expired entry that the change does not touch, printed with the mark `expired` and as a GitHub `::warning::` line; `--pending-base` names a git checkout of the pull request's base commit, which may be sparse (`pr.yml` passes its own), whose HEAD's `lint-exceptions.yaml` lint reads through git: a pull request that changes proof files has no `licence-pending` entry that the base commit lacks; when the text rules read 256 files or more they run on every CPU the process may run on (its affinity set, so `taskset` narrows it), but on no more processes than the available memory holds at 1 GiB each: `MemAvailable`, and no more than the narrowest cgroup (version 2) above the process allows, which is its `memory.max` less its `memory.current` plus the page cache the kernel can hand back — `memory.current` counts that cache, which the kernel reclaims rather than failing an allocation, so `memory.stat`'s `inactive_file`, no more than the `file` total beside it and less the `shmem` in it that no swap can reclaim, counts as available. `memory.current` and `memory.stat` are separate files and so separate moments, and each figure is taken at its least favourable reading: a cgroup is read five times, `memory.stat`, `memory.max`, `memory.current`, `memory.stat`, `memory.current`, with the total taken at the larger of its two readings and the cache at the smaller of its two, so that a cgroup which moves once while they are made cannot have cache credited against a total read without it. The cache credited is never more than the total, nor more than what is left of the total once the larger `anon` of the two readings is set aside; a total that cannot be read a second time credits nothing. Nothing rebuilds `memory.current` out of `memory.stat`'s own fields — such a sum leaves out whatever that kernel does not print there (`kernel` before Linux 5.19, `sock`, and whatever is added next), and each omission reads as memory that is free when it is held. This is a bound and not a guarantee: measured over every interleaving of a family of readings, a cgroup that moves once or twice while the five are made never reads above what it holds, and one that moves three times or more can, by no more than the cache that moved. A reading a box does not have (cgroup version 1, no `memory.stat`, no `inactive_file`, `file`, `shmem` or `anon` in it) subtracts nothing, which is the low side, and is named rather than passed in silence. A run that chose the number itself prints one line on stderr: the processes, the CPUs, the memory available, `MemAvailable`, and the readings of the one cgroup that bound the answer — not of every level it looked at — so that a run on one process says whether the machine is small or the reading of it was. `--jobs` sets the number of processes, 1 or more, and the findings do not depend on it; each process stops the run when it holds more resident memory than `--max-rss-gib` (default 4), and the run then exits 3 with no verdict; `--root` may be a sparse worktree: lint lists the files with `git ls-files` and reads only those on disk (the rules `held` and `provenance-path` also read the left-out files that they need, from git's objects: the paragraph on a sparse checkout under "The rules" below), so it judges the files present as a full checkout does, but a lint without `--changed-only` reports an exception whose file is not checked out as unused; `--changed-only` runs the per-file text rules (`private-data`, `links`, `proofs`, `licence`), and the reads of a proof file's first lines by the rules `sources` and `provenance-path`, only over the files that differ from commit `BASE` (`provenance-path` reads the provenance lines of every proof file when the change deletes or renames one, or edits, in one that `BASE` holds, a line that a verdict on another file can read: one of its first 11 lines, a line of its leading comments that names a source, or a derive_y line), and reports an unused exception only for a path that differs from it, or, saying so on stderr, runs them over every file when a fact (a file [`paths.py`](paths.py) classes as facts, but `CHANGELOG.md`, which no other file's verdict reads), a finding's `finding.yaml`, a build record (`provenance/PROVENANCE.yaml` in a fuzz target's proofs folder), a project's `NOTICE` (`projects/<project>/NOTICE`, which decides the `licence` rule on its project's proof files), a `.gitattributes`, [`lint-exceptions.yaml`](lint-exceptions.yaml), [`third-party-proofs.yaml`](third-party-proofs.yaml), a licence text lint pins (`PINNED_VERBATIM` in [`lint.py`](lint.py): `LICENSES/anthropic-proofs-LICENSE`, `-LICENSE-MIT` and `-NOTICE`, and `LICENSES/coq-community-huffman-LICENSE`) or the running tools (this directory, when it is inside the tree) differ from it, since these decide what a file may hold; the rules over the whole tree still run, but the byte checks of `paths` read only the files the per-file rules read and each path under the `classifier/` folder of a directory whose `proof.yaml` they read, a deleted one too (that file says whether the path is the program it pins), and every path keeps its name checks (below). It needs `--root` at the top of a git checkout and a `BASE` that names a commit, and fails otherwise. Its verdict on an unchanged file is the one that file had at `BASE`: `pr.yml` passes it for each change into main (a pull request, a merge queue group, a push), each judged on its own change, and lints every file for a pull request into any other branch and for a push with no base to compare with. A run over the whole tree (no `--changed-only`) also prints on stderr how many proof files carry no licence line at all — no SPDX tag, no copyright line of Anthropic's and no licence named in words in their first ten lines, and not a file that opens with the comment of its kind — in total and one line per fuzz target. That is a count and no rule: requirement 7 of [docs/adding-a-proof.md](../../docs/adding-a-proof.md) says a file with no licence lines was written here under MIT, so none of them is a finding (none outside a project that is `release: private` with a `NOTICE`, where no proof file is under MIT), but a file whose Anthropic header was dropped is the same bytes as one written here, and within lint only a count makes the second visible. The strip check of the lint job of `pr.yml` sees the drop in the change itself: it fails the change in a fuzz target whose `proofs/provenance/evidence/licence/made-from.tsv` is in the tree at the base or at the head, and prints a notice in other fuzz targets. The count fails nothing |
| `./oft lint-inputs --out DIR [--project P...] [--changed FILE] [--pr-kind KIND] [--changed-only BASE] [--pending-base DIR] [--jobs N]` | writes `DIR/<P>.json`, the input file of `./oft lint --project P`, for each project of the tree (each `--project`, else every one): each value that P's per-project rules read and that is no file of P, from the whole tree (the values of `release.yaml` they read, the facts layout, whether the tree has `tools/publish/`, where `cluster-word` runs, the fact URLs that a link of P's files needs, the donor builds that P's `Read from:` comments name, and P's entries of `lint-exceptions.yaml`), and from the flags, which it takes as `./oft lint` takes them. So one project's change moves no other project's input file. It reads no clock: the rules of a `licence-pending` entry that read the date are the cross-project mode's, so the date moves no input file. Run it on the tree that the per-project runs judge: an input file written from another tree gives wrong findings and no error |
| `./oft ledger --base REV [--tip REV]` | the findings ledger over the history `REV..TIP` (below) |
| `./oft fetch <project>...` | downloads a project's binaries from its release asset and checks the archive's SHA-256 and every file's; `--findings` fetches the unpatched binaries its findings run on instead, into `projects/<project>/unpatched-bin/` (never tracked). A release that is not public (a draft, or a release of another repository) has no download URL: with `OFT_RELEASES_REPO=<owner>/<repo>` and a token in `GH_TOKEN` or `GITHUB_TOKEN`, the assets come from that repository's release of the same tag through the GitHub API, a draft included, with the same checks |
| `./oft verify-sha <project>...` | checks fetched binaries against their `harness.yaml` |
| `./oft check <project>/<harness>...` | builds the images and statements and has the kernel type each statement `harness.yaml` lists that `Statements.v` carries and print what they assume, checks every proof through a wrapper and every assumption the wrapper prints against `toolchain/allowed-axioms.txt`, and re-runs every counterexample; after the statements build, the statements part reads, for each `live: code` check and each build without UBSan, the build's line fact with its published binary ([`binary_code.py`](binary_code.py), the tool check: the fact's sequences tie to `.text` and to the frame records of `.eh_frame`, and a conditional branch whose row names a line of the check's range reaches `unimp` or `ebreak`), prints a verdict line for each and fails the part when it refuses one (`python3 -m oft.binary_code --root R P/H` prints the same verdicts); `--parts findings` re-runs every finding on the unpatched binaries and compares each run with its record, and `--record` prints the runs of a finding that has none yet, only when its input shows each statement false and its control shows none false; `--rocqchk` adds an independent re-check with `rocqchk`, which can take hours for one proof and is not part of the verdict. `--proof-jobs N` builds a harness's proof library and its proof directories once, with dune, then audits each statement's proof in a process of its own (`python3 -m oft.check UNIT --parts proofs --statements S --lib DIR --proofs-built`), N at once; a statement passes only when its process exits 0 and prints the statement's own line, and with `--rocqchk` the proofs stay in one process. Without `--parts` it checks each of statements, proofs and counterexamples that the unit has. It refuses a unit it examined nothing in: one whose `Statements.v` is missing, lacks one of those statements, states one as an axiom (`Axiom`, `Parameter`, `Admitted`) or makes them assume an axiom outside the allowlist, or has none to define (each withheld or withdrawn), and one with no proof when `--parts` names proofs (`ci/check-units.sh` checks the units a job's `proof_units` leaves out with `--parts statements`). A run that requests statements or proofs but compiles nothing is VOID, not a failed proof (below). Every check first loads the facts of the whole tree and checks its rules; two options split that from the rest, so that a unit can be checked in a view that holds only its own files. `--facts-to DIR` loads the facts and checks the rules of the whole tree, writes the facts each unit's check reads (and nothing of another unit or of the whole tree but the release's namespace and opam stem, and its model and checker, which say whether the unit is at another model, all of which a view holds no `release.yaml` to give) to `DIR/<project>/<harness>.yaml` with the SHA-256 of each unit file they came from and the list of the unit's proof, counterexample and finding directories, and builds and runs nothing. `--facts-from DIR` checks each unit as a plain check would, with its facts from `DIR` and without loading the tree or checking its rules, so `--root` may be a view of the unit; it stops the run as VOID when a unit's facts file is missing, malformed, of another format version or of another unit, or its namespace does not give `harness.yaml`'s `rocq`, or, for a part it checks, its facts came from a file that is missing under `--root` or differs, or its directories differ. It compares nothing else; the rules read more, in the unit (`source/`, `Distribution.v`, `proofs/<p>/<h>/provenance/`) and in the rest of the tree (`theories/Shapes.v`), so it cannot show that the facts and the view come from one tree. So the facts must be written from the checkout the views are made from, `DIR` must not be writable by a unit's check (mount it read-only), or one unit's check could change the facts it or another unit is checked with, and a unit's check gets only its own file, since another unit's file holds that unit's facts. The file's format is part of the checker, so a change to it re-keys every unit. CI runs it as `python3 -m oft.check`, which loads the checker and none of the other commands' modules. Before the `statements` and `proofs` parts it sets the stack's soft limit to the smaller of the hard limit and 2 GiB, refuses no hard limit, measures the stack it got with `stackprobe.c` (compiled with `cc`), and prints one line, `stack: <N> MiB usable (soft <S>, hard <H>; started with soft <s0>, hard <h0>; runtime <gvisor\|linux>)`; a step that runs out of stack fails as `stack exhausted at <N> MiB`, a class apart from `does not compile` ([docs/checking.md](../../docs/checking.md#stack-size)) |
| `./oft plan [--base REV] [--pr-kind KIND] [--store gs://<bucket>/verdicts/oft-check] [--units FILE] [--hosted] [--corpus-checks FILE] [--explain PROJECT/HARNESS \| --contracts PROJECT/HARNESS]` | the parts CI checks, as JSON for its job matrix. Each part of each harness (`build`: its statements and proofs, for a harness with published builds and a statement `Statements.v` carries; `counterexamples`; `findings`) has a content key: the SHA-256 of the git object ids, and the checkout attributes, of what that part's check reads, except that its own regular `Statements.v` is read by its Rocq code (`oft.rocq.code`), with its bytes kept for a `:{{` quotation, a comment or string literal open at the end, a NUL byte, a carriage return, bytes that are not valid UTF-8, a file over `facts.MAX_BYTES`, or `imeout` outside comments; comments and layout otherwise move no key though they remain in the check's view, because no keyed check's verdict depends on them (OSSV-537, R10). The key also holds the checker image or the runner image and the checker itself, every file of `tools/` but the files that `keys.NOT_THE_CHECKER` names ([keys.py](keys.py)). A part is checked when its key has no pass record in the store that `--store` names (below the table), and, with `--base`, when its key differs from its key at the base: so a change is checked on what it changes, and a change to a file no check opens checks nothing. A build part that `--corpus-checks` defers (below the table) is not checked either. For `--pr-kind maintainer` or `contributor` the statements are the base's, as `pr.yml`'s check job takes them; `--tools REV` names the tools the check jobs run (default: the base, else `HEAD`). Each part's row says why it is or is not checked; `--explain` prints one harness's rows with every input of each key. `--contracts` prints, as JSON, the work key of each contract file of one harness (a `<fn>_c.v` under `Prog/` of its proof library) at `--change`: which contracts need an agent after a change, never a basis for verdict reuse (a proof imports its harness's whole image module, which the key does not hold), so it refuses `--store`. The key is the SHA-256 of the id of the contract file; the code (`rocq.code`: comments and layout left out) of each file it requires (its `Require` commands, transitively), of the proof library (`lib/<path>`) or of the statement library (`harness/<file>`: `Statements.v`, `Images.v`, `Characterise.v`, `Distribution.v`); the proof environment as the build key holds it (`theories/`, `toolchain/allowed-axioms.txt`, the project's `dune-project` stanzas, the statement folder but its `harness.yaml`, `images/`, `symbols/`, `lines/`, `Symbols.v`, `source/` and those Rocq files); for each function, data object or section it or those files name from `Symbols.v`, its masked bytes (`masked` in the symbol fact) and, for a function, its targets (`targets`: what the immediates its mask zeroed point at, so that a call or a read of another symbol changes the key), or bytes, and its size when it has no bytes or a `Size.` reference names it, never its address; the checker and the checker image. A contract that uses a module of `Symbols.v` as a whole (`Import Symbols.Plain`, `Module S := Symbols.Plain`, `Import Symbols`, `Module S := Symbols`), or names from it what cannot be resolved (a build with no symbol fact, a name its fact gives no identifier), has the state `unknown` and no key. Each row has its `state`, `key` and `unknown` (why the key is unknown, and where); its `references`, each with its `build`, its path in the build's module as `written` (`s_x`, `Size.s_x`, `Sec.s_x`), and `status` `resolved` with the `name` and `kind` of the symbol it names, or `unresolved` (an identifier is never read as a symbol's name); `base` (`no base`, `not at the base`, `unknown at the base` with `base_unknown`, or `keyed at the base`); `changed`, when both keys are known, each component whose id differs from the base's with its `type` (`contract`, `library`, `environment`, `symbol`) and, for a symbol, its `build`, `name` and `kind` and `size` at each commit (`before`, `after`); and `why`, text written from them ([contracts.py](contracts.py) `contract_keys`). No CI job reads these keys: every check compiles every proof. Each job lists its `check_units` (whose build it checks) and, of those, its `proof_units` (with a proof of one of their statements). The checked units are dealt into jobs by [`pack.py`](pack.py), from the minutes the weekly sweep measured for each ([`templates/sweep-times.tsv`](templates/sweep-times.tsv), a data file and no template, read by `pack.sweep()`): first, alone in a job of its own, each harness with proofs that [`proof-times.tsv`](proof-times.tsv) gives fewer CPUs than its most, or that takes longer than `pack.CAP`, or whose check no run ever saw finish (such a harness counts as longer than any timed one, never as a middling one); then the other harnesses with proofs longest first, each to the job with the least measured time so far; then the rest, each to the job with the fewest. With `--hosted` the plan first leaves out each harness the sweep measured above `pack.HOSTED_CAP`, which no hosted job can be planned to check at all, and carries one sentence about each in its `skipped` for the run's summary, naming the last passing build-cluster check of record that still stands for it (`pack.cluster_checks()`, which in this repository reads the `pass` rows of `dev/stream/data/corpus-checks.tsv`, and in the public tree `templates/cluster-checks.tsv`, which the release cut writes from those rows) or saying that none was found. Each job's `cpus`, which `ci/check-units.sh` gives its checker container, is the fewest the table gives any of the harnesses whose proofs it checks, and 0, every CPU of the runner, when each of them passed at the table's full width. The plan's `cluster` is `{harness: reason}` for each planned harness with a proof that `pack.cluster_units` says no hosted job can check in the time it may run: one the sweep measured above `pack.HOSTED_CAP`, whether its check finished or the 6-hour limit cut it, and one with no finished sweep reading whose longest passing check on the build cluster in [`templates/cluster-times.tsv`](templates/cluster-times.tsv), of those run on 16 CPUs or more, projected to the runner's 16 (`pack.at_16`), took longer than the cap. A harness that neither table reads is not named, and gets a job of its own. `pr.yml`'s elsewhere step answers for a run's markers as a whole (the path rule, the change's `keys.checker`, `plan.vm_evidence_keys`): when it refuses them, it fails a merge queue group whose plan holds a harness of `cluster`, and in the run of a pull request that a merge queue checks after it leaves each such harness to the group; in the internal repository `release-check.yml` takes each out of the hosted plan (`./oft plan-drop`) and reads the marker on the commit for it (`plan.vm_evidence_units`). A plan with no `cluster` was written by tools older than that rule |
| `./oft plan-drop --plan FILE --units FILE` | writes to standard output the plan in `--plan` (as `./oft plan` wrote it) without the units `--units` lists, one per line: they leave the plan's `units` and `check_units` and each job's `units`, `check_units`, `proof_units`, `counterexamples` and `findings`; each job's `projects` and `cpus` are computed again from what the job keeps, as `./oft plan` computes them, a job left with no unit goes, and the jobs left are numbered again from 0. The plan's `parts` and every other field stay as they were. It is for a run that leaves some units' verdicts to elsewhere: the internal repository's release check, which reads the marker of their check of record on the build cluster (`plan.vm_evidence_units`), and the run of a pull request that a merge queue checks after it, which leaves its units of the plan's `cluster`, which no marker covers, to that group. The rest are not dealt again, so no job grows, and a job that keeps one unit is not merged with another |
| `./oft lps-impact --commit SHA --checker-image REF --out DIR` | checks every unit in a checker image built from an LPS commit and says what each unit's first error is, for an LPS move: it runs `oft check` of each unit in that image as the unit check of [`ci/check-units.sh`](ci/check-units.sh) runs it (`--parts statements,proofs` for a unit with a proof, `--parts statements` for one with none, no network, dune's cache off), but over the whole tree and not over that unit's view, so a unit is checked here with more of the tree readable than CI gives it and the run loads the tree's facts once per unit. Each arm is read proof by proof, never unit by unit: `oft check` runs every step and names each step it failed (`FAIL <proof path>: ...`) and each proof that passed, so a statement whose own proof passed in a run its unit failed reads `pass`. `--control-image REF` checks a failing unit again in the release checker, and a statement reads `pre-existing` only when its own proof fails in that image too, so a unit with one proof that was broken before the model moved does not hide the proofs the move broke; a control check that could not run, or that ended before this statement's proof, reads `control-infra`, which attributes the failure to nothing. `--units proved` checks only the units with a proof; `--shard K/N` takes the K-th of N disjoint parts, for a run over several machines; `--first FILE` checks the units that file lists before the others, each named unit once; `--jobs N` checks N units at once, and from 2 each worker checks in a copy of the tree of its own, since one `_build` and one dune workspace lock serve one build at a time and `oft check` renders each proof library's `lib/dune` into the tree it checks. It writes `DIR/units.tsv` (a first line naming the model commit, the image, the proofs tree and the scope, then `unit parts result stage exit first_error proofs_pass proofs_fail wall_s control control_stage control_exit`), `DIR/impact.tsv` (one row per statement: `id kind reading status revision_change proof recheck class stage first_error`), a log per unit and per control run under `DIR/logs/`, and under `DIR/logs/<unit>.d/` every log `oft check` wrote inside the container: the container's `TMPDIR` is `DIR/work/<unit>` of this host, mounted, because a `--rm` container takes with it the Rocq log that each error names, and without it every failure is one line naming a file that is gone. `DIR/work/<unit>` is removed once its logs are copied out.  The container is the thing being measured, so it does not choose what the host reads back: only a regular file is copied, never a link, and the log an error names is read only when a line that starts with `FAIL ` names it and it resolves to a regular file inside that unit's own `logs/<unit>.d/`; a path with a `..` segment is refused, and each path refused is one line on standard error, once for each path in one arm. Outside `DIR` the run writes only `--work` (default `/var/tmp/lps-impact`): the per-worker trees and a dune cache per image; at `--jobs 1` the check also builds `_build` in the checkout itself and renders `lib/dune` there, and the run clears that `_build` before it starts. A unit whose check could not run (the image, docker, the out-of-memory killer, a worker tree that could not be made, a host or docker-client error while the unit was checked, a non-zero exit with no `FAIL` line, or a run the checker refused before its first step: it could not raise the stack limit, read the unit's facts, or find the part `--parts` names) reads `infra`, never `fail`, in `result` and in `recheck` alike, and its class is `infra`, never a failure class; it has no failure to attribute, so the control image is not spent on it; `stage` and `exit` say what stopped it, so that a row which could not run is never read as a finding of the model. A check that ran past `--timeout` has its container removed, so that it cannot go on building in the tree the next unit is checked in, and reads `timeout`. A statement with no proof of its own in a unit that failed in another statement's proof reads `not-attributed`, never `fail`. It opens no file of the checker, so it changes no unit's key |
| `./oft release-tree` | turns a checkout into the files of a release, in place: keeps the proof of each statement that nothing holds back (its fuzz target not held by `private_harnesses`, its project not held whole, the statement not held, and the proof no refutation), with its fuzz target's whole `lib/` and build record, and removes every other proof (a fuzz target's whole proofs folder when it keeps none of its proofs, but for part of the folder's `provenance/`: when the folder holds the fuzz target's build record, `PROVENANCE.yaml`, and nothing else but its generated `dune` (no statement folder, shipped or not), that file with `PROVENANCE.md`, `port/`, `LICENSES/` and `recipe/`, each when present (`release_tree.RECORD_KEEP`; `evidence/` and any other entry of `provenance/` go, but for the TLS scans that lint's deviation rule reads, `evidence/deviation/<build>.tls.tsv` of each build, which stay when the fuzz target's `harness.yaml` names a `deviation`), while a record beside a statement folder goes with the whole folder; with no record, its `provenance/recipe/` when it holds a `targets/<target>/` folder that holds a file: the recipe target whose pin and harness patches the release gates rebuild the fuzz target's published binaries from (`recipe_provenance` in `tools/publish/plan.py` and `ossv-gate`); the cut keeps that part and removes the rest of the proofs folder, its generated `dune` among it, which the final render writes again in the per-project layout; the cut's facts (`facts.cut`) leave such a kept record out, so the cut gives it the edits for a held fuzz target below as it gives every build record it keeps, and the cut's own `oft lint` reads it from the files; a fuzz target held whole, or held by `private_harnesses`, keeps none of it), whatever `approvals.yaml` lists (a fact file, which the rules check while it exists and the cut removes); removes, under each `provenance/` that it keeps whole or in part, the process records that `release_tree.PROVENANCE_INTERNAL` names (an assignment of the work, readings, rulings, moves: no part of the build record), with its `!` exceptions kept; leaves out what the hold (`facts.hold`) holds back: by one removal path, turns each project held whole (`release: private` in its `project.yaml`, or a finding `patched` or `reported`, or `open` in a project that is not enrolled) that OSS-Fuzz has into a held project (its `project.yaml` rewritten to `schema`, `project`, `homepage`, `language`, `oss_fuzz`, `status: held`, `reason: held`, and the rest of `projects/<p>/`, its counterexamples and patches, `notes/<p>.md` and proofs removed), and removes whole one OSS-Fuzz does not have (a held page for a project never released would tell the reader that a finding exists), printing `held back by a finding that is not public: <project>` for each project a finding holds whole; for an enrolled project (`enrolled: true`) whose holding findings are all `open`, removes only the statements they name and every agreement or halts statement their recorded input shows false, with each held agreement's bound, decidability and classifier statements and each twin of a held statement (a held counting twin also holds its first and that first's other twins), their proofs and counterexamples (a hold that would leave a harness with no statement, or a harness that publishes a build with only withheld statements, or in a project with a proof library, `proofs/<p>/<h>/lib/`, which ships unchecked, or in one with a published binary that `findings/<p>/unpatched.yaml` does not pin as the one its findings run on, holds the whole project instead); writes `release.yaml`'s `counts` and `oss_fuzz.projects` as the cut leaves them, and drops each `image_libraries` entry no build of the cut links; removes every finding entirely (`findings/`, each `projects/<p>/<h>/findings/` and each `projects/<p>/unpatched.yaml`) and what only this repository has (the entries of `LINT_ONLY_INTERNAL` of [`lint.py`](lint.py), then `INTERNAL` of [`paths.py`](paths.py), and then the two skill directories of `release_tree.SKILLS`, which paths.py does not name, written out as [`release_tree.INTERNAL`](release_tree.py), whose comment says why each is there; a directory it removes whole and never reads for what is held back; a test the release keeps finds each file it needs there, or checks that the file exists and skips without it, which `test_release_tree.ReleasedTests` checks by reading each test's code: a test names a path of `release_tree.INTERNAL` (a directory's path read without its trailing `/`, so that a join that names the directory matches) by an `os.path.join` whose first argument is a name the test assigns or imports at its top level, or an expression of `__file__`, and whose other arguments are literal strings that, split at `/`, begin with the path's last one or more parts, and names one under `.github/workflows/` also by a string of its file name alone; it checks that the path exists by a call of `os.path.exists`, `isdir`, `isfile` or `lexists` on such a join, or on a name such a join is assigned to, whether or not a skip follows); rewrites `tools/oft/lint-exceptions.yaml` without each entry whose path, in either layout's form, is at or under a path the cut removes, and without every `licence-pending` entry, so a release carries none (the lines above its `exceptions` key stay as written), and with its key `removed_by_cut`: the sorted fuzz targets whose whole proofs folder the cut removes, but the held entries and each name that the cut's disclosure needles hold (`release_tree.removed_by_cut`; the key is absent when none is left), which the `provenance-path` rule of the cut's own lint reads; writes the packer's data files ([`pack.py`](pack.py)) for the fuzz targets it carries, `templates/cluster-checks.tsv` from the last `pass` row of each in `dev/stream/data/corpus-checks.tsv`, and `templates/sweep-times.tsv`, the build cluster's readings `templates/cluster-times.tsv` and the sizing table `proof-times.tsv` without the rows of the others, so that `pack.py` and every other file a gate hashes ship as they are; writes `AGENTS.md` and `.github/workflows/pr.yml` without each block from a line that holds `BEGIN-INTERNAL` through the next line that holds `END-INTERNAL` (`release_tree.cut_marked_blocks`, by `release_tree.strip_internal_blocks`, the reading `tools/publish/verify` checks in both files), since a block holds text for this repository only, and a file with no block stays as it is; writes `.gitignore` without the block of the shared generated files (the marker line `release_tree.GITIGNORE_MARKER` and one line for each pattern of `paths.SHARED` under it, which keep those files out of this repository's commits), so a release commits what its last render writes, and a `.gitignore` with no such block stays as it is; renders again and prints the cut's statement counts for its CHANGELOG section; it names each refuting proof it leaves out (`held back as a refutation: <project>/<harness>/<statement>`), and each fuzz target whose `lib/` it keeps while removing some of its statement directories; and it changes nothing, since every check runs before the first change, when the facts have an error (an `approvals.yaml` entry of a held or private project, a held statement or a refutation among them, while that file exists), the checkout holds a symbolic link outside an ignored path, a path the cut removes is a symbolic link (an ignored one, `projects/<p>/bin/` or a `_build/` of a held project, among them), git tracks a file at an ignored path, a fuzz target's proofs folder holds a file beside its statement directories (its generated `dune` aside), a file under `proofs/` is in no fuzz target's proofs folder (`proofs/lib/`, which no path pattern admits, among them), a kept statement directory holds anything but `Proof.v`, `proof.yaml`, `dune` and a `<statement>.witness.json` (the witness record, carried with the proof it is of, never removed from a kept statement: `release_tree._statement_file`, by the same `*.witness.json` suffix `paths.py` owns), `AGENTS.md` or `.github/workflows/pr.yml` holds a marker line with no partner (a start inside a block, an end outside one, a start never ended, or both texts on one line) or a marked block in text that is not UTF-8, a marked block of `pr.yml` starts or ends on a line that is no comment line (spaces, then `#`; text after the word may say why), `pr.yml` without its marked blocks does not load as YAML (`yaml.safe_load`) or has lost the plan step the release gate reads (exactly one step `id: plan` with a `run` script in its plan job, as `public_ci_plan_step` of `ossv-gate` reads it; the cut checks no other job, since a job of `pr.yml` may move into a called workflow), a file under `.github/` other than `pr.yml`, whether the cut keeps it or removes it, holds a marker line, whose block the cut would not take out (a comment line whose comment begins with `BEGIN-INTERNAL` or `END-INTERNAL`, text after the word included; a later mention of the word in a comment, or one after code on its line, is none: `release_tree.github_marker_lines`), the facts as the release will have them have an error, `.gitignore` holds the marker line of the block of the shared generated files but not that block (a second marker line, fewer lines under it than `paths.SHARED` has, or a line under it that is not the next of them), or holds the marker and is not UTF-8, a holding finding's evidence cannot be read within its cap, the checkout has `tools/oft/pack.py` and no corpus check table, or no readings or sizing table, or one the packer cannot read row by row, the generated files are not current, or a file the release keeps or writes (the held page, a rewritten `harness.yaml`, the rewritten `lint-exceptions.yaml` and `.gitignore`, the packer's data files, `release.yaml` and every generated file, as the cut's facts render them) discloses what is held back, whole or in part, or names the internal repository, and each refusal names the file, the kind of what it holds and the finding or project it belongs to. A fuzz target that a project's `private_harnesses` holds (the `harnesses` of `facts.hold`) goes whole, and the rest of its project publishes. The cut removes every folder of it that [`layout.py`](layout.py) gives, in both layouts (`projects/<p>/<h>/`, and `proofs/<p>/<h>/`, `counterexamples/<p>/<h>/` and `findings/<p>/<h>/`), with each proof of it. In each `projects/<p>/project.yaml` that the release keeps, it removes the entry of each such fuzz target, with the comment lines directly above it, and the field `private_harnesses`, with its comment lines and inline comments. In each build record that the release keeps, it removes the files of such a fuzz target from the copy of the port (`provenance/port/`), and the lines and rows there that name one by the rule of `disclosure.held_match`. In a YAML file of that copy, a key or a list item that names one goes whole, with its value (`manifest.yaml`'s `targets` key and `fuzz_targets` item among them). Where such a project builds from the port's internal copy, the cut writes the port repository `none`, and keeps the port commit's id, in `build.oss_verify` and in the `port` of each build record that the release keeps. A project that publishes also loses each flag of `withheld` in its `project.yaml` for which no item the release keeps is withheld for that reason (`release_tree.cut_withheld`, which reads the reasons as lint's `withheld` rule does: a withheld build, classifier or original, and each statement of status `withheld`), with the comment lines directly above the flag: a held fuzz target, or a held statement, may hold the project's only such item. The whole key goes when no flag is left, and a flag of a flow mapping on one line goes with the comma beside it. `tools/publish/verify` computes the same flags with `cut_withheld` to check this edit. These are line edits: every other byte of each file stays. The cut prints `held back by private_harnesses: <project>/<harness>` for each such fuzz target. It also changes nothing when `tools/publish/private-harnesses.txt` is missing or does not give the fuzz targets of the `private_harnesses` fields (in a tree that has `tools/publish/` only), or when a line edit for a held fuzz target or a withheld flag cannot give a file as the cut's facts have it. The search of the files the release keeps or writes ([`disclosure.py`](disclosure.py)) always looks for the full name of the internal repository, so it reads each such file in every cut, whether anything is held or not. It runs on lint's forked file scanner, so a worker that dies fails the cut. What it catches is a closed list, frozen on 2026-10-26: findings never ship, a held project is removed or cut to its held page, and every release pull request is reviewed, so the search is a safety net for the common accident. It catches a copy of a holding finding's evidence (1) whole, or any part of 32 or more letters and digits, or a whole short unit (a hunk's lines, its added text or its removed text, or a printable run of 8 or more characters of an input's payload); (2) with changes of white space, line endings, case or Unicode normal form; (3) in UTF-8, UTF-16 or UTF-32; (4) through HTML character references, percent escapes and the backslash escapes of C, Python, JSON and YAML, octal and YAML's `\0`, `\a`, `\e` and `\_` among them; (5) with the line prefixes of Markdown quoting and code comments; (6) as hex in the layouts of `xxd -p` and `xxd` (with item 5's marks on each line, too), and as a C array of bytes (`xxd -i`, Python's `hex()`, or decimal items); and (7) by an input's exact bytes or its SHA-256; and it catches the names below. Each item applies on its own: a combination of items is out of scope, and so is everything else: word and colour diffs, quoted-printable, a URL query's `+` for a blank, the layouts of `od` and `hexdump`, per-line decorations such as `cat -n`, `cat -A`, `git blame` and `git grep`, base64 (YAML's `!!binary` among them), and anything retyped or paraphrased. It reads each file's text by its byte order mark, or as UTF-8 and as UTF-16 and UTF-32 from every offset, with HTML character references, percent escapes and backslash escapes (JSON's `\uXXXX`, and `\f`, `\v`, `\b`, `\a`, `\e`, `\0` and YAML's `\_`, `\N`, `\L` and `\P` as the characters they stand for, among them; a backslash before an octal digit as C and Python read it, and, when an input holds a NUL before an octal digit, also as YAML reads `\0` then; a backslash before a line break keeps the break, and the bytes below join the lines) decoded until nothing changes (at most eight rounds, by a decoder that never raises: a numeric reference of more than seven digits after its leading zeros stays as it is), NFKC-normalised and case-folded, and compares it in three forms. In the long form, only its letters and digits, so comment prefixes (`//`, `#`, `*`, `>`, `|`), quotes, doubled quotes, punctuation, white space, zero-width characters and soft hyphens all read the same, it compares evidence in windows: every run of 32 characters of a holding finding's summary (whole and each sentence), of each patch's subject and commit message, of each hunk's removed lines joined and of its added lines joined, of each hunk's new side (its context and added lines in file order) where the run holds a character the change adds or spans the place of one it removes, of the printable text of each input's payload, and of the hex of each input and each digest, is a key of one hash table, except a run of fewer than 8 different characters, which is chance text, and a run made only of the outcome vocabulary (`disclosure.OUTCOME_WORDS`: build names, outcomes, connectives and digits), which every counterexample note writes; a 16-character index of the windows is probed every 17 positions of a file's long text and each hit is checked against the windows around it, so every 32-character copy is found, and the upstream context lines a harness quotes never count by themselves. In the punctuation form, each line without the marks a copy puts at its ends (diff's `+`, `-`, `<` and `>`, a reply quote's `>`, a table's `|`, a comment's `#`, `//`, `*`, `;` or `(* *)`, a string's quotes; a backslash before a line break keeps the break here, so each line keeps its marks) and then without white space, with a run of one quote read as one, short evidence counts whole, from 8 characters and whatever its characters: each hunk's lines in diff order (context included), its removed text and its added text, and each printable run of each input's payload, so a fix of a few characters and a reproducer that is mostly punctuation count; it counts in the plain form too, the text without white space alone, so a copy rewrapped, or folded by YAML's writer, counts where a new line begins with a character a mark would take (`(*t`). In the bytes a file spells, one byte per character (its own; the text of each decoding round, and of each decoder alone, so that none reads the bytes another wrote, a backslash before a line break there joining the lines and the blanks after it, as YAML's writer folds a string; `\0` before an octal digit read as YAML reads it, a NUL and the digit, when an input holds that byte pair; percent escapes read one byte each; each of these with adjacent string literals joined and with each `0xNN` or `0xN` item of a C array read as its byte, and as it is; and the bytes of its `xxd` and `xxd -p` lines and of its decimal arrays in brackets or braces), each input's bytes and every run of 32 of them with at least 8 different bytes count, so a copy as Python's `repr`, a C string of `\x` or octal escapes, YAML's escapes and this repository's YAML writer, percent escapes, `xxd`, `xxd -p` or `xxd -i` writes it counts. An input that is the driver's header alone counts not at all, and neither does the SHA-256 of empty output. It looks for names at a name boundary, so that a prefix of another name never matches and a name followed by a source or header suffix (`openssl/x509.h`) is read as a file's name, in the file's path and its text with each path resolved (`.`, `..`, repeated slashes), each line break and each blank beside a `/` deleted, and every dash read as `_`: each fuzz target of a project held whole that no unit row of `tools/publish/public-before-hold.tsv` names, or that `private_harnesses` holds (a unit row relaxes no held fuzz target), as `<project>/<harness>` and as its Rocq module with or without its namespace (`<namespace>.`, release.yaml's), and of each other one a unit row names, each statement its facts hold that no statement row names, as a held statement is caught below (the record's rows are the fuzz targets, and their statements, that a public release carried before the hold began, since what went public before a hold stays public: the hold's pull request adds them, pr.yml's `public_rows` job checks them, and an unreadable record, or one with a line that is no row or a statement row that does not fit its unit row, relaxes nothing; a statement that was public before the hold and that a held bug later shows false keeps its row, since the bug changes its status and not its name; the file is this repository's alone, and the cut removes it with the rest of `tools/publish/`); the slug, each patch file name (every `*.patch` of its directory, whether or not a field names it) and each recorded output digest of a finding that holds its project back, and the SHA-256 of each non-empty input; each held statement as `<project>/<harness>/<statement>`, as its folders of the per-project layout, `<project>/<harness>/proofs/<statement>` and `<project>/<harness>/counterexamples/<statement>` (under `projects/`, where its id is no part of the path), by its Rocq names with or without the root, as `<harness>/<statement>` (not after a `/`, where it ends another fuzz target's name), and, in a file of its own fuzz target (under its directories or the project's notes, or one that names its Rocq module), as `<statement>` or `<statement>_holds`. It also looks, in the same way, for the full name of the internal repository, in every cut, and for the Rocq module of each fuzz target that `private_harnesses` holds, with or without its namespace. Such a fuzz target also counts by the rule of `disclosure.held_match`, in the file's path and in each text reading of its bytes, with no escape decoded and no case folded. That rule has three forms: `projects/<p>/<h>/` wherever it stands, and `<p>/<h>` and the bare name `<h>` where no letter, digit or `_` stands on either side |
| `./oft approvals FILE --approved-by LOGIN --date DATE` | writes `approvals.yaml`: one entry for each line of FILE whose fuzz target has a proof in the checkout: a line with a submission's record names the proofs that record covers (it must name them, and each must be a statement of the fuzz target), a bare line names every other proof of its fuzz target; a fuzz target may have one bare line and record lines with different records and disjoint statements; a refutation, or a fuzz target of a private project, is never listed; a fuzz target of a project a finding holds back is omitted and printed as `held by a finding that is not public: <project>/<harness>`, and a statement an open finding of an enrolled project holds back as `held by an open finding: <project>/<harness>/<statement>` (a line whose every proof is held gets only those lines); an existing entry for the same fuzz target, origin and record whose content is unchanged keeps its approver and date |
| `./oft revisions PREVIOUS [--write-pins] [--repin-changed] [--write-revisions] [--earlier OLDER...]` | fingerprints this tree and `PREVIOUS`, a checkout of the previous release, with the same tools, and gives each statement's meaning (same, changed, re-rendered: these tools render other code for it than `PREVIOUS`'s did, or model-changed: the model's name, version or commit, the Rocq package or version, or the repository, tag or commit of Theorem's fork of Rocq that its checker image is built from (`images.checker_build.rocq` of the own `images` block in force, its harness's or its project's, when that block holds a record, else `release.yaml`'s), differs), the revision it must have and what happens to its proof; fails when a revision is wrong; `--write-pins` sets the pin of each proof that carries forward to its statement's fingerprint here; `--repin-changed` does the same, and also sets the pin of each re-checked or new proof that holds its statement's fingerprint in `PREVIOUS` when that fingerprint changed: only for a change whose re-check is the next corpus run (a change to the code of `theories/Shapes.v`), never to silence a proof that failed; a re-checked or new proof whose pin is neither fingerprint keeps it; against a commit that is not a release (a proof branch's base before that change) only the pins count, and the revision errors and the exit status, which compare with that commit, are to be ignored there; `--write-revisions` sets each wrong revision in `harness.yaml` to the one the statement must have (a `revision:` line after `status:`, none for revision 1), every file computed before any is written, names the render to run next (`./oft generate`, with `--skip-shared` when the tree's own tools offer it), and then does not fail on it. It fails, and writes nothing, when `PREVIOUS` or an `OLDER` holds a file that `oft release-tree` removes from every release (`approvals.yaml`, `review.md`, ...), since against any commit but a release the revision it writes is wrong, or when a new statement's revision is above 1 (name with `--earlier` the release that has it, or, if no release has it, remove its `revision:` line); `--earlier` names the releases before `PREVIOUS`, strictly newest first (by date, and on one date by release, a candidate `-rc.N` by N and before its release; another order compares nothing), so that a statement `PREVIOUS` left out (held back by a finding, or private) is compared with the newest of them that has it instead of counting as new ([docs/versioning.md](../../docs/versioning.md)) |
| `./oft port-layout [--dry-run]` | moves the old layout of a checkout to the per-project one (below), in place: every file under `proofs/<project>/<harness>/`, `counterexamples/<project>/<harness>/`, `findings/<project>/<harness>/` and `patches/<project>/`, and each `findings/<project>/unpatched.yaml`, whatever its name; it moves everything or nothing: it refuses, and moves nothing, when any path has no place in the per-project layout (`proofs/lib/`, `proofs/lib-lean/`, a file directly under `proofs/<project>/`), is a symbolic link, or would land on a path that holds other content; a second run moves nothing; `./oft generate` then writes the new folders' `dune` files. `--commit REV` does the same to REV's tree without a checkout and prints the id of the tree it writes into the repository |
| `./oft port-branch BRANCH [--layout-commit LC] [--namespace-commit NC] --worktree DIR [--onto REF]` | ports an old-layout branch or pull request head onto the per-project layout in DIR (a worktree of BRANCH): merges `LC^1` (the last old-layout commit) when BRANCH lacks it, rendering generated files again where they conflict, ports the merged tree with `port-layout --commit`, commits it with LC (the pure move, whose tree is `port-layout --commit LC^1`) as second parent, checks that the change against LC is the change against `LC^1` with every path moved, merges REF (default `origin/main`) and runs DIR's own `./oft generate` (the tools the branch now has, which its CI runs), with `--skip-shared` when an option line of those tools' `generate --help` lists it; with `--skip-shared` it then gives each shared generated file (those tools' `paths.is_shared`) REF's version and removes the ones REF lacks, so the port carries none, as lint's `paths` rule requires of a pull request; it prints the `git push` and `gh pr comment` commands and runs neither. The push it prints is `git -c pack.useSparse=false push`, because git's default sparse object walk sends every moved file again with a commit on top of the move (a 2.41 GB push against 462 KB, over GitHub's 2 GB limit). With `--namespace-commit NC` (the commit `./oft rename-namespace` made: its tree is its first parent's renamed), after the layout when both are given, it merges `NC^1` when BRANCH lacks it, takes NC's tree with each file BRANCH changed against `NC^1` taken from BRANCH and renamed as `rename-namespace` renames it (no whole-tree rename runs), commits that with NC as second parent, and checks it file by file: every file BRANCH did not change is NC's, every file it changed is the rename of BRANCH's, and NC changed no file BRANCH changed by more than the rename (else that change would be lost); a BRANCH that already holds NC has the files it changed since renamed. Exit 0 ported, 2 a conflict the owner resolves, 3 a refused path (or a file the rename refuses), 4 the check found a difference, 5 no merge base with `LC^1` (or `NC^1`) |
| `./oft symbols --unstripped U --stripped S --lines L --harness P/H --build B` | writes build B's symbol fact, `projects/P/H/symbols/B.tsv` ([`symbols.py`](symbols.py)): every function (kind `func`), of size 0 too, and every data object with a size (kind `object`) of the symbol table of U, the build's unstripped twin (aliases each under its own name), and every allocated section of S (kind `section`, named with its leading `.`), with its address and its size. A function with a size also gets the SHA-256 of its bytes in S, exact and with its address immediates masked (a jal's or a branch's displacement whose target leaves the function, auipc, a lui whose every use as a base forms an address inside an allocated section of S, and the 12-bit low halves and gp-relative offsets that complete them, where a register holds a high half on every path inside the function: an auipc's also through the frame slot the compiler spills it to; a jump through a register goes only to the targets of a jump table proven from the code and the bytes S cannot write, and leaves the function as a tail call when its target is a loaded pointer or a number the code makes that is no address inside it, S (outside its unwind tables and the entries of the jump tables proven from a function's code, which are offsets) holds the address of none of its instructions but its entry, the function forms an address of itself only to call itself or jump to its entry, and no value an auipc or a lui makes in it, at any distance, goes into arithmetic other than a 12-bit immediate or into memory; when every such tail call is through a loaded pointer, that last rule is narrower: no such value is stored, and none that arithmetic moved (but a stack address plus a number, or a comparison's 0 or 1) is moved to an FP register, passed to a call or a tail call (a jal that leaves the function too), or given back; any other one may go anywhere in the function; a call to a global or weak function `symbols.NORETURN` names, or to a sanitizer runtime's function `symbols.NORETURN_RUNTIME` names (`__sanitizer::CheckFailed`, which a static link makes local), does not return, and after any other call no register the callee may overwrite holds a high half; and no register holds one in a function with landing pads, an FDE of S's `.eh_frame` with an LSDA), the SHA-256 of what those masked immediates point at (`targets`: each as the row of the same fact whose address and size hold it, the smallest function or data object, else the section, and the offset in that row, so that a move leaves it as it is; `-` for a function whose mask zeroed no immediate, and `?` for one whose immediate lands in no symbol and no section), and its source lines from L, the output of `llvm-dwarfdump --debug-line U` run in the toolchain image of `release.yaml`; a function of size 0 (musl's `_start`) gets `-` for all four. A data object or a section gets the SHA-256 of its bytes in S, or `-` for one with no file contents (`.bss`), and `-` for masked bytes, targets and lines. One case is still trusted as a tail call: a GNU C label address biased far from the function (`lla a0,.L2+8192`) and passed as a call argument to a callee that does the label arithmetic and stores the result, which the function then loads and jumps to; no path then leads from that jump to the label, so a field offset at the label can be masked as a low half and a changed function can read as `moved`. That is acceptable because a function's class only directs agents to the proofs to revisit, and Rocq checks every proof whatever the class; closing it (a value an auipc or a lui makes, passed as a call argument, takes the tail calls) made 610 of the 1,814 functions with a jump through a register in libreac's 36 v1.9.0 builds conservative under the rule of Ruling 53, which made 264; 122 are conservative now (`changes/masker/scan-tables-tools-fixes.txt`). Refuses an S whose SHA-256 is not the one `harness.yaml` pins for B, and a pair whose `.text`, a data object's bytes, or an allocated section (its bytes too, but a note's: each link writes its own build-id) differ. No check reads the fact: `elf.py` and `symbols.py` are not the checker (`keys.NOT_THE_CHECKER`) |
| `./oft lines --unstripped U --stripped S --lines L --harness P/H --build B` | writes the line fact of build B, `plain` or `asan`, `projects/P/H/lines/B.tsv` ([`symbols.py`](symbols.py), in the format [`binary_code.py`](binary_code.py) reads): each sequence of L, the output of `llvm-dwarfdump --debug-line U` (U the build's unstripped twin), that has a row of a file whose DWARF md5 is that of a copy under `source/`, every row of it with its address and, for such a file, its `source/` path and line (a row of another file as `-`), its end, and in an `asan` fact the address of `__asan_handle_no_return` of U's `.symtab`. S must be the binary `harness.yaml` pins and have U's `.text`; a sequence whose rows are all outside `.text`, whose code the linker removed, is left out and counted; a fact whose structure the tool check would refuse (`binary_code.structure`: each sequence in `.text`, its rows not going back, and one frame record of `.eh_frame`) is not written. The tool check of each check's branch runs in `oft check`, not here. A release pull request writes it for each harness with a `live: code` check ([docs/facts.md](../../docs/facts.md#a-check)) |
| `./oft classify BASE.tsv HEAD.tsv [--json]` | compares two builds' symbol facts ([`classify.py`](classify.py)) and prints one row per function, with its class, its names and its address and size in each build, then a count per class (`--json`: the rows, with each build's row of the fact, and the counts). Data objects, sections and functions of size 0, which have no bytes to compare, are not classified. A function is the names that share an address and a size (a name and its aliases). Functions are matched through their names: first each name with one function in each build matches those two; then a name with more than one function in either build (static functions of different files) matches each of them with the one an alias of that function already matched it with, so aliases stay together, then by bytes: the same address and exact bytes first, then the same masked bytes. A function is `identical` (the same bytes at the same address, with the same targets), `moved` (the same masked bytes and the same targets: only an address immediate, its own address, or the address of something it names, differs), `changed` (other masked bytes, other targets, or targets that landed where its build's fact has no symbol and no section, `?`, which is equal to nothing), `added` (a name only HEAD has, or a duplicate with no match) or `removed` (a name only BASE has, or a duplicate with no match). The masked bytes alone are too little: `mask` zeroes a call's displacement and the halves of a data address, so a function that calls or reads another symbol masks equal, and the targets of the fact say which symbol and which offset. Exits 1 naming a fact that does not load. No check runs it: `classify.py` is not the checker (`keys.NOT_THE_CHECKER`) |
| `./oft prove PROJECT/HARNESS --base REF [--head REF] [--json] [--post-check OWNER/REPO@SHA]... [--post-check-optional OWNER/REPO@SHA]...`, or `./theorem prove ...` | a change's functions, contracts and source lines in one report ([`prove.py`](prove.py)), between commit `REF` of `--base` and `--head` (default `HEAD`): the class of each function of each build with a symbol fact at either commit (`oft classify`; a build with a fact at one commit only has every function added or removed) and a count per class over every build; each changed, added or removed function with its source lines from the head's symbol fact (a removed function's from the base's); and each contract file of the fuzz target at the head with its state, the first that holds: `changed contract` (its own file is new or changed), `needs work` (a function it names from `Symbols.v` is changed, added or removed; a reference the head's fact cannot resolve is resolved through the base's identifiers, never read as a symbol's name), `unknown` (its work key, `oft plan --contracts`, cannot be computed at the head or at the base), `needs work` (its work key differs from the base's in another component: a file it requires, the proof environment, a function's or a data symbol's kind or size), `data changed` (its work key differs only in the bytes of data objects or sections it names, each of the same kind and size at both commits: Rocq decides, and no agent is predicted) or `unchanged` (its work key is the base's), with why; then each contract file of the base that the head lacks, `removed`. The state is a prediction of which proofs need an agent, never a verdict: Rocq checks every proof. Prints Markdown; `--json` prints, under `schema: oss-verify/prove/1` (a reader refuses any other), every function with its class, names, source lines and place in each build, and every contract with its state, why, `base`, `changed` and `references` as `oft plan --contracts` gives them, and `functions`, the class and source lines of each function it names, for the change ledger. `--post-check` also posts the report as the pull request check `theorem/prove: PROJECT/HARNESS` (each fuzz target's check run has a name of its own, so a pull request that changes two shows both), a GitHub check run on commit `SHA` (the full commit id of the pull request's head) of `OWNER/REPO` ([`check_run.py`](check_run.py)): `action_required` when a contract needs work, is a changed contract, is removed or is unknown; `neutral` when every other contract is `data changed` (the summary says Rocq decides); else `success`. Its title is `<n> contracts need work, <m> functions changed` (n: needs work, changed contract and removed; m: the changed, added and removed functions of every build), then `, <k> data changed` and `, <u> unknown` when there are any; its summary is the Markdown, cut to GitHub's limit of 65,535 characters when it is longer: the counts stay whole, then come the rows of the contracts that are changed contracts, removed, need work or are unknown, then the changed, added and removed functions, then the other contracts, and a last line says how many rows are left out (the full report is the command's output, and every row is in `--json`). `--post-check` may be given more than once, and each is posted; `--post-check-optional` is posted after every `--post-check`, the same way, except that GitHub's refusal with 403 or 404 (the App is not installed on `OWNER/REPO`, or may not write its checks) is a warning, `WARN ...; no check run there`; a refusal stops no other post. The token is `GH_TOKEN`, a GitHub App installation token or a workflow's `GITHUB_TOKEN` with `checks: write` on `OWNER/REPO`, and the API is `GITHUB_API_URL` (default `https://api.github.com`); a line on stderr, after the report, names each check run and its page, or GitHub's answer and the permission it asks for. A token that holds whitespace, a control character or a non-ASCII character is refused unsent and is not shown. In the stderr line, `[token]` stands for each whole copy of the token in GitHub's message, its body (when it has no message, cut to 200 characters after the token is replaced), a header or an error; a part of the token, or the token written in another form (escaped or encoded), is not found. Exits 0 with a report and every check run asked for (an optional one GitHub refused with 403 or 404 apart), whatever its states, and 1 naming a unit that is not `PROJECT/HARNESS` or has no symbol fact and no contract file, a commit git does not have, a symbol fact that does not parse, `--post-check` or `--post-check-optional` with no `GH_TOKEN` or a malformed one (both before the report), or, after every other post, a check run GitHub did not make (its refusal, no answer, or an answer cut short). No check runs it: `prove.py`, `check_run.py` and `ci/prove-pr` are not the checker (`keys.NOT_THE_CHECKER`). On a pull request, [`prove.yml`](../../.github/workflows/prove.yml) runs it in one leg for each unit main's plan names that has a symbol fact (below) |
| `./oft change-ledger tag (CHANGE or --target PROJECT/HARNESS) --step STEP --session ID --host HOST --transcript PATH [--vm NAME]... [--from TIME] [--until TIME]`, `./oft change-ledger check CHANGE --step STEP (--time-log PATH | --cluster-run DIR)`, `./oft change-ledger no-work CHANGE --step STEP --why TEXT`, `./oft change-ledger sum (CHANGE or --target PROJECT/HARNESS) [--unit PROJECT/HARNESS --base REF [--head REF]] [--vm-samples FILE]... [--vm-deletions FILE]...` | what one change cost, from the records that hold it ([`change_ledger.py`](change_ledger.py)), in `changes/CHANGE/`, which only this repository has (`oft release-tree` removes `changes/`). `tag` records in `sessions.tsv` an agent session that worked on a step of the change, the machine it ran on, the VMs it drove and its window (`--from`, `--until`: ISO 8601 times with a time zone; `-` is no bound); the transcript must be the session's own, and a session counts in one step of one change. A session that worked on several steps or changes (a walk over upstream commits, one change each) is tagged once for each, each tag with a window, no two windows of one session overlapping: each transcript entry counts in the one tag whose window holds its timestamp (`--from` is in the window, `--until` is not; a turn counts whole in the window of its own timestamp) and in no change when none does, so no cost is summed twice and none is a typed share; with a window, a usage with no timestamp is not measured, and a window that holds no entry is refused. A resumed agent's transcript, `X-2.jsonl` beside `X.jsonl`, is a fragment of the same session (under a new session id or its first): it is tagged in the same step (or with a window apart from the others'), `sessions` counts the session once, an entry a fragment repeats counts once, by its id, and a fragment's wall time and machine span are those of its own entries. `check` records in `checks.tsv` a check run: its GNU `time -v` log, or the directory `ossv-job fetch cluster/RUN DIR` wrote for its build-cluster run (`result.json` and `job.log`), since the build cluster writes no `time -v` log; each option is refused for the other's kind. `no-work` records in `no-work.tsv` that a step needed no work and why (`--why`, such as `oft prove` finding no function changed between the upstream commits): its row reads 0 for the agent figures, `vcpu_hours` and `check_seconds`, `-` for its wall time, and `gaps.tsv` names nothing for it; the total reads so when every step needed no work. A step with a tagged session or a check log did work and is refused; a step with no record at all still reads `not measured`. `sum` checks each tag again (the transcript's own session, one step of one change per session or windows apart, no session or check log in a step that needed no work), then writes `ledger.tsv`, one row per step and then `total`, with the columns `step, sessions, wall_start, wall_end, agent_hours, waiting_hours, tool_hours, waiting_clock_hours, input_tokens, output_tokens, cache_read, cache_write, cost_usd, vcpu_hours, check_seconds, proof_lines_added, proof_lines_removed, identical, moved, changed, added, removed, contracts_changed, contracts_needing_work, edits_address, edits_layout, edits_content`; `session-totals.tsv`, each tag of a session with its window, the model it asked for and the models that answered; `gaps.tsv`, each figure not read in full and why, and each session file that ran inside the change's window, in a folder of one of its transcripts or below it, that no tag of the change claims (column `sessions`), with the change that does tag it, if any; a session file there whose span cannot be read or is uncertain (an empty file, one that cannot be opened, one with no entry with a readable timestamp, one with a line that cannot be read or dated other than omp's untimed `title` entries) may have run inside the window, so it is named the same way with the reason, never left out, and so is a folder there that cannot be listed; a file's span is its earliest and latest timestamp over every line, read whole however long, since entries are not in time order (a background call's result is written after later entries); `inputs.tsv`, the unit, the commits and the sample and deletion files it read, and when; `check-results.tsv`, each recorded check's seconds and what it found, read from its own output: `passed` only when it exited 0, its last `oft check:` line says no step failed and it proved or refuted a statement (its own line for a passing statement, in either layout, with a bound if it has one), else `failed` or `not read`, with the statements proved, those refuted when there are any (a refutation shows its statement false, so it is counted apart), the steps passed and failed and the exit status; with no check recorded, a sum removes the file an earlier sum wrote; with `prove.json` (`oft prove --json`, saved when the change was made and before any contract was edited), `contracts.tsv`, each contract's predicted state against whether its file was edited; and, when it is missing, `journal.md` from [`templates/journal.md.tmpl`](templates/journal.md.tmpl). The tokens and `cost_usd` are each assistant turn's `message.usage` (omp's price of the call) and those of omp's own calls for the session (`model_usage`); `agent_hours` is each assistant turn's time from the transcript entry just before it over the turns of 10 minutes or less, `waiting_hours` the same over the turns longer than that, where the agent waited, so the two together are all turn time, and `tool_hours` the time the session's tool calls took, from each turn that asked for calls to the last result of that turn's calls, one interval per turn, which is where a build or a build-cluster run shows up and is none of it inside a turn; no second is in two of the three, and none of them is the span; `waiting_clock_hours`, in `ledger.tsv` alone, is not a sum but the time with at least one of the row's sessions waiting on a tool, so a wait two of them share counts once, and a turn with no timestamp, after an entry with none or timed before it not measured; `vcpu_hours` is the samples (`--vm-samples`: `notes/compute-ledger.tsv`, `notes/idle-stop.tsv`) of each session's host and VMs inside the session's span, each interval between two samples under 45 minutes apart times the vCPUs its machine type names (`<series>-<class>-<vcpus>` or a custom type; any other form names none); two samples of different lives of a VM (`idle-stop.tsv`'s `created` and `last_start`; a sample with no life takes that of the latest start before it, unless a recorded deletion ended that life first) make no interval, and a life counts from its last start; a deletion the compute inventory records (`--vm-deletions`: `gone=`, which `bin/ossv-ledger` writes; one that a later sample of a running life contradicts is another VM's) ends the life it falls in, and less than 45 minutes after the life's last sample the time up to it counts; each part of a span in which a machine may have run with no measurement (a sampling gap of 45 minutes or more, the time after a life's last sample up to its deletion if one is recorded, the stretch between two deletions with no sample between them, the time after a deletion before the next sample of a life of no known start, a machine type with no vCPU count, a machine with no sample) is named in `gaps.tsv`, and so is a span in which no record shows a machine running; a `vcpu_hours` with no measured interval is `not measured`, never 0.00; `check_seconds` is each time log's elapsed time; with `--unit`, the proof lines are `git diff --numstat` over the unit's proofs folder, the function classes and `contracts_changed` are `oft prove`'s, and each rewritten line pair of `git diff -U0` there is `edits_address` (equal with its hex literals masked), `edits_layout` (equal with every number masked) or `edits_content`. A figure no record holds is `not measured`, one read in part `<sum> + not measured`, never zero (0 is written only for a step `no-work.tsv` records); `-` does not apply to its row (the git figures are on the total row). A transcript cut by a crash (a tail of zero bytes or half a line) counts what it holds, and `gaps.tsv` names it; a tagged transcript or check log that cannot be read, a malformed line in a transcript, a tag that breaks `tag`'s rules, or a `prove.json` of another unit or base exits 1 and writes nothing. No check runs it: `change_ledger.py` is not the checker (`keys.NOT_THE_CHECKER`). `tag` and `sum` take a fuzz target instead of a `CHANGE` (`--target PROJECT/HARNESS`), whose records are `changes/targets/PROJECT/HARNESS/`: the same files with the same columns, so that what a target cost, and from it new linked kB per agent-hour, is read from the sessions that settled it rather than inferred from commit trailers. The target must be one this repository has (`projects/PROJECT/HARNESS/harness.yaml`), else the command is refused and writes nothing, and `targets` is therefore no change's name; the row's two name segments in [`paths.py`](paths.py) are `*`, not placeholders, so a ledger stays readable after its fuzz target leaves the tree. The change ledgers and the target ledgers are separate axes over the same sessions, each with the one-tag rule inside it, so the session that settled a target as part of a change is tagged once in each and neither sum counts it twice; a target's `gaps.tsv` names an unclaimed session file in its own words (`this fuzz target's window`, `tagged to no fuzz target`), with the other targets that tag it. `check` and `no-work` take a `CHANGE`, so a target's ledger holds its sessions alone and its `check_seconds` is `not measured`, with that reason in `gaps.tsv`. A `tag --target` writes one local file and reads no repository, so it runs with no credential, but it is not a pure writer: it opens and parses `--transcript`, holds that file's own session entry to `--session`, and refuses a window that holds no entry of it, so the transcript must be on the disk of the machine that runs the command and a path string alone is not enough. It says what it did on one line and in its exit status: 0 and `tagged now`; 3 and `already tagged` when this target already counts this session in a window that shares a moment with this one, which writes nothing and is no error, so a settle step may run again, from another machine (another host, another VM list, the transcript at another path) or after the session grew — 3 and not 2, because argparse exits 2 on a usage error and prints nothing, which a caller reading the status alone must not confuse with a target already recorded; 1 and `FAIL oft change-ledger: refused: <reason>`, which writes nothing (a transcript it cannot read, or one whose own session entry is another, is such a refusal). A tag whose window shares no moment with the session's other tags of that target is a second stretch of its work, and is recorded. A `sum --target` with no tagged session is refused rather than written, since an empty ledger read as 0 hours would make a settled target look free (a `sum CHANGE` with none is written as before, `not measured` with its reason in `gaps.tsv`); with `--base` and no `--unit` it takes the target as the unit, and reads this checkout's git history for that unit's figures |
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
requested statements or proofs covered no compiling work and its guard refused no
proof directory. A proof directory the guard refuses (a `dune` file other than
`oft generate`'s, a symbolic link, a `.v` below its top) is a failed proof, so such
a run returns 1 with `COMPILED 0`. A facts refusal stops before the next unit.
`--facts-to` only writes facts, and counterexamples-only and findings-only runs
compile nothing by design; they are not VOID merely for that reason.

Every VOID refusal prints one line on stdout, with `VOID: ` at its start:

    VOID: <reason>; NOT A VERDICT (exit 7): any FAIL, ERROR or step count above describes the harness this run was given, not its proofs.

The stream's kit job script prints a line of the same shape and exits 7 for
a round it voids itself, so a lane greps `^VOID: ` and reads exit 7 whichever of
the two spoke.

The final two lines of a run that reaches its steps' end, when it asked for
statements or proofs, are:

    COMPILED C file(s) with dune -j J
    oft check: N step(s) passed, M failed; work files in W

The `oft check: ` line is unchanged byte for byte, and it is still LAST.
`dev/evals/paired-run/check/ship-cluster.sh` matches it WHOLE, and a
build-cluster pod runs the checked commit's own `tools/`, so a clause added
inside it would make `ship-cluster.sh` exit 1 on a passing check. The
check-of-record tool's build-service rule takes the last non-blank line of
`job.log` and requires it to be that line, so a line
printed after it would leave every passing check of record `unresolved`. The
counts therefore go on the line BEFORE it, which starts with neither
`oft check: ` nor `FAIL `. A counterexamples or findings run compiles nothing
by design: it prints no COMPILED line and is never voided for that.

`C` counts each target given to dune, including cache hits: the statement
side's (`.vo` files and directory aliases), the proof library's `.vo` files and
each proof directory's `.vo` files. It also counts each `rocq compile` that
`oft check` starts itself: the file that names each listed statement, and each
proof's wrapper. dune compiles every proof file; `oft check` compiles none of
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
`projects/<project>/<harness>/` ([`layout.py`](layout.py) spells every path):

| path | contents |
|---|---|
| `projects/<project>/<harness>/` | the facts and the rendered statements (`harness.yaml`, `Statements.v`, `Images.v`, `images/`, `source/`, each build's symbol fact, `symbols/<build>.tsv`, with `Symbols.v` rendered from them, and the line fact of each build without UBSan of a harness with a `live: code` check, `lines/<build>.tsv`) |
| `projects/<project>/<harness>/proofs/<statement>/` | one statement's proof: `Proof.v` (or `Refutation.v`), `proof.yaml`, `dune` |
| `projects/<project>/<harness>/proofs/lib/` | the fuzz target's proof library |
| `projects/<project>/<harness>/proofs/provenance/` | the build record of its binaries |
| `projects/<project>/<harness>/counterexamples/<statement>/` | one statement's counterexample |
| `projects/<project>/<harness>/findings/` | its findings (`<slug>/`) and their `series` |
| `projects/<project>/unpatched.yaml`, `projects/<project>/patches/` | a project's unpatched pins and its patches |

A generated `dune` file in each `proofs/` and `counterexamples/` folder shuts it out of the statement theory of the
folder above.  The tools also read the old layout, in which these lived under `proofs/<project>/<harness>/`,
`counterexamples/<project>/<harness>/`, `findings/<project>/<harness>/`, `findings/<project>/unpatched.yaml` and
`patches/<project>/`; a fuzz target with files in both layouts is an error, and so is an old-layout path in a tree
that holds per-project ones.  `./oft port-layout` and `./oft port-branch` move a tree or a branch from one to the
other.  Lint exceptions match a path in either layout.

## The facts, and what is rendered from them

The facts are `release.yaml`, `projects/<project>/project.yaml`, public patch
text in `projects/<project>/patches/` (`patches/<project>/` in the old layout;
each `patches` entry names its file there), `projects/<project>/<harness>/harness.yaml`
(with the harness's `source/` copy, `Distribution.v` and the symbol facts `oft
symbols` writes beside it), and the proof and counterexample directories. Their
YAML schemas are in [`schemas/`](schemas/), in a small closed vocabulary
that [`schema.py`](schema.py) reads: any key a schema does not list is an
error.  [`rules.py`](rules.py) adds the rules that relate one fact to
another; among them, a statement's name follows from its fields, and the
header of `Distribution.v` must agree with the definitions in its body.
`rules.symbol_facts`, which `oft generate` runs and `oft check` does not
(`symbols.py` is not the checker), refuses a symbol fact that does not load,
and two names of one that give one identifier of `Symbols.v`.

From the facts, `generate` renders `Statements.v`, `Characterise.v`,
`Images.v`, `Symbols.v`, `images/dune`, the per-harness `dune` file,
`dune-project`, every README, `index/`, and the header of each
`Distribution.v`; it fails a `Distribution.v` whose body is not in one of the
two forms [`claims.py`](claims.py) reads, with the values and weights
`harness.yaml` gives, each weight above 0; the second form, for a model whose
file system is a record, is only for a payload of plain bytes with no envp
component.  `Symbols.v` (`<namespace>.<p>.<h>.Symbols`), for a
fuzz target with a symbol fact, has a module for each build with one (`Plain`,
`Ubsan`, `Asan`, `AsanUbsan`) that defines `s_<name> : Z`, the address of each
function and data object, and, in its module `Size`, `s_<name> : Z`, its size,
with each character of the name outside `[A-Za-z0-9_]` written `_`, and the
same in its module `Sec` for each allocated section, less the leading `.` of
its name (`names.symbol_idents`); a name that two or more functions or
objects, or two or more sections, of the build share has no identifier there,
and the module says so.  A contract names a function or an object as
`Symbols.<Build>.s_<name>`, its size as `Symbols.<Build>.Size.s_<name>`, and
data no symbol names, such as a GOT slot, as a section and an offset,
`Symbols.<Build>.Sec.s_got + 0x10`, never by its address (lint's
`contract-literals` rule).  All of
the prose is in [`templates/`](templates/) and
[`phrasebook.yaml`](phrasebook.yaml); [`shapes.py`](shapes.py) is the one
place that maps a statement's fields to the definition of
`theories/Shapes.v` (or, for a classifier statement,
`theories/ClassifierShapes.v`) it uses, and refuses a combination it does
not list.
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
whose holding findings are all `open` ships without the statements they name, and without any their recorded input shows false (with each held agreement's bound, decidability and classifier statements, and each twin of a held statement). Holding a counting twin also holds its first statement and that first's other twins. The whole project is held instead if that would leave a harness with no statement, or a harness that publishes a build with only withheld statements, if the project has a proof library (`lib/` in a fuzz target's proofs folder, which ships unchecked), or if it publishes a binary that its `unpatched.yaml` does not pin as the one its findings run on, since that build may carry the fix;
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
| `paths` | every path matches exactly one entry of [`paths.py`](paths.py), which says who owns it, or, when it matches none, an entry of `LINT_ONLY_HAND` or `LINT_ONLY_INTERNAL` in [`lint.py`](lint.py); CI compares the proposed findings ledger with its trusted base, file by file, so a finding and its unpatched pins are never deleted, moved or renamed, a base finding's `input.bin` and `control.bin` and the unpatched pin of each build its statements name never change, nor do its recorded runs of those builds unless the proposed `release.yaml` pins another runner image, its `statements` only grow, and its state never returns to `open` from `patched`, `reported` or `public` (its state may otherwise change, from `pruned` or `not-a-defect` back to `open` too, as may its summary, `upstream` and patch text, and a pin for another build may be added), and `./oft ledger` holds every commit of the change's history to the same rule from each record's anchor, its first version whose `input.bin` and `control.bin` are regular files that begin with a complete driver header and whose `finding.yaml` names agreement or halts statements only and records a run of every build they name, of the shape `oft check --record` prints (a draft before it may change, be renamed or be deleted, two anchors of one record that differ are refused, and only a record anchored in the base's history may record its runs again under another runner image); every finding file is a bounded regular file before the loader reads it, so links and special files are refused before their target can be opened; exported facts change only in a release pull request; a contributor's pull request touches only `proofs/`, `counterexamples/`, `docs/` and generated files, and the paths only this repository has (`INTERNAL` of `paths.py`) are a maintainer's; in the internal repository (a tree that has `tools/publish/`), no pull request adds or changes a shared generated file, a release included (`SHARED`: each release renders them, and that repository's `main` holds none, so run `./oft generate --skip-shared`); in the public repository, only a release pull request adds or changes one, and only as `./oft generate` renders it from its own tree; a pull request of either repository may delete one; no `.vo`, `.hex`, `.pyc`, ELF file (but the small ones the tests of `oft symbols` read, in [`tests/fixtures/elf/`](tests/fixtures/elf/README.md)), LFS pointer, symbolic link or other file that is not regular (none is followed, opened or read for the text rules); no NUL byte anywhere in a file, but in a counterexample's or a finding's `input.bin` and `control.bin` (in either layout), in the tests' fixtures, and in a classifier program, which under a proof's `classifier/` is the one ELF file and the one binary file, the program its `proof.yaml` pins (`classifier.elf`, with its `classifier.sha256`); no `.gitattributes`, in any case of the name, but the one at the top of the tree named so, and no LFS filter or `working-tree-encoding` in that one (a checkout by another file's rules, or in another encoding, would hide a file's text from the text rules; a case-insensitive checkout on macOS or Windows reads `.GitAttributes` as `.gitattributes`); no name with a `"`, a `\` or a control character (git lists such a name quoted, and CI could not judge it); notes only for listed projects; a symbol fact is named for a build its `harness.yaml` publishes, and a line fact (`lines/<build>.tsv`) for one without UBSan, `plain` or `asan`; size caps (a file over its cap is not read for the text rules); with `--release` only, every project folder holds the project page `oft generate` renders; in a tree whose `release.yaml` renames the Rocq namespace, no file but the ones `./oft rename-namespace` leaves alone and the shared generated files holds the default one (run `./oft rename-namespace`, or `./oft port-branch` for a branch) | CI |
| `schema` | closed schemas; no repeated YAML key, no YAML alias and no YAML collection nested more than 64 deep; the rules between facts (counts, names, the images, withheld builds and statements, and a harness that publishes a build carries a statement `Statements.v` defines, unless it withdrew every one); a finding's recorded input shows each of its statements false (none, once it is pruned) and its control none, a harness's series is exactly the patches of its patched, reported and public findings; the `patches` entries and copied port records agree with the findings as [`docs/facts.md`](../../docs/facts.md) ("Public patches") says; `enrolled` is `true` and never `false`, and the maintainers' `project.yaml` in each build record of a port-built project's own `build.oss_verify` decides it: those copies agree, and the field is there when they name a `primary_contact` that is a person and not there when they do not. A project whose records keep no such copy, and a recipe-built one, say nothing about the maintainers, and their field stands (`check_enrolled`: the field weakens a hold, and the enrollment is the one writer); a not-a-defect finding's statements are recorded as false; only a project held back whole (a finding holds it back whole, or its `project.yaml` says `release: private`), or a project with a held fuzz target (`private_harnesses`), builds from the port's internal copy, and only a project a finding holds back attaches to `findings-<project>`; an asset on an enrollment commit's drafts is on the project's own, `enroll-<project>-<12 hex>` for the binaries and the same with `-src` for the rest, of one commit; `release.yaml`'s counts describe the tree the file is in, and `oft release-tree` writes the release's own into the cut; each `approvals.yaml` entry names an included fuzz target, at most once per source (origin and record), of a project no finding holds back and not private, statements it has, each in one entry of its fuzz target only, none of them refuted or held back by an open finding of an enrolled project, and, for a fuzz target whose build record says its proofs came from a package, only statements `proofs.written_here` names in a `this-repository` entry and none of them in a `submission` entry (and only such a record has `written_here`), and a record exactly when it is a submission; a symbol fact (`symbols/<build>.tsv`) reads whole and its `sha256=` is the one `harness.yaml` pins for its build, which must be one it publishes (`paths`); a line fact (`lines/<build>.tsv`) reads as [`binary_code.py`](binary_code.py) reads it, naming the line it refuses, and its `sha256=` is its build's pin; a check's or reject's `where` range starts at line 1 or later, and not after its last line; a trap check recorded `live: code` has, in its `where` file and range, the plain form that [`docs/facts.md`](../../docs/facts.md), "A check", lists, as a reader that fails closed reads it, and a trap check recorded `live: true` calls in its range, in a plain file, no macro defined as that section says, since such a macro prints no text (`check_trap_checks`); with `--release`, no placeholder digest is left. An `enrollment` entry of `approvals.yaml` names a pull request on the OSS Verify port, or a pull request on the internal repository for a project that may build from the port's internal copy only: a project held back whole (a finding holds it back whole, or its `project.yaml` says `release: private`), or a project with a held fuzz target (`rules._approvals`, by the set of `rules.internal_port_projects`). Each project's `private_harnesses` is a list of harness names (`check_private_harnesses`). Each name is listed one time, has the form `[a-z0-9][a-z0-9_-]*` that every reader of the held entries takes, and has 8 characters or more. No name is a harness of another project (a folder with a `harness.yaml`, or an entry of that project's `project.yaml`), because the scanners match a held fuzz target by its bare name. No name of another harness and no name of a project, of any project and the project's own included, holds a name by the bare form of that match rule (`disclosure.held_match`), which matches where no letter, digit or `_` is next to the name: lint refuses a held `held_target` beside a harness `held_target-v2`, and takes it beside `held_target_v2`. No name has the Rocq module of a kept harness of its own project when case is ignored (`names.ident` writes `-`, `.` and `+` as `_`): lint refuses a held `url_fuzzer` beside a kept `URL_FUZZER`, `url-fuzzer`, `url.fuzzer` or `url+fuzzer`, because the cut looks for the module of a held fuzz target in every kept file and ignores case. More widely, lint refuses every held name that the cut or either `ossv-binscan --held` finds in the name, the entry, the path or the rendered Rocq module of a kept fuzz target of any project, or in a project's name, in the case each of them reads: the cut's own needles (`disclosure.held_name_stops`) and the scanners' held needles in lower case (`disclosure.held_scan_match`). So lint refuses a held `url_fuzzer` of zlib beside json's `url-fuzzer`, whose module is `json.url_fuzzer`, and a held `parse_cbor_x` beside json's `PARSE_CBOR_X`, because each would stop every publication. A name may come before the files of its fuzz target exist. Each of these findings tells a person to hold such a fuzz target with its whole project instead (`release: private`). A field does not hold every fuzz target of its project that builds (that has a published build) when the project has one and is not `release: private`: the cut would then keep no binary of the project and stop (`'assets' with every binary withheld`). That finding tells a person to hold the whole project with `release: private`. The cut holds a `release: private` project back whole, so its field may hold every fuzz target. In a tree that has `tools/publish/` (the internal tree), no `build.oss_verify.repository` and no build record's `port.repository` is `none`, the form that only the cut writes (`check_port_none`) | CI |
| `private-data` | in every NUL-free file read as text, link or not: no host path (one under `/data`, `/home` but `/home/opam`, `/srv`, `/Users`, `/legion`, `/root`, `/mnt/disks` or `/mnt/nvme`; the change ledgers in `changes/` may name one, since each records where its logs and inputs are on the machine that summed it and `oft release-tree` removes `changes/`), private key, access token, or `theorem-labs` repository outside the public ones (among them the OSS Verify port, `theorem-labs/oss-verify`) named as `theorem-labs/<name>` or `theorem-labs.github.io/<name>` (after `/`, `\` or `:`) or as `theorem-labs:<name>` (GitHub's owner:name, as a compare link's `main...theorem-labs:<name>:main` writes it), in any case, also written with `%2F` or a character reference, in a path whose steps (`..`, `.`, `//`) resolve to one (`theorem-labs/rocq/../<name>`), or, in a file GitHub renders as Markdown, split by a backslash escape or an HTML comment; the port's internal copy is allowed only as the value of `build.oss_verify.repository` in `projects/<p>/project.yaml` and of `port.repository` in a build record of `<p>` (`provenance/PROVENANCE.yaml`, in either layout), for a project `<p>` held back whole (a finding holds it back whole, or its `project.yaml` says `release: private`) or with a held fuzz target (`private_harnesses`). A project that says `release: private` and builds from the port's internal copy, as a library whose repository is not public does, may name its own library's repository (its `library.repository`, a `theorem-labs` repository on GitHub) in its own files and in its rows of `analyses/failure-handlers/failure_handlers.tsv`, which `oft release-tree` keeps out of a release, and nowhere else; on any line of its fuzz targets' source copies (`projects/<p>/<h>/source/`, the harness's own bytes, which may name the copy that builds it) it may also name the port's internal copy as `theorem-labs/<name>`, not after `/`, `\` or `:`. Outside upstream copies (a fuzz target's source copied from upstream, the licence texts and the recipe slice of a build record), also no private IPv4 address (including Tailscale's shared range, `100.64/10`), e-mail address or private host name (a name under `localhost`, `internal`, `internal.cloudapp.net`, `local`, `corp`, `lan`, `home.arpa` or `ts.net`, in any case). In a third-party proof file whose bytes its row of [`third-party-proofs.yaml`](third-party-proofs.yaml) pins, the rule does not read the lines of the upstream author's notice that the row names by number, and reads every other line. A reviewed entry in [`lint-exceptions.yaml`](lint-exceptions.yaml) can clear one occurrence in an upstream copy or copied port `project.yaml`, or one e-mail address in another copied port project file (such as an author's copyright line; never a URL's user information) | CI |
| `links` | links in the files this repository wrote, in the port's files of a port build record, and in an OSS Verify target's source copy, as a regular expression reads them (in a file whose name GitHub renders as Markdown, in any case, also the forms GitHub renders as a link, and each line read again as GitHub shows its text, without backslash escapes and HTML comments), judged by what a browser opens, as [`urls.py`](urls.py) parses it after the WHATWG URL standard: never a machine on a private network, including through a non-web scheme with a DNS-shaped or IP-literal host, and a `theorem-labs` repository, on any host, only if it is a public one, or the own library of a private project in that project's files and rows, as `private-data` says; a URL whose host IDNA refuses is a finding; in rendered text, docs and facts every link is one the facts record or a fixed public one (the Debian snapshot archive, which the runner image installs from, may be read over http, and the two pages AddressSanitizer's runtime names in a report, which the comparison kit copies into a build record's evidence, stand as they are written and nothing under them). Upstream source copies, licence texts and the recipe slice of a build record are not read for links; port files and an OSS Verify target's source copy are held to the private-host and private-repository checks but not the allowlist. Markdown HTML reads `href`, `src`, `srcset`, `cite` and `longdesc` | CI |
| `release` | when `release.yaml` holds the record of a build of the checker image from Theorem's fork of Rocq (`images.checker_build`), each value the record copies is the value it copies: `rocq.opam_version` is `rocq.version`; the `labels` name `rocq`'s repository, tag and commit; `rocq.archive.url` and the `url` of each `contexts.rocq-opam-released.derived` entry are the archive GitHub makes of `rocq.commit` (`<repository>/archive/<commit>.tar.gz`), and each entry's `checksum` is `sha256=` and `rocq.archive.sha256`; `contexts.lps.commit` is `semantics.commit`, `contexts.lps.paths` the pathspecs of `toolchain/lps-core.paths`, and `contexts.lps.tree_sha256` the `LPS_TREE_SHA256` of `toolchain/checker.Dockerfile`; and with `--release` only, since a change of the checker's recipe merges before `images.yml` can build the image a record describes, `build_args.ROCQ_OPAM_REPO_SHA` and `contexts.rocq-opam-released.base.commit` are the Dockerfile's `ROCQ_OPAM_REPO_SHA`, `build_args.OPAM_BASE` its `OPAM_BASE`, and `build_args.OPAM_PACKAGES` its default `OPAM_PACKAGES` with `rocq-runtime.9.2.0` and `rocq-core.9.2.0` at `rocq.opam_version` and `coq-core` added at it, as `images.yml` builds the fork (each build argument read from its one line `ARG <name>=<value>`). One finding per value that differs, naming both. With no record, `rocq.version` has no `+` part, which only the fork's opam version has (`9.2+bet-…`): with no record the checker is the official release, and the README names it so | CI |
| `free-text` | no free-text field that the rendering has no place for | CI |
| `licence` | a proof file's licence lines agree with [`NOTICE`](../../NOTICE) and [docs/adding-a-proof.md](../../docs/adding-a-proof.md), requirement 7: they open the file, in its first 10 lines (a licence tag, a copyright of Anthropic, changed or not, or the words of the copyright line of a project's `NOTICE`, in any case, below them is refused); every `SPDX-License-Identifier` tag there names one licence (a second tag may restate it), `Apache-2.0 OR MIT`, `MIT` or `LicenseRef-Proprietary`, or `LGPL-2.1-or-later` in a third-party proof file, which a row of [`third-party-proofs.yaml`](third-party-proofs.yaml) names by its path and pins by the SHA-256 of its bytes (a row's file whose bytes are not the row's is refused, whatever its lines say, and one whose bytes are the row's, so under the row's licence, is refused while that licence's text, `LICENSES/<owner>-<name>-LICENSE` of the row's upstream repository `<owner>/<name>`, is not in the tree or is not a text lint pins other than Anthropic's three; a row may come before its file, and a table or a row that is not exact is a finding, which names each field of a row that is not of the form [`schemas/third-party-proofs.yaml`](schemas/third-party-proofs.yaml) gives); a licence text lint pins (`PINNED_VERBATIM` in [`lint.py`](lint.py): `LICENSES/anthropic-proofs-LICENSE`, `-LICENSE-MIT` and `-NOTICE`, and `LICENSES/coq-community-huffman-LICENSE`) is refused, at its path, when its bytes are not the pinned ones, whatever else it holds; a file named `anthropic-proofs-NOTICE` whose own folder is named `LICENSES`, at any depth (a build record's copy of the notice), is held to the pin of `LICENSES/anthropic-proofs-NOTICE` the same way; while a `harness.yaml` publishes a classifier or an original (lists it and does not withhold it), `NOTICE` holds its sentence on them (`NOTICE_IMAGES` in [`lint.py`](lint.py), which the root README says too), else one finding at `NOTICE` names the first such harness, in every lint, one with `--changed-only` too; a file with Anthropic's copyright line, `(* Copyright <year> Anthropic PBC *)`, says `Apache-2.0 OR MIT` and names no changed copyright of Anthropic beside it, and a file that says `Apache-2.0 OR MIT` has that line; such a file is in a fuzz target's proofs folder whose build record lists `LICENSES/anthropic-proofs-LICENSE`, `-LICENSE-MIT` and `-NOTICE` under `proofs.texts` (not checked in a contributor's pull request, whose record the maintainer writes); a file that opens with the comment of a program's instruction words or of data computed from one has no other licence lines; a file that says `LicenseRef-Proprietary` is in a project whose `project.yaml` says `release: private` and whose folder holds a `NOTICE` (`projects/<project>/NOTICE`, a `paths` finding in any other project), and has the line `(* Copyright Theorem Labs. All rights reserved: see projects/<project>/NOTICE. *)` of its own project above the tag in its first 10 lines (`lint.PRIVATE_LINES`), a line no other file has; no file names another project's `NOTICE`, and no file holds that line's words in another case (a changed line, refused as a changed copyright of Anthropic is, and not counted among the files with no licence line); in such a project no file says `MIT`, a file with no licence line is refused unless it opens with the comment of its kind (and is not counted among the files with no licence line), and a third-party proof file keeps its row's licence; and a file whose first 10 lines hold no licence line but name a licence in words outside string literals (a licence's name, such as `GPL` or `Apache License`, or the opening words of its notice) carries that licence's `SPDX-License-Identifier` line, as it would otherwise read as a file written here, under MIT or, in such a project, under its `NOTICE` (it is a finding, so no part of the count of files with no licence line above). The rule reads each proof file on its own: it compares no file's text with another file's, so it finds no copy. A change to a licence text lint pins, or its removal, makes `--changed-only` read every file. A `licence-pending` entry in [`lint-exceptions.yaml`](lint-exceptions.yaml) (`unit`, `rule`, `due`, `series`, `reason`) lists a fuzz target whose licence lines a series of its own applies: lint prints and counts that fuzz target's licence findings as pending and does not fail on them. No entry holds the finding of a file held to the pin of `LICENSES/anthropic-proofs-NOTICE` whose bytes are not the pin: it fails, and it still counts as a licence finding of its fuzz target. The series removes its own entry: an entry is a finding when its fuzz target has a Rocq file and no licence finding left (judged when every file is read; an entry may wait for a fuzz target whose proofs have not come yet), and when it is not exact; after its due date (in UTC) it is a finding for a lint with no change to judge and for a change that touches its fuzz target (in either layout) or adds or edits the entry in `lint-exceptions.yaml` (compared with the base; with no base, any change of the file), and a warning for any other change, so a series that deletes its own entry fails on no other; and in a pull request's lint (`--pending-base`) an entry that the base commit does not have is a finding when the pull request changes a file of a fuzz target's proofs folder, so the list only shrinks: a proof pull request adds no entry, and a pull request of the tools adds one and its review judges it. A carriage return before a line feed is part of the line end | CI |
| `contract-literals` | a contract file (`<fn>_c.v` under `lib/Prog/`, `lib/U/Prog/`, `lib/A/Prog/` or `lib/B/Prog/` of a fuzz target's proofs folder, in subfolders too) of a fuzz target with a symbol fact writes no numeral, hexadecimal or decimal, outside comments and strings, whose value (read whole, with its fraction and its exponent: `0x1.32ap16` is `0x132a0`, and `784.96e2` is `78496`, the same number) is an integer that an allocated section (a `section` row of the fact) of one of its builds holds: that is an address, and it names the function, object or section from `Symbols.v`; the finding names the section and the first build, in the order plain, ubsan, asan, asan-ubsan, that holds it. Any other numeral (a count, a size, an offset, the image's base, a division's magic multiplier, a float's bits, a stack bound, a value that is no integer, a numeral inside a name) is no address `Symbols.v` names and passes. Each reference to `Symbols.v` it writes, `Symbols.<Build>.<path>` (under the library's path or not) or, after `Require Import Symbols`, `<Build>.s_<name>`, `<Build>.Size.…` or `<Build>.Sec.…`, read as the whole name Rocq reads (blanks and comments may stand before each `.field`), is one the build's module defines: a name the build's symbol fact lacks (a function the compiler inlined, say), a longer path under a defined name, a name two or more of its rows share, and a build with no symbol fact are findings, before any compile. A change to a symbol fact makes `--changed-only` read every file | CI |
| `read-from` | a Rocq file of a fuzz target's proofs folder need not say which binary its numerals were read from, but where it does, in a comment of its own — `(* Read from: <file> (<project>/<harness> <build>) sha256 <hex>; unstripped twin sha256 <hex> *)`, or with the pin written inside the parenthesis — that comment must agree with the facts: `<file>` is the `file` of a build this fuzz target's own `harness.yaml` records, and every SHA-256 the comment holds is that build's size-and-SHA-256 pin there. The finding for a digest that is not the pin names the file, the line, the digest the comment holds and the digest `harness.yaml` pins. A comment that names a binary that is no build of this fuzz target is a finding naming its builds, and one that holds no SHA-256 of the binary at all is a finding naming the pin. Four things are left alone, each because the facts cannot judge it or it is not this fuzz target's claim: the unstripped twin, which is the same link without `--strip-all`, read for its symbol names, and which no `harness.yaml` pins ([`symbols.py`](symbols.py)), so its clause is cut out before the digests are read; a withheld build, which shows no digest at all (`withheld`); a build record's copy of someone else's proof text (`provenance/recipe/`, `provenance/port/`), which ships as it is and describes the donor's image; and a relocated file's donor line. A proof ported from another fuzz target keeps the donor's line, which says which image the donor's numerals were read from, and gains a line of its own: rewriting the donor's line would make the file say something false to satisfy a check. That donor line passes only where the same file also carries a `Read from:` naming a build of its **own** fuzz target whose name and SHA-256 are the pin that unit's `harness.yaml` gives in the tree being linted. A name that is no build of any fuzz target the tree records is still a finding, a donor line with no line of this fuzz target's own beside it is still a finding, and a pin that cannot be read — a withheld build, or a record with no `sha256` — is not a pin that matched, so it clears nothing. An exempt donor line does not fail and is not silent either: `oft lint` counts it and prints one line per fuzz target with its count, or each line with `--list-donors`, and names the total in its summary. The comment's text runs to its `*)`, or to the end of the file when it has none | CI |
| `proofs` | no `Axiom`, `Parameter` (but a field of a sealed tie: a `Parameter` of `Module Type X_seal_t`, which `Module X_seal : X_seal_t`, the sentence right after the type's End, ascribes opaquely and defines field by field, the type's name standing nowhere else, in the form [docs/proving.md](../../docs/proving.md) gives), `Admitted`, `admit`, `Admit Obligations`, plugin, file effect or `Unset ... Checking` in a fuzz target's proofs folder, no axiom declared another way there (`Declare Instance`, `Declare Module`, and `Variable`, `Hypothesis` or `Context` outside a Section, where a Section that the control flag `Fail` or `Succeed` opens is none, and `#[Fail]` is no such flag; lint counts no Section or Module that has a `#[...]` attribute either, although Rocq opens it; as intended, the `End` of one then closes for lint the Section or Module around it, so lint can refuse a `Variable`, `Hypothesis` or `Context` after that `End`, also one that Rocq reads inside a Section, and each `Parameter` of a sealed tie in the file, wherever the tie stands), no `Include` (including `Type` and `!`), `Module Type` sentence holding `:=` or sentence holding `<+` in which any name's last part is on `LIBRARY_MODULE_TYPES` or ends in `_seal_t` (the whole sentence is read, with comments and strings blanked and qualified names joined across Rocq's blanks around dots, so in such a sentence a listed name that includes nothing is refused too: one in a term or in the type of a functor's parameter, and, as universe annotations are kept, one used as a universe), no `deprecated` or `warn` attribute (its note prints where the theorem is used), no `Attributes` command and no `Reset` (but `Reset Ltac Profile`), and no `Load`, `Cd` or `Extra Dependency` in a generated Rocq file of `projects/` (comments and strings are skipped by a real lexer; in a proofs folder, a notation token or a comment that could make Rocq lex them otherwise is refused, and so is a declared token that ends in `.` (but `..`), which would end a sentence for these rules; a reviewed entry in [`lint-exceptions.yaml`](lint-exceptions.yaml) that names one such token exactly (path, line, message, its string literal, count 1) clears it; an entry less exact, or one no finding matches, is a finding; in either, a Rocq file that is not text is refused); no wall-clock limit in a Rocq file of the repository (the proofs folders, `theories/`, `projects/`, `tests/` and the `.v.tmpl` templates): no `timeout` or `timeoutf` used as a name, Ltac2's `Control.timeout` and `Control.timeoutf` among them, no `Timeout <n>` and no `Set Default Timeout <n>`, unless the line that has it ends with `(* timeout-ok: <why> *)` saying why an expiry cannot fail the check, which a reviewer judges; and a Ltac2 `@external` binds only a primitive of `lint.EXTERNAL_ALLOWED`, which no such comment clears ([docs/proving.md](../../docs/proving.md)); between two words of a sentence (its lead, a `Timeout <n>`, a goal selector, `Set Default Timeout <n>`, `Reset Ltac Profile`, a sealed tie) lint takes only Rocq's blanks, a space, a tab, a CR or a LF: U+00A0, which Rocq reads as a letter (so U+00A0 before `Section S.` makes a name, and no Section opens), and VT and FF, which it reads as no blank, separate no two words; the wrapper's `Print Assumptions` and the allowlist are the authority | CI |
| `withheld` | a withheld item shows no detail: a withheld build has no size, SHA-256 or segment count and ships no binary, a withheld statement has no evidence and no fingerprint, and a project that withholds anything says so, by reason only | CI |
| `held` | with `--changed`, in a tree that has `tools/publish/` (the internal tree, which `./oft release-tree` cuts): no file the change touches names what the release holds back where the release keeps it, nor a file the change makes the release keep (the rest of a statement folder it touches, and the proofs folder, library and build record with it, of a fuzz target whose first kept proof it brings, by git's tree at `BASE`), nor a file the cut writes (some ten on the real tree, whose text can come from a file the release does not keep: `tools/oft/templates/cluster-checks.tsv` from the corpus check table). Each file is read as the cut's search reads it, with the cut's own needles (`disclosure.needles`) and plan (`release_tree.plan`): a file the cut writes (a `project.yaml` without its `private_harnesses`, `AGENTS.md` and `.github/workflows/pr.yml` without their marked blocks, a build record, `lint-exceptions.yaml`, a table of units) as the text it writes, a generated file as the cut renders it, any other as it is, and none that the cut removes or that is not there. So a change that names a held fuzz target in a kept file (a workflow comment, say), or that makes the release keep a file that names one, fails its own pull request, in the cut's words, and not the cut. With `--changed-only` it reads the touched files that the per-file rules read. Where the cut would stop before its search on a stray file of a proofs folder, a symbolic link where it removes, a file it cannot edit line by line, a table, `AGENTS.md`, `.github/workflows/pr.yml` or `.gitignore` it cannot write, or a holding finding's evidence it cannot read, the rule says why, in the cut's words, and reads no file. It does not repeat the cut's two other stops (`release_tree.plan`'s `whole=False`): a file git tracks at an ignored path, and the rules over the facts as the release has them. Neither decides which files the release keeps nor what it reads in them; lint's own rules check the facts, and `./oft release-tree` still runs both. A tree whose facts have an error, or with no `release.yaml` (a skeleton, whose facts' errors `lint --skeleton` clears), gets no finding of this rule. A file it reads that a sparse checkout leaves out (a proof library, in `pr.yml`'s lint of a pull request) is read from git's objects, but a touched one that differs from `BASE`, which is lint's `paths` finding and which the lint job checks out; one whose bytes git cannot give is this rule's finding. Left to the cut: a changed hold can make text in a kept, untouched file name what is held. A new hold or a row removed from `tools/publish/public-before-hold.tsv` can do this. Adding a fuzz target to a project held whole, or a line to `tools/publish/private-harnesses.txt`, changes `disclosure.needles`. The change's own labelled run finds such text through its G7 cut. `./oft release-tree` also finds it at the release cut. No exception clears it | CI (a pull request, a merge queue group, a push to main) |
| `cluster-word` | in a tree that has `tools/publish/` (the internal tree; a release cut has none, and the rule does not run there): no line of a text file and no path of this repository says the old name of the build cluster, the four letters f-a-r-m, or with an s, in any case, as a part of a name or of text. It reads every text file, each internal path among them (which the other text rules read for a private key or an access token alone), and the name of every file, also in a lint with `--changed-only`, which may read the text of the changed files alone. The text is split at each character that is no ASCII letter, and each run of letters before each capital that has a lower-case letter before it or after it, so `HF_arm` says no part of it, nor does a run that splits into `F`, `Mpf` and `Arm`. A run id of the old form (`<name>/<YYYYMMDD>t<HHMMSS>z-<6 hex digits>`, with no letter or digit on either side) is not read, in any file; under `projects/` alone, a run of 512 characters or more with no whitespace is not read either (encoded proof data), and outside `projects/` every run is read. The finding names the file and the line, and each part of the line that says the name. [`lint-exceptions.yaml`](lint-exceptions.yaml) allows a line by a line entry (`path`, `rule`, `key`, the key of the whole line, `count` and `reason`), which clears up to `count` such lines of its file, and a folder by a folder entry (`path`, ending in `/`, `rule` and `reason`), which clears every such line of every file under it, but no name. An entry that clears nothing is a finding; a folder entry is judged so only by a lint that reads every file. In a release cut no entry of the rule is read: it clears nothing and is not reported | CI |
| `model-field` | a project names its own model and checker in its `project.yaml`, which its units are checked at in place of `release.yaml`'s, and a harness its own in its `harness.yaml`, which its unit is checked at in place of its project's or `release.yaml`'s ([`unitmodel.py`](unitmodel.py) reads them), only in this form: `semantics` (of `release.yaml`'s form) and `images: {checker: ...}`, both or neither, each a mapping; `semantics.name` is `release.yaml`'s; `images.checker` is `ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>`. Any project may, public or private, and any harness. A release keeps the two blocks of each file that it publishes, while their model commit is public, so it states the own model of each such unit ([docs/checking.md](../../docs/checking.md#a-release-with-units-at-several-models)). Each block the file's parsed keys hold is a line `semantics:` or `images:` and nothing else (no quote, no escape, no flow mapping), since the resolver parses a `harness.yaml` only when its bytes hold the name of a block, and so misses no block this rule passes; and a `harness.yaml`'s two blocks are its last top-level entries, so that the key and the view of each sibling, which hold the file less them (`unitmodel.strip_model`), cut them as whole lines. A top-level key the schema does not list whose name reads as a model's (it holds `model`, `semantic`, `checker`, `lps` or `image`, in any case) is refused naming that form. A `project.yaml`'s own `images`, and a `harness.yaml`'s alike, may also hold `checker_build`, the record of its checker's build from Theorem's fork of Rocq, in `release.yaml`'s form (`unitmodel.py` gives no record, so this rule reads it from the block, a `harness.yaml`'s as a `project.yaml`'s): each value it copies is the value it copies, as the `release` rule holds `release.yaml`'s record, with the build arguments of `toolchain/checker.Dockerfile` with `--release` only, except that its `contexts.lps.commit` is the file's own `semantics.commit`, its `contexts.lps.paths` and `contexts.lps.tree_sha256` are the pathspecs and the `sha256` of that commit's line of the tree's own `tools/oft/model.yaml` (a commit on no line, or on a `cut: package/` line, is one finding that names it), and it has no `rocq.opam_version` to hold, since a project or a harness has no `rocq.version`. A project's or a harness's own checker holds a record exactly when `release.yaml`'s does: from the switch to the fork's Rocq, when `release.yaml` holds a record, an own `images` with no `checker_build` is refused, and before it an own `images` with one is refused, since no period has two checkers deciding a verdict. Two files, or a file and `release.yaml`, that name one `images.checker` with two different records are refused, naming both files. Each finding names the `project.yaml` or the `harness.yaml` | CI |
| `model-import` | a Rocq file at one model requires no file that is checked at another ([`unitmodel.py`](unitmodel.py) says each fuzz target's model: its harness's own, else its project's own, else `release.yaml`'s): a fuzz target's file requires no file of another fuzz target at another model, of its own project or of another, so two harnesses of one project at two models meet in no proof; and, at a model other than `release.yaml`'s, no file of `theories/` but those that compile at every model (`Shapes.v`, `Images.v`, `Driver.v` and `ClassifierShapes.v`, `unitmodel.CORE_AT_EVERY_MODEL`) and no file of `tests/`, which are checked at `release.yaml`'s model; such a fuzz target keeps a copy of what it needs, at its model, in its proof library. A file's model is the model together with the checker that checks it, so a project or a harness that names `release.yaml`'s model commit with another checker is at another model. Each `Require`, in the `From X Require Y.` form or the qualified `Require X.Y.`, is resolved as [`contracts.py`](contracts.py) resolves it, as Rocq 9.2 finds a library, against the logical paths of every fuzz target at once. With no fuzz target at a model of its own it reads no file; with one, it reads every Rocq file of that fuzz target, and every other Rocq file whose bytes hold the identifier of its project or of its fuzz target beside a dot. Each finding names the requiring file, the file it requires and both models, each with the file that names it and its checker | CI |
| `sources` | a build record with a `proofs:` block names, in an entry of its `proofs.sources`, each other fuzz target that a proof file of its own fuzz target names. A proof file names the fuzz target `<project>/<harness>` (a folder `projects/<project>/<harness>/` with a `harness.yaml`) when its first 10 lines hold Anthropic's copyright line, as the `licence` rule writes it, and a path that begins `proofs/<project>/<harness>/` or `projects/<project>/<harness>/proofs/` and is not part of a longer path, whatever word comes before it; a path of the file's own fuzz target, in either layout, is not counted, while the file's other paths are. An entry names the fuzz target when it holds the whole name `<project>/<harness>`, with no letter, digit, `_`, `.`, `+` or `-` on either side: `/` is a boundary, so an entry that gives the proofs folder's path names it, and `zlib/api-driver-two` does not name `zlib/api-driver`. Only the string items of `proofs.sources` count: a name in `proofs.origin`, in `proofs.modified` or in a YAML comment does not. Where `proofs.sources` is present, it is a list of strings. The findings are on the build record: one for each pair of a record and a fuzz target that no entry names, which names the fuzz target and the first file, in sorted order, that names it, and one for a `proofs.sources` that is not a list of strings, whose pairs are judged against its string items. A record that does not load, or that has no `proofs:` mapping, is not judged (other rules report a bad record). In a tree with no `tools/publish/`, the rule leaves alone each fuzz target that [`lint-exceptions.yaml`](lint-exceptions.yaml) names under `taken_from_public`, the fuzz targets whose folder a release (a platform release or a project publication) took from the public repository, a held project's, each kept unit (a fuzz target whose model is not public) and each unit that a platform release leaves out (`--exclude-unit`), but no held entry and no fuzz target whose proofs folder a platform release takes from the internal tree (`--held-proofs-from-source`): no proof file of one names a fuzz target, and its build record is not judged, neither its pairs nor its shape. A proof file of another fuzz target that names one is judged as before. In such a tree, a `taken_from_public` that is not a list of `<project>/<harness>` is a finding of the rule `provenance-path`, and names no fuzz target. A tree that has `tools/publish/` does not read the key. With `--changed-only` it reads the changed proof files, and a changed build record or `harness.yaml` makes it read every file. It reads the first 10 lines of each file only, on `--jobs` processes, and runs in the cross-project mode, since it reads the fuzz targets of the whole tree (`check_sources`) | every lint whose kind is not `contributor`; in CI, for example: the lint job of a pull request that is not a contributor's, the lint job of a push to `main` that no merge queue run checked, a merge queue group and the whole-tree lint of the `whole_tree_lint` job, which lints with no kind; not the lint job of a contributor's pull request (`--pr-kind contributor`), because the maintainer writes the build record before the merge. In theorem-labs/oss-verify-proofs the `whole_tree_lint` job runs on every pull request that is not a draft, a contributor's included, so there a missing name fails that job until the maintainer adds it |
| `provenance-path` | a provenance line of a `.v` file under `projects/*/*/proofs/` (or `proofs/<project>/<harness>/` in the old layout) names a path that the tree holds. A line in the file's first 10 lines with `copied from`, `relocated from`, `ported from` or `made from`, in any case, is judged by the next word, with `'s`, `:N`, `:N-M`, `.`, `,`, `;`, `:` and `)` removed from its end again and again until none is there: `projects/<p>/<h>/proofs/<rest>` and `proofs/<p>/<h>/<rest>` name `<rest>` in the proofs folder of `<p>/<h>` (the folder itself when `<rest>` is empty), read in the layout of the file; `lib/<rest>` names `lib/<rest>` in the file's own proofs folder; and a fuzz target `<p>/<h>` followed by a word that begins `lib/` names that word in the proofs folder of `<p>/<h>`. A line whose word has none of these forms is not judged. Nor is a line that pins its source by a commit (a token of seven or more characters of `0-9a-f` with no letter or digit beside it) or by `file sha256 <hex>` or `generator <hex>`, on that line or on the next line while the comment that holds the match is still open. Each line of the file that holds `by derive_y.py`, at any line, is judged by the forms that derive_y.py writes instead: `derived from <path> of this library` names a path under the file's own proofs folder, and `copied from <path>.v` a path in either layout; a commit on such a line is not read. The rule refuses a judged path that is neither a file nor a folder that holds a file, among the files of git's index that are on disk or that a sparse checkout leaves out, so a deletion that is not committed counts (a tree with no `.git` reads the files on disk; where git cannot read its index, each judged path is a finding that says so). A source of a file is each proof `.v` file that a provenance line of the file names, or a line of its leading comments (the comments from line 1 to its first code, nested as Rocq reads them, past line 10 too), a line that a pin exempts too, and the rule does not check that the file came from it. A line that the file carries byte for byte from the first 10 lines of a source is not refused when it passes in that source by its paths, as the rule reads it there: there a pin on the next line exempts it, as in the file itself (for line 10 of the source, a pin on its line 11), and each line of the source that holds `by derive_y.py` is read too. It also passes when the source carries it from a source of its own in the same way, and so on down a chain of at most 8 sources, the first one included (`lint.CARRIED_DEPTH`). An entry of a source does not make the line pass: when the line passes in a source only because an entry of that source lists it, the file needs its own entry for the line, and the finding says so and names the missing entry. Requirement 7 of [docs/adding-a-proof.md](../../docs/adding-a-proof.md) has a copy carry its licence lines so (case 2), but the rule checks no case. A source that a sparse checkout leaves out is read from git's objects at `HEAD`, so the line gets the verdict of a whole checkout, and the rule judges no line of a left-out file. A source that git's index does not hold, or that git cannot give, carries no line, and neither does a symbolic link, on disk or in git. In a tree that has `tools/publish/` (the internal tree) the rule judges every line with all its sources present and reads no hold, so a hold that a change adds or lifts changes no verdict there. The finding names the file and its line (`<file>:<n>`), the word as written, the path it reads and why. An entry of rule `provenance-path` in [`lint-exceptions.yaml`](lint-exceptions.yaml), with exactly the keys `path`, `rule`, `line` (the whole line) and `reason`, lists a line that the rule refused when the rule was added, and clears each refused line of that file with that text, never a derive_y line and never a line of another file. An entry is a finding when it is not exact, when its file is gone, when its line is gone from the file's first 10 lines (judged when the run reads the file), when every path its line names is now held, when the rule refuses its line in its file but the line passes in a source of the file by its paths, with no entry along the way, so the finding says to remove the entry (judged when the run reads the file; no entry makes another entry unneeded), and, in a lint with `--pending-base` of a tree that has `tools/publish/`, when the base's `lint-exceptions.yaml` has no entry with the same `path` and `line`, unless the line is carried from a source line that the base already lists (an entry that both the base and the tree hold lists the line in a source down the chain; an entry that only the tree holds gives no such leave), so the list grows only by such entries. Nor is an entry new when it stands for an entry of the base for the same file that the tree no longer holds: each line of the file's first 10 lines with the entry's `line` (not a derive_y line), whether the rule judges it or not, names exactly the paths that each line of the base's copy of the file with that entry's `line` names, as the rule reads them, a pin on the next line included, wherever the lines stand in the file; and no later change outside those lines (one that only removes the next line's pin, one that only makes words `<p>/<h>` fuzz targets, or one that does only both) can make them name a path that the base's lines, after the same change, would not. The new entries take such entries of the base in the order of `lint-exceptions.yaml`, each the first one that names its paths and that no earlier new entry took, so an entry of the base stands for one new entry at most, and a pull request that rewrites only the words of a listed line, and its entry with it, passes, also when it drops a path that a pin on the next line hid. An entry is still new when the edit changes, adds or drops a path of the line, when it adds a path that a pin on the next line hides or that a `<p>/<h> lib/...` names for a fuzz target the tree does not hold yet, or moves a path from behind one of those to behind the other, or names a path through another such fuzz target, when it puts the line's paths behind the next line's pin, when it removes the next line's pin so that the line's paths are judged, or when a second copy of the line names other paths; and so is a second new entry for the same entry of the base, and a new entry beside an entry of the base that the tree still holds. The rule reads the base's copy of the file from git's objects at the `HEAD` of the `--pending-base` checkout; a copy that git cannot give, of the base or of the tree, matches nothing, and the entry stays new. A tree with no `tools/publish/` does not refuse an entry for being new: its entries came through the cut from the internal tree, and a publication brings the entries of the files that it publishes. With `--changed-only` it reads the provenance lines of the changed proof files, and the sources of their refused lines. It reads the provenance lines of every proof file, and says so on stderr, when the change deletes or renames a proof `.v` file (`lint.deleted_proof_files`), or when it edits, in a proof `.v` file that the commit that `--changed-only` names holds, one of its first 11 lines, a line of its leading comments that names a source, or a line that holds `by derive_y.py` (`lint.head_altered_proof_files`, which compares these lines, `lint._compared_lines`): a line of a file that did not change can name the deleted file, or be carried from the edited one. An edit of another line of the leading comments, such as the prose of a licence header, does not count. In CI that commit is the base that the plan names (a pull request's base, a merge queue group's base, or main before a push). When a sparse checkout then leaves proof files out, one finding names the first deleted or edited file and asks for the whole checkout. When the change adds a proof `.v` file, the run judges every entry and reads the file of each, from git's objects when a sparse checkout leaves it out, but not every proof file: the line of an entry can pass in the added file. A tree with no `tools/publish/`, a cut such as theorem-labs/oss-verify-proofs, reads two keys of `lint-exceptions.yaml`, each a list of `<project>/<harness>`: `removed_by_cut`, the fuzz targets whose proofs folder the cut removed, but the held entries and the names that the cut's disclosure needles hold, which `oft release-tree` and a platform release write (`release_tree.removed_by_cut`, `overlay.removed_by_cut`; a platform release names only fuzz targets whose names are public already), and `taken_from_public`, the fuzz targets whose folder a release (a platform release or a project publication) took from the public repository, a held project's, each kept unit (a fuzz target whose model is not public) and each unit that a platform release leaves out (`--exclude-unit`). A fuzz target whose proofs folder a platform release takes from the internal tree (`--held-proofs-from-source`) is not in `taken_from_public`, since that folder is not the public repository's copy. A listed fuzz target is a fuzz target of either list. In such a tree, in every run, with or without `--release`, a path that lies in the proofs folder of a listed fuzz target, in the layout of the file, is not refused, and a listed fuzz target `<p>/<h>` followed by a word that begins `lib/` names that word also with no `harness.yaml`. The rule reads a written proofs-folder prefix in the layout of the file and then resolves the path's `.` and `..` parts as text. A final `..` of the next word is removed as two `.` endings, so it is not resolved; a `..` that stays in the path can take the path out of that proofs folder. The exemption follows the proofs folder, in the layout of the file, in which the resolved path lies, not the fuzz target that the written prefix names: a path that resolves into another fuzz target's proofs folder is exempt only when that fuzz target is listed, and a path that resolves into a fuzz target's counterexamples or findings, or into a proofs folder of the other layout, gets no exemption. A path in a fuzz target that neither key names is refused when the tree lacks it, also when that fuzz target's proofs folder holds no file. The rule judges every line of each file of a fuzz target under `removed_by_cut`: the cut removed that proofs folder, so a change wrote each file that it holds. It judges no line of an unchanged proof file of a fuzz target under `taken_from_public`: the tree holds the public repository's older copy of it, and the lint of this repository judges the line where the file is present. A run without `--changed-only`, the release gate's among them, judges no line of such a file, also with a `--changed` list. A `--changed-only` run judges such a file that the change adds or edits, also when its per-file rules read every file, but only the lines that the change adds or alters: each judged line that no judged line of the file at the commit that `--changed-only` names matches in its text and in the paths that it names (`lint._base_provenance`), so a pin that the change removes from the next line makes the line new. It judges every line of the file when git cannot give the file at that commit. For a file inside a listed fuzz target that the rule judges, a path in the proofs folder of the file's own fuzz target is not exempt, a path in the proofs folder of another listed fuzz target stays exempt, and rule (i) does not apply; so a file that a change adds to a fuzz target under `removed_by_cut` changes no other file's exemption. Like any file that a change adds, it can make a path exist that a line of another file names: that line then passes, and an entry whose line now names only paths that the tree holds is refused, which a maintainer removes, since a contributor's pull request cannot. The rule judges an entry for a file of a fuzz target under `taken_from_public` by its keys alone. When the rule's search for a refused line reaches a source in a listed fuzz target, a source of the file or a source further down a chain of sources that hold the line in their first 10 lines (`lint._carried`), rule (i) reads the line as if it stood in that source. The line passes when each path that it names there lands in the proofs folder of a listed fuzz target, in the layout of that source. A derive_y line never passes so, and each other refused line of the file is judged on its own. Rule (i) has a residual: a missing relative path (`lib/...`) in a file that names a listed source can pass when every path of its line, read in that source, resolves into the proofs folder of a listed fuzz target, in the layout of that source. That is one way for such a path to pass, not the only one; the lint of this repository judges that line with every file present. Rule (i) is for the judged lines alone: a listed source never makes the line of an entry pass, so such a tree does not refuse an entry that the internal tree needs. In such a tree, a value of either key that is not a list of `<project>/<harness>` is one finding of this rule, and names no fuzz target. A contributor's pull request cannot change the keys: the `paths` rule refuses its change of `lint-exceptions.yaml`. A tree that has `tools/publish/` reads neither key. It runs in the cross-project mode, since it reads git's index of the whole tree (`check_provenance_paths`) | CI: every kind of run, a contributor's included |
| `records` | on every lint, with or without `--release` or `--changed-only`: each build record says what its `project.yaml` pins. A port record (one with a `port` and no `fallback` block) names its `project.yaml`'s `build.oss_verify` as its `port` (repository, commit and path), and its `assets.port` as its `port.asset`. Every record's `binary_asset` and `source_asset` are its `project.yaml`'s `assets.bin`, `assets.src` and `assets.src_manifest`. Each archive is named by file, bytes and SHA-256: a record names no release, since `project.yaml`'s assets are the one place that names one (Contract C1, [`tools/enroll/README.md`](../enroll/README.md)), and a record written before C1 that still names one names `project.yaml`'s. A port-built project's binary archive goes with its port archive (`assets.port`). So a change of a pin alone fails each record it leaves behind. Also on every lint, each port patch of a project that ships names its source. A project ships when the hold (`facts.hold`) does not hold it whole: it is not `release: private`, and no finding holds it back whole. Each item of a record's `port.patches` (a fallback record's too) has the bytes of a `patches` entry of its `project.yaml`: the SHA-256 of that entry's file in the project's patches folder is the item's `sha256`, whatever file the entry names. That entry has `upstream` `reported` or `fixed-upstream` and a `url` (a fix disclosed upstream), or `upstream: not-a-defect` (build glue). And `port.patches` lists, in order, the patches that the record's copy of the port's `series` lists (`port/<port.path>/series` beside the record), so a record that lists a patch has that copy ([`docs/facts.md`](../../docs/facts.md), "Public patches"). With `--release`: every fuzz target with a proof has a build record, `provenance/PROVENANCE.yaml` in its proofs folder (in the layout its facts are in: `projects/<project>/<harness>/proofs/`, or `proofs/<project>/<harness>/` in the old one), and each record is complete and says what the facts say. It holds no value `pending`, `NOASSERTION` or `TODO`, nor `pending: true`, but under a key whose name ends in `_in_release_records`. Its `binaries` are the four published builds of its `harness.yaml`, by SHA-256 and size. Its `toolchain.builder_image` is one of `release.yaml`'s `images.builder`, the one its `project.yaml`'s `build.builder` names, and a record a recipe built names `images.builder[0]`, since both publish paths (the publishing workflow, whose `tools/publish/plan.py` gives its gate job the image, and the stream's `dev/stream/bin/ossv-gate` with its job) rebuild every recipe-built target in that image; a port record may name another listed builder. Every record a recipe or a port built names one static-asan commit (`toolchain.static_asan.commit`). A port record names no recipe. A fallback record names a reason, the recipe commit and the builder image by digest, its two static-asan commits (every fallback record one public one), and a rebuild that gave `identical x4`, with its evidence. `LICENSES/` holds exactly the texts its `licence.components` name; `upstream.licence` is set; the `licence.source_bundle` of a GPL- or LGPL-licensed component is C1's list of `{file, sha256}` entries, which cites the project's `-src.tar.zst`, each file once, and each with the SHA-256 that its `project.yaml`'s assets or `release.yaml`'s recipes and sources pin it with, which the publishing workflow downloads and checks; every recipe patch is build glue; and each `recipe.overlay` file has the SHA-256 that `recipe/MANIFEST.tsv` gives. The recipe a record cites is the `schema` rule's | the comparisons with `project.yaml` and the port patches: CI, on every lint; the rest: a release (`release.yml`, the publishing workflow) |
| `model` | with `--release`: the model the checker image builds is the one `release.yaml` names. The cut of the model at `semantics.commit` (the files `toolchain/lps-core.paths` lists, or without that file `package/`), fetched from the model's public repository and hashed as `toolchain/checker.Dockerfile` hashes it, is the `LPS_TREE_SHA256` that file pins, and the hash [`model.yaml`](model.yaml) requires of a commit on that line of the model's history. And the commit of each model a `project.yaml` or a `harness.yaml` names (any project's or harness's, in an uncut tree and in a release, which keeps the blocks of each file it publishes while their model commit is public) is the `commit` of a line of `model.yaml`, a code-owned file, and the cut of that commit with the line's cut (its inline `paths:`, or the file its `cut:` names) hashes to the line's `sha256`; the finding names the `project.yaml` or the `harness.yaml` that names the model | a release (`release.yml`, the publishing workflow) |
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
`walk`, so their findings are in the cross-project part. `lint.mode_files` lists the files that `walk` lists and that
each mode reads; a folder that git's exclude files leave out of `walk` is read too, by `facts.load` and by those
per-project parts. `lint.rule_files` gives W4's path rule for each project: every path whose change can change the
per-project mode's findings for it, written as what it leaves out.

The per-file text rules (`private-data`, `links` and `proofs`) read a path only this repository has (`INTERNAL` of
[`paths.py`](paths.py), but its `INTERNAL_DIRS`, and `LINT_ONLY_INTERNAL` of [`lint.py`](lint.py), the enrollment
scripts' `dev/enroll/`, `.github/rekey-window`, the file that opens a re-key window, `dev/gateway-model/`, the
model gateway's formal model, `.github/workflows/gateway-model.yml`, which builds it,
`.github/workflows/gateway-model-group.yml`, its jobs in a merge queue group, which pr.yml's job `gateway_model` calls
from a marked block, `dev/evals/`, the tools that run
the evals, `.github/workflows/paired-run.yml`, which runs the paired run's tests, `repo-pairs/`, the parts of the
repository pair, and the nine workflows of the move of the export to the public repository
(`.github/workflows/repo-pair-export.yml`, `.github/workflows/repo-pair-import.yml`,
`.github/workflows/repo-pair-preview.yml`, `.github/workflows/repo-pair-scan.yml`,
`.github/workflows/maintainer-holds.yml`, `.github/workflows/repo-pairs-ready.yml`,
`.github/workflows/public-projection.yml`, `.github/workflows/public-scan.yml` and
`.github/workflows/release-pull-request.yml`), `.public/`, the public text of files that the export publishes at other
paths, `.github/workflows/rocq-release.yml`, the shared Rocq build service's release test,
`.github/workflows/platform-release.yml`, the release workflow of this repository, which makes each platform release,
`.github/workflows/search-rows.yml`, which publishes the search rows of main's commits with this repository's account,
`.github/workflows/held-refscan.yml`, the daily scan of the public refs for held fuzz targets,
`.github/workflows/held-content-private.yml`, the scan of the public repository's pull requests with the private
rows, which no release carries (Dispatch issue OSSV-898),
`.github/workflows/verdicts.yml`, the one writer of the store of build-cluster results,
`.github/workflows/rocq-dev.yml`, the weekly check of every unit on a checker built from upstream Rocq's dev, which
gates nothing, `.github/workflows/dequeued.yml`, which cancels the pr.yml runs of the merge queue groups a pull request
left, `.github/workflows/enroll-push.yml`, which starts a project's image build on a push to its enrollment branch,
`.github/README.md`, the page GitHub shows on this repository's front page,
`.github/actions/arc-check/action.yml` and `.github/actions/arc-check/arc-check.sh`, the internal local action that
runs a proof check on agent-infra's ARC runner scale set `linux-14cpu-ephemeral`, which no release carries,
`.github/workflows/candidate.yml`, the workflow that runs the release checks of a pull request into this repository's
main, `.github/facts-review/`, the facts review's fresh reader and the fixtures of its tests,
`.github/actions/check-route/action.yml`, the internal local action that holds the route of the proof checks
of a pull request and calls agent-infra's action, which no release carries,
`.github/workflows/job-route-admission.yml`, the internal workflow that runs agent-infra's admission check of the
build cluster's Job route as the merge queue's account in a marked merge queue group,
`.github/workflows/branch-references.yml`, the internal workflow that scans every branch and cross-repository pull
request head for OSSV branch cleanup, and `.legion/`, Legion's role files for this repository's work)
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

Every rule fails when it examined nothing, but `records` in a tree with no proof and no build record.  The tests in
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
this repository it does not run: that pull request's merge queue group runs it.

With `--changed-only` every path keeps the name checks of `paths` (a name with
a `"`, a `\` or a control character, pattern, project, fuzz target, statement,
a symbol fact's build, the patches entry, `NOTICE`, a `.gitattributes` below
the top, a left-out link, and a derived file, on each path that is a regular
file), but its byte checks (a symbolic link, a file that is not regular, the
size cap, a NUL byte, an ELF file, an LFS pointer, the lines of the top
`.gitattributes`, a classifier program's SHA-256) read only the files the
per-file rules read and each path under the `classifier/` folder of a
directory whose `proof.yaml` they read (one the change deletes too), since
that file says whether the path is the program it pins, whose SHA-256 it then
checks, or an ELF file or a NUL byte no proof pins.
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
file), as a merge queue group and a push to main do.
enroll.yml's facts job,
which lints a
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
and the counterexamples and the findings in the runner image. In `pr.yml` and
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
of the plan, lint, rekey and required jobs that need no container, each taken
from that commit's own `pr.yml` and run as GitHub runs it (the one GitHub API
call among them, the plan job's compare of the base, is answered by a
stand-in), with one summary line per step.  It starts each job as the job's
`if:` says, and reads a job's outputs through its `outputs:` block. The full
rehearsal keeps every tracked file and initializes sparse-checkout metadata
so trusted workflow steps can add selected inputs. It runs
no slow job and no test-suite job, and no job that needs the checker image,
the pinned models, a release or the runs bucket: when GitHub would start
`tests`, `whole_tree_lint`, `enroll_publish_tests`, `controls`, `lps_pin`,
`check`, `fetch-drafts`, `draft_ids`, `stream_tools`, `stream_outside_tests`,
`stream_alone_tests`, `stream_whole_tree_tests`, `search_rows_rocq`,
`cluster_tests`, `made_from`, `corpus_rows`, `public_rows`, `private_ids`,
`archive_head`, `archive_facts`, `archive-drafts`, `archive_check`,
`archive_check_base`, `outside_inputs`, `gateway_scripts` or
`gateway_model`, it records that job as not run, never as passed, and fails
with no verdict of `required` to rehearse; of those, `fetch-drafts`,
`draft_ids`, `archive_head`, `archive_facts` and `archive-drafts` are then recorded as passed,
so that the `if:` of each job that needs one of them reads it as GitHub would,
had it passed, and `gateway_scripts` and `gateway_model` too, whose results no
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
dispatch.  Its header says what it runs, what it changes in each step, and
what it leaves out.

[`ci/pin-digests.sh COMMIT`](ci/pin-digests.sh) prints the two digests
[`migration-pin.yaml`](migration-pin.yaml) names for the change whose tree is
`COMMIT`'s, as `pr.yml`'s plan step computes them: `digest`, of `tools/` and
`theories/` with their checkout attributes, and `tree`, of the whole tree; both
leave the pin file out.  The pull request that sets the pin takes them from it;
with `check: deferred` the pin also defers that one tree's proof check to the
check of record it names, so `pr.yml` plans every part and runs no check job,
where `dev/stream/data/corpus-checks.tsv` at the base holds a `pass` row for
each planned part at its key in that tree, among the rows the `corpus_rows`
job recomputed (the pin's own line, prose, defers nothing), and
`release-check.yml` plans nothing for its push when `pr.yml`'s merge queue runs
passed it (the comment in the pin file says how).  While such a pin stands, a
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
to it is in the merge that lands.) When the base then takes such a change,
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
`.github/`, `.claude/`, `toolchain/`, `theories/`, `tests/`, `lean-proofs/ci/integrity/`
(the integrity tool of the `lean/libreac` branch, whose own copy of this step names it, so that a port of `main`'s
`tools/` keeps it; `main` has no `lean-proofs/`), `release.yaml`, every dune file and every `.gitattributes`. A base
that moved only by the files another change brings ([`layout.py`](layout.py) `is_change`: its proofs,
counterexamples, findings and unpatched pins, in both layouts, for fuzz
targets this change does not touch) or by the pages `oft generate` renders is
in no key of this change's parts, and passes.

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
pattern `.github/review/**` of `LINT_ONLY_HAND` admits it, and an exact entry
for such a file gives it two classes, so lint gives the finding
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

Each comment in [`.github/workflows/pr.yml`](../../.github/workflows/pr.yml) states its rule. Where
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

The base's `plan-lint-gate.sh` reports `checkout_filter=blob:none` and the three sparse sets only
when the base's `tools/publish/checkout_inputs.py` guard implements `checkout-inputs/1`, the
interface the script names (`--narrowing checkout-inputs/1`). The guard and its `pr_checkout.py`
helper ship together. An older base, or a public release's base without the guard, keeps today's
checkouts. A present guard that fails, implements another interface or gives any answer but
`true` stops the plan.

With that capability, `check` keeps the lint metadata projection, including every library's
`lib/dune` and `lib/Instances/`, and adds complete libraries only for its selected build units,
in head and base. The base's preparation verifies both sets before the overlay or rendering.
The overlay still keeps base statements and head proofs, counterexamples, findings and unpatched
records, including deletions. `controls` keeps tests, theories, toolchain, oft code/data, tracked
Dune configurations and their includes. Both images get the same control files.

`made_from` discovers its selected units' inputs and cross-unit records, candidate copies and
origins from committed blobs, using the base generator's parser. It fetches and verifies that
set before the generator decides. `lint` keeps its full-scope checkout and existing changed-only
arm; the latter verifies the projection and changed files after its additions. Full-scope lint
and `whole_tree_lint` require every tracked file before their readers. `whole_tree_lint` obtains
only the guard from the base, separate from the head's lint code. `private_ids` still keeps its
complete source subject and its separate bare ref repository.

### plan: the runner and the checkout

The plan job's checkout holds every file but the proof libraries. The base's `pr_checkout.py plan`
adds each library's identity to head/, then verifies a declared read set of head/ with those
identities, in `paths` mode. `pr_checkout.py patterns plan` prints that set's non-cone sparse
patterns: `PLAN_READS` in tools/publish/pr_checkout.py, whose comments name each group's reader,
and `PLAN_LEFT_OUT`, the library files it leaves out.

The guard refuses a checkout missing a tracked path of this set, or an identity after the step
adds them, and names the path. A wider sparse checkout passes, with the same identities added. Its
base/ check is tools/ and .github/scripts/pr/, in `paths` mode.
The plan checkout runs before the base exists, so no base step can hand it patterns: to narrow it,
write the lines of `patterns plan` into pr.yml.

Two inline readers in pr.yml test paths outside this declared set. The reach step tests the
cluster-suite files under dev/stream/bin/ that pr.yml's cluster suites table names; their static coverage
rows in test_checkout_inputs.py read that table and require those files where tracked. Nothing but
the plan-guard window of Dispatch issue OSSV-276's queue holds page covers the paths step's read of
the shared generated files: this repository tracks none, so a static row could never fail.
Narrowing pr.yml also requires the paths and reach steps to ask the commit's tree.

### The trust boundary

The rules come from the base branch, never from the pull request.  The lint, the generator, the plan
and the check all run from a worktree of the base, and the statements they check are the base's: a
pull request contributes only its proofs, counterexamples and findings (proofs/, counterexamples/
and findings/, or in the per-project layout projects/<p>/<h>/proofs/, counterexamples/ and findings/
and projects/<p>/unpatched.yaml) and, for a release pull request, its facts.  For any other pull
request, the check renders the generated files of that tree again, with the base's tools.  One
change is judged by the tools it brings instead, and only where the base itself names it:
tools/oft/migration-pin.yaml, on the base, carries the digest of the approved change's tools/ and
theories/, and the plan job compares it with this tree before anything of the change runs (see that
step, and that file).  The same file may defer a proof check to a check of record outside this
workflow, for the one tree it names, whichever tools judge that tree, where the base's
dev/stream/data/corpus-checks.tsv records a pass of every planned part at the key it has in that tree,
or on the pin's line where the base lists no such table (theorem-labs/oss-verify-proofs; the plan
job's elsewhere step): then no check job runs, and required passes with 'checks not run here: ...'
and names those rows' runs or the pin's line. In a merge queue group at another tree whose tools/ and
theories/ are the base's and main's, each build part with such a pass row at its own key is left
out of the plan, and every other part is checked (the plan step says when). No repository secret
is used.  The untrusted compile runs in
the checker image: on a hosted runner with no network, or, in the internal repository, in a Job of
the build cluster whose pod holds no GitHub token and keeps its network, since the pod cannot take
the network away from one process (Dispatch issue OSSV-1011, its waiver of CI rule 9).  No job but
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
contents: read cannot see a draft release,
and a release pull request's new binaries stay drafts until release.yml publishes them, which it
does only once the publishing check has passed the tagged commit.  So fetch-drafts and archive-drafts
alone have contents: write, each calling fetch-drafts.yml, which checks out nothing and runs no script
from the tree, only `gh release download` of its pins and a SHA-256 check of each. Its YAML is the
pull request's own copy of fetch-drafts.yml, as pr.yml is (GitHub reads a pull request's workflows
from its merge commit). That is the boundary: only a branch of this repository gets a write token,
and its author already has write access; a pull request from a fork gets a read-only token, so
neither can read a draft for it; plan and archive_join say so. No job of this workflow saves a cache of anything a draft release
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
and names its two exceptions. review.lock.yml's top is one, under the waiver of CI rule 9 on OSSV-276's CI rules page,
and the test holds the waiver's conditions: its job agent sets cache-mode read, no checkout of it names a ref or a
repository, every action of it is local or pinned by a full commit SHA with no cache action and no setup cache input,
and the engine of its job detection gets no Actions runtime token. The other, which exists in the internal repository
alone, is facts-review.yml's keep job. So, under these workflow files, no job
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

- `plan`: the base, which tools judge this change (the pin, above), and the parts of harnesses to
  check (oft plan, from those tools, for this change's kind): each part whose content key
  (tools/oft/keys.py) differs from its key at the base (none for a push to main on
  theorem-labs/oss-verify-proofs, which release-check.yml checks); the planned binaries in a release
  that a read-only token cannot see (a draft), and which group needs each; whether the change can
  alter what `oft lint` finds when run with the change's own tools, whether it touches an input of
  the controls, whether it touches what the tools' tests read, and the paths under dev/stream/ it
  touches
- `lint`: the repository's rules (tools/oft/README.md), from the tools the plan job named: every
  rule over every file of the change's tree for a pull request into a base other than main and for a
  push with no base to compare with (the base step says which); for a change into main (a pull
  request into main, a merge queue group, a push to main) the same, except that the per-file text
  rules read only the files the change touches (--changed-only), or every file when it touches a
  fact (but CHANGELOG.md), a finding's finding.yaml, a build record, a project's NOTICE, a
  .gitattributes, tools/oft/lint-exceptions.yaml, tools/oft/third-party-proofs.yaml or a licence
  text lint pins (LICENSES/anthropic-proofs-LICENSE, -LICENSE-MIT and -NOTICE, and
  LICENSES/coq-community-huffman-LICENSE); the findings ledger over the change's history
  (oft ledger; the tip's whole history for a push with no base to compare with); a proof file of a
  unit with a licence record keeps Anthropic's copyright line (the strip check, Dispatch issue OSSV-451);
  in a pull request's run and a merge queue group of the internal repository, the base's name scan
  over every file whose bytes in the release this change changes, by the release gate's scanner and
  the table beside it (dev/stream/bin/ossv-binscan) and the release cut's own plan of each side
  (tools/oft/release_tree.py), which fails where this change needs either and the base lacks it,
  takes the 1-second path in a pull request's run (no cut and no scan) for a change whose every path
  the release cut's plan neither carries nor reads, fetches a blob the checkout lacks in one request,
  and on a push ends at its test of the event, after its clock (OSSV-276's architect, 2026-11-27,
  and Dispatch issue OSSV-998) (these four each run after a failed one of them, so each
  reports its own result: "lint: each check's own result", below); generated files equal their
  rendering, except the shared ones (tools/oft/paths.py SHARED), which no pull request carries:
  `./oft generate --shared-only` renders them in a checkout, and a release renders its own copy;
  and the public review workflow's generated files: the step holds .github/aw/actions-lock.json, which
  gh-aw reads as its cache of each action's commit SHA and writes back unchanged, to the bytes whose
  SHA-256 lint-render.sh pins, downloads gh-aw v1.4.8 pinned by its SHA-256, compiles
  .github/workflows/review.md with `--strict` in a copy of the change's .github folder, and fails
  unless review.lock.yml and .github/aw/actions-lock.json equal what it writes and it writes no other
  file (the step runs the base's copy of lint-render.sh where that copy holds the pin of
  actions-lock.json, and the head's copy where it holds none, as main's copy before the compile: so
  the pull request that brings the compile checks itself, and once main holds it a change cannot move
  a pin with the file the pin guards; a move to another gh-aw version or another action SHA changes
  the pins in one pull request and the compiled files in the next)
- `tests`: the tools' own tests (tools/oft/tests), at this change, in one pool of processes, one per
  group of a module's test classes, part of a heavy class or class alone
  (tools/oft/tests/parallel.py, by tools/oft/tests/class-times.tsv), on every file but the proof
  libraries, the whole-tree lint test skipped.  It is a slow job: it starts in no run that the reach
  step's fast filter holds, and in every other run, beside whole_tree_lint ("What runs where")
- `whole_tree_lint`: the whole-tree lint test (test_this_repository_is_clean) alone, on the whole
  tree and 16 cores, in every run that starts the slow jobs: a merge queue group, a push to main
  that no merge queue run checked, and every pull request of theorem-labs/oss-verify-proofs; tests
  and enroll_publish_tests run beside it there
- `enroll_publish_tests`: the enrolment and the publishing tools' tests, tools/enroll/tests and
  tools/publish/tests (where the tree has them), in one pool dealt to four legs by the classes'
  measured seconds, beside the tests job.  It is a slow job: it starts in every run that starts the
  slow jobs, where the tree has either folder, and on no pull request of this repository ("What runs
  where")
- `fetch-drafts`: each draft binary once, checked against its pin, as an artifact of its own, after
  lint passed (skipped when there is none)
- `draft_ids`: when fetch-drafts ran, each draft binary's artifact id, from the log of the
  fetch-drafts leg of this attempt, whose artifact may be of an earlier attempt of the run, checked against the run's artifacts, for
  the check jobs.  While a leg's success is not listed yet, it reads the run's jobs list again,
  10 s apart, at most 6 more times.  A fast job, on the check's path
- `check`: the planned parts in up to 20 jobs, 20 at once, on a hosted runner (in the internal
  repository the counterexamples and findings alone: there the route jobs, named check <n>, check
  each job's build parts as Jobs of the build cluster, and this job is named runner <n>): fetch (a
  draft from the artifact of its id), build, every proof through its wrapper with its assumptions
  against the allowlist, counterexamples, findings on the unpatched binaries.  A change that is not
  a release is checked on a worktree of the base that takes only the change's proofs,
  counterexamples and findings (in either layout), with its generated files rendered again by the
  base's tools, and the base's tools run the check, so only those three can change a key.
- the archive jobs (archive_head, archive_facts, archive_join, archive-drafts, archive_check, archive_check_base):
  tools/enroll/README.md, "Which job runs which code"
- `controls`: tests/: positive controls pass and negative controls fail, a slow job: in every run
  that starts the slow jobs ("What runs where")
- `lps_pin`: a change to release.yaml, toolchain/ or theories/, against the model and the checker
  and runner images this repository pins: release.yaml's semantics.commit, cut to
  toolchain/lps-core.paths and hashed as the image build hashes it, is
  toolchain/checker.Dockerfile's LPS_TREE_SHA256; the checker and runner images release.yaml names
  were built and attested by images.yml on main; a change that moves the checker image (a repin)
  moves it to one built from this change's build definition (the rollback rule), holding the opam
  packages and the model it pins, and one that moves the runner image, in which every
  counterexample and finding runs, to one built from this change's toolchain/runner.Dockerfile and
  tests/toy/; and this change's theories/, when it or the checker image moves, compiles in that
  image.  It holds tools/oft/model.yaml and a project's or a harness's own model too
  (docs/checking.md, "A project or a harness at its own model").  It waits for the plan alone and
  reads no hold, where the controls skip a draft, so a draft
  runs it too: a theories/ change no job compiled is a failure, never a pass with everything
  skipped (Dispatch issue OSSV-440)
- `stream_tools`: dev/stream/, the OSS Verify stream's operational tools (dev/stream/README.md):
  their own check (the stream tools' own checker with --require-tools, over the paths under
  dev/stream/ this change touches, which plan found) and the tests of dev/stream/tests, one process
  per CPU, but the two that read the whole tree (stream_whole_tree_tests').  A slow job, where the
  head tree holds dev/stream/.  It deploys nothing: a box takes a merged commit itself.
  dev/stream/ is in no part's key (keys.checker reads tools/ alone), so such a change plans no proof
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
- `stream_outside_tests`: the test files of dev/stream/bin/, dev/stream/branch-refs/,
  dev/stream/budgetwit-layer2/ and dev/stream/cloudbuild/ (dev/stream/tests/outside_tests.tsv, but its
  `alone` rows), beside stream_tools and with its condition: a slow job
- `stream_alone_tests`: the `alone` rows of that list, the files that run with no other test file
  beside them, one at a time.  A fast job (plan's `stream_fast`): on a pull request of this
  repository for a change under dev/stream/, under tools/budgetwit/ or to one of the five files of
  tools/publish/ its tests read, and in every other run where the head tree holds dev/stream/
- `stream_whole_tree_tests`: the two tests of dev/stream/tests that read the whole tree
  (STREAM_WHOLE_TREE_TESTS), a fast job, with stream_alone_tests' condition
- `search_rows_rocq`: the tests of the compiled rows and their Rocq plugin, of the rows from the
  check job's pack and of verify-unit, in the checker image release.yaml pins, with rocq, dune and
  ocamlfind required (.github/workflows/search-rows-rocq.yml, which it calls; docs/checking.md,
  "search_rows_rocq").  It runs the change's own code, after the plan alone ("The order of the
  jobs").  A slow job ("What runs where"): it runs where the plan answers stream_tools true, and
  where the change moves release.yaml's images.checker (the plan's checker_repin) in this
  repository, which alone has dev/stream/.  required waits for it, and a draft skips it by its own
  `if:`
- `cluster_tests`: the test files of dev/stream/bin/ that stream_outside_tests and stream_alone_tests
  leave out: the build-cluster runner's and the Lean build's (one process of each can take more than
  900 s) and the N6 driver's, each split by test over its own legs of a matrix, each leg's share over 4
  processes on the 4-core runner but for two cases that run alone.  A slow job: every leg of every
  file the head tree holds, where the slow jobs run
- `made_from`: made_from.py --check, each made-from record against its generator, after the plan, on the
  4-core larger runner with the committed input closure described above, with the tests of dev/licence/. A slow job: where the slow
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
- `outside_inputs`: the checks whose inputs lie outside tools/, after the plan, on a sparse checkout of
  what they read, one step each: first the base's tools/enroll/ci/ledger-pins (each none row of
  analyses/failure-handlers/failure_handlers.tsv names its project's library pin), before any of
  the change's code runs; then tools/publish/tests/test_withheld_list.py (every project whose
  projects/<p>/project.yaml says `release: private` is in tools/publish/withheld.yaml's `withheld`)
  and the two cases of tools/enroll/tests/test_facts.py that read
  projects/reac-repacer/project.yaml and analyses/failure-handlers/failure_handlers.tsv, when the
  change touches a projects/<p>/project.yaml, a file of analyses/failure-handlers/, ledger-pins,
  withheld.yaml or test_withheld_list.py, or runs in full (the reach step), and in every run that
  starts the slow jobs, where the head tree holds tools/publish/, and only then (it checks the
  change's own inputs, so the fast filter leaves its routing as it is: "What runs where";
  tools/enroll/README.md, "pr.yml's outside_inputs job", gives what each step reads)
- `gateway_model`: calls gateway-model-group.yml in a merge queue group alone, after the plan: its
  build, mutants and gather jobs run the model gateway's formal model's build and checks when its
  route job finds that the group changes what they read (the internal repository's
  dev/gateway-model/ci/README.md)
- `gateway_scripts`: the model gateway's scripts, after the plan, on a sparse checkout of what they
  read: changes/gateway-proofs/hand_copies.py check of the unit's hand-kept copies, and the tests of
  changes/gateway-proofs/ and changes/gateway-premise/, when the change touches what they read or
  the job (the reach step), and only then (it checks the change's own files, so the fast filter
  leaves its routing as it is: "What runs where")
- `required`: fails if anything failed, or if the plan named harnesses and none was checked, or
  named the controls, the LPS pin check, the stream tools' check, the compiled rows' test
  (search_rows_rocq, on stream_tools' answer or a checker repin of this repository), the cluster_tests
  job's tests, the made-from records' check, the public-before-hold rows' check, the corpus table's
  rows check, the private-commit rule's check on the real refs (private_ids), the outside inputs'
  checks (ledger-pins and the tests that read them), the gateway's scripts or the archive jobs and
  they did not pass, or if
  whole_tree_lint, enroll_publish_tests, stream_outside_tests, stream_alone_tests or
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
waits for it, and lint takes its base.  check (which compiles the change's proofs) and fetch-drafts
wait for lint as well, so a proof is compiled, and a draft binary downloaded, only for facts lint
accepted, and check waits for draft_ids when a group needs a draft.  The other jobs that run the
change's code (tests, whole_tree_lint, enroll_publish_tests and controls, which run its tools' tests
and its tests/check.sh, the stream jobs, search_rows_rocq, cluster_tests, made_from, public_rows, outside_inputs,
gateway_scripts, gateway_model, rekey, unread_tables) wait for the plan alone and start beside lint;
the archive checks (archive_check and archive_check_base) wait for the plan and their chain,
archive_join and archive-drafts, which runs no code of the change and waits for the plan,
archive_join and archive_facts.  None waits for lint (Dispatch issue OSSV-1029, P1 to P6): no code of
a pull request that is no draft runs before the plan job's step `each changed path is one this kind
of change may touch (lint's paths rule, by the plan's tools)` has accepted every path it changes,
except, for the change the base pins, the tools the pin names, which the plan job runs to count what
they read of this tree and to plan it.  That step applies lint.check_changes' clauses on each path
of changed.txt (its kind, theories/ and toolchain/, the shared files) for the run's KIND, with its
messages and the tools the plan step names for lint (its output `tools`: the base's, or the pinned
change's own, as lint takes them), right after the plan step, and fails plan on a refusal, so that
no job after plan starts.  A draft skips it: after the plan it runs only the jobs that run on
drafts (lps_pin, corpus_rows, release_window, archive_head, archive_facts and archive_join), which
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
pin of actions-lock.json (`lint` above).  Until a change lands, a step still gives the base's copy
the variables that copy reads: until Dispatch issue OSSV-737's change is on the base, the base's
plan-lint-gate.sh reads SINCE, its lint-left-out.sh RECORD_KEY and SINCE, its lint.sh SINCE and its
made-from-tests.sh EVERY.  So the plan job's step `whether lint reads only the changed files` and
lint's steps `the left-out files lint reads` and `lint, by the base's rules` set SINCE and
RECORD_KEY empty, and
made_from's step `the tests of dev/licence/, wherever the made_from job runs` sets EVERY true.  With
those values each base copy does what that change's copy does.  A push to main is decided by its own
change, as every other run is (below), unless merge queue runs of this workflow already passed each
commit it pushed, when the push reuses those runs instead (queue_run, below); release-check.yml,
when enabled, checks on it what that push changes, and weekly.yml every committed proof and finding
after each release.  On theorem-labs/oss-verify-proofs a push to main checks no harness, since
release-check.yml checks there what that push changes, on that commit alone, and a second check of
the same parts would say nothing more.  A merge queue group is the commit main becomes, and is
checked as a push to main is in any other repository: its harnesses too.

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
release.yml tags a commit only when the newest check run on exactly it of the publishing workflow
(ossv-publish/checked) or, until the gate's publish path retires, of the gate (ossv-gate/publish),
both by GitHub App 5447700, passed, which is evidence of its own and not a run of this workflow.
Any other push (one with a commit no merge queue run passed on its parent, as a push past the queue,
or one to a main with no queue, as on theorem-labs/oss-verify-proofs) is checked by its own diff, as
below; on theorem-labs/oss-verify-proofs its harnesses are left to release-check.yml (above).

### What a run is judged by

Every other run is decided by its own change: a pull request by the diff from its base, a merge
queue group by the diff from the queue's base, and a push to main for which queue_run found no merge
queue run by the diff from main before the push.  So such a push that changes only CHANGELOG.md
plans no harness and lints that one file by the per-file rules (and the tree by the rest).  The jobs
that run whole suites read no path at all: the tools' tests, the whole-tree lint and the controls
run in every run that starts the slow jobs, whatever the change, and on a pull request of this
repository they run nowhere ("What runs where").  A push with no base to compare
with (one that made main, or whose base cannot be fetched: the base step) is a change of every path,
which also plans every part.  A run's verdict
rests on its own checks of its own change against the base it names, with one exception, which
queue_run bounds: in a push run whose jobs queue_run skips, required passes on the merge queue runs
that checked each commit of that push, once, against that commit's own parent.  It is the only run
whose success rests on other runs' checks. Such a push's diff from main before it is everything that
push changed, whether it came through the merge queue or not; a push whose base's run failed is
still judged on its own change, and that failed run stays failed. release-check.yml, when enabled,
checks on main what each push changes that this workflow's merge queue runs did not (its header says
which); weekly.yml checks every committed proof and finding from nothing after each release.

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
`none`.  On a draft (`draft`) lint does not run either, and neither does any job that waited for it
before Dispatch issue OSSV-1029 (tests, whole_tree_lint, enroll_publish_tests, controls, stream_tools,
stream_outside_tests, stream_alone_tests, stream_whole_tree_tests, cluster_tests, made_from, public_rows,
private_ids, archive-drafts, archive_check, archive_check_base, outside_inputs, gateway_scripts, unread_tables,
gateway_model, rekey): each waits for the plan (archive-drafts, archive_check and archive_check_base
for their chain as well) and skips a draft by its own `if:`, which holds
`needs.plan.outputs.hold != 'draft'`, and required judges each as skipped, but rekey: its step
passes a rekey that succeeded as well.  search_rows_rocq, the compiled rows' test, does the same: it
waits for the plan alone and skips a draft by its own `if:` (Dispatch issue OSSV-1118's R1), and
required judges it as skipped.  A draft's pushes are not the head that merges, and marking it
ready for review runs this workflow again in full.  Without the label (`label`), a made_from job that only
proofs-only units would start (made_from_proofs) does not run either.  The author adds `check` when
the head is final and then re-runs the head's run (gh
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
measured, not assumed (the plan job's elsewhere step).  First, every path of the group's diff from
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
group's plan job before any check job starts; a queued pull request's run leaves it to its group.
required reads one pair for both changes whose checks are of record elsewhere, this one and the
pinned tree's deferred check: `checked_elsewhere` and its note.  The elsewhere step's text is in
`.github/scripts/pr/plan-elsewhere.sh`.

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
as a new group of that pull request: when GitHub requests the new group's run of this workflow
(workflow_run), one job there cancels the runs of that pull request's older groups (its comment says
how it tells them apart).  A pull request taken out of the queue builds no new group: on GitHub's
`dequeued` event, the other job reads the removal from the pull request's timeline and, unless its
reason is `merged`, cancels the runs of that pull request's groups made before the removal.  Neither
cancels a group that merged, nor a newer group of the same pull request.  Their cancel skips this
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

### cache_in_main

The cache entries that the runs of pull requests and of merge queue groups read, saved in main's scope: the wheels the
jobs' `pip install`s take out of the Actions cache ("The wheels in the Actions cache", below), and the pinned
shellcheck tarball the stream_tools job takes out of it ("The shellcheck tarball in the Actions
cache", WHY IT IS CACHED).  A cache entry belongs to the ref of the run that saved it, and a run reads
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
its own jobs, and downloaded from PyPI or from github.com, the outside services the cache is there to remove (rule 1
of OSSV-276's CI rules).  This job saves each entry in main's scope where main has none under its key, on each push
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
This workflow had 107 push runs on main from 2026-11-27T08:54Z to 2026-12-04T08:54Z, about 15 a day, so the job runs
at most about 15 times a day on the 1-core runner, at $0.002 a minute on GitHub's price list (how many minutes a run
bills was not measured).

Which runner: actions/cache versions an entry by its path, with `${{ runner.temp }}` filled in, and
by its compression, so a save from a runner with another runner.temp or without zstd would be an
entry no job restores. ubuntu-slim gives what the jobs that restore get.  The logs of plan job
134450813851 (ubuntu-slim), controls job 134432299245 (ubuntu-24.04-4core) and tests job
134432299402 (ubuntu-24.04-16core), 2026-11-17, all give runner.temp one and the same directory
(_temp under the runner's work folder) and all restore with zstd; and that plan job restored an
entry that lint job 134432193610 (ubuntu-24.04) had saved under a folder of ${{ runner.temp }} (an
entry pr.yml no longer writes). It is also the cheapest runner, and one CPU is enough to download and save.

What it does on a push, for each of the three entries: the key that the jobs that restore it ask
for, at the pushed commit, under the same path; a restore, which asks main's scope (this run's own)
for the key; and on a miss, the download those jobs make, with the same text
(tools/oft/tests/test_shellcheck_cache.py, WheelsJob, holds the copies equal), and the save under that key and
path.  The restores of the tools' wheels and of the tarball are lookup-only: they download nothing, so that a hit
ends that entry's work.  The stream's restore takes the wheels, since the case's pytest is installed from
them.  The tools' key is the hashFiles of the pushed tools/oft/requirements.txt: the next group's
plan job reads that file as its base's, and its other jobs as their base's or their head's (hashFiles
hashes the files' bytes, not their paths).  The stream key step is the stream jobs' own, and the tarball's key
step stream_tools' own; a tree with no dev/stream/uv.lock (the public repository's, which a release
cuts without dev/stream/) saves neither of those two entries and runs no case.  The directory is
emptied before the stream's download, so that each entry holds its own wheels alone, as a job
that downloads them on a miss leaves it.  It runs on a push alone (THE CASE, below, says why).

THE SECOND PATH.  The job saves each set of wheels a second time, under the same key, at
~/.cache/pip-wheels, a path that names no work folder.  actions/cache makes an entry's version from its
path string, with `${{ runner.temp }}` filled in, and the pool's 2-CPU set (linux-2cpu-ephemeral) has another
runner.temp, under a work folder of its own, so a job there misses each entry at `${{ runner.temp }}/pip-wheels`.
No job restores the second path yet: the jobs move to it in the pull request
that splits pr.yml's test legs (#4211), as OSSV-276's architect decided (comment e4b67493 on Dispatch issue
OSSV-1029), and the saves at the first path stay until no job restores it.  Each set has a lookup-only restore
of its own at the second path, right after its restore at the first, and a save of its own there, right after
its save at the first.  It adds no step that runs a script (rule 16 of OSSV-276's CI rules): the set's download
step, the one the jobs that restore have, runs where either lookup missed, and reads both answers.  Where the
first path's lookup missed, it downloads into `$RUNNER_TEMP/pip-wheels`, as on a push before this path.  Where
the second path's lookup missed, it removes ~/.cache/pip-wheels and downloads into it by the same commands, so
that each entry holds its own set's wheels alone.  Each save runs on a miss of its own path's lookup, whatever
the other found: a save that waited on the first path's miss would never be made where main already holds the
first entry.  tools/oft/tests/test_shellcheck_cache.py, WheelsJob, holds the two downloads equal but for the
folder, and runs the step's script over each pair of answers.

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
("The wheels in the Actions cache"): rule 1 of OSSV-276's CI rules allows an install pinned by
version and hash.  This job runs the case too, from dev/stream under the `ci` group's pytest, as
cluster_tests runs that file, in every push run of this job, and its step fails on a skip, so there a
pin with no wheel for an image's Python fails, after the merge.  It judges nothing: required does
not wait for it.  It runs on no pull request and in no merge queue group: OSSV-276's architect
ruled, on 2026-11-28, that required judges the case wherever it runs for a pull request or a merge
queue group, and a pull request runs it nowhere, since it runs no cluster leg.

### The case of the pins for each image's Python

THE CASE ("cache_in_main", above) runs last in that job, so that a failed case leaves no entry
unsaved, under pytest as the stream jobs install it, out of the directory the stream's restore or
download filled.

The case reads tools/oft/requirements.txt (the pins), the N6 driver's cluster script (its IMAGE_PYTHON
table: each image's Python) and its own file, and pytest reads dev/stream/conftest.py and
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
or on a live mirror with no pin (rule 1 of OSSV-276's CI rules; its architect asked for this cache
in comment f8bb341b on Dispatch issue OSSV-737, 2026-11-17).  All but
lps_pin's: that job is held to one text with release-check.yml's copy of it
(test_workflow_verdicts.py, LpsPinTest), a workflow Dispatch issue OSSV-119 holds, so it installs
from PyPI until both copies change together; and release_window's (OSSV-122): its install runs only
while the release window's tag exists, as every step after that job's window step does
(test_workflow_verdicts.py, ReleaseWindowTest, holds that step's text), so it reaches PyPI only
then; and check's (Dispatch issue OSSV-909): that job runs the change's code, and its one Actions cache step is the
restore of main's object store before its checkout (test_check_job_isolation.py), so its install reaches PyPI in
every run; and outside_inputs' two
(Dispatch issue OSSV-716): the base's tools/oft/requirements.txt, for the base's ledger-pins before any
of the change's code runs, then the change's, for the change's tests at the change's own pins, two
files where one entry holds the wheels of one, and a cache must not change what that job tests, so
both reach PyPI in every run of it, a few seconds each (test_workflow_verdicts.py,
OutsideInputsJobTest, holds both steps' text); and unread_tables' (R6 of Dispatch issue OSSV-299): its
install step runs the base's .github/scripts/pr/unread-tables-install.sh, which installs uv and the
`ci` group from PyPI, and a step runs the base's copy of each script, so a cache of it takes effect
only once the base holds a script that installs out of one (docs/checking.md, "unread_tables: the
step install"); and archive_head's, archive_check's and archive_check_base's (Dispatch issue
OSSV-717), and archive_facts' (Dispatch issue OSSV-1029, P3), each of tools/oft/requirements.txt from
PyPI by hash: each sets cache-mode none, so it reads and writes no cache; and gateway_scripts' (Dispatch issue
OSSV-976), of PyYAML, capstone and pyelftools from PyPI by hash: the job runs the change's code, so
it reads and writes no cache (its cache-mode is none, CI rule 9); and check_route's and
check_route_restarts' (Dispatch issue OSSV-1011), the internal repository's route jobs of main's
#4146, kept as main has them, each of the base's tools/oft/requirements.txt from PyPI by hash: check_route reads and
writes no cache (its cache-mode is none), and check_route_restarts installs in a step with a 1-minute limit, in a job
held under ubuntu-slim's 15 minutes with continue-on-error, which is no leg and whose failure required passes, though
not its cancellation; and cluster_tests' case of the pins
for each image's Python, whose install of tools/oft/requirements.txt from PyPI by hash, as the N6 driver's
`stage` does, is what it checks (THE CASE, under "cache_in_main", says what a PyPI failure does to
it and why rule 1 of OSSV-276's CI rules allows that install).  The steps follow
stream_tools' shellcheck steps ("The shellcheck tarball in the Actions cache" gives each reason at
length).
Each job that installs has these three, which point here: the restore of $RUNNER_TEMP/pip-wheels
under the key pip-wheels-v1-py3.12-<what is installed>, here the
hashFiles of the requirements file, which names each wheel by its SHA-256: a raised pin asks for an
entry that does not exist yet.  No restore-keys, since a near match is the wrong set.  One path in
every job, since another path would be another entry (actions/cache versions an entry by its path as
well as its key).  A cache that cannot be read is a miss, never a failure (the shellcheck restore
says why).  A miss leaves the restore's cache-hit empty, not 'false', so the step after it runs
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
stream_outside_tests, stream_alone_tests, stream_whole_tree_tests and cluster_tests install the same
by the same steps over the change's own lock, beside which no step of theirs runs the base's code,
and so share the entry when the two locks are the same, and the cache_in_main job keeps it in main's
scope with this key step's text on each push to main.  And a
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

### Python's bytecode

THE TEST JOBS KEEP IT, OUT OF THE TREE.  Each step of a test job that runs Python tests or tools
(tests, whole_tree_lint, enroll_publish_tests, made_from, stream_tools, stream_outside_tests,
stream_alone_tests, stream_whole_tree_tests, cluster_tests and cache_in_main's case) sets
PYTHONPYCACHEPREFIX to `${{ runner.temp }}/pycache`, and none of them runs `python -B`.  Python then
writes the bytecode of each module it compiles under that folder, at the module's own path, never
beside the source, and each later process of the job that imports the module reads it there and
does not compile it again.  Before, the workflow's `env:` gave every job PYTHONDONTWRITEBYTECODE=1
and the test steps ran `python -B`, so every process compiled every module it imported.  Measured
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
the test could not fail.  Three do: dev/stream/tests/test_bufq_asan_reloc_2026_11_06b.py, for the
guard suite of the bufq-asan-reloc 2026-11-06b set (its case t9 runs each tool without -B, and its
mutants take `sys.dont_write_bytecode` out of relocR.py and maps/auipc_ab.py);
tools/enroll/tests/test_facts.py, for the Python processes facts.py starts (run_whole); and
dev/stream/bin/test_ossv_gate_quick_statements.py, for the gate's calls of `python3 -m oft`.

### What runs where

The plan job's reach step answers which jobs a run starts, and for the jobs that run whole suites it
answers from the kind of run alone.  Its FAST_FILTER is the one place this workflow writes that rule
(Dispatch issue OSSV-737, R6 and R10):

- A pull request of this repository, whatever its base, is a fast filter: it starts the fast jobs
  alone.  Those are plan, lint, lps_pin, stream_alone_tests and
  stream_whole_tree_tests, each by the rule it has at main.  No slow job starts.
- A merge queue group, a push to main that no merge queue run checked, and a pull request of
  theorem-labs/oss-verify-proofs, whose main merges with no queue, start every slow job whole, where
  the head tree holds its suite.
- A push to main whose every commit a merge queue run checked starts nothing: queue_run skips the
  plan job and every job after it ("A push to main that merge queue runs checked").

The slow jobs are the test jobs over 5 billed minutes at p90 on pull requests, with that p90:
whole_tree_lint (168), tests (147), made_from (63), stream_tools (49), enroll_publish_tests (28),
cluster_tests (22 a leg), controls (20) and stream_outside_tests (15).  The jobs that check the change's
own files keep their routing by what the change touches: public_rows, corpus_rows, outside_inputs,
gateway_scripts, check, check_route and check_route_restarts (with fetch-drafts and draft_ids, which
feed check and check_route), lps_pin and the archive jobs
(archive_head, archive_facts, archive_join, archive-drafts, archive_check and archive_check_base, by the plan's
archive step and archive_join's answers); cache_in_main runs on each push to main
alone, once lint passed or the plan was skipped; private_ids in a merge queue group alone, by the files of
the private-commit rule, its job and its route that the change touches (tools/publish/README.md, "The
private_ids job"); and gateway_model, which main's #2585 added, in a merge
queue group alone, after the plan: it checks the gateway's formal model through
gateway-model-group.yml, whose route job builds and checks it when the group changes what it
reads, and required judges it there.  outside_inputs,
which runs ledger-pins and the tools' tests that read a projects/<p>/project.yaml or a file of
analyses/failure-handlers/ the change touches, also starts in every run that
starts the slow jobs, as enroll_publish_tests, which holds those
tests, does.  unread_tables, the numeral-table ratchet of the fuzz targets the change touches, is a
fast job too: it runs after the plan on every pull request that is no draft and every merge queue group of the internal
repository, as before, and the fast filter does not stop it.  search_rows_rocq, the compiled rows'
test, is a slow job by the same rule, with no answer of its own: docs/checking.md, "search_rows_rocq:
when the job runs", gives its billed minutes.  So it
starts on stream_tools' answer, where the slow jobs run, and in any run of this repository whose
change moves release.yaml's images.checker (the plan's checker_repin, a path answer the fast filter
leaves as it is): a pull request of this repository runs it on a checker repin alone.  It waits for
the plan alone.  rekey, release_window, required and main-gate keep their routing.

THE TOOLS' TESTS.  Where the slow jobs run, three jobs run the tests of tools/ side by side, each on
its own answer of the plan: whole_tree_lint the whole-tree lint test alone, on 16 cores and the
whole tree; tests every other test of tools/oft/tests, on 4 cores; and enroll_publish_tests the
enrolment and the publishing tests, in four legs on 4 cores ("whole_tree_lint").  So every commit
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
opens: each fast job starts by the written rule it has at main, such as stream_fast's path rule.  A
pull request of this repository is a filter, not the check of record: the merge queue group of its
change, or of the pull request into main that brings its base there, runs every slow job whole on
the merged tree, and the queue takes out a change that fails one.

THE LEAN BASES.  A pull request into a base that carries its own pr.yml, such as the lean/* bases,
runs that file, which routes its own jobs: nothing in this section holds of such a run.

### The reach step: the controls and lps_pin

The controls are a slow job: `dune build @theories/default @tests/default` and tests/check.sh in the
checker image that release.yaml's images.checker names.  They run in every run that starts the slow
jobs, and on no pull request of this repository ("What runs where").  They read theories/, tests/,
toolchain/ and that image, and dune reads every dune, dune-project and dune-workspace file of the
tree, so a path rule for them would be as wide as the tree.

The model and the checker image every proof is checked against, and the change's theories/ written
against them: the lps_pin job.  It holds release.yaml's semantics.commit and
toolchain/checker.Dockerfile's LPS_TREE_SHA256 to one hash of the model's files, verifies the build
attestation of the image release.yaml's images.checker names, and compiles theories/ in that image;
it verifies the attestation of the image images.runner names too, which every counterexample and
finding runs in.  theories/ is the statement core (OSSVerify.Core) every harness and every proof
requires, and the controls, the one other job that compiles it, skip a draft, as lint does:
#2360, a draft whose one change was theories/Premises.v written against LPS 727298f3, planned 0
units, skipped every build job and passed required and main-gate (run 42509915684, 2026-11-08;
Dispatch issue OSSV-440).  release.yaml and toolchain/ hold the pins themselves: a change to them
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

### The reach step: the cluster suites

The test files of dev/stream/bin/ that the stream_outside_tests and stream_alone_tests jobs leave
out because one process of them takes too long or once failed there
(dev/stream/tests/outside_tests.tsv), which the cluster_tests job runs instead, each in its own legs.
It is a slow job: where it runs ("What runs where"), every leg of every file the head tree holds
runs, and on a pull request of this repository none does.  pr.yml's table names each file and its
legs; dev/stream/tests/test_repo_checks.py holds the table to the rows of outside_tests.tsv that
leave their file to this job, and holds the imports of the files the legs run to the standard
library and pytest.
Every pytest run also reads dev/stream/conftest.py and pyproject.toml, with the pytest
dev/stream/uv.lock pins.  A row whose file is not in the tree runs nothing
(theorem-labs/oss-verify-proofs: the release cut removes dev/stream/).

THE LEGS.  test_ossv_job_cluster.py, the build-cluster runner's, runs the job tool and the
build-cluster runner of bin/ as subprocesses and loads both with importlib.  One process of it took
over 900 s, 79 of 119 cases done when CI stopped it on 2026-11-03 (the run of pull request 961).  In
run 41810453064 of pull request
1758 main's 213 cases took 3,145 s on the standard runner, 639, 769, 802 and 934 s in 4 legs (the
slowest 15.6 min), and in run 41814246039, 6 legs, 676, 549, 487, 675, 290 and 506 s (11.3 min, 58
billed minutes as for 4).  7 legs, the count pull request 2673 set: a case's leg is its place in
pytest's collection order (the file's classes in order, each class's cases by name) modulo the legs,
with places counted after cluster-leg.sh's `alone` cases are deselected (they run apart:
"cluster_tests"),
so slow cases can meet in one leg.  At 840 cases (pull request 2673 merged into main), 6 legs took
1,012, 1,714, 1,005, 880, 860 and 981 s of tests (the second leg in run 44467170290, the others in
run 44476267972, where the second passed the job's time-out, then 30 minutes, and was cancelled);
those runs' case times put the slowest of 7 legs at 1,047 s.  Those legs ran one process each on the
2-core runner, as the job did before Dispatch issue OSSV-737; each leg now runs its share over 4
processes on the 4-core runner (the cluster_tests job's `runs-on` says what that measured).
test_ossv_job_cluster_logs.py runs the build cluster's manager-route node-log recovery cases in 1 leg.
It loads test_ossv_job_cluster.py's fixtures by path without collecting its tests again, serves captured kubelet and
container-runtime answers through a loopback Logging API, and uses controlled clocks for the 90 s read budget.
test_ossv_n6.py, the N6 driver's, runs the N6 driver's cluster, pod and shard scripts, and the
build-cluster runner through a wrapper the driver takes as $OSSV_JOB (every case points that at a
stand-in, so the job tool is not read).  The driver runs the peaks reader for a unit's memory peak.
One case reads
dev/stream/docs/n6-sizing.md.  3 legs: its 425 cases took 631 s in one process on a loaded dev box;
on ubuntu-24.04 (run 45355675650 of pull request 3691, #3631's change into a branch at main's merge
of pull request 3486) the 3 legs' jobs took 222, 203 and 167 s, their test steps 200, 182 and 146 s.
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
it ran past the 900 s that tests/run_outside_tests.py gives one file (tests/outside_tests.tsv).  8
legs: with 3, one leg ran over the 600 s for one leg that round 9 of Dispatch issue OSSV-571 asks
for, in pull request 3361 (Dispatch issue OSSV-800, which took 4 legs) and in pull request 3923
(Dispatch issue OSSV-917), whose 1,218 cases took 511, 747 and 392 s in 3 legs on the build
cluster at a test commit of legion/OSSV-917 on 2026-11-27.  Their merge holds 1,553 cases, and its
6 legs took 612, 487, 639, 523, 557 and 714 s of tests at the merge of main into legion/OSSV-917 on
2026-11-28 (3,532 s in all), so 8 legs give each about 440 s.  Its real-Lean cases skip here, as CI
has no OSSV_TEST_LEAN.  Two cases read
dev/stream/docs/lean-build.md.  The table's shared-file imports src/ossv/rendered.py and its
package file src/ossv/__init__.py (Dispatch issue OSSV-668), which the cases copy beside their
bin/.

### The reach step: the made-from records

The made-from records, which the made_from job checks: that job runs the head's made_from.py --check
of each unit that this block names.  It is a slow job ("What runs where"): on a pull request of this
repository the block names no unit, and both of its lists are empty.  In every other run it puts
each unit whose head tree holds a made-from.tsv under its proofs/provenance/ in one of two lists:
strict where the change touches the unit's proofs/provenance/ or its images/dune, or can move every
record, and proofs only otherwise.  So exit 3 fails a merge queue group for the same units as
before Dispatch issue OSSV-737, and the group still checks every unit.

- made_from_units, the strict units: exit 3 of --check (the record names no path twice, and every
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

made_from is true when made_from_units names a unit.  The job runs on made_from true, or on a
made_from_proofs that is not empty when the plan's hold is none: so in a merge queue group and on
a push it runs whenever a unit has a record.  On a pull request of theorem-labs/oss-verify-proofs
without the label `check`, a run with proofs-only units alone does not start it, as before.
Wherever it runs, it also runs the tests of dev/licence/.  changed.txt lists both sides of a rename
and the path of a deletion, so a move between two units touches both.  A unit that the change
deletes, or whose two files it deletes, has nothing to check: the head tree holds no record of it,
so the block does not name it.

The block reads only changed.txt, ROUTED, BASE, whole and head/, so
tools/oft/tests/test_workflow_verdicts.py (MadeFromReachTest) runs its text alone.  It makes its
JSON with python, so that test needs no jq.

### stream_tools: the paths and lines of the change

The paths under dev/stream/ this change touches go to the stream_tools job, in this run's artifact
`stream-changed`, which the reach step writes whenever it answers stream_tools true; a change that
touches no path under dev/stream/ writes an empty list, which the checker reads as a change that
names no path of the tools tree.  An artifact and no job output: a change that brings dev/stream/
whole writes a row per file, and as an output that list became the environment of the job's step,
which failed to start ("Argument list too long", run 41439353720 of pull request 496, the first into
main).  `^"?dev/stream/` in the grep of the list: git quotes a path holding a '"', a '\' or a control
character whatever core.quotePath says, and a quoted line that did not match '^dev/stream/' used to
skip this job altogether while `required` stayed satisfied, which was widest for the worst names.

The stream_tools job then adds the lines: a `dev/stream/<path>:<start>-<end>` row per run of lines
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
stream_tools job instead.  Code that runs in the plan job could rewrite that job's outputs, which
GitHub reads from a file under RUNNER_TEMP when a step ends, and the base's tools that the steps
after it run, whatever variables are taken out of its environment (a stand-in did both:
tools/oft/tests/test_workflow_verdicts.py, PlanRunsNoChangeCodeTest).  The stream_tools job runs
the base's checker over the change's tree, so it works the lines out, from the base the plan
resolved, with that same one parser.  Its history holds the base (a pull request's merge commit has
it as its first parent, a merge queue group's base is main below the group, a push's `before` is
main below it); a base it does not hold, as after a force push, is fetched as that history was.  A
run with no base to compare with has no lines to write.  These two steps (the lines and the check),
and every step before them, run no code of the change: its tests and the steps after them do.

### lint: each check's own result

Four steps of the lint job judge the change on their own: the findings ledger, the strip check,
lint by the base's rules, and the name scan of the files of the release tree the change adds or
changes (the base's ossv-binscan; in a pull request's run and a merge queue group).  Each runs
after a failed one of them, so each reports its own result in one
run (Dispatch issue OSSV-737, R7).  Before, each had GitHub's implicit success(), and the first
failure skipped the rest: on pull request #3207 the scan step of run 44800748646 failed at
19:32:47Z on 54 zlib proof files, and the next three runs (44805092439, 44809036886 and
44816946864) failed "lint, by the base's rules" first and skipped the scan, which hid its failure
for hours.

Their `if:` is `!cancelled()` and the base step's success, and for the three after the step "the
left-out files lint reads" also that step's not failing.  Without the base a step can read nothing
and pass: the ledger exits 0 when base/ holds no tools/oft/ledger.py.  Lint's `if:` names the
left-out step because lint reads each changed file from the checkout: without that step, lint reads
none of the changed files that the checkout leaves out.  The scan does not pass a file unread: it
fetches from origin each blob it scans that the left-out step did not check out, and a blob that it
cannot fetch is UNKNOWN (exit 3).  The ledger comes before the left-out step, so its `if:`
does not name that step: GitHub gives no outcome for a step that has not run yet, and actionlint
refuses the id of a later step.  The left-out step itself runs after a failed ledger too, on the same
two terms, so that lint and the scan read the changed files it checks out.

The step "generated files equal their rendering" keeps the implicit success(), since it runs the
change's own tools for a maintainer's change to tools/: it runs only when every step before it
passed.  The job still fails when any step fails, and the check jobs need lint's
success, so no proof check starts for a change that any step refuses.

### tests

The tools' own tests, tools/oft/tests, in one pool of processes, one per group of a module's test
classes, part of a heavy class or class alone (tools/oft/tests/parallel.py; PARTS and GROUPS,
below), on every file but the proof libraries.  Their test of
this whole repository (test_this_repository_is_clean, which set this job's floor and its runner
while it ran here) is the whole_tree_lint job's, and the pool here lists it as skipped.  The
enrolment tests, which EnrollTools ran in one process (779 s on 16 cores, job 134244165864), and
the publishing tools' tests, which ran here after the pool in one process, are the
enroll_publish_tests job's, in a pool of the same kind (the pool here
leaves EnrollTools to it where tools/enroll/tests is in the tree: parallel.py says how).  This job
starts in every run that starts the slow jobs, beside the whole_tree_lint job, which runs the one
test the pool here skips, and beside enroll_publish_tests ("What runs where"); the required job's
collecting step wants it passed wherever the plan answers tests.

PARTS.  The pool runs by the weights of tools/oft/tests/class-times.tsv (`--weights`), as each leg
of enroll_publish_tests runs by its own file ("enroll_publish_tests", THE HEAVIEST CLASSES IN PARTS,
says how a class runs in parts, and when its row says `whole`): it starts the heaviest class first,
and runs each class that weighs more than 300 s in parts of a process each.  Why: Dispatch issue
OSSV-737's rehearsal cases (pull request #2869) grew oft.tests.test_workflow_verdicts.PrStepsTest
to 515.7, 686.6 and 505.1 s in runs 44915292609, 44915657764 and 44915666284 (2026-11-21, over the
tools' tests of #2869's head of 14:32Z), the longest class of the pool, which took 669.3, 890.1 and
657.6 s while its 401 classes summed 2,304-3,094 s over 4 processes; OSSV-276's architect asked that
this pool take weights as the legs do.  The file's rows were refreshed on 2026-11-22 from runs
45002038704, 45003739489 and 45003745021, after main's merge of #2907 (its header says which rows,
and why).  By those rows PrStepsTest ran in 3 parts of 269.3 s; dealt over the tree of pull request
#2869 that refreshed them, with no test run, the pool's 424 classes and parts summed 2,909.0 s,
about 727 s a process, longer than any of them (oft.tests.test_parallel.ToolsTestsPool had no row
and weighed the median of the rows, 1.4 s): the longest were the three parts of PrStepsTest and
test_keys.Plan (151.1 s).  Since main's merge of #4256 (Dispatch issue OSSV-1033) moved the
rehearsals out of PrStepsTest into classes of their own, its row is 3.5 s, timed alone in a
development pod on 2026-12-03 (Dispatch issue OSSV-737), no row weighs more than 300 s, and the pool
runs no class in parts.  None of PrStepsTest's tests reads what another of them writes: each makes
what it runs on (its repository, its work and output folders, its venvs) in a temporary folder of
its own, and the class has no setUpClass.  A weight decides only the order in which the pool starts
the classes, how many parts a class runs in and which classes share a process, never whether it
runs; a tree without the file runs the pool as before, each class whole and alone, and says so on
the pool's first line.  The file is refreshed from the logs of this job as "enroll_publish_tests",
THE WEIGHTS, says for that job's file.

GROUPS.  By the same weights the pool runs the classes of a module in groups of 300 s (parallel.py's
CAP) or less, a process each, as each leg of enroll_publish_tests does ("enroll_publish_tests", THE
CLASSES OF A MODULE IN GROUPS, says how, and what keeps a class out of a group).  Why: each process
pays Python's start, the imports and its module's setUpModule, and a group pays them once for all
its classes.  Measured in a development pod (Dispatch issue OSSV-737), test_generate's 22 small
classes took 76.1 s in a process each and 59.4 s in one process, and test_disclosure's 12 took 30.0
and 20.4 s.  OSSV-276's architect approved groups as a departure of the same kind as the parts: the
same tests run, with the same outcomes, and only the unit of the pool changes.  At first a group held
only classes under 10 s.  On 2026-11-22 the architect chose this layout, groups of every class that
can be in one (Dispatch issue OSSV-737).  Dealt over the tree of pull request #2869 that made that
change, with no test run, the pool's 424 classes and parts (422 classes) are 72 units, where groups
of only the classes under 10 s made 110: 54 groups of 406 classes (1,951.9 s), 15 classes alone and
the three parts of PrStepsTest (269.3 s each), which are still the longest units.  The heaviest
group is test_workflow_verdicts' 47 classes (248.9 s).  Measured on CI (Dispatch issue OSSV-737): in
five scratch runs on 2026-11-22 of a change into main that starts this job and enroll_publish_tests
(runs 45036283727, 45036283893, 45036285143, 45036285527 and 45036291967), at p90, with the waits
for a runner left out, this job ended 13.20 minutes after lint.  In each of the five runs this job
failed only on test_parallel's checks of the 10 s rule, which this change replaces.  Those runs
billed about what runs of the groups of only the classes under 10 s billed: five runs a side cannot
tell the two apart, since the runners' speed moves a run's billed minutes more than the layout does.

RUNNER.  4 cores, the size measured in Dispatch issue OSSV-737's scratch runs (a full pool costs the
same or less per core-minute on a larger runner): there the pool took 591-648 s, and the job ended
10.4-11.3 minutes after lint at 22-24 billed minutes; on the 2-core runner the job took 11.8-19.5
minutes, as fast as its runner was; 8 processes on 4 cores (--jobs 8) were no faster.  These tests
never take the 16-core runner: the whole_tree_lint job beside this one runs the whole-tree lint test
alone.

TIME-OUT.  30 minutes, over twice the slowest of those runs (11.3 minutes): a class that hangs costs
at most 60 billed minutes here (a 4-core minute bills as two), where a time-out of 60 minutes would
cost 120.

Every file but the proof libraries, as plan checks out: proofs/<p>/<h>/lib/ (in the per-project
layout projects/<p>/<h>/proofs/lib/) is 4.56 GB of the tree's 4.66 GB, and with the whole-tree lint
test skipped (the whole_tree_lint job runs it, on the whole tree) no test reads under it (the tests
read tools/, .github/, the contributor skill files, release.yaml and
dev/stream/data/corpus-checks.tsv, which pack.cluster_checks reads). Measured: the same 653 tests
run and pass either way, and the checkout takes 3-4 s (95 MB, 12,074 files) against 89-116 s for the
whole tree (4.5 GB, 71,119 files), or 5-7 s against 8.2-8.9 minutes for a proofs/ branch's.  A file
under lib/ is not on disk, so a test that opened one would fail, not pass on bytes it never read.

### whole_tree_lint

The tools' test of this whole repository, test_this_repository_is_clean
(tools/oft/tests/test_lint.py, Clean), which lints every file of the tree with the change's own
tools, and no other test: the job runs it by its id from tools/ of the whole checkout (`python
oft/tests/outcome_record.py oft.tests.test_lint.Clean.test_this_repository_is_clean`, with
OFT_SKIP_REPOSITORY_LINT=0 and its bytecode under PYTHONPYCACHEPREFIX: "Python's bytecode").  The
runner is outcome_record.py's, which the tests job's pool runs each class with, so that the log
gives the test's outcome and its seconds, as the pool's log gives them for every other test.  A job
of its own, so that no other test of the tools takes the 16-core runner or the whole checkout with
it.

WHERE IT RUNS.  In every run that starts the slow jobs (plan's `repository_lint`; "What runs
where"): a merge queue group, a push to main that no merge queue run checked, and every pull
request of theorem-labs/oss-verify-proofs, whose main merges with no queue.  So every commit
that reaches a main is read by a whole-tree lint with the change's own tools, which is the check of
record, before it lands there.  It does NOT run on a pull request of this repository: the
group's own run is that check, and a change that breaks the whole-tree lint fails the
group and takes the head out of the queue (tools/oft/tests/test_lint.py, TestsJobCheckout).  Run on
those pull requests too, it took the 16-core runner in 69 of the 74 `tests` jobs of the 284
pull-request runs created 2026-11-03 17:00-20:42Z, US$61.03 of that job's US$61.32, a median of 24.5
minutes against 9.5 on the standard runner; job 126172236153 spent 813 s of its 28.2 minutes in the
whole-tree checkout and 871 s in the tests.  The runner: 16 cores, as the lint job takes for a
whole-tree lint, since the test lints every file of the tree over one process per CPU
(test_lint.Clean took 718 s on 16 cores in job 134244165864).

BESIDE IT.  The tests and enroll_publish_tests jobs start on their own answers of the plan, which
the reach step gives wherever it starts this job, so in every run that starts the slow jobs the
three run side by side, and the required job wants each of them passed there.  This is step 1 of
Dispatch issue OSSV-737's design, which OSSV-276's architect chose on 2026-11-23: 16 cores for the
whole-tree lint alone, and every other test of the tools on 4 cores. Apart from the base's one-file
guard checkout described above, this job takes only the whole subject tree. The reviewed ofts and
the base's tools/oft are the publishing tools' tests', which run in enroll_publish_tests alone.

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
MODULE IN GROUPS, below), dealt to four legs (FOUR LEGS, below), and each leg's run of
tools/enroll/tests reports EnrollTools's one test, which the tests job leaves to it, in place of the
leg's classes there.  A job of its own beside the tests job, so that each pool fills
its runner (the tools' own tests and these are about 28 and 27 core-minutes: Dispatch issue
OSSV-737).  It is a slow job: it starts in every run that starts the slow jobs, where the tree has
either folder, beside the tests and whole_tree_lint jobs, and on no pull request of this repository
("What runs where").

One pool over the folders the tree has, run from the repository root: the pool runs each folder
from its own working directory, as `python -m unittest discover -s tools/<folder>/tests` runs from
there, and PYTHONPATH lets -m find tools/oft/tests/parallel.py.  The publishing tools' tests get the
reviewed ofts and the pull request head's tools/oft, which the step `reviewed` fetches, and the
checkout of the base's tools/oft.  A tree with neither folder fails: the plan started the job for
one of them, and a pool of nothing is no pass.

THE CHECKOUT AND ITS HISTORY.  The tests job's checkout, every file but the proof libraries and
blobless, as plan checks out, but with the token kept and this commit's whole history.
test_assets, test_facts and test_go of tools/enroll/tests read assets.py and facts.py as older
commits had them (`git cat-file blob <commit>:<path>`, in test_assets' packer_at and test_facts'
facts_source_at), and skip where git cannot give them; three of those commits are in main's
history, and one is not.  In merge group run 45647686376, whose checkout of head/ was one commit
with no token, 7 of them skipped so ("<commit> is not in this checkout: fatal: could not read
Username for 'https://github.com'"), where main's tests job had run them out of main's object
store.  So the job runs stream_outside_tests' step "this commit's whole history, and no other
branch's", the same step ("stream_outside_tests" says what it fetches), before the tests, and the
checkout keeps its token for that fetch and for git's lazy fetches as a test reads: the old blobs,
and the one commit outside main's history with its own history.  The job's grant is `contents:
read` on this repository alone, and its GIT_TERMINAL_PROMPT=0 makes the step's fetch fail, not
wait, where no credential serves (stream_tools' env says why).  The change's own code runs in this
job, so it can use the token, as in stream_tools.  Measured in a pod on 2026-11-25, on a depth-1
blobless clone of main as actions/checkout makes it: the clone took 7 s (11 MB of .git), the step's
fetch 10 s (47 MB), `git cat-file blob` 0-1 s for each of the three commits in main's history, and
8 s for the one outside it (a lazy fetch of that commit and its history, 32 MB more); without a
credential each of these fails with "could not read Username", the skip above.  On a runner,
main's stream_tools step of that name, the same fetch and then one of a tag, took 6 s (job
139238452168 of merge group run 45622648121, 13:28:10Z to 13:28:16Z).

FOUR LEGS.  The job is a matrix of four legs, each on 4 cores, and each leg runs its share of the
one pool (`--leg K/4`; parallel.py says how): each discovers the same classes and deals them by
weight, the heaviest first, each to the leg whose share weighs least so far, so that the legs
together run each class, part of one and group of classes exactly once.  Each leg's log starts with
a line that says its share, a line that names each class the legs run in parts and one that names
each group.  required reads the matrix's one result, a success only when every leg passed, and its
failed-tests step names a failed leg `enroll_publish_tests (0)`, `enroll_publish_tests (1)`,
`enroll_publish_tests (2)` or `enroll_publish_tests (3)`.  Why: each routed test job but
whole_tree_lint is held to 14 minutes from lint's end at p90, and in six runs the one pool on 4
cores ended 13.33, 17.02, 14.38, 12.85, 13.32 and 10.77 minutes after lint (p90 17.02).
The pool is bound by the CPU: in run 44567945243 its test step took 954 s while its 232 classes
summed 3,654 s, and the two longest are test_verify.Project (51 tests, a median of 532 s) and
test_verify.Platform (42 tests, 485 s).  OSSV-276's architect chose two legs on 4 cores, the classes
dealt by their measured seconds, as the cluster_tests job's legs share out their files' cases.  The
change of Dispatch issue OSSV-892 (pull request #3311) adds about 1,640 s of test work to this job
(its run 47727418144, against run 47727397682 of main's tip), so that two legs could not keep the
job's longer leg within main's; that issue's spec (Design 13) gives such a change a third leg, and
its architect chose one.

THE HEAVIEST CLASSES IN PARTS.  A leg cannot end before its longest process.  After main's #3207,
test_verify.Platform (55 tests) took 796.3 and 906.6 s in runs 44887666045 and 44900606059, and the
leg that ran it took 14.5 and 16.45 minutes, while the classes of each of the two legs it then had
summed 1,219-2,176 s over its 4 processes.  So a leg runs each class that weighs more than
parallel.py's CAP, 300 s, in ceil(weight / 300) parts (never more parts than tests), each in a
process of its own: the class's test names, sorted, go round the parts; each part weighs its share
of the class's weight and is dealt as a class of its own; and each part's process loads only its own
tests, by their ids, so the module's and the class's fixtures (setUpModule, setUpClass and their
teardowns) run in each part's process, and each test sees what it saw in the class's one process.
OSSV-276's architect approved this departure from one process per test class.  The rows of this
job's weights file (THE WEIGHTS, below) were refreshed on 2026-11-22 from runs 45002038704,
45003739489 and 45003745021, after main's merge of #2907 (its header says which rows, and why).  By
those rows test_verify.Platform ran in 5 parts of 247.6 s and test_verify.Project in 3 of 253.9 s;
dealt to two legs over the tree of pull request #2869 that refreshed them, with no test run, they
held 129 and 128 classes and parts of 2,133.5 and 2,133.4 s, their longest units test_verify.Cut
(290.7 s) and test_dry_run.DryRun (286.9 s). Main's merge of #4397 (Dispatch issue OSSV-1034)
split the longest classes into classes that each end within 60 s alone. The rows of the classes
it split are the seconds of main's merge group run 47075617269 (job 144151070329, on
ubuntu-24.04-16core), and of a development pod for the enrolment tools' classes (the file's
header says which). The later 348.2 s row of test_gate_job_publicci.LintTestLeftOut, from scratch
run 49068294191, keeps every discovered case in the canonical class; the scheduler partitions it using that measured weight.
EnrollPublishLegs checks that every scheduled unit fits CAP, no oversized class is kept whole,
and every discovered test runs once on one leg, with the grouping and balance checks unchanged.
A class whose tests read what another of its tests writes (a class attribute, a
module global other than what setUpModule builds for every test to read, a file outside each test's
own folder) must keep its one process: the third field `whole` of its row keeps it whole, whatever
it weighs, and each leg's log names it, and why.  Neither test_verify class needs it: each test
builds its own case in its own folder (Base.make copies setUpModule's P0 and S0 before it changes
them), and neither class has a setUpClass.  The tests job's pool runs a class over the cap in parts
the same way, by a file of its own ("tests", PARTS).

THE CLASSES OF A MODULE IN GROUPS.  Each process pays Python's start, the imports and its module's
setUpModule (the tools' own tests' measure: "tests", GROUPS).  So a leg runs the classes of a module
of one folder in groups of parallel.py's CAP, 300 s, or less by the weights, a process each, and the
module's import and setUpModule run once a group.  A group weighs the sum of its classes' weights
and is dealt and started as a class of its own, and its process loads its tests by their ids, as a
part's does, so the module's setUpModule and tearDownModule run once in it and each class's
setUpClass and tearDownClass once.  A module unittest could not import, a class whose row says
`whole`, a part of a class and a class over CAP kept whole are never in a group.  A module with only
one class that can be in a group has no group: that class runs alone.  Where a module's classes that
can be in a group weigh more than CAP together, they form groups of CAP or less, in the order of
their names.  A group's header and progress line name it
`<module> (a group of n classes: <class>, ...)`; each of its tests still prints its own line with
its outcome, a failed test is named by its id, a group whose process wrote no report or ran fewer
tests than discovery found is named as a class is, the closing line counts each class of a group,
and EnrollTools's test counts each class of a group that failed.  A class whose tests need a
process of their own (they read what another class of the module left in the process, or must not
share one) needs the `whole` row, which keeps it out of a group too.  OSSV-276's architect approved
this departure, of the same kind as the parts: the same tests run, with the same outcomes, and only
the unit of the pool changes.  At first a group held only classes under 10 s.  On 2026-11-22 the
architect chose groups of every class that can be in one ("tests", GROUPS).  Dealt over the tree of
pull request #2869 that made that change, with no test run, the pool's 257 classes and parts (251
classes) are 51 units, where groups of only the classes under 10 s made 72: 34 groups of 240
classes (2,193.5 s), 9 classes alone and the 8 parts of test_verify's Platform and Project.  Dealt
to the two legs the job then had, they held 25 and 26 units, of 2,133.4 and 2,133.5 s, and each
leg's longest unit was a group: on leg 0, test_verify's 7 other classes (299.7 s), and on leg 1,
test_overlay's 6 classes (297.7 s).  Measured on CI in the same runs as the tests job's ("tests",
GROUPS): at p90, with the waits for a runner left out, those two legs ended 10.48 minutes after
lint.

THE WEIGHTS.  tools/publish/tests/class-times.tsv, which the step passes as `--weights`: each
class's seconds in this job, the median of six runs of it at #2869's head of 2026-11-19 15:05Z (its
header says which runs, which rows it left out, and which rows later runs set).  It is under
tools/publish/, which no release carries (it names the publishing tools' classes) and which
keys.NOT_THE_CHECKER leaves out of the checker key.  A class with no row (a new one) weighs the
median of the rows, 1.1 s, as tools/oft/proof-times.tsv counts a unit it does not list, and a tree
without the file deals every class one weight.  A weight decides only which leg runs a class, in how
many parts and which classes share a process, never whether it runs, so a stale file costs time and
no test.  Measured on a merge of main at its merge of #3118, the pool had 235 classes, 15 of them
with no row, and the job's two legs then held 118 and 117 classes of 1,310.5 s each.  To refresh
the file: from the logs of every leg of a few runs at
one commit, take each class's line `ok <seconds>s <class>`, which the pool prints as the class ends
(`FAIL` in place of `ok` for one that failed), and write one `<class><TAB><seconds>` row a class,
the median of its seconds over the runs, and the commit and the runs in the header.  A class run in
parts has a line `ok <seconds>s <class> (part i of n)` for each part, on either leg: its seconds in
a run are the sum of its parts' seconds (or its seconds run whole, where a run ran it whole).  A
class run in a group has no line of its own: the group's line, `ok <seconds>s <module> (a group of n
classes: <class>, ...)`, gives its classes' seconds together, so share them out over the group's
classes in proportion to their rows (or keep those rows), and measure a class alone with `python3 -B
-m unittest <class>` from its folder's working directory.  Keep the third field `whole` of a row
that has it.

### stream_tools: the runner and the time-out

4 cores, measured in Dispatch issue OSSV-737's scratch runs of a change to
the bin/ archive-dirs tool: the job ended 7.3-10.4 minutes after lint, at 16-22 billed
minutes; on the 2-core runner it took 11-18 minutes, at fewer billed minutes, but one of its three
runs of that change then ended 21.7 minutes after it started, past the 20 minutes at p90 that the
issue holds a run to; `-n 8` on 4 cores and `-n 6` on 2 were no faster than `-n auto` (one worker
per CPU: the tests are bound by the CPU).  With stream_outside_tests on 2 cores, that change's run
cost 31-37 billed minutes (38-39 at main's merge of #2849) and ended 16.2-17.9 minutes after it
started.

TIME-OUT.  30 minutes, about three times the slowest of those runs (10.4 minutes).  It was 75 while
the job held the outside tests (bin/'s and, at main since Dispatch issue OSSV-768, cloudbuild/'s;
lane/'s until Dispatch issue OSSV-665),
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
step's text is in `.github/scripts/pr/stream-tools-history.sh`.

And it checks out directories, not the tree: the working tree of this repository is 251,126
files, and writing it is what filled the runner in the run after the one above (`cannot create
directory at 'projects/spirv-tools/.../provenance': No space left on device`, in actions/checkout
itself).  This job reads dev/stream/ and nothing else, except for the files that its tests and tools
read:

- dev/stream/tests/test_repo_checks.py reads .github/workflows/pr.yml (this job's text among it);
- the Rust census tool of dev/stream/bin/ measures a binary with tools/enroll/ci/size.py, imported
  from the tree so that it measures exactly as the enrollment does, and its sizes-check, its selftest
  and their tests die where that file is not there (those tests run in stream_whole_tree_tests, whose
  checkout is this one);
- the counts step below imports each test file of dev/stream/bin/ that the stream_outside_tests and
  stream_alone_tests jobs run, and dev/stream/bin/test_held_match.py loads
  tools/publish/release_pins.py as it is imported;
- dev/stream/budgetwit-layer2/, layer 2 of tools/budgetwit's group census, and its tests import the
  census and the generator they test, tools/budgetwit (as the package tools.budgetwit, from the
  checkout's root); stream_outside_tests runs those tests, and its checkout takes tools/budgetwit too;
- the copy check takes its lexer (load_lexer, ROCQ), its opening-comment reader (opening_comments), its record
  row check (copy_sources_row_ok) and its constants (ADDRESS, the one mask of the hex addresses of a derived
  copy, SCRUB_LINE, WORD_KINDS, COMMENT_KIND, LISTING_KIND, SEPARATORS, COPY_SOURCES_HEADER, MODULE, PROGRAM,
  BUNDLE_TAG, APACHE_TAG, ANTHROPIC, LICENCE, PRINTED_ID, WHO, IMPORTS) from dev/licence/made_from.py, never a
  second copy of any, and its tests run the check on
  derived copies and load made_from.py to read the record the check writes; without dev/licence/
  each of those tests fails with FileNotFoundError.

Where one of these files is not there, its test fails, or its check stops in silence.  The files of
tools/oft/ and tools/publish/ that the tests of dev/stream/bin/ read as they run are in
stream_outside_tests' checkout, which names them.  So the cone is those directories (the
counts step's base worktree takes five of them): at internal pull request 2621, tools/oft is 192
files, 6.1 MB, tools/publish 61 files, 2.6 MB, and tools/enroll/ci 22 files, 0.5 MB; at internal
pull request 2632, tools/budgetwit is 51 files, 0.9 MB.  The checker's
baselines are objects, read by `git show`, and need no file in the working tree.

The filter makes this a promisor clone: every commit and tree of this branch, and only the blobs of
the directories.  Before any check runs, the checker fetches the blobs it will read and this
clone has not got (and the tag, when the step below could not fetch it) in one step, in batches of
1,000 ids, with the token the checkout persisted, and `contents: read` above is the whole of what
that token can do.  Its other git reads fetch nothing (git 2.45.0 and later, or a security build of
May 2024).  A check whose blobs it cannot fetch says DID NOT RUN, and the report names the file that
lists them and the command that fetches them.  The blobs are one per commit that wrote a
MANIFEST.tsv row (29 on this branch), one per manifest.d/ entry the record's history holds, and the
revisions of each imported file whose bytes differ from its row (39 such files on this branch, none
in a change that imports nothing).

### The shellcheck tarball in the Actions cache

The tool shellcheck, one of the four tools this job needs, is pinned as the other three are (the pins step,
after these three steps and the three wheel steps), by version and by the hash of the file that is unpacked,
except that it is not a Python package and so cannot come out of the lock: the official release tarball, checked
against its sha256 and put on PATH.  What stood here was `apt-get install -y -qq shellcheck`, so the version was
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

These three steps are written here and not in a composite action of their own, although this is the
one job that installs shellcheck, because a new file is dearer than it looks: a path under
.github/actions/ fails the lint of every pull request that adds it, since a pull request is judged
by the base's rules and the base's tools/oft/paths.py does not know that path; and a path under
tools/ moves keys.checker, which re-keys every unit and may merge only in an announced re-key window
(rule D11, the rekey job).  A second job that needs shellcheck is the point at which an action earns
one of those two prices.  The cache_in_main job keeps this entry in main's scope with copies of the
key step and of the step after the restore, which it runs on a miss alone and needs no shellcheck
from (tools/oft/tests/test_shellcheck_cache.py, WheelsJob, holds the copies to this text), and it saves the entry.

WHY THEY COME FIRST.  The three steps run before any code of the change runs in this job, so the
tarball is hashed, and shellcheck is on PATH, before the change can touch them (test_shellcheck_cache.py,
Structure, holds that order).  The install after them (and after the three steps that bring its wheels)
installs the `ci` group of the base's dev/stream/uv.lock (.github/scripts/pr/stream-tools-pins.sh exports
it with `uv export --project base/dev/stream`), and the lines and the check after it run the base's
checker, under base/dev/stream/bin/, over the change's tree: the change's own code first runs at the
collection of its tests, and then in its tests step ("stream_tools: the paths and lines of the
change").  No step of this job saves a cache entry: cache_in_main saves this one, and there the entry
is the one tarball that the step before the save hashed.

WHY A HIT IS STILL HASHED.  Anyone with read access to the repository can read a cache entry.  Only the
workflow files' cache-mode keeps a run of a pull request from saving one into that pull request's scope,
and a change can edit a workflow file, so a cache entry is not evidence of anything by itself.  The
sha256 is checked on every run, on a hit exactly as on a miss, and a hit whose bytes
do not match fails the job naming the entry rather than quietly downloading over it: the entry is
the only thing that could have put those bytes there, and a job that passed over it would hide a
cache nobody can trust.

ONE ENTRY, IN MAIN'S SCOPE.  A cache entry belongs to the ref that saved it, and a run reads its own
ref's scope, then its base branch's, then the default branch's. So the entry main keeps is the one
every pull request and every merge queue group restores.  Only the cache_in_main job saves it, in main's
scope, on each push to main ("cache_in_main" says why).  This job, as every other job of this workflow, may
only read the cache ("The trust boundary" says which jobs of which workflows may write it).  So after a
change to the pin, each run that asks for the new key misses and downloads the tarball from github.com,
until cache_in_main keeps the entry on the next push to main.  The entry is 2,560,674 B as GitHub stored
it (run 42599253138), against the repository's 10 GiB cap and the 2.43 GiB that pull request 2380's object
store leaves free, and GitHub drops an entry no run has read for 7 days, which cache_in_main then saves
again on the next push.

### stream_tools: the tests step

!cancelled(): a failure of the checker above must not hide this answer, and this step reads nothing
the checker writes.  The two were one `set -e` script until run 41359875763 (pull request 682): the
checker failed on 254 findings of its own, and the tests, which no run on this branch had yet
reached, did not run either.  One red with one cause hid a check with another purpose.  The job
still fails when the checker fails -- a failed step fails the job whatever runs after it, and
`required` reads the job's result (stream_tools=true needs `success`) -- so this shows both answers
and lets neither one excuse the other.  It does read what the install step above put there: without
pytest, pytest-xdist and the rest of the `ci` group the run fails on its imports or its arguments,
not on the tree.

--continue-on-collection-errors: ONE file that cannot be imported must not take the whole
directory's answer with it.  Without it pytest stops the session at collection -- `Interrupted: 1
error during collection` -- and runs nothing: 0 of 2,011 tests on 2026-11-09 (pull request 2422, run
42560175158) and 0 of 2,123 the next day (pull request 2434, run 42602367205), both for a test file
that imported numpy, which the `ci` group does not install.  The job was red both times, and the red
named the import, so the suite's own answer was given by nobody and every guard that lives in that
directory (test_outside_tests_listed.py, test_repo_checks.py, test_launchers.py, test_tree_root.py)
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

-n logical --dist loadgroup: one worker per CPU of the runner (pytest-xdist counts the logical CPUs
with psutil, and without it, as here, where the `ci` group installs no psutil, the CPUs this process
may run on; `-n auto` would count physical cores, fewer than a runner's CPUs, once psutil came in),
each test sent to whichever worker is free, except that the tests of one `xdist_group` all go to
one worker, one after another.  Four groups.  `whole_tree_run`: the seven tests of
test_repo_checks_whole_tree.py that read its session fixture of that name, one run of every check
over the whole repository (56.0 s in run 44038134305), which each worker that ran one of them would
run again.  `postgres`: test_ossv_find_meaning.py and test_ossv_find_embed.py, which both write the
job's Postgres service (`services:`, above), the first dropping its schema `public` per test, the
second making a server-wide role and taking an advisory lock.  `shared_tmp`: the four cases of
test_ossv_refusal_sweep_marks.py and the one of test_ossv_refusal_sweep_limits.py that run
pod/sweep.py, whose shared run uses the box's own /tmp and then removes each name new there that its
user owns: two such cases at once on two workers removed each other's names (Dispatch issue
OSSV-737: the three files that
test_planted_tmp_names_the_shared_run_may_not_remove_are_left_and_named plants were gone in
stream_tools jobs 137192239818 and 137192018366).  `tree_walk`: the two tests of
test_live_path_defaults.py and the two of test_live_search_service.py that walk every Python file of
the tree, whose parse test_live_path_defaults.py's parsed() keeps for its process (parsed() says
why), so that each worker that ran one of them would parse the tree again.  The groups hold only
under the pytest bound of dev/stream/pyproject.toml (its `dev` group says why).  Each worker has a
TMPDIR of its own (conftest.py's own_tmpdir, under the controller's: measured in the pod, and gone
after the run). One process ran this step in 1,172 s at the median and 1,804 s at p90 (pull requests
into main, 2026-11-16 to 17, Dispatch issue OSSV-737).

-rA: pytest's short summary names every case with its outcome, whatever worker ran it (PASSED,
SKIPPED with its reason, XFAIL, XPASS, ERROR and FAILED, and a subtest's SUBSKIPPED, SUBXFAIL and
SUBFAILED), and above it -rA prints what each passed case wrote, as pytest prints a failed case's.
So the log of each run is the record of each test's result, which Dispatch issue OSSV-737's check
c3 reads test by test (OSSV-276's architect made this part of that change on 2026-11-23).  A skip
is named with its reason: this step runs the database cases against the job's pgvector service,
and a case that skips there again is named in the log rather than counted alone (Dispatch issue
OSSV-686, R5).  -rA folds the skips into one line per location and reason (`SKIPPED [6]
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
lists, the two tests of this directory that read the whole tree, which the stream_whole_tree_tests
job runs instead ("stream_whole_tree_tests").

### stream_tools: the collected tests against the base's

The count of tests each directory collects, against the base's, which is the one number that tells a
suite that passed from a suite that never ran (dev/stream/tests/collected_counts.py says what it
reads and why). The base's count is read by running the head's program over the base's tree, so both
numbers are measured the same way rather than kept by hand anywhere.

The base is the base of this change, as the plan job's base step reads it: the first parent of the
merge commit GitHub built for a pull request, EVENT_BASE for a merge queue group or a push.  Its
commit and trees are already here -- the unshallow above fetched this commit's whole history with
`--filter=blob:none`, which keeps every commit and tree and no blob -- so this is a worktree of that
commit, cut to five of the seven paths this job checks out (not tools/enroll/ci or tools/budgetwit, which no
collection reads), exactly as the plan job takes the base it routes by.  A checkout of a promisor clone fetches
the blobs it is missing in one batch, which a path list of this program's own would not: cut to what
a collection reads, the base failed to import 17 modules, because `ossv.tree` walks up for a
directory holding manifest.d/ and there was none (measured, 2026-11-09, which is how the comparison
says it cannot read the base rather than counting a missing file as a deleted test).  A push that
made the branch has no base (EVENT_BASE all zeros): the counts are then printed against nothing, and
the import of every file is still checked.  This job's step `the base of this change, whose collected
tests the next step counts` has its text in `.github/scripts/pr/stream-tools-base-tree.sh`.

### stream_tools: the deployed layout

The defect no test of dev/stream/tests can hold: an entry point whose import form works where its
tests run and not in the layout it is deployed into.  A commit of #496 copied three files off the
box whole, and the box's copies use flat imports (such as `import ossv_statements`) of modules this
directory keeps in the package `ossv` (src/ossv/).  Every one of those files passed its tests,
because pytest reads `pythonpath = ["src"]` AND prepends each test file's own directory, so bin/ is
on the path there; and `python -m pytest dev/stream/tests` above never runs an entry point at all.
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

!cancelled(): a failure of the checker or of pytest above must not hide this answer, and this step
reads nothing either of them writes.  It does read what the install step above put there: without
`pyyaml` four subjects fail on `import yaml` inside src/ossv/statements.py, so a failed install is
read here as four layout failures.  The install step is pinned and hashed and fails loudly of
itself.

What this step does NOT cover: it runs each entry point from the source tree with src/ on the path,
so the package resolves at dev/stream/src/ossv.  On a box the package is installed into the tree's
own .venv (src/ossv/tools.py, install_package), and a module that finds files relative to its own
`__file__` resolves them inside site-packages there.  That defect killed the work-events loop for
31 hours on 2026-11-07..08 with this step green; dev/stream/tests/test_tree_root.py builds that
layout and is what holds it.

### stream_outside_tests

The test files of dev/stream/bin/, dev/stream/branch-refs/, dev/stream/budgetwit-layer2/ and
dev/stream/cloudbuild/ (dev/stream/tests/outside_tests.tsv), but its `alone` rows (stream_alone_tests, below), in
a job of their own beside stream_tools, which ran them after its own tests until Dispatch issue OSSV-737: the
step took 700 s at the median and 805 s at
p90 there (pull requests into main, 2026-11-16 to 17).  They read dev/stream/, .github/ and the
files of tools/oft/ and tools/publish/ that its checkout names, of this commit and its whole
history (below), the proofs clone below, and the `ci` group, which holds ruff; no row that runs
names shellcheck (a grep of the rows on 2026-11-18), so it is not fetched here.

The standard 2-core runner, with six files at once (the step's --jobs 6), measured in Dispatch issue
OSSV-737's scratch runs of a change to the bin/ archive-dirs tool: the job ended 10.6-12.6
minutes after lint, at 11-13 billed minutes; with two at once there (one per CPU) 17.6-18.1 minutes;
on 4 cores with four at once 10.4-10.9 minutes at 22 billed minutes.  Many of these files wait on
real time, not on a CPU, so three files per CPU fill the runner.

The job lasts as long as its slowest file, and one file of its rows runs over four processes for
that: dev/stream/bin/test_ossv_job.py, marked `xdist`, which tests/run_outside_tests.py runs as a
`pytest` row with `-n 4 --dist load` added, in the same pool (one of the six), for a file whose cases
wait on real time and share no state.  It was the job's slowest, 138 cases in 520-580 s in one
process.  A pilot OSSV-276's architect asked for ran it so: the job took 8.0 minutes and 8 billed
minutes (run 44508538486 and the bump after it), against 14.2 minutes and 15 billed at the same head
without (run 44508713860); in the pod the file passed under -n 4 --dist load, 137 passed and 1
skipped, in 266-270 s.

The checkout: this commit's dev/stream/, which holds the rows and their runner, .github/, and two
directories of tools/ for the files that the tests of dev/stream/bin/ and dev/stream/cloudbuild/
read out of the checkout:

- tools/publish/: bin/test_held_match.py reads all four of held-match-cases.tsv, withheld.yaml,
  private-harnesses.txt (these two through read_held) and release_pins.py, and
  bin/test_ossv_binscan_held.py reads held-match-cases.tsv (held_cases).  Without the table both
  fail, and without tools/publish/, 4 of the tests of test_held_match.py failed and 2 skipped (run
  42460746706 of internal pull request 2283, Dispatch issue OSSV-424);
  bin/test_ossv_gate_job_parity.py and cloudbuild/test_gate_job.py read gate-job, the publishing
  gate's job script;
- tools/oft/: bin/test_ossv_gate_release_internal.py reads release_tree.py, and skips its case
  without it; bin/test_ossv_gate_publish_child.py imports unitmodel.py and model.py with the files
  of tools/oft they import, and bin/test_ossv_cuts_key.py copies __init__.py, layout.py and
  unitmodel.py into the trees it stages (OSSV-769, OSSV-775).

The whole history of this commit, and no other branch's: dev/stream/bin/test_ossv_gate_withheld.py's
SixHolds reads what tools/publish/withheld.yaml listed before each of six hold commits, on this
checkout's first-parent history, and skips where the clone is shallow ("not a git checkout with its
whole history").  stream_tools ran that file after its own tests until Dispatch issue OSSV-737 moved
bin/'s tests here, with the history its step "this commit's whole history, and no other branch's"
fetched: main's stream_tools passed the file's 40 tests in merge group run 45622648121, and here 39
passed and SixHolds skipped, in the job of merge group run 45647686376 (job 139326821369), before
this job had the step.  The step is public_rows' of that name, in pr.yml's own text: one fetch of
this commit by name, commits and trees alone, then an error where the clone is still shallow
("stream_tools: the checkout" says why the history is this commit's alone, and not `fetch-depth:
0`).  It is not stream_tools' script, which also fetches the tag its checker's baselines start
from, and which this job would run only from one more checkout, of the base.  enroll_publish_tests
runs the same step.  main's stream_tools step of that name, the same fetch and then the tag's, took
6 s (job 139238452168 of merge group run 45622648121, 13:28:10Z to 13:28:16Z).  Apart from SixHolds,
no row runs git in this checkout (each makes repositories of its own, or reads other commits in the
proofs clone).

The head checkout keeps its token (`persist-credentials: true`, as stream_tools' and public_rows'
do), `contents: read` on this repository, for two fetches: the history step's, and the blobs git
fetches as a test reads them.  The filter and the cone fetch the blobs of the five directories at
this commit alone ("stream_tools: the checkout" says why the whole tree is not checked out, and what
tools/oft and tools/publish weigh); SixHolds reads withheld.yaml as it was before each hold commit,
versions the blobless clone does not hold, and git fetches each from origin, with this token.  The
change's own code runs in this job, so it can use the token: the grant is stream_tools' and the
proofs clone's below.  stream_alone_tests, which has no row now, keeps none.

The proofs clone, for the REVIEWED case of dev/stream/bin/test_ossv_gate_proof_split.py (Dispatch
issue OSSV-964, R6): the step "the commits of the reviewed ofts, and the blobs of their tools/oft"
fetches into it the commits whose tools/oft that case hashes.  A tree without that test file (a
released tree has no dev/stream/) runs neither that step nor the clone.

It is not the head checkout above, which holds one commit of this branch: the case reads other
commits.  The event's own commit at depth 1 with no blobs, and one file in its working tree.

The test files outside dev/stream/tests: bin/ holds about ninety, which nothing ran until Dispatch
issue OSSV-276, and one of them failed 23 of 24 on main after two changes of the tool it tests (#496
and #575) that nothing saw; cloudbuild/ holds test_gate_job.py, which nothing ran until Dispatch
issue OSSV-768; budgetwit-layer2/ holds the tests of layer 2 of tools/budgetwit's group census.
dev/stream/tests/outside_tests.tsv names every one of them and says how it runs, or why it does
not; tests/test_outside_tests_listed.py, in stream_tools' tests step, fails when a file is in no
row.  A case that needs gcloud skips, and -rA prints each case with its outcome and the place and
reason of each skip, and a file that collects nothing fails.  OSSV_GATE_REVIEWED_CLONE is the
proofs clone above, for the REVIEWED case of bin/test_ossv_gate_proof_split.py, which the step "the
commits of the reviewed ofts, and the blobs of their tools/oft" gives its commits, and empty in a
tree without that file, where neither step ran.  One process per file,
six at once (an `xdist` row's file over four more, its pytest-xdist processes, above):
three per CPU of the job's 2-core runner, since many files wait on real time (the job's `runs-on`
says what that measured); the script gives each the git identity a commit in a scratch repository
needs, which a runner has not got.

The proofs clone is outside head/, and the case reads it through OSSV_GATE_REVIEWED_CLONE.

No concurrency group of its own: the workflow's group (`pr-<number>`) already cancels a pull
request's run when a newer push comes, and this job with it; stream_tools' group
(`stream-tools-<number>`, cancel-in-progress) would make this job and stream_tools of one run cancel
each other.

### stream_alone_tests

The test files that dev/stream/tests/outside_tests.tsv marks `alone`, one at a time and with no
other test file beside them (tests/run_outside_tests.py --alone): a file that measures itself under
load.  There was one, dev/stream/bin/test_ossv_vm_quota_wait.py, which Dispatch issue OSSV-665 deletes
with the agent-VM tools, so the job has no row now: tests/run_outside_tests.py --alone then reports
`0 of 0 file(s) passed` and exits 0.  That file's case
QuotaWait::test_54_84_creates_at_once_lose_no_job_to_the_claims_compare_and_set started 84 creates at
once, each with a 30 s bound, and said that a busier machine loses more rounds.  Beside five other
files in stream_outside_tests (six at once on the 2-core runner) it failed in 1 of about 25 runs: in
run 44489676054 one create could not take the host's turn within its 30 s and ended "no room ...
after waiting 32 s".  Before Dispatch issue OSSV-737 it ran with no other file beside it, in 253 s
on the 2-core runner; its slowest measured run, beside others, took 380 s.  OSSV-276's architect
chose a job of its own over a looser bound, which would weaken what the case shows, and over running
the file alone inside stream_outside_tests, which would add about 4 minutes to that job's time.  It
costs about 5 billed minutes in each run that starts the stream tools' jobs.

It has stream_fast's condition, the rule stream_tools has at main, and the standard 2-core runner
the file ran on before.  Its checkout is stream_outside_tests' but for the token and the history
step, which that job's test of old commits needs and no row of this one does; so a row reads the
same files in either job.  Its wheel steps and install step are stream_tools', out of the same
cache entry.  No row it runs reads OSSV_GATE_REVIEWED_CLONE, so it makes no proofs clone and sets none of that
job's env.  25 minutes: the file's slowest run, 380 s, and the 900 s at which run_outside_tests.py
ends a file, with the setup steps besides (6.3 + 15 = 21.3 minutes).  required judges it by its own
condition ("required: the five jobs it judges by their conditions").

### stream_whole_tree_tests

The two tests of dev/stream/tests that read the whole tree, which the workflow's
STREAM_WHOLE_TREE_TESTS names: test_ossv_rust_census.py and test_ossv_unread_tables.py, which
stream_tools' tests step leaves out.  They read every file of .github/ (test_ossv_unread_tables.py)
and tools/enroll/ci/size.py ("stream_tools: the checkout"), so they run in a job of their own, a
fast one: on a pull request of this repository for a change under dev/stream/, under
tools/budgetwit/ or to one of the five files of tools/publish/ the stream tools' tests read, and in
every other run where the head tree holds dev/stream/ (the plan's `stream_fast`; "What runs where").
Dispatch issue OSSV-737's R10 asks
for this job.  In ten runs at #2869's head of 2026-11-22 11:05Z (attempt 1), it took 0.47 to 0.67
minutes, median 0.58, and billed 1 minute each.

The standard 2-core runner, after the plan as the other stream jobs.  The two files took 6.4 s
and 1.5 s in run 44994265394, and the steps before them are stream_alone_tests' (a
checkout, setup-python, the three wheel steps out of the same cache entry and the install), which took
16 s in that job of run 44966065209 (a cache hit); 10 minutes holds both, and a miss's download.  Its
checkout is stream_tools' directories, so that these tests read what they read there
("stream_tools: the checkout": the census tool measures a binary with tools/enroll/ci/size.py), one
commit with no history and no token kept, as stream_alone_tests' is, since no step of this job
fetches into it.  One pytest process over both files, with -rA --no-fold-skipped, as stream_tools'
tests step: the log names each test with its outcome, a skipped one on a line of its own, and
required names each failed one.  A file that
STREAM_WHOLE_TREE_TESTS names and the tree does not hold fails here (pytest finds no such file),
while stream_tools' `--ignore` of it is silent.  required judges it by its own answer
("required: the five jobs it judges by their conditions").

### cluster_tests

The test files of dev/stream/bin/ that stream_outside_tests and stream_alone_tests leave out
(dev/stream/tests/outside_tests.tsv): the build-cluster runner's and the Lean build's (one process of
each can take more than 900 s), the N6 driver's, and the build cluster's node-log recovery file (one leg).
Until this job nothing in CI ran the build-cluster runner's or the N6 driver's, and authors ran the
build-cluster runner's by hand in 6 build-cluster shards (pull request
1713); the stream_tools job ran the Lean build's until its one process took over 900 s.  The plan's
reach step names the legs, one {file, index,
count} each, from its cluster suites table (which says what each file reads, and why its count): only
the files whose paths, or this job, changed.  Every leg of a file collects the same cases, in
pytest's collection order, once, and keeps every count-th of them from its own index, so the legs
together run each case exactly once and no list of cases is kept anywhere to fall behind the file.
The leg's step says how it picks them inside its pytest run, how many processes run them
(PROCESSES), and which two cases run after them in a pytest process of their own, in one leg each.

4 cores, with the leg's cases over 4 processes (its step's PROCESSES), measured in three scratch
runs each of a change to dev/stream/bin/gcs_key.py, which starts every leg (Dispatch issue
OSSV-737): one process on the 2-core runner took 9.7-19.3 minutes a leg of the build-cluster runner's
file and 4.3-5.0 for the N6 driver's, 101-103 billed minutes for the seven legs then (the
build-cluster runner's file had 6); four on 4 cores 2.7-6.5 and 1.8-1.9 minutes, 66-70 billed.

From dev/stream, as tests/run_outside_tests.py runs a pytest row, so conftest.py points every
live-path default at /nonexistent/, with a git identity (the N6 cases commit in scratch
repositories, and a runner has none): GitHub Actions' own bot's, whose noreply address is the one
shape of address lint's private-data rule takes. One collection of the file a leg: the step writes a
pytest plugin, leg_share, to a directory of its own and loads it (that directory on PYTHONPATH, then
-p), and the plugin keeps the leg's cases in the pytest run that runs them.  The plugin's hook runs
last (trylast), so it sees the order `--collect-only -q` prints, after pytest's own
reordering of parametrized cases and after --deselect (dev/stream/conftest.py has no hook, and
pytest-xdist, the one plugin the `ci` group adds, only renames ids, under --dist loadgroup); it
keeps case i (from 0) when i % LEGS == LEG, reports the others to pytest as
deselected and prints how many it keeps. PROCESSES is how many processes run the leg's cases: 1 runs
them in pytest's own process, with no -n; a count above 1 runs them over that many pytest-xdist
workers (-n PROCESSES --dist load; the step above installs pytest-xdist with the rest of the `ci`
group).  Each worker collects the file itself and loads the plugin (xdist gives its workers the -p
options, sys.path and the environment), and so keeps the same cases, which are a function of the
order alone; xdist stops a run whose workers collect different cases.  It is 4, a worker per CPU of
the job's 4-core runner (its `runs-on` says what that measured).  The build-cluster runner's cases wait on
real time (one sleeps 3 s and expects a process still running, one expects 12 processes to pass
within 90 s), so a count above 1 was kept only once three runs of each file over it gave the same
outcomes as one process, but for two cases, which run alone. The cases that run alone (the step's
`alone`, each with why) pass in one process and fail under xdist (Dispatch issue OSSV-737's scratch
runs; OSSV-276's architect, Envoy message cbeb71d1): the xdist part deselects them by the same full
node ids (--deselect), and after it a plain pytest process (no -n) runs this leg's share of those of
its file, as the plugin keeps it over them (the one of index i, from 0, in the order `alone` names
them, when i % LEGS == LEG), so each runs in exactly one leg; a leg whose share holds none of them
has nothing to run there (pytest's exit 5), which is no failure.  Every leg of the file names all of
that file's ids to that run, so an id that names no case (a case renamed or removed) fails each of
them: pytest exits 4 on a node id it cannot find, where a --deselect of one is silent (both measured
in the pod with the lock's pytest 9.1.1).  Both parts run, and the leg fails when either does. A
collection that fails, or a leg left with no case in its xdist part (pytest's exit 5, which the
plugin names), fails the leg; -rA names each case with its outcome, a skipped one with its reason
("stream_tools: the tests step", -rA), and --durations=0 prints each case's time, which is what the
leg counts above were measured from.

The job's checkout is dev/stream/ and tools/oft/, one commit: the tests read their files of bin/,
conftest.py and pyproject.toml, and no history, and bin/test_ossv_n6.py copies __init__.py,
layout.py and unitmodel.py of tools/oft into the trees it stages (OSSV-769), and unitpaths.py,
names.py and shapes.py (OSSV-775; "The reach step: the
cluster suites").  It holds tools/oft/requirements.txt too, so bin/test_ossv_n6.py's case that
installs those pins from PyPI, by hash, for each image's Python runs here, in every merge queue
group, where required judges it (THE CASE, under "cache_in_main", says what fails it, what skips
it, and why that install may reach PyPI).  The leg's step runs
dev/stream/ci/cluster-leg.sh, which holds the plugin, the `alone` list and the runs above ("The size
of pr.yml").

### required: the five jobs it judges by their conditions

The five jobs the step that collects every job's result does not judge, each against the condition
that starts it: the guard each holds (the plan passed, and its hold is not `draft`: a draft skips all
five) and its own answer.  lint's result is no part of it: none of the five waits for lint, and the
collecting step fails a run whose lint failed (Dispatch issue OSSV-1029, P6).  whole_tree_lint: the
plan's `repository_lint`;
enroll_publish_tests: the plan's answer of that name, also where whole_tree_lint starts, since the
two run side by side (each job's `if:`);
stream_outside_tests: stream_tools, whose condition it has; stream_alone_tests and
stream_whole_tree_tests: stream_fast, the plan's answer for the two fast stream jobs.
A job its condition started fails this step when it failed, was skipped, was cancelled or left no
result, and a job its condition did not start fails it when it ran; the step names each such job.
The collecting step's two exits stay its own: a draft passes here into any base (that step passes it
into this main and fails it into any other base), and so does a push the merge queue checked, whose
plan and later jobs queue_run skipped (the step for such a push names the runs).  A plan that
failed, and an answer read here that is neither true nor false, fail this step, as they fail the
collecting step.

### required: each failed test

Each failed test of this run, and its job (Dispatch issue OSSV-737): the steps above name the jobs
that did not pass, and the tests that failed are in those jobs'
logs, which this step reads so that a red run names them in one place.  The test jobs write their
failed tests to their logs and nowhere else: a matrix leg's job outputs overwrite each other's, and
an artifact would take a step in every test job. So this job reads this run's own jobs, with the
job's token (actions: read, above), in two reads and no other: the list of this run attempt's jobs,
every page (one of the 60 newest pull request runs held 37 jobs, more than the API's default page of
30, and the fetch-drafts legs alone may be 256, more than a page of 100), and the log of each job or
matrix leg of that list that failed, by the id the list gives.  The parser is inline here, as the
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
main's required checks name it as well as main-gate;
[`tests/test_workflow_size.py`](tests/test_workflow_size.py) holds the two texts equal and runs them
(Dispatch issue OSSV-841).

To stay under the limit, each comment of pr.yml states its rule.  Where a comment names a
sub-heading, of this README or, on a `# why:` line, of docs/checking.md, that place holds the
reasons, the measurements and the history.  Scripts hold what pr.yml would otherwise write out more
than once or at length:

- the install of the `ci` group in stream_outside_tests, stream_alone_tests and
  stream_whole_tree_tests, one text for the three, is dev/stream/ci/install-ci-group.sh, which each
  job's install step runs, after the job's wheel steps;
- the script of a cluster_tests leg is dev/stream/ci/cluster-leg.sh, which the leg's step runs;
- the run text of each step that calls a file of .github/scripts/pr/ is that file: the step's whole
  `run:` is one call of the base's copy, `"$GITHUB_WORKSPACE/base/.github/scripts/pr/<file>"`
  (Dispatch issue OSSV-841; "The order of the jobs" says why the base's), but lint's step of the
  generated files, which chooses the base's or the head's copy of lint-render.sh (`lint` above);
  [`tests/test_pr_scripts.py`](tests/test_pr_scripts.py) holds each call to its shape.

The first two are under dev/stream/.  On a pull request of this repository a change to either
starts stream_alone_tests and stream_whole_tree_tests (the plan's `stream_fast`), and each run that
starts the slow jobs runs every job that calls them.  The steps before the jobs' installs are
pr.yml's own text or the base's copies of its scripts under .github/scripts/pr/, so no other code
of the change runs before the install.

YAML anchors and aliases, which GitHub reads in a workflow since 2025-09, are not used:
tools/oft/yamlio.py, the loader the tools and their tests read the workflows with, refuses every
alias, and it is a file of the checker (OSSV-276's architect, 2026-11-19).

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

    cd tools && python3 -B -m oft.tests.parallel [--jobs N] [--leg K/N] [--weights FILE] [FOLDER ...]

With `--start DIR`, it runs the tests under DIR, as `python3 -B -m unittest
discover -s DIR` does.  The top-level directory is DIR, or the directory that
`--top` gives.  A relative DIR is read from the current directory.  The tests
run in the current directory, and their PYTHONPATH starts with the top-level
directory and `tools/`.  The classes with the most tests start first, so that a
long class does not start last and make the run longer:

    PYTHONPATH=tools python3 -B -m oft.tests.parallel --start DIR [--top DIR] [--jobs N]

Each `FOLDER` is a folder of tests under `tools/`, and the folders named run in
one pool: `oft/tests`, the default, and `enroll/tests` and `publish/tests`, the
tests of the enrolment scripts and of the publishing tools, which only the
internal repository has.  With `--weights FILE` the pool starts the classes by
their seconds in that file, the heaviest first, runs a class of more than
300 s in parts of a process each, and runs the other classes of a module in
groups of 300 s or less, a process each (but none whose row says `whole`).
`--leg K/N` runs leg K (from 0) of N legs: each leg discovers the same classes
and deals them to the legs by those seconds, so that the legs together run
each test once.  `pr.yml` runs the pool in two jobs, and the test of this
repository in a third:

- `tests`, on the 4-core runner: `oft/tests`, by the weights of
  `tools/oft/tests/class-times.tsv`, with `OFT_SKIP_REPOSITORY_LINT=1`, so
  the pool lists the test of this repository (`test_this_repository_is_clean`,
  above) as skipped;
- `enroll_publish_tests`, on the 4-core runner, in four legs (`--leg K/4`, by
  the weights of `tools/publish/tests/class-times.tsv`): `enroll/tests` and
  `publish/tests`;
- `whole_tree_lint`, on the 16-core runner with the whole tree: the test of
  this repository alone, by its id (`python oft/tests/outcome_record.py
  oft.tests.test_lint.Clean.test_this_repository_is_clean`), with no pool.
  Each runs without -B, with its bytecode under PYTHONPYCACHEPREFIX ("Python's
  bytecode").

The three start side by side in every run that starts `pr.yml`'s slow jobs
(a merge queue group, a push to main that no merge queue run checked, and a
pull request of theorem-labs/oss-verify-proofs), each over its whole suite
(`enroll_publish_tests` where the tree has either of its folders), and none
of them on a pull request of this repository, whose merge queue group runs
them.  Each job's comment in `pr.yml` says when the job starts, and the job's
sub-heading of "pr.yml's jobs, and why they run as they do", above, gives the
times measured on its runner.
