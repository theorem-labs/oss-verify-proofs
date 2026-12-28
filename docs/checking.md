# How a proof is checked

The verdict on a proof is one command, `oft check`, run in the checker image
that [release.yaml](../release.yaml) names (`images.checker`), or in the one
that a project or a harness names for its own model
([A project or a harness at its own model](#a-project-or-a-harness-at-its-own-model)).
Counterexamples run in the runner image that release.yaml names
(`images.runner`). This page says what that command does, which Rocq it
uses, how it audits axioms, and what CI runs.

## Rocq

The checker image holds the official Rocq 9.2.0 (opam packages `rocq-runtime`,
`rocq-core` and `rocq-stdlib` at 9.2.0), LPS at the commit of its model with
its `elf-snapshot` tool, and the libraries that LPS and the proofs use: stdpp
1.13.0, Flocq 4.2.2 and rocq-read-file 0.0.2. The commit of the model is the
one that release.yaml names (`semantics.commit`), or the one that a project or
a harness names for its own model. The image also holds dune and Python 3, and
the proof library `LinuxProcessSemantics.Common`
(LPS's `theories/Common`) that the LPS package installs, with its tactics
(`StepTac`, `SymTac`, `flia2` of `LiaFast` and `cert_refl` of `CertRefl`)
([toolchain/checker.Dockerfile](../toolchain/checker.Dockerfile),
[toolchain/lps-core.paths](../toolchain/lps-core.paths)). The base
image is pinned by digest, the Rocq opam repository by commit, every opam
package by version and checksum, and the LPS files by a hash over them. The
Ubuntu packages that the image installs (libgmp-dev, pkg-config, m4, python3
and time) are not pinned.

The proofs load their libraries with plain `Require`. The kernel checks every
term as `rocq compile` builds it.

## What `oft check` does

For each harness that it checks, `oft check`:

1. checks every binary against its SHA-256 in `harness.yaml`;
2. builds the memory images from the ELF files, then `Images.v`,
   `Statements.v` and `Characterise.v`, and the harness's `Symbols.v` and
   shape files (`shape/*.v`) when it has them. For a fuzz target whose halts statements
   split at the counting bit, `Statements.v` also imports that target's
   `ScriptedShapes.v`.
3. builds the harness's proof library,
   `projects/<project>/<harness>/proofs/lib/`, if it has one (once), with dune
   from the `lib/dune` file that `oft generate` writes, and refuses a library
   with any other build file. When the harness's proofs folder holds the file
   `uses-common`, its proofs and its library depend on the shared proof
   library `common/` (`OSSVerify.Common`), whose files dune builds as a proof
   requires them; `oft check` refuses that file unless a `.v` file of the
   proofs folder requires a module of `OSSVerify.Common` as
   `From OSSVerify.Common Require ...` or `Require OSSVerify.Common.<module>`
   does, refuses such a file without it (`oft lint` refuses both too), and
   refuses `common/` unless it holds a `.v` file, `common/dune` is exactly
   what `oft generate` writes (it writes that file, and the library's package
   in `dune-project`, only while `common/` holds a `.v` file), `common/` holds
   no other build file and no symbolic link, and each
   `.v` file of it passes the scan that lint's `proofs` rule makes of a proof
   (`tools/oft/proofrule.py`: no plugin, no `Load`, no `Redirect`, no
   `Extraction` to a file, and the rest of that scan). Then dune
   builds the harness's proof
   directories, once, with an empty dune cache of their own, so every check
   compiles each proof from its `.v` files; a `rocq compile` that dune ran
   with a flag that `oft generate`'s dune file does not give refuses them.
   In CI this runs under `docker run --network none`, so it has no network;
4. compiles, with every warning off (`rocq compile -w -all`), a wrapper that it
   writes itself, against the `.vo` files that dune built; it compiles no file
   of the proof itself. The wrapper gives the proof's theorem the type of the
   statement, and has `Print Assumptions` write what the result assumes into
   a file of its own, `assumptions.out`:

       (* written by oft check; never supplied by a pull request *)
       From Stdlib Require Import QArith.
       Require OSSVerify.zlib.checksum_fuzzer.Statements.
       Require OSSVerify.Proofs.zlib.checksum_fuzzer.plain_halts.Proof.
       Definition certified : OSSVerify.zlib.checksum_fuzzer.Statements.plain_halts
         := OSSVerify.Proofs.zlib.checksum_fuzzer.plain_halts.Proof.plain_halts_holds.
       Set Printing Fully Qualified.
       Redirect "assumptions" Print Assumptions certified.

   A proof of any other statement does not type-check. The proof and its
   library are built from their `.v` files only, against the statements that
   `oft check` built, so a proof written against an edited statement does not
   type-check either;
5. audits `assumptions.out` (below). It never reads what the compile printed,
   so a note that a proof makes Rocq print while the wrapper compiles cannot
   reach the audit. Turning the warnings off only keeps the compile's log
   quiet; a proof can turn them on again, and the audit does not depend on it.

By default, `oft check` also runs each counterexample under qemu-riscv64. The
checker image has no qemu, so CI runs `--parts statements,proofs` in the
checker image, with `lemmas` too for a whole program that lists its top
lemmas, and `--parts counterexamples` in the runner image.

In CI, `oft lint`, `oft plan` and `oft check` always run from the base branch
of a pull request, never from the pull request. The statements also come from
the base branch, except in a release pull request, which changes the facts on
purpose ([pr.yml](../.github/workflows/pr.yml)). The proofs come from the pull
request, and so does the model that a whole program may name
(`dev/gateway-model/theories/`, below).

### A whole program

A whole program ([facts.md](facts.md#a-whole-program)) is checked in the same
steps. It may hold no statement. Then the part `statements` builds its images,
and its `Symbols.v` and its shape files when it has them, and it defines no
statement. Its line says how many shape files it compiled:

    projects/<project>/<harness>: statement side compiled (its images and symbols, and its 3 shape files); no statement is listed, so none is defined; <n> rules run, <m> under theories/

The plan gives a whole program a build part also when it has no statement.
Its proof library may list top lemmas, which the part `lemmas` checks, and it
may name the model as a dependency (below).

### A whole program's top lemmas

A whole program's proof library lists its top lemmas in
`proofs/lib/top-lemmas.txt`
([facts.md](facts.md#a-whole-programs-proof-library)). A lemma of the library
states no claim, and maybe no proof of a statement uses it yet. The part
`lemmas` checks each listed lemma all the same, whether the unit has
statements or not:

1. It reads the list. A line that the rules of the list refuse fails the
   part, before anything compiles.
2. It builds the proof library, as the part `proofs` does (step 3 above).
3. For each module that the list names, it writes a wrapper of its own and
   compiles it with `rocq compile -w -all`, against the library and the
   statements that dune built. The wrapper requires the module. Then it has
   one line for each lemma of that module, in the order of the list, which
   has `Print Assumptions` write what the lemma assumes into a file of its
   own:

       Require OSSVerify.Proofs.toy.prog.lib.Closed.
       Set Printing Fully Qualified.
       Redirect "oss980_closed" Print Assumptions OSSVerify.Proofs.toy.prog.lib.Closed.oss980_closed.
       (* written by oft check; never supplied by a pull request: one lemma a line above *)

4. It audits what `Print Assumptions` wrote for each lemma, with
   `wrapper_assumptions` and the allowed list, as step 5 audits a proof. It
   also refuses a lemma that is among its own axioms: an `Axiom`, a
   `Parameter`, or a lemma that ends in `Admitted`. So a lemma passes only
   when the library defines it, its proof ends in `Qed` or `Defined`, and it
   assumes only allowed axioms.

The part names each lemma as the list names it, `<module>.<lemma>`. Each
lemma that passes gets a line:

    projects/<project>/<harness>/proofs/lib/top-lemmas.txt: Closed.oss980_closed: assumptions: closed under the global context

For a lemma that assumes allowed axioms, the line gives their count. When a
lemma fails, the part fails: its line starts with `FAIL lemmas: `, and it
gives one line for each lemma that fails, which names the lemma and says why.
A wrapper that does not compile fails the lemma of the line of Rocq's first
error, for example a name that the library does not define. The part does not
read the lemmas after that line of the same wrapper, and it names them.

Without `--parts`, `oft check` checks each of statements, proofs,
counterexamples and lemmas that the unit has. `--parts lemmas` fails a unit
with no list. A fuzz target has no list (lint refuses one), so the part never
runs for a fuzz target. `oft check --rocqchk` also re-checks the library
modules that the list names ([below](#rocqchk)). CI runs the part for each
unit of the plan's `lemma_units` ([below](#what-ci-runs)). In Theorem Labs'
internal repository, the build cluster's unit driver and both release gates
run it too.

### The model as a dependency

A whole program may name the model gateway's formal model,
`dev/gateway-model/`, in `proofs/lib/dependencies.yaml`
([facts.md](facts.md#a-whole-programs-proof-library)). The Rocq files of the
model are in `dev/gateway-model/theories/`, and its own build script compiles
them as the theory `GatewayModel`. For a unit that names the model:

- `oft generate` lists `GatewayModel` in the theories of the unit's
  `lib/dune` and of the `dune` file of each of its proofs. It lists it in the
  `dune` file of the statement theory when the unit has shape files or an
  `until-stopped` statement.
- Before it builds the unit, `oft check` writes the dune file of the model,
  `dev/gateway-model/theories/dune`. It renders the file from the block
  `model` of [templates/proof-dune.tmpl](../tools/oft/templates/proof-dune.tmpl):

      (rocq.theory
       (name GatewayModel)
       (package rocq-<opam_stem>-core)
       (flags :standard -w -register-all,+comment-terminator-in-string)
       (theories Stdlib Flocq)
       (modules :standard \ Extract))

  So dune builds only the modules of the model that the files of the unit
  require, with the flags of the model's build script. It never builds
  `Extract.v`, which runs `Extraction` and writes a file. Lint (its rule
  `dependencies`) scans each other module of the model as it scans a proof
  file, so a module that a check builds declares no axiom, loads no ML
  module, reads or writes no file and changes no load path.
- `oft check` writes the dune file of the model as it writes
  `proofs/lib/dune`, but it never keeps it. `proofs/lib/dune` is tracked:
  `oft generate` renders it, and the tree holds it. The dune file of the model
  is not tracked: `.gitignore` names it, and the content key refuses a tracked
  dune file that declares `GatewayModel` (`keys.check_hand_dune`). The model
  keeps no dune file of its own.
- Each wrapper that `oft check` compiles for the unit gets
  `-Q _build/default/dev/gateway-model/theories GatewayModel` on its load
  path.
- The content key of the unit's build holds the component
  `dependency:dev/gateway-model`: the id of `dev/gateway-model/theories/`,
  read at the commit whose proofs it checks. The view of the build holds that
  folder too. A change to any other file of `dev/gateway-model/`, such as its
  tests or its build script, moves no key.

For every unit that does not name the model, no key and no view holds a file
of `dev/gateway-model/`, and no check opens it.

## Axioms

[toolchain/allowed-axioms.txt](../toolchain/allowed-axioms.txt) lists every
axiom that a proof may use:

- the primitive 63-bit integers, arrays and strings of Rocq, and the axioms
  that specify them (`Corelib.Numbers.Cyclic.Int63.*`, `Corelib.Array.*`,
  `Corelib.Strings.*`);
- six axioms of the standard library: `Classical_Prop.classic`,
  `FunctionalExtensionality.functional_extensionality_dep`,
  `IndefiniteDescription.constructive_indefinite_description`,
  `PropExtensionality.propositional_extensionality`, and
  `ClassicalDedekindReals.sig_forall_dec` and `sig_not_dec`.

The audit is the function `wrapper_assumptions` in
[tools/oft/check.py](../tools/oft/check.py), about 30 lines of Python. It reads
what `Print Assumptions` wrote for the wrapper, and nothing else:

- Nothing is assumed only when that is exactly the one line "Closed under the
  global context". An axiom's printed type can hold that line too.
- Otherwise it must be a list of assumptions from its first line on, and each
  entry under "Axioms:" must be a name in the allowed list.
- Everything else is refused: an inductive type assumed positive, a fixpoint
  assumed guarded, an unsafe universe hierarchy, definitional UIP, a change to
  the logic, and output that it cannot read.

A proof may not declare an `Axiom` or a `Parameter` (but the field of a sealed
tie that [proving.md](proving.md) describes) or end in `Admitted`, nor declare
an axiom another way: `Declare Instance`, `Declare Module`, or a
`Variable`, `Hypothesis` or `Context` outside a Section. It may not carry a
`deprecated` or `warn` attribute, whose note Rocq prints wherever the theorem
is used, or go back in the file with `Reset`. `oft lint` refuses these on
sight. An `Admitted` lemma is an axiom, so the audit would refuse a proof that
uses one in any case, and it refuses every one of these axioms too.
`oft lint` also refuses library or sealed module types in `Include`,
`Module Type` sentences holding `:=` and sentences holding `<+`, by the
whole-sentence rule in [proving.md](proving.md).

## `rocqchk`

`rocqchk` is not part of the verdict, and CI does not run it. `oft check
--rocqchk` adds it as an independent second check of the compiled libraries:
`rocqchk -o -bytecode-compiler no`, once per harness over its statements,
once per harness over the wrappers of all its proofs and their closure, and
once per whole program over the library modules its list of top lemmas names
(`lib/top-lemmas.txt`) and their closure, with every axiom that it reports
checked against the allowed list. Without its
bytecode machine, `rocqchk` checks every `vm_compute` by reduction, which can
take hours for the proofs of one harness. With the bytecode machine on,
`rocqchk` 9.2.0 refuses every library that holds a
primitive string, and it runs the bytecode stored in each compiled file instead
of compiling it from the checked terms. Both problems are fixed upstream after
9.2.0 ([rocq-prover/rocq#22361](https://github.com/rocq-prover/rocq/pull/22361),
[#22353](https://github.com/rocq-prover/rocq/pull/22353)).

## Stack size

Rocq recurses on the system stack, and large proof terms overflow the usual
8 MiB. So before the `statements` and `proofs` parts, `oft check` sets the
stack's soft limit, which every `rocq`, `rocqchk` and `dune` it starts
inherits, to the smaller of the hard limit and 2 GiB. An unlimited hard limit
counts as infinite, so the soft limit is always finite: glibc gives each new
thread a stack of the soft limit's size, and a soft limit far above the
memory stops `dune` and `zstd` from starting their threads. This changes where
the kernel runs, not what it checks.

`oft check` refuses no hard limit. Below 2 GiB it runs with soft = hard. A
runtime can also give less stack than the limit says: gVisor, the build
pool's runtime, gives 8 MiB when the limit reads unlimited, and about 128 MiB
under a limit of 1 GiB or more. So `oft check` measures the stack it got, with a small
C program (`tools/oft/stackprobe.c`, compiled with `cc`, which the checker
image has), and prints it before it checks anything:

    stack: 127 MiB usable (soft 2147483648, hard unlimited; started with soft 8388608, hard unlimited; runtime gvisor)

The limits are in bytes. "runtime" is `gvisor` when the kernel's release name
holds `gvisor`, the gate's own test, and `linux` otherwise; it only labels the
line, and the measured stack is what counts. Without `cc` the line says
`not measured (no cc on PATH)` in place of the size.

A step that runs out of stack (Rocq's `Error: Stack overflow.`, or a crash
with SIGSEGV) fails with the stack it had, apart from a proof that does not
compile:

    FAIL projects/zlib/checksum_fuzzer/proofs/plain_halts: projects/zlib/checksum_fuzzer/proofs/plain_halts: stack exhausted at 7 MiB (see .../zlib.checksum_fuzzer.proofs.dune.log)

Such a failure is about the machine, not the proof: check it again where the
stack is larger.

Without `--ulimit`, a container gets its stack limit from the Docker services
that start it. On a host with systemd, these services usually get it from
systemd's `DefaultLimitSTACK`. `docker run --ulimit stack=-1:-1` gives the
container an unlimited hard limit, whatever the host sets, so the check gets
its 2 GiB. The commands in
[proving.md](proving.md#checking-a-proof-locally) and
[adding-a-proof.md](adding-a-proof.md#steps) pass it.

Outside a container, `ulimit -Hs` shows the hard limit in KiB (2 GiB is
2097152). Only root can raise it.
[tests/check.sh](../tests/check.sh) sets its own limit for the controls,
which it compiles with `rocq compile` and not through `oft check`
(`ulimit -s unlimited`).

## What CI runs

| workflow | when | what |
|---|---|---|
| [release-check](../.github/workflows/release-check.yml) | each push to `main`, and on request | what the push changes. `oft plan` checks each part of each harness (its statements and proofs, its counterexamples, its findings) whose content key ([tools/oft/keys.py](../tools/oft/keys.py)), the hash of what that part's check reads, differs from its key at the commit before the push; every part when the push changes what no key holds (`toolchain/`, the checker (every file of `tools/` but those `keys.NOT_THE_CHECKER` names), `tools/oft/keys.py`, `.github/actions/`, a `.gitattributes`, or a path git quotes), or when the checker's id cannot be computed; no part when pr.yml's merge queue already checked every commit of the push with the tools it has. Every committed proof and finding on request. In the internal repository a planned unit of the plan's `cluster` (`pack.cluster_units`, as for `pr` below) gets no check job, since GitHub would cancel the job before the unit's check ends: the `release-check` job takes, unit by unit, the marker that a `--commit <sha>` run of the stream's queue check posts on the commit, by each part's key and the commit's own `keys.checker` (`plan.vm_evidence_units`), with no rule on the paths the push changes. Without that marker it fails, naming the unit and the commands that give it one: the queue check with `--commit <sha>`, then `gh run rerun <run id> --failed`, which runs the `release-check` job alone again. That command checks only a commit whose `tools/` tree a commit of `main` has held, since it runs the commit's own tools, so for any other commit (a run on request on a branch that changes `tools/`) the line names the route that remains: the merge group of the open pull request whose head the commit is, for one into `main`, and for one into another base the build-cluster run its tester submits, which is the verdict there. A commit that touches `release.yaml`, `toolchain/`, `theories/` or `tools/oft/model.yaml`, or a project's or a harness's `semantics` or `images` ([its own model](#a-project-or-a-harness-at-its-own-model)), also passes the LPS pin check (the `lps_pin` job, pr.yml's step for step): the status of main says what the status of a pull request says, since a commit reaches main without a pull request run too. `oft check`, in the checker image; the badge on the README shows its result |
| [pr](../.github/workflows/pr.yml) | each pull request, each merge queue group, and each push to `main` | `oft lint`, `oft generate --check`, and `oft check` on each part of each harness that the change affects. The tests of `tools/oft`, the controls in `tests/` and the job `made_from` are slow jobs. A pull request of the internal repository, into any base, starts the tests of `tools/` whatever it changes, and each other slow job by its path rule. Controls use one input rule for both that pull request and its merge group; the group compares its head with `merge_group.base_sha`, the entry ahead in the queue. Other slow jobs run whole in a merge group. A push to `main` that no merge queue run checked, and a pull request of theorem-labs/oss-verify-proofs run each slow job whole, controls included. A change that touches `release.yaml`, `toolchain/`, `theories/` or `tools/oft/model.yaml`, or a project's or a harness's `semantics` or `images` ([its own model](#a-project-or-a-harness-at-its-own-model)), also passes the LPS pin check (the `lps_pin` job), which holds the model's two pins to one hash — `release.yaml`'s `semantics.commit`, cut to `toolchain/lps-core.paths` and hashed as the image build hashes it, is `toolchain/checker.Dockerfile`'s `LPS_TREE_SHA256` —, verifies that the checker and runner images `images.checker` and `images.runner` name carry the attestation images.yml made on `main`, holds an image the change repins to the change's own build definition (below), and, when `theories/` changes or the checker image moves, compiles the change's `theories/` in that image; it waits for the plan alone, so a draft runs it too, and `required` fails such a change when the job did not pass. The job `made_from` checks the made-from records (the made-from check under "Licences" in [adding-a-proof.md](adding-a-proof.md#requirements)). With base tools that have content keys, a part is checked when its key differs from its key at the base; the key holds the statements the run checks, the change's proofs, counterexamples and findings (each harness's `proofs/`, `counterexamples/` and `findings/` folders), the change's shared proof library `common/` for a harness whose proofs use it, the change's `dev/gateway-model/theories/` for a whole program that names the model ([The model as a dependency](#the-model-as-a-dependency)), and the base's tools, which the check jobs run, so a change to the tools or the workflows checks no part here. A pull request that is not a release is checked on the base's facts and tools with its harnesses' `proofs/` and `counterexamples/` folders, whose generated files, `dune-project` among them, the base's tools render again. The check job also copies the change's `common/` into that tree, for the harnesses whose proofs use it, and its `dev/gateway-model/theories/`, so a whole program that names the model is checked on the change's model, which its key holds. So does the route job `check_route` of Theorem Labs' internal repository, whose `.github/scripts/pr/check-work.sh` holds the lines of the check job's step `work`, and its build-cluster Job takes that folder from the tree. Each refuses a symbolic link at `dev/` or at `dev/gateway-model/`. A merge queue group runs no check job when five things hold: every path of its diff from the group's base is a file of a unit's own `proofs/` folder in either layout, which only that unit's build reads and whose id that unit's build key holds, a file of `dev/gateway-model/` (the model gateway's formal model), which no check opens but the build of a whole program that names the model in `proofs/lib/dependencies.yaml`, whose build key holds the model's `theories/`, `CHANGELOG.md`, a file of `tools/` that `keys.not_the_checker` names, a file of `dev/enroll/` (the enrollment scripts), of `dev/licence/` (the shared licence-record generator), of `dev/evals/` (the tools that run the evals) or of `dev/stream/` (the stream's operational tools), or the gateway model's workflow `.github/workflows/gateway-model.yml` or the paired run's workflow `.github/workflows/paired-run.yml`, which no check opens, or the shared Rocq build service's release-test workflow `.github/workflows/rocq-release.yml`, which `oft check` does not open, or a fuzz target's or a project's generated `README.md`, which no key holds; the `keys.checker` of the tree the group checks is its base's, since a change is not judged by its own checker, and a change that moves it keeps the route of a deferred check in `tools/oft/migration-pin.yaml`; every pull request of the group carries the `<!-- vm-evidence head=<its head> mode=... -->` comment of OSS Verify's queue check for its own head now, edited by nobody but the app; every part the plan marks for checking is of a kind an evidence line can record (`plan.HANDLED_PARTS`: a unit's `build` and its `counterexamples`) and its content key here, by the base's tools, equals the key that comment recorded for that part at its check of record (`<!-- vm-evidence-key unit=<name> key=<64 hex> -->`, the name being the unit alone for its build and `<unit>:<part>` for any other part, `plan.evidence_unit`), so nothing that part's check reads — its proofs folder included — moved between the two trees; and every comment names the checker its check of record ran under on its own line (`<!-- vm-evidence-checker id=<64 hex> -->`), the `keys.checker` of the tree this run checks, since a key says nothing about the tools that computed it. The equal keys, not the paths, are what makes the skip safe. Then `required` passes naming each comment. A planned part of a kind no evidence line records, `findings` today, leaves the group its checks, and so does a planned part with no line of its own, and a comment with no checker line, with more than one, or with another checker's id. A key that differs from the one the group's last entry recorded leaves it nothing: the plan job fails, naming that pull request, the unit and the two keys, so the queue takes that entry out instead of holding every entry behind it for a check of a tree its owner never measured, and its owner measures it again at its new head and queues it again. A failing group takes out the entry its branch names and no other, so an earlier entry's key that differs leaves this group its checks and is taken out by the group that entry's own branch names. A pull request's own run that is not a draft runs no check job by the same five rules, with the pull request as the one entry: its own comments for the head its merge commit merges, and the plan's keys over that merge commit; a key that differs there leaves it its checks, and the run does not fail, since no queue entry is there to take out. When the markers do not stand, the run checks every planned unit, except a unit no hosted job can check in the time it may run, which the plan names in its `cluster` (`pack.cluster_units`): one whose check in the hosted sweep took more than `pack.HOSTED_CAP`, 240 minutes, finished or cut, and one with no finished hosted reading whose longest build-cluster check on 16 CPUs or more in `tools/oft/templates/cluster-times.tsv`, projected to the runner's 16, took more. A merge queue group whose plan holds such a unit then fails in minutes, before any check job starts, naming the unit, why the markers do not stand and the unit's route: the command that checks it on the build cluster, the stream's queue check of pull request `<n>`, and then a new enqueue, or, for a change no marker can cover (one that changes a path a check reads, or that moves `keys.checker`), a deferred check in `tools/oft/migration-pin.yaml`. The run of a pull request into a `main` that merges through a merge queue leaves such a unit to the group, with the label `check` or without it, and `required` names it, with that route, on a line of its own: `checks skipped: <unit> is checked on the build cluster before the merge queue (<route>)`. The queue check checks such units on the build cluster and posts the marker as the app, through the secrets broker. A merger runs it from its issue pod, under the merger's rules in `.legion/roles/merger.md`, which the line of such a unit names. Into a base other than `main`, and on theorem-labs/oss-verify-proofs, no merge queue checks the change after the run, so every unit stays with the run's check jobs |
| [weekly](../.github/workflows/weekly.yml) | every Monday at 03:17 UTC, after a release that attaches files, and on request | A scheduled run, or a run on request with no unit list, checks every statement and every proof, with no cache. After a release, the release workflow runs it on the fuzz targets of the projects whose files that release attached. Every run compares ELF snapshots made on two kinds of machine, and downloads and hashes every release asset that the facts pin by SHA-256. |

Every `oft check` first loads the facts of the whole tree and checks the rules
between them. `--facts-to DIR` does only that, then writes the facts each
harness's check reads to `DIR/<project>/<harness>.yaml` with the SHA-256 of
each file they came from, and the release's namespace and opam stem, which a
view holds no `release.yaml` to give; it builds and runs nothing.
`--facts-from DIR` then checks each harness as a plain check would, from its
facts file alone, so it can run in a view that holds only that harness's
files. Facts it cannot use are VOID, not a failed harness: a facts file that is
missing, of another format version or of another harness, or whose namespace
does not give `harness.yaml`'s `rocq`, or, for a part it checks, whose facts
came from a file that differs in the view, or whose view has other proof,
counterexample or finding directories, stops the run at once with one
`VOID: <reason>` line and exit 7. Nothing was checked, so nothing failed.
It compares nothing else. The rules read more, in the harness (`source/`,
`Distribution.v`, the build record under `provenance/`) and in the rest of the
tree (`theories/Shapes.v`), so it cannot show that the facts and the view come
from one tree. Write the facts from the same checkout as the view, mount
`DIR` read-only, and give each check only its own file. The format is part of
the checker ([tools/oft/keys.py](../tools/oft/keys.py)), so a change to it
checks every harness again.

CI's check jobs ([tools/oft/ci/check-units.sh](../tools/oft/ci/check-units.sh))
run on a GitHub-hosted runner. In Theorem Labs' internal repository pr.yml's
check jobs check only the counterexamples and findings there: each build part
is checked in a Job of the build cluster, which a job of pr.yml creates from the
same tree, in the same checker image. On the hosted runner the two phases run
this way. `--facts-to` runs once per job, on the whole tree
mounted read-only. Then each part of each harness (its build, its
counterexamples, its findings) is checked in a container of its own. That
container's `/work` is a view that holds the paths of the part's content key
([tools/oft/unitpaths.py](../tools/oft/unitpaths.py)) and the harness's
binaries, each mounted read-only, and no other file of the tree. So a proof
cannot read another harness's files. A change that the key does not see also
cannot change the result. The exception is the unit's own `Statements.v`:
outside the byte-read shapes listed in [keys.py](../tools/oft/keys.py), the key
reads its Rocq code, not the comments or layout that remain in the view,
because no keyed check's verdict depends on them. Nothing that one check
compiles is shared with another: dune's cache is off, and the view's directory
is removed after each check.

Each job of the plan lists its `check_units`, whose build it checks, and of
them its `proof_units`, which have a proof, and its `lemma_units`, the whole
programs whose proof library lists top lemmas. The plan packs units in either
list by measured time and applies their proof-library CPU limits. Its
`cluster` (`pack.cluster_units`) names those that no hosted job can check
within the hosted cap. A unit in both lists is counted once, including when
`oft plan-drop` sizes the jobs it keeps. The check jobs of pr.yml,
release-check.yml and weekly.yml pass the last two lists to check-units.sh as
`PROOF_UNITS` and `LEMMA_UNITS`. check-units.sh checks a unit with
`--parts statements`, adds `proofs` for a unit of `PROOF_UNITS`, and adds
`lemmas` for a unit of `LEMMA_UNITS`. The build view of a whole program that
names the model holds `dev/gateway-model/theories/`, as its key does, and no
other view holds a file of `dev/gateway-model/`.

In Theorem Labs' internal repository pr.yml's route job `check_route` does the
same for each build part. Each route entry holds the job's `proof_units` and
`lemma_units` cut to the units of its checker (`lemma_units` only when that
names a unit), and its build-cluster Job checks a unit with the n6 parts
`statements`, then `proofs` and `lemmas` by the same two lists. Its work tree,
made by `.github/scripts/pr/check-work.sh`, holds the change's
`dev/gateway-model/theories/` as the check job's does, and the Job gives that
folder to the build of a whole program that names the model.

Three parts of a harness's build record are in neither its key nor its view:
its prose, `provenance/PROVENANCE.md`; its licence evidence,
`provenance/evidence/licence/`; and the index of its evidence directory,
`provenance/evidence/MANIFEST` and `MANIFEST.md`, which a licence-only change
rewrites where a script writes the index. No rule a check runs and no build
opens any of them, so a change to them leaves every recorded pass standing
([tools/oft/unitpaths.py](../tools/oft/unitpaths.py) `PROOFS_DROP`). The
record itself, `provenance/PROVENANCE.yaml`, which the rules read, is keyed as
before, and so are its build recipe, its port copy, its licence texts and its
other evidence.

The checker and runner images are built from
[toolchain/checker.Dockerfile](../toolchain/checker.Dockerfile) and
[toolchain/runner.Dockerfile](../toolchain/runner.Dockerfile) by the workflow
[images.yml](../.github/workflows/images.yml). It builds a checker for each
model a checker is pinned for, and that of release.yaml's model twice: with
Rocq 9.2.0, and with the Rocq of a release of Theorem's fork of Rocq that
images.yml names by its commit; no pin names the fork's image yet. The runner
carries a copy of
tools/oft: the one a release has already published. The workflow also records a
build provenance attestation for each image it pushes, for the maintainers'
own checks; it is not published with the image. Each build verifies the
attestation it has just stored, and the workflow's verify-pins job verifies the
attestations of the two digests release.yaml pins, and of each checker image a
project or a harness names
([below](#a-project-or-a-harness-at-its-own-model)), every day and on a run by
hand that builds nothing. An image pinned before that workflow existed was
built by hand and has none, so verify-pins fails until its pin is replaced.
release.yaml pins each image by digest (`images.checker`, `images.runner`), a
project or a harness at its own model pins its own checker the same way, and
nothing else pins them. A new image is used only after a pull request changes
its pin, and that pull request re-checks what runs in that image. Its `lps_pin`
job verifies the new digest's attestation before it can merge, and holds the
image to that pull request's own build definition: for a checker, the commit
images.yml built it at has its `toolchain/checker.Dockerfile`, less its
`ARG LPS_TREE_SHA256=` line, and holds the image's model's cut with the same
pathspec lines and the same `sha256`, and the image holds each opam package
the Dockerfile's `OPAM_PACKAGES` pins, at its version, and the model that
`sha256` pins. release.yaml's checker takes its cut from
`toolchain/lps-core.paths` and its `sha256` from the Dockerfile's
`LPS_TREE_SHA256`; the checker of a model that a project or a harness names
takes both from its model's line of
[tools/oft/model.yaml](../tools/oft/model.yaml), and images.yml gives that
build the line's `sha256` as `LPS_TREE_SHA256`, which is why the ARG line is
not compared. For the runner, in which every counterexample and
finding runs, that commit has its `toolchain/runner.Dockerfile` and its
`tests/toy/` (the self-test, which the build runs as root), byte for byte, and
the image's label `oss-fuzz-theorems.tools.tree` names the git tree of the
public `tools/oft` it carries. That `tools/oft`, and the PyYAML its
`requirements.txt` pins, come from the public repository's `main` and are not
compared with the pull request.
Where `release.yaml` records a build of the checker from Theorem's fork of Rocq
(`images.checker_build`), the image holds instead each opam package of the
record's `build_args.OPAM_PACKAGES`, at its version. Before the image is read,
that list is held to the Dockerfile's `OPAM_PACKAGES` by images.yml's rule for
a fork build (`rocq-runtime` and `rocq-core` at the record's
`rocq.opam_version`, and `coq-core` at it after `rocq-core`), so a change to
`release.yaml` alone cannot pin a package that `toolchain/` does not name. And
on every checker repin, the image's labels `oss-fuzz-theorems.rocq.repository`,
`oss-fuzz-theorems.rocq.tag` and `oss-fuzz-theorems.rocq.commit` are the
record's `rocq.repository`, `rocq.tag` and `rocq.commit`; with no record, the
image carries none of them, so an image of the fork's Rocq cannot be pinned
without its record.
On every checker repin, the digest names one image manifest, never an image
index or a manifest list, whose digest can resolve to a different child image
on each platform. The job reads the raw manifest from the registry and takes
its kind from the manifest's own bytes, the ones the digest covers, and never
from a header: their `mediaType`, or, where they have none, a `manifests` list
for an index and a config and layers for one image.
A change to `release.yaml` or `toolchain/` that leaves an image's pin as its
base pins it (for release-check, as `main` pinned it before the push, or, on a
run by hand, as the commit's parent pins it) has that digest's attestation
verified and nothing more: the digest was held to its definition when it was
pinned, and `toolchain/` lands on `main` before an image built from it can be
pinned. For the checker, a change to its record `images.checker_build` or to
`rocq.version` is a repin too, though the digest is the base's. The job then
holds the image to this change's build definition, as it holds a new digest
(above): the commit images.yml built the image at must have this change's
`toolchain/checker.Dockerfile`, less its `ARG LPS_TREE_SHA256=` line, and hold
the model's cut with this change's pathspec lines and `sha256`.
So once a change to `toolchain/checker.Dockerfile` or to the model's cut lands
on `main`, a change to the record or to `rocq.version` that keeps the digest is
refused until the pinned image is one built from the new definition.

images.yml builds a third image, OSS Verify's test image, in which the Buck2
test actions of the Python tools run on the shared build service, and the
shared pool's golden, dune, exception and image-token checks, which run its
CPython as `/usr/local/bin/python3` (a link to `/usr/bin/python3`). The image
holds a C toolchain (gcc, binutils and libc6-dev) pinned by each package's
version, as the Rocq actions' static launcher builds in it if the person
declines the mirror, from stage 1's main pull request until the checker pull
request moves it onto `checker`, and if the launcher cannot move onto
`checker`, from the move of `shared` on, for good; otherwise only
`ExceptionList`'s `cc -static` uses it. It is built from
[buck2/python/image/Dockerfile](../buck2/python/image/Dockerfile),
with that folder as its build context, and pushed to the private package
`ghcr.io/theorem-labs/oss-verify-tests`, linked to this repository, with its
attestation, as the other two are pushed to their public ones; a reader signs
in to ghcr.io with its job's token first.
Its Dockerfile's last step is the image's own check, which runs as each user id
of a runner: among its checks, `python3` finds no module, package or `.pth` file
of a third party (`third-party.py` in the build context, which the apt step
also uses to remove such packages); each toolchain package is at the version
the Dockerfile records, and the check prints each package of the base that the
toolchain's install removed; and, with no `PATH` as the shared pool runs an
action, `cc -static -O2 -Wall -Werror` builds `static.c` of the build context
into a program with no dynamic section, which runs, and `/usr/local/bin/python3` is
CPython 3.12 with `/usr` as its prefix. The image holds no file of this
repository. Its one pin is `tests_image` in the `[ossv_platforms]` section of
the tree's local Buck2 configuration, the file `.buckconfig` with the suffix
`.local`: the image by digest, after Buck2's scheme `docker` and two slashes. No
release carries that file. images.yml builds the image on a push to `main` that
changes `buck2/python/image/`, and by hand with `-f image=tests`, and its
verify-pins job verifies the pin's attestation. pr.yml's reach step,
release-check.yml's `lps_pin` step and verify-pins read the pin with
`tools/oft/ci/project-models/tests-image.py`, whose docstring says how it reads
the file and what it refuses. A change to the
local Buck2 configuration or under `buck2/python/image/` runs `lps_pin`, which
verifies the attestation of the pin where it names the test image's package. A
change that moves the pin passes `lps_pin` only where it names that package by
digest and images.yml attested the digest on `main` at a commit whose
`buck2/python/image/` is the change's own, by git tree id. A change under
`buck2/python/image/` that leaves the pin is no repin, as a change to
`toolchain/` is none: images.yml builds on `main` alone, so an image of the new
folder can be pinned only once that change has landed. An action runs in the
image only where the build service's router admits it: the router must admit
`ghcr.io/theorem-labs/oss-verify-tests` by digest on the `rocq` instances, the
instance the local Buck2 configuration names, as it admits the checker's
package. That admission is the build service's own, and it changes there. The
package is private and the router holds no credential for it, so the router
reads a test image only from a copy in the private Artifact Registry repository
`us-west1-docker.pkg.dev/theorem-agent-infra/ossv-test-images`, under the same
digest, once the build service points its read there (the build service's own
change too). images.yml's push job copies each test image it pushes there after
its attestation, verify-pins reads the copy of the pinned digest, and a run by
hand with `-f copy_digest` copies one attested digest again, building nothing
(`tools/oft/ci/project-models/tests-image-copy.sh`). A digest whose copy is
missing is pinned in vain: the router refuses it until such a run copies it. The
router admits an image of 4 GiB at most, and images.yml's step "the test image
is at most 4 GiB" fails a test image over that bound, unpacked.

`release.yaml` takes three optional fields for a pin of the fork's checker
image. `images.checker_build` is the record of that image's build, as
images.yml's step "the record of the fork build" writes it: the fork's
repository, tag, branch, commit, archive and opam version, the build
arguments, the build contexts with their sources and hashes, and the image's
rocq labels. `images.checker_tree` and `images.runner_tree` are the tree
digests of the checker and runner images, each in the form `HASH/SIZE` (64
lower-case hexadecimal digits, `/`, a size). No pin sets them yet: the switch
of the checks to the fork's Rocq sets all three, with the pin of the fork's
image, and makes them required.

Once `release.yaml` holds a record, its model and its checker change together,
in one pull request. Lint's rule `release` holds the record's `contexts.lps` to
`semantics.commit`, to the pathspecs of `toolchain/lps-core.paths` and to the
`LPS_TREE_SHA256` of `toolchain/checker.Dockerfile` on every lint. So a change
of the model that keeps the pin and the record is refused, and a change of the
record alone is a checker repin, which the lps_pin job refuses until the pinned
image is one built from the change's definition (above). To move
`release.yaml` to another model:

1. Add the model's line to `tools/oft/model.yaml`, as step 1 of "To name a
   model for a project or for one fuzz target" says, in the section "A project
   or a harness at its own model" below.
2. When that change is on `main`, run images.yml with the `model` input set to
   the commit, as step 2 there says. It builds the stock checker and the fork
   checker from the model's cut, and its summary prints the record of the fork
   build.
3. In one pull request, set `semantics.commit` to the commit, the Dockerfile's
   `ARG LPS_TREE_SHA256` to the line's `sha256`, `images.checker` to the digest
   of the fork checker that the run pushed, and `images.checker_build` to the
   record that the run's summary prints, copied whole.

`release.yaml`'s model is cut to the pathspecs of `toolchain/lps-core.paths`.
A model whose cut is another list changes that file in the same pull request.
Then each line of `tools/oft/model.yaml` that names
`cut: toolchain/lps-core.paths` and must keep its cut gives its pathspecs under
`paths:` in place of `cut:`, as the line of `2afba80c` does.

No proof check restores dune's cache: release-check and pr compile every
library and statement that a check reads on every run, and weekly's sweep reads
no cache. A valid compiled `Statements.vo` of other statements, put in a filled
cache under the same key, made doctored proofs pass: dune restores a cached file
without hashing its bytes again, and the kernel does not check a compiled file
again when a proof loads it. Each proof and its wrapper are also compiled
afresh: each proof by dune, with an empty cache of its own, and its wrapper by
`oft check`.
`oft check` builds a proof library only from the `lib/dune` that `oft generate`
renders (it writes that file itself; in CI, check-units.sh writes it with the
same tools before the view is made, since the view's copy of the library is
read-only), and refuses a library that holds a symbolic link or any other build
file, or a build file in a directory above it. For a harness whose proofs
folder holds `uses-common`, it holds the shared proof library `common/` to the
rules that step 3 of [What `oft check` does](#what-oft-check-does) gives. It scans the `.v`
files of `common/` itself, since no gate's proof split runs lint on `common/`.
One part of lint's `proofs` rule is not in that scan: that no file sets the
option of Theorem's fork of Rocq that skips the kernel's check of a proof at
`Qed`. `oft lint` alone refuses that option in `common/`. Only such a
harness's build key and view hold `common/`, so a change to `common/` checks
again only the harnesses that use it. The library's package stanza in
`dune-project` is in the build key of a project's harnesses only when that
project's proofs package depends on it (a harness of the project holds
`uses-common`). So the library's first files, which bring `common/dune` and
that stanza, check again only the harnesses that use it and the other harnesses
of their projects.

For a whole program that names the model, `oft check` also writes the
untracked dune file of the model, `dev/gateway-model/theories/dune`, before it
builds the unit, and in CI check-units.sh writes it with the same tools before
the views are made ([The model as a dependency](#the-model-as-a-dependency)).

Every counterexample and its control input are run again in the runner image,
and a counterexample that stops reproducing fails CI.

A checker image built from `toolchain/checker.Dockerfile` trusts no root of
eMudhra's emSign CAs or of Comodo's AAA Certificate Services: the Dockerfile
disables them in the system store and fails the build if one remains. A
checker image built before that step, such as the one v2026.10.1 pins, still
trusts them. No check uses TLS in any checker image: they run with no
network. The build fetches the Rocq opam repository with git, which checks the
pinned commit's hash. The runner image has no store of trusted roots.


[tests/check.sh](../tests/check.sh) runs the same check on the toy controls in
`tests/`. It fails if a control that must be refused is accepted, or if it is
refused for the wrong reason. In pr.yml, one hosted four-core controls job runs
`build+controls`, `mutate:0/1` and the scripted halts controls side by side.
Each part has its own input-equivalent tree in a no-network container; the
scripted tree is read-only. Both pinned images pull beside setup. The job waits
for all parts, prints their complete outputs and fails naming any failed or
missing part. [tests/scripted/check.sh](../tests/scripted/check.sh) checks the
two scripted halts forms in the checker for LPS `3de439ea`, whose filesystem
model can resolve the input file's path.

### pr.yml: uv's pin

The comment on the workflow-level `UV_REQUIREMENT` value of
`.github/workflows/pr.yml`, moved here word for word without its `# ` marks, so
that the file stays under the 490,000 bytes that `workflow-size` allows. A
`# why:` line there names this section. "This file" in it means `pr.yml`.
Where "unread_tables: the step install" below,
`.github/scripts/pr/unread-tables-install.sh` and the comment of each of the six
uv key steps of `pr.yml` ("its comment says why uv is pinned") name that
comment, they mean this text.

uv's pin: the requirement and its hash, on one line (tools/oft/ci/pr-steps.sh, which rehearses this file, takes no
env value of more than one line).  Each stream job's key step (and cache_in_main's copy of it) writes it to
$RUNNER_TEMP/uv-requirement.txt as two lines, the hash on a line of its own after a backslash.  Every writer of that
file writes the same bytes, since each cache key holds the hash of that file.  The write splits the value at its
first and last space, so the value must stay two words, the pin and one --hash
(tools/oft/tests/test_shellcheck_cache.py holds that shape and the bytes).  uv itself is the one pin
this file writes, because uv is what reads the lock and so cannot come out of it: it resolves this repository's
dependencies rather than being one of them.  It is installed for its own sake too -- uv builds the environment a
box runs from (src/ossv/tools.py, install_package), and without it a deploy falls back to `python3 -m venv` and pip
and resolves afresh; tests/test_ossv_tools.py takes the same branch, so a job without uv proves only the fallback.
The hash is the manylinux x86_64 wheel, which is what a GitHub runner takes.

### pr.yml: lps_pin

The comment on the `lps_pin` job of `.github/workflows/pr.yml`, moved here
word for word without its `# ` marks, so that the file stays under the
490,000 bytes that `workflow-size` allows. A `# why:` line there names this
section.

A change to release.yaml, toolchain/, theories/, tools/oft/model.yaml, the tree's local Buck2 configuration (the file
.buckconfig with the suffix .local), buck2/python/image/ or a project's or a harness's own model, against the
models and the checker, runner and test images this repository pins, and nothing else.  Every proof is checked in the
image release.yaml's images.checker names, or in its project's or harness's own (docs/checking.md, "A project or a
harness at its own
model"), and toolchain/checker.Dockerfile is that image's build definition: it pins the base image by digest,
Rocq and every opam package by version (OPAM_PACKAGES), and the Linux process semantics by LPS_TREE_SHA256, the
hash of the model's files which the image build refuses to differ from (for release.yaml's, cut by
toolchain/lps-core.paths from its semantics.commit).  images.yml builds the image from these files on main
alone, and attests each build.  theories/ is the statement core (OSSVerify.Core) every harness and every proof
requires, written against that model.  This job holds:
  - the two pins of the model, semantics.commit and LPS_TREE_SHA256, to one hash, on this change's files;
  - the image release.yaml names to images.yml's build attestation, made on main;
  - on a repin (the plan's checker_repin: images.checker, images.checker_build or rocq.version is not the base's;
    in release-check.yml, not the one main pinned before the push, or the parent's on a run by hand), the image
    to this change's build definition by the rollback rule, and it holds each opam package OPAM_PACKAGES pins, at
    its version (or a fork build record's, held to those by images.yml).  With a record, the rocq labels name its
    release; with none, there are none: a fork's checker is pinned with its record.  The digest is one image
    manifest's, not an index's or list's, which name an image per platform (R3 of OSSV-135).  Comparing with this
    change, not only the attestation's commit, refuses a rollback to an older reviewed definition's image: stock
    Rocq 9.2.0 accepts public proofs of False (Dispatch issue OSSV-644);
  - when theories/ changes or the image moves, the image's own model files to LPS_TREE_SHA256, and this
    change's theories/ to compile in that image;
  - each model and checker image a project or a harness names, as release.yaml's are (the base's project-models
    action);
  - the runner image images.runner names, which every counterexample and finding runs in, as the checker image
    (its step says how): a passing counterexample counts as a proof does (tools/oft/ci/check-units.sh takes the
    container's exit status as the verdict), so without this a change could repin images.runner to an image in
    which a fake counterexample passes, and only images.yml's daily verify-pins, after the merge, would refuse
    it.  A change that moves images.runner changes release.yaml, so this job runs on every one;
  - the test image tests_image in [ossv_platforms] of the local Buck2 configuration pins, where it names
    ghcr.io/theorem-labs/oss-verify-tests, to images.yml's build attestation, made on main; on a move of that pin (the
    plan's tests_repin: tests_image is not the base's), the pin to that image by digest, and the commit the
    attestation names to this change's buck2/python/image/, every input of the image.  Before the first pin,
    tests_image names another image, or there is none, and a change that moves no pin has nothing to hold.

An image whose pin is unchanged is not compared with this change's definition: it was compared when pinned, and
toolchain/, or buck2/python/image/ for the test image, lands on main before an image built from it can be pinned
(images.yml builds on main alone), so that
comparison would fail every change, and every push to main (release-check.yml runs this job too), until the
repin lands.  A theories/ change after a change of the model fails until its repin lands: the image's model
files must hash to this change's LPS_TREE_SHA256.

It waits for the plan alone and reads no hold, where the controls, the one other job that compiles theories/,
skip a draft; and a theories/-only change plans no unit: #2360, a draft whose one
change was theories/Premises.v written against LPS 727298f3, planned 0 units, skipped every build job, and
passed required and main-gate with nothing having compiled it (run 42509915684, 2026-11-08; the red team's
finding, Dispatch issue OSSV-440).  So this job runs on a draft too, and `required` fails when the plan says
it runs and it did not pass.

### pr.yml: lint's last step

The comment on the last step of the `lint_records` job of `.github/workflows/pr.yml`,
"generated files equal their rendering", moved here word for word without its
`# ` marks, so that the file stays under the 490,000 bytes that
`workflow-size` allows. A `# why:` line there names this section.

The change's own code runs last: the generator, for a maintainer's change to tools/ (the tools' tests run in the
tests, whole_tree_lint and enroll_publish_tests jobs), and the head's lint-render.sh where the base's copy holds
no pin.  Either runs as this job's user in this workspace, so it could rewrite base/; no step after it reads base/.

### lint

The sections below explain `lint`'s lines in `.github/workflows/pr.yml`, and
`whole_tree_lint`'s fetch of the base's guard. A `# why:` line there names each
section. The comments on lint's waits, runner and strip check were moved here
without their `# ` marks to keep the workflow at or below 487,000 bytes,
under the 490,000 bytes that `workflow-size` allows. The base-fetch descriptions
say what the steps do now.
"This job" and "lint" mean that job; "the condition" means its `runs-on`
condition, and "the checkout step below" means its checkout step in `pr.yml`.

#### lint: what it waits for

The plan job decides which tools judge this change (its `tools` output), and queue_run says whether a merge
queue run already checked this push; lint waits for both, and only for a plan job that succeeded, as the tests
job does: after a failed or cancelled plan, lint has no base, or a base without the plan's lint answers, and
required names the failure of the plan (Dispatch issue OSSV-878).  Not on a draft.  Only check, check_route,
fetch-drafts and required (and cache_in_main, on a push) wait for it; each of the 18 jobs that waited for it
before Dispatch issue OSSV-1029 (tools/oft/tests/test_ci_budget.py, WAITED_FOR_LINT) waits for the plan, or the
plan and the links of its chain, and skips a draft by its own if: (tools/oft/README.md, "Drafts, the label check
and do-not-merge", says why, and how required reads such a run).

#### lint: the runner

Which runner: the plan job's `lint_changed_only`, the one answer to "will the per-file text rules read
only the changed files?" (its lint_gate step lists every clause).  The per-file arm is minutes of work
(lint step median 0.27 min on 16 cores), so it takes the 4-core larger runner, where the whole job
measured 8.93 minutes against a median 5.3 on 16 (run 41336282390 against runs 41314662044 and
41331348741): US$0.108 a run instead of US$0.252.  Every other change keeps 16 cores, because the
whole-tree arm is some 36 CPU-minutes over proofs/ and does NOT get cheaper by moving: 50.3 minutes on
4 cores against 15.0 on 16 (run 40788123995 against run 41330868783), US$0.612 against US$0.630, for
3.4 times the wall time on a job the whole run waits for.  Since 2026-11-03 a routed pull request into
any branch, not only main, takes the per-file arm (the lint step's comment says why the gate into main is
unchanged): before, 152 of 158 lint jobs into other branches in 14:00-22:00Z 2026-11-02 were whole-tree.
Disk, which is why neither arm is a standard runner: on a private repository's ubuntu-24.04 runner
this job ran out of disk at about 13.5 GB written (4.0 GB of history, the 8.46 GB head tree and
1.03 GB of the base worktree); the 4-core larger runner has 150 GB and the 16-core one 600 GB.
The checkout is not most of the job: in the 4-core lint job 134041330110 (2026-11-17) the lint step took
129 s of its 313 s, and the checkout step below gives the checkout's time and records a way of cutting it
that was measured and refused.
To put every lint back on 16 cores, delete the condition.  A lint whose checkout leaves out the proof
libraries (the plan's `lint_files_left_out`) holds about 0.1 GB of files, so it takes the standard runner.
Here the 4- and 16-CPU arms take the pool's sets of those sizes, the plan's runner_4cpu and runner_16cpu, and
the hosted runners where those are empty, as in the public repository (R7 of Dispatch issue OSSV-1029).

#### lint: the base's fetch

Both full-head arms start the fetch in the existing checkout-setup step, after
the object-store restore and before checkout writes the disk. Only the
every-file arm configures parallel checkout. The fetch runs one commit deep
with `--filter=blob:none` in its own bare store, `$RUNNER_TEMP/base-fetch.git`,
rather than rewriting `head/.git` while checkout changes it. The base step
waits for the background process to end (a zombie that the runner has not reaped has ended),
prints its log and reads its own exit status. A nonzero or missing result fails
the step with the existing `::error::the base …, which the plan judged this
change against, cannot be fetched` message, before any lint or guard can run.

After that wait, the base worktree belongs to the separate store. Its
`objects/info/alternates` points to `head/.git/objects`, so checkout reads the
restored blobs without fetching them again. Head's alternates points back to
the base store, so routing, the strip check and lint can read the base commit
and trees. Head keeps origin as a `blob:none` promisor, as the former in-place
fetch made it: the strip check's rename detection may need an old blob that
neither store holds. Lint keeps the token in the base store's configuration
for its worktree's lazy blob fetches, as its head checkout keeps it for the job.

The left-out arm keeps the in-place fetch: it has no restored full object
store to rewrite. A run with no base starts no fetch. `lint_records` also
keeps its in-place fetch. Both jobs retain the plan's base and routing and
the same base read set.

`whole_tree_lint` starts its prefetch only where the former guard checkout ran:
the plan's `checkout_filter` is not empty. The background process fetches the
exact base guard blob before losing its token. The existing dependencies step
waits for that result and reads the blob offline, with `GIT_NO_LAZY_FETCH=1`,
before running the base's guard against head. No head guard substitutes for
it. Its token is in the background process's environment alone, never its
configuration; the change's code starts only after that process has ended.

Why before checkout. The checkout saturates the disk: the nodes' 256 GiB
pd-balanced disk caps it at 211.7 MiB/s. In run 49006883582,
the background fetch (way B) brought every part of both jobs to 170–184 s.
Run 49012726542 measured way 2, the same background fetch in the existing steps, at 175–184 s,
against way 3's maximum 193 s. Way 3, `core.fsync=none` on the in-place fetch,
left no margin under the 193 s target; its lint fetch still took 14.2–15.6 s
writing a 3.36 GB pack while the disk was 100% busy. Way 2's lint fetch took
1.5–4.6 s and the base step waited at most 0.003 s. This does not establish an
`fsync` cause. No disk change is needed to meet that target.

#### lint: the base read set

The read-set and fetch comments from `lint`'s base step. `lint_records` keeps
the same sparse set. The first comment named the scan as "the step after
lint"; that step is `lint_records`' name scan now.

This job reads the base's trusted tools and findings ledger (findings/, or in the per-project layout
projects/<p>/unpatched.yaml and projects/<p>/<h>/findings/), the files at the top of the tree the tools
need (release.yaml, whose runner the ledger comparison reads), the release gate's scan tools
(dev/stream/bin/, the internal repository's alone), whose scanner lint_records' name scan runs, and the
scripts of this job's steps (.github/scripts/pr/; tools/oft/README.md, "The order of the jobs"); nothing else.

One commit of the base: this step compares two trees and reads no history (the ledger step fetches the
history it reads), and a clone of every branch's history does not fit beside the two trees on the disk.
Its trees but not its files (blob:none): the worktree checks out only the base's tools/, findings and
top-level files, and git fetches just those blobs for it.  Fetching every file of the base took 148-366 s
of this step; without them it takes 1-3 s, with the same findings (measured 2026-10-31).

#### lint: the strip check

The strip check (Dispatch issue OSSV-451).  A proof file is a .v file under projects/<p>/<h>/proofs/, outside
proofs/provenance/.  A unit has a licence record when proofs/provenance/evidence/licence/made-from.tsv is in its
tree at the base or at HEAD (the base, so that a change that deletes the record and strips files fails too).
This step fails a change in which a proof file of such a unit carries Anthropic's copyright line at the base and
does not carry it at HEAD.  The step's rules are those of the shared generator dev/licence/made_from.py
(Dispatch issue OSSV-400), which each unit's made_from.py calls.  "Carries" is a rule of
dev/licence/made_from.py: a match of `Copyright \d{4} Anthropic PBC` in the first 10 lines of a file.  This step
applies it only to a regular file: a symbolic link carries no line here, since its blob is a path, not the
file's text.  A file in a unit with no licence record gets a ::notice:: line, and the step does not fail on it.

What it compares.  `git diff --raw -M "$BASE" HEAD` of the whole tree, with no pathspec, so that a move out of
proofs/ (into provenance/, to a name that does not end .v, or out of projects/) still has its base side.  The
rows whose base path is a proof file are compared: M and T at one path, and R at the path that git's rename
detection gives (git's default limits).  A D row is paired with an A row, or with the head of an M, T or R row
whatever its base path and whether or not its bytes changed (git's rename detection can take an added file as
the rename of a twin, of a file that is no proof file or of a file of the same bytes, and a change can write
the text over another file), when their text is the same after their leading licence lines, or after every
leading blank and every leading comment (comments nested as Rocq nests them).  The step reads the leading
licence lines as licence_lines() of dev/licence/made_from.py reads them, but without its test that the comment
closes on its line.  A text that is empty or only white space pairs no file.  This pairs a file that is moved
past git's rename limit, and a file whose copyright line is not among its leading licence lines.  The unit of
the base path decides, also for a file moved into another unit.
The head's left-bare.tsv of the unit that the head path is in declares a file, by the rules of left_bare() of
dev/licence/made_from.py (path relative to <unit>/proofs/, a tab, a reason).  A head path outside every unit's
proofs/, or a symbolic link, cannot be declared.  Any status but M, T, R, D or A fails the step.

Why git objects.  The lint_files_left_out checkout leaves out proofs/lib/, so the working tree does not hold
the files.  The step reads blobs of $BASE and HEAD and never the working tree.

Why at this place.  It runs after every step that reads only git and the base's tools, and before "lint, by
the base's rules", the first step that can run code of the head (PYTHONPATH=head/tools when the plan's tools
output is head).  Code of the head can write $GITHUB_ENV, $GITHUB_PATH or head/.git (refs/replace/, for
example), so a check after it can be fooled.  The fetches below need the token that lint's checkout keeps in
head/.git/config, and no step of this job removes it.  It runs no file of the change, so KIND changes nothing.

The two checkouts and the fetch. Head is a `blob:none` promisor clone in both
arms. The base's background store or the in-place base fetch gives it the
base's commit and trees; the left-out arm checks out head with `blob:none`
as well. In
the whole-tree arm many base blobs are local, from main's object store that the cache restored.  In the
sparse arm the base blobs and the left-out head blobs are not local.  So the step asks git which blobs are
missing (GIT_NO_LAZY_FETCH=1 git cat-file --batch-check) and fetches only those, as git's own lazy fetch does,
in at most three requests: the head blobs of the pairs with the base blobs of the deleted files, then the base
blobs of the pairs whose head lacks the line, then the blobs of the added files and of the heads of the rows
whose base path is no proof file or whose bytes did not change.  A left-bare.tsv that the step reads and that
is not local is one request more.  A fetch that fails is tried 3 times, 30 s then 90 s apart.  A blob that is
still missing fails the step.
The step reads the base blob of a pair only when its head blob lacks the line: on part 2 of the namespace
rename (pull request 617, 2026-11-03; 241,974 changed proof files) that is 50,873 base blobs.  It reads the
deleted files before the heads, so it computes the texts of a head only when a deleted file carries the line.
It holds one blob in memory at a time.
timeout-minutes: 30, so a fetch that does not end fails the step and does not hold the job to its 45 minutes.

What it prints.  One line of counts, the ::notice:: lines, and one ::error:: line for all files that fail.
A file name is only in the data of those ::notice:: and ::error:: lines, escaped as escape() of the made_from
job's records step does: the runner reads the old `##[` form of a workflow command anywhere in a plain line.

What it does not see.  It does not see a file that one change deletes and a later change adds back without
its lines: the later change has an A row with no base side.  The made_from job can take the file's unit as a
proofs-only unit for that change (tools/oft/README.md, "made_from", says when).  It then runs the unit's
made_from.py --check only when the plan's hold is none, and an exit 3 there is a warning.  That check reports
such a file only in the cases that "The limit of the record", in the module docstring of
dev/licence/made_from.py, lists.  For
example, it does not report a file that comes back with our MIT tag.  This step fails a file that loses
Anthropic's copyright line and takes our MIT tag in one change: no left-bare.tsv row declares a file with a
licence line.  It does not see a moved and stripped file that git's rename detection does not pair and that
has even one more changed character after its leading comments: neither text pairs such a file.  And git pairs
no file by similarity when a change passes git's rename limit, which git counts over the deleted and the added
files of the whole tree.  So in such a change, the step does not see a moved, stripped file with even one more
changed character.

### unread_tables

The job runs the numeral-table ratchet of `dev/stream/bin/` and its baseline
test (R6 of Dispatch issue OSSV-299). A change fails when it adds, to a fuzz
target that it touches, a numeral table that no reader names and that the
fuzz target's baseline does not hold. In a file with two or more top-level
modules, each module counts as a file of its own, so a table is not read only
because its file was merged with others. The main exception: what an `Import` or a
`Require Import` above the modules brings is in scope in all of them, and a
module that defines the table's name itself then counts as its reader. The
header of the tool gives the others. A fuzz
target with a `.v` file under its `proofs/` and no baseline fails too, and so
does one with a file whose `Module`, `Section` and `End` sentences do not pair
up, because the job cannot judge it. The ratchet was first a step of the check
job. That step was removed before it merged, since the check job is skipped
for a merge queue group whose checks are of record elsewhere, the path by
which proof changes merge: pull request #2484 merged that way and added two
such tables to libreac/fuzz_identity. So this job reads no output of the plan
job but its base, its legs and its hold, and `required` needs it. It runs on a pull
request and a merge queue group of the internal repository, the one that has
`dev/stream/` (a release cuts it out), after the plan, and its `if:` skips a draft. The
plan packs the fuzz targets with a `.v` file under `proofs/` that the change
touches into legs, from the bytes of each one's `.v` files: the time of a
ratchet follows those bytes, so a count of fuzz targets does not bound a leg.
With 8 fuzz targets in each leg, leg 0 of run 45319297134 took 11 minutes,
and jsoncons/fuzz_json_encoder (867 MB of `.v` files) took 246 s of it. Each
leg's estimated work stays at 150 s or under before the 256-leg folding, and a
fuzz target over that gets a leg of its own. Every leg uses the matching four-CPU pool,
or `ubuntu-24.04-4core` where the plan names none, up to 256 legs, GitHub's limit of
jobs in a matrix; past that a leg takes more than one list. A change that
touches none gets one leg. Each leg ratchets the fuzz targets of its own list.
A fuzz target with no `.v` file passes at once and is in no list; leg 0 alone
lists it, and does not check out its folder.

The rules come from the base. The job checks out the change's tree and puts
the base's `dev/stream/` in place of the change's, but
`dev/stream/data/unread-tables/`, which holds the change's baselines. A fuzz
target that gains its first `.v` file under `proofs/` writes its baseline in
the same change. So no module, package or configuration that the change adds
or edits under `dev/stream/` runs: the tool, its test, the test's
`pyproject.toml` and `conftest.py`, and the lock that pytest comes from are
the base's. A base where neither pr.yml nor a workflow file that it calls
(`uses: ./.github/workflows/<file>`, followed through each called file) has
the job `unread_tables` predates the job, and its tool refuses a `proofs/`
folder with no `.v` file. There the change's own copies run, and the log says
so. The checkout is blobless and sparse:
`dev/stream/` and the folder of each fuzz target of the leg's list. The
baseline test lists the fuzz targets from git's index, which holds every one
of them. The checkout keeps no credential. The two steps whose git commands
reach the repository, the list of touched fuzz targets and the overlay, take
the job's token in their own environment alone, so no later step, which can
run the change's own `dev/stream/`, can read it.

The job's own tests, which run its steps from `pr.yml` and the scripts under
`.github/scripts/pr/` that its steps call, are
`tools/oft/tests/test_unread_tables_job.py`, beside the other tests of
`pr.yml` in `tools/oft/tests/`. The `tests` job runs them. It has no path
rule, and [tools/oft/README.md](../tools/oft/README.md#what-runs-where) says
which runs start it. The tool's own tests are
`dev/stream/tests/test_ossv_unread_tables.py`. The `stream_whole_tree_tests`
job runs them. It has no path rule either, and
[tools/oft/README.md](../tools/oft/README.md#stream_whole_tree_tests) says
which runs start it.

The sections below give the reasons for the job's lines in `pr.yml`, and for
the plan job's lines that make its legs. A line
`# why: docs/checking.md#<anchor>` in `pr.yml` names each one. Each section
starts with the text of the comments that were in `pr.yml`, word for word,
without their `# ` marks; the paths that hold `<p>` are in backticks.

#### unread_tables: the plan's legs

unread_units, a JSON list of lists of fuzz targets, leg i's share at place i: each fuzz target with a .v file that
the change touches is in one of them, and it is `[[]]` when the change touches none.  unread_legs, the job's
matrix, is [0, 1, ..., n - 1] for those n lists (the reach step says how it packs them). Every leg uses
runner_4cpu or its matching hosted fallback ("unread_tables: the legs").

#### unread_tables: the reach step's legs

The unread_tables job ratchets each fuzz target that the change touches, under `projects/<p>/<h>/` or as its
baseline `dev/stream/data/unread-tables/<p>__<h>.tsv`, the two forms its touched step reads.  Only one
whose proofs/ holds a .v file is judged (the others pass at once), so only those go into a leg, from git's
index as the tool's baseline test reads them.

The time of a leg is its runner's setup and its own steps, 30 to 40 s for a leg of one 8 MB fuzz target
(measured in a build-cluster Job sized as the runner), and then, for each of its fuzz targets, the checkout of
its folder and its ratchet, which follow the bytes of its .v files.  Run 45319297134 (#3566, at a merge of main) put
50 fuzz targets in 7 legs of 8, and its leg 0 took 11 min 8 s: 497 s of ratchet and 146 s to check out its
fuzz targets; jsoncons/fuzz_json_encoder (867 MB of .v files) took 246 s of that ratchet.  So a count of fuzz
targets does not bound a leg.  Run 45800842932 (#2680, 105 fuzz targets, one in each leg) gives each one's
checkout and ratchet alone: by a least-squares fit over the 105, 20 s and 0.38 s for each MB of its .v files
(the bytes as the API below gives them), and the ratchet alone 0.2 to 0.75 s for each MB.

So the step estimates a fuzz target's work as 20 s and 0.5 s for each MB, and packs the fuzz targets, the
largest estimate first and then by name, each into the first leg whose estimate stays at 150 s or under with
it, or else into a new leg (first fit, decreasing).  The estimate can fall short of a leg's real work: in run
48458792629 (#4211's c1 run 1), leg 0's estimate stayed at 180 s or under, the cap then, but its ratchet and
checkouts took 190 s, and its job 241 s. The cap of 150 s came from a historical projection of real work near
160 s (190 s times 150/180) and a multi-unit job near 210 s. A fuzz target over 150 s gets a leg of its own,
as each did before (but past 256 legs, below). The same tree gives the same legs. The plan's checkout holds no
blob under proofs/lib/, and git reads a blob's size only from the blob, which a blobless checkout fetches one at
a time.  So the plan reads the sizes from the GitHub API: one recursive read of the tree of each fuzz target's
proofs/ (`git/trees`), eight at a time, with the plan job's token (contents: read), in the base step's environment
as GH_TOKEN.  A read that fails, or a tree that the API truncates, gives -1, an estimate of 151 s, over the cap, so
that fuzz target gets a leg of its own.

The base step starts those reads in the background once it has written the list of changed paths, so they run
beside the plan's later steps; they took 5.5 to 7.4 s of the reach step in #4211's c1 runs 2 to 7.  Each step is a
shell of its own, so the reach step cannot wait for the process: the reads write a file of their own and rename it
to unread-bytes.tsv only once every read has ended, and the reach step waits for that name, 120 s at most.  The
slowest reads measured took 14.4 s, for 82 fuzz targets (merge-group run 48198105027), and main holds 109 fuzz
targets with a .v file.  Reads that have not ended by then give every fuzz target -1, as a failed read does, from
a file of another name, so a late rename changes nothing the step reads, and the step says so on one line.  What
the reads print on their standard error, a failed read's message, the reach step prints.

A change that touches no such fuzz target gets one leg, leg 0, and reads no tree. GitHub runs
256 jobs of a matrix at most: past 256 legs, leg i takes the lists i, i + 256, and so on of the packing, so such a
leg can hold more than 150 s of estimated work, and more than one fuzz target over 150 s or of unknown size.

#### unread_tables: the job

The numeral-table ratchet of dev/stream/bin/ and its baseline test (R6 of Dispatch issue OSSV-299): the base's
copies of the tool, its test and its configuration over the change's tree, with the change's baselines.  required
needs it.  It runs in the internal repository alone, after the plan, whatever the plan's checked_elsewhere.
docs/checking.md, "unread_tables", says why.

#### unread_tables: when the job runs

as the tests job: !cancelled(), plan's own result and its hold, which skips a draft (that job says why)

#### unread_tables: the legs

one leg for each list of the plan's unread_units (its reach step, "unread-tables legs", says how it packs them
by the bytes of the fuzz targets' .v files).  Each leg judges its own list.

The runner: every leg runs on the pool's 4-CPU set (the plan's runner_4cpu), or on ubuntu-24.04-4core
where the plan names none.

In run 48484621790 (#4211's c1), leg 0 held one fuzz target over
the cap alone, took 196 s of work and ended at 292 s; the run ended at 308 s. The leg's other steps take a
fixed 60 to 70 s (the two checkouts 14 to 19 s, the fuzz targets' checkout 29 to 36 s, the overlay 7 s, the
install 13 s). In Dispatch issue OSSV-1029's M2 profile (run 48486472572, scratch pull request #5058), that
leg's ratchet, work and job span took 134, 171 and 205 s on the 4-CPU pool, and 241 s in c1's run beside every
other job. On ubuntu-24.04-16core they took 132, 164 and 194 s, on a different runner size.
The later largest-unit four-CPU path in run 49022783254 took 226 s, above 225 s.

#### unread_tables: the token

The checkout keeps no credential (persist-credentials: false). The two steps whose git commands reach the
repository, touched and overlay, take the job's token in their own environment alone (GIT_CONFIG_*), so no
.git/config holds it and no later step, which may run the change's dev/stream/, can read it.

#### unread_tables: the checkouts

dev/stream/ alone; the next step adds the folder of each fuzz target of this leg's list

The second checkout, which keeps no credential either, puts the base's
`.github/scripts/pr/` in `base/`. The steps touched, overlay, install and
ratchet each run their script from there, the base's copy, as every step of
`pr.yml` that calls a script does (its header says why): a pull request's own
copy of a script decides nothing.

#### unread_tables: the step touched

This leg's list of the plan's unread_units (UNITS) joins the sparse checkout, and leg 0 also lists each fuzz
target with no .v file whose folder or baseline the change touches, and keeps its folder out: the ratchet passes
it at once.  RUNNER_TEMP keeps the list (unread-tables/units) and each one's changed paths
(`unread-tables/changed/<p>__<h>.txt`).  The step reads from git's index which fuzz targets have a .v file and a
harness.yaml, one read for all of them.  With a read for each touched fuzz target, as before, the step took 147 s
in a leg of one fuzz target of a change that touched 2,198 (the 2,198 Statements.v files of #2680); it now takes
7 s (measured as above, in a build-cluster Job sized as the runner).  It fails when the plan's lists do not hold
each touched fuzz target with a .v file once: a fuzz target that no leg holds would not be judged.  A plan that gives
no lists (no unread_units, a plan from before the packing) leaves UNITS empty, and leg i of n then takes the places
i modulo n of the sorted list, as before, so no mix of an old plan and this script fails a run or leaves a fuzz
target unjudged.

Before adding the folders, the base's `pr_checkout.py unread-blobs` fetches the listed units' missing blobs
with the step's token header. At 1,536 or more missing blobs it uses up to four concurrent requests, each of at
least 768 blobs, instead of waiting for GitHub to compress the full set serially. Smaller sets keep one request.
When every missing blob arrives, it prints `acquire: <commit>: <n> blob(s) fetched in <k> request(s)` to stderr, so a
step log shows how many requests the fetch took.
A failed fetch or a blob still absent stops the step and names its path, blob and commit. Each failed request
also reports its exit code and Git's diagnostics. The complete-input guard still runs after the folders join
the checkout.

#### unread_tables: the step overlay

or nothing, where neither the base's pr.yml nor a workflow file it calls has the job unread_tables (docs/checking.md
says why)

#### unread_tables: the step install

as the cluster_tests job installs it (the comment on the workflow-level `UV_REQUIREMENT` value in `pr.yml` says why uv is pinned here)

#### unread_tables: the step baseline

-c: the base's dev/stream/pyproject.toml is the configuration, so no other file is read as one

#### unread_tables: the step ratchet

each listed fuzz target with a .v file, judged whole against its baseline (the tool's header says why whole);
a missing baseline's message gives the command that writes it

### search_rows_rocq

The job runs the tests of the compiled rows, the check job's packs and
verify-unit in the checker image release.yaml pins, with rocq, dune and
ocamlfind required, whenever plan says stream_tools runs (Dispatch issue
OSSV-464). It runs too when the change moves release.yaml's `images.checker`
(the plan's `checker_repin`) on the internal repository, since the test runs
in that image and the plugin builds against its Rocq. The public repository
has no `dev/stream/`, so a repin there does not run it. `required` needs it.
`required` fails where the job was wanted (`stream_tools` is `true`, or
`checker_repin` is `true` on the internal repository) and did not pass, and
where it was not wanted and the job ran. A second step runs, in the same image,
the Rocq cases of `tools/oft/tests/test_lint.py` and of
`dev/stream/bin/test_ossv_check_pod.py`, and the two Rocq cases of
`dev/stream/tests/test_search_rows_identity.py`, which an issue pod of OSS
Verify skips (Dispatch issue OSSV-1314).

On a merge queue group, each route leg of the check (`check_route`, in the
internal repository) also holds each unit that its Job checked and passed,
packs the holds for the search rows after its last part, and uploads those
packs (`dev/stream/docs/search-rows.md`, "Rows from the check job").

The job's steps are in `.github/workflows/search-rows-rocq.yml`, which the
job `search_rows_rocq` of `pr.yml` calls, so that `pr.yml` stays under the
490,000 bytes that `workflow-size.yml` allows. GitHub runs it from the same
commit as `pr.yml`. The job in `pr.yml` keeps its `needs`, its `if` and its
`permissions`, and passes the checker image, the plan's output `checker`, as
the input `checker`. The called workflow holds the runner, the time limit and
the steps. It declares `permissions: {}` and `cache-mode: none` at its top,
and its job `test` takes `contents: read` (the checkout) and `packages: read`
(the image pull), which the calling job grants. A called workflow does not
take its caller's `env` or `defaults`, so it sets the two of `pr.yml`'s that
its steps read: bash as the shell, and `PYTHONDONTWRITEBYTECODE`.

The sections below give the reasons for the job and `required`. The two
sections on `check_route`'s steps, "search rows: the pack" and "search rows:
the upload", are in `dev/stream/docs/search-rows.md`.
The `# why: docs/checking.md#<anchor>` links in both workflow files point
here. The `search_rows_rocq` link also covers its subsections.
Each section starts with the text of the comments that were in `pr.yml`,
without their `# ` marks. That text is word for word, except in
"search_rows_rocq: the job", "search_rows_rocq: when the job runs",
"search_rows_rocq: the checkout" and "search rows: required". The first lines
of the first and the last now also say that the job runs when the change moves
the checker image, and those of the first two that it waits for the plan alone
(Dispatch issue OSSV-1118, R1). The first line of the checkout's section now
also names `tools/oft/`. No comment of `pr.yml` was the text of
"search_rows_rocq: the tools' dependencies" or of "search_rows_rocq: the Rocq
cases". A comment that was at the end of a line comes after the key of that
line.

#### search_rows_rocq: the job

The tests of the compiled rows and their Rocq plugin, of the rows from the check job's pack and of verify-unit
(dev/stream/tests/test_search_rows_{compiled,check_unit,verify}.py) in the checker image release.yaml pins.
stream_tools runs them where their Rocq cases skip; here OSSV_ROCQ_REQUIRED=1 makes a missing tool fail
(OSSV-464).  It runs the change's own code, so after the plan, and when stream_tools runs or the change moves the
checker image.

`packages: read`: the pinned checker image from ghcr.io

#### search_rows_rocq: when the job runs

as the tests job: !cancelled(), plan's own result and its hold, which skips a draft (that job says why)

The job also needs the plan's `stream_tools` to be `true`, or its
`checker_repin` to be `true` on a repository other than
theorem-labs/oss-verify-proofs, which has no `dev/stream/`. So a repin that
breaks the plugin fails this job, and not the next change under
`dev/stream/`.

It starts on `stream_tools`, which the reach step answers true in every run
whose base's tree lists `dev/stream/`, a draft's included
([tools/oft/README.md](../tools/oft/README.md#what-runs-where), THE STREAM
TOOLS): every pull request of the internal repository, every merge queue group
and every push to main that no merge queue run checked. Its hold skips a
draft. Over 23 successful pull-request runs of #2603's branch, its job
`search_rows_rocq / test` took 110 to 143 s on the 4-core runner, 138 s at
p90. GitHub bills that as 3 minutes, and a 4-core minute as two, so 6 billed
minutes a run.

#### search_rows_rocq: the runner

Disk: the checker image beside a checkout, as in the controls job, which says why the 4-core runner.

#### search_rows_rocq: the checkout

dev/stream/ and tools/oft/, one commit: all that the tests read

`persist-credentials: false`: the change's code runs here, and this job fetches nothing more

One commit is what actions/checkout fetches when no `fetch-depth` is given.

#### search_rows_rocq: pytest

uv pinned as in stream_tools' install step; the dev group less ruff from dev/stream/uv.lock (--locked), as
pure-Python wheels for the image's python3 (3.12), on a PYTHONPATH the container reads.

#### search_rows_rocq: the tools' dependencies

The lint test of `tools/oft/` imports PyYAML and idna, which the checker image
lacks. This step installs `tools/oft/requirements.txt`, pinned and hashed, as
wheels for the image's python3 (3.12), into a folder of its own. Only the
lint test's run puts that folder on the container's `PYTHONPATH`. The other
tests of the job still run on the standard library and pytest alone.

#### search_rows_rocq: the test

The tests build the plugin and the planted unit in a temporary directory and write nothing under dev/stream/:
the tree and pytest mount read-only, scratch and HOME are the image's /tmp, and there is no network.

The container starts in `/work/dev/stream`, so the paths of the three test
files are relative to that folder. The runner's bash expands
`tests/test_search_rows_{compiled,check_unit,verify}.py` to the three paths.

#### search_rows_rocq: the Rocq cases

The step runs the cases that compile Rocq and that ran only in issue pods:
the compile of the module-type variants in `tools/oft/tests/test_lint.py`, and
the four Rocq classes of `dev/stream/bin/test_ossv_check_pod.py` (Scan's
`test_spans_match_rocq_time`, Loop, Goals and ServeRocq), and the two Rocq
cases of `dev/stream/tests/test_search_rows_identity.py`
(`test_the_compiled_rows_are_the_same_bytes_under_the_file_before_its_move`,
with both of its parameter sets, and
`test_planted_two_blocks_that_import_one_notation_two_ways_fail_the_old_dump_and_dump_on_retry`). An issue pod of OSS
Verify refuses each Rocq compile, so there these cases skip and give the
reason. Here `OSSV_ROCQ_REQUIRED=1` makes them fail when a tool that they need
is missing or refused.

The step names each case by its pytest node id, not by `-k`. A node id that
names no case makes pytest exit 4, so a renamed case fails the step. `-k Loop`
and `-k Goals` would also take LoopParts, LoopFake and GoalsParts, which run
anywhere.

The lint test runs from `tools/`, where its package `oft` is. The warm check's
test runs from `dev/stream/`, so pytest reads that folder's `pyproject.toml`
and `conftest.py`, as in the other jobs that run it. The step runs both, and
fails when either fails. As in the step before it, the tree and pytest mount
read-only, scratch and HOME are the image's /tmp, and there is no network.

The step runs whenever the job runs: on every pull request of the internal
repository that is no draft, in every merge queue group and on every push to
main that no merge queue run checked ("search_rows_rocq: when the job runs").
So every change to `tools/oft/lint.py`, to the warm check's tool or to their
tests runs these cases.

#### search rows: required

the compiled rows' test in the checker image, which runs on the same answer as stream_tools, and on a checker repin

The plan's `stream_tools` is `false` where the base's tree lists no
`dev/stream/`; in every other run it is `true`
([tools/oft/README.md](../tools/oft/README.md#what-runs-where)). Its `checker_repin`
is `false` when release.yaml's `images.checker` is the base's. `required`
reads both answers, and fails on an answer that is neither `true` nor
`false`. When neither answer wants the job, the job must be skipped, and
`required` fails when it ran.

## Checks of record outside a run

A run of `pr` does not check again what a check of record outside the run
already checked. The plan job's step `the parts a check of record outside this
run checked` (its id is `elsewhere`) decides that, with the base's tools, and
`required` reads its answers. Two changes have such a check of record: the tree
the base pins with a deferred check, and a merge queue group, or a pull request
that is not a draft, whose markers stand for every planned part (the `pr` row
above gives the rules). This section says why each rule is there.

A check job would compile the same proofs against the same statements with
the same checker a second time, for the same answer: the OSS Verify lead
forbade such re-checks of unchanged proofs on 2026-11-01. A pull request's own
run reads its own comments, for the head its merge commit merges, and the
plan's keys over that merge commit: #1478 was proved on the build cluster,
and its run otherwise checked it again for two hours.

The tree the base pins with a deferred check
([tools/oft/migration-pin.yaml](../tools/oft/migration-pin.yaml)) names that
tree, whichever tools judge it, and its `check_of_record` is a sentence, which
defers nothing alone. The deferral holds only where the base's
`dev/stream/data/corpus-checks.tsv` records a `pass` of each planned part at
its key, among the rows the `corpus_rows` job recomputed before they merged;
otherwise the tree goes on as any other change does. Where it holds, every
planned unit is deferred: the elsewhere step empties `plan.json`, so the plan
job's `units` is 0 and `checked_elsewhere` is `true`. A check job starts when
`units` is not 0 and `checked_elsewhere` is not `true`. The second answer
matters for a base whose `plan-elsewhere.sh` predates `units`: such a script
writes no `units`, so the plan job's `units` is the plan step's count, and
`checked_elsewhere` alone keeps the check jobs off.

For the markers the answer is for the whole run: they stand for every planned
part or for none. The paths decide first. A change to a path a check reads --
a statement, `theories/`, `toolchain/`, `.github/`, `release.yaml`,
`dune-project`, a counterexample, a finding, a `projects/<p>/unpatched.yaml` --
leaves the run its checks, whatever the markers say, and
[plan.paths_a_check_reads](../tools/oft/plan.py) is the list. Then the keys: a
part's content key holds everything its check reads, the unit's own files,
every proof library its check may read, its statements, `theories/`,
`toolchain/allowed-axioms.txt`, its project's rows, the images and the checker,
so equal keys say that nothing that part's check reads moved between the two
trees. That, and not the paths, is what makes the skip safe.

A key says nothing about the tools that computed it. On 2026-11-06 a lane
posted markers whose keys were computed with `main`'s tools while its
build-cluster runs had executed the older tools of the pull requests' heads,
from before #2109 moved `keys.checker`: the keys matched, although no run had used
`main`'s checker. So a marker names the checker its check of record ran under,
and that id must be the `keys.checker` of the tree the run checks (the OSS
Verify lead, 2026-11-06 18:10Z). The step reads that id and its base's with
the base's tools, from the checkout the plan keyed. A change that moves
`keys.checker` takes no marker at all, since its markers can name only its own
checker and a change is not judged by its own checker: none is read for it, and
it keeps the migration pin's route. With the path rule in place that refuses no
marker the paths accept, since such a change changes a file of the checker.

A merge queue group's entries are cumulative. The queue branch names the last
one (`gh-readonly-queue/main/pr-<n>-<base>`, with the group's base at its
end), and each commit from the base to the group's head names its own, `(#n)`
at the end of its first line. The commits must name as many pull requests as
the group has commits, and the last commit must name the branch's. That is two
calls of the API for a group, where the association API would take one per
commit. A group this step cannot read so (no base to compare with, a compare
that is no commit list or longer than its one page, a commit that names no
pull request) keeps its checks, and the step prints why. Every marker is read
by one text, between `# vm evidence` and `# end of vm evidence`, which the
step, `required`'s acceptance of a check held for the label, and
release-check's marker step hold word for word.

A key that differs from the one the marker of the group's last entry
recorded, for a unit that one pull request recorded under one key, fails the
plan job: the evidence that pull request carries was measured on another tree.
The queue takes that entry out, and its owner measures it again at its new
head and queues it again (the OSS Verify lead, 2026-11-01). A full check of
such an entry would hold the queue for every entry behind it: #613 held six
approved pull requests for three hours on 2026-11-01. A group that fails takes
out the entry its branch names and no other (GitHub's "Managing a merge
queue"), so an earlier entry's moved key leaves this group its checks, and so
does a moved key in a pull request's own run, which has no queue entry to take
out. A change of a unit's statements moves its key.

No hosted job can check a unit of the plan's `cluster` in the time it may
run: GitHub would cancel the job before the check ends, and every entry behind
the group would wait for it. So, when the markers do not stand and the plan
holds such a unit:

- in a merge queue group, the plan job fails in minutes, before any check job
  starts. Its line names the unit, why the markers do not stand, and the
  unit's route: the command that checks it on the build cluster, the stream's
  queue check of pull request `<n>`, the one the reason is about, and
  then a new enqueue; or, for a change no marker can cover -- one that changes
  a path a check reads, or that moves `keys.checker` -- a deferred check in
  `tools/oft/migration-pin.yaml`;
- in the run of a pull request into a `main` whose merge queue checks it after
  the run, with the label `check` or without it, the unit leaves `plan.json`.
  `required` names it on a line of its own, `checks skipped: <unit> is checked
  on the build cluster before the merge queue (<route>)`, and passes when every
  other planned unit passed or is held for the label. The route is
  the queue check of `<n>`, or, for a change no marker can cover, the deferred
  check in `tools/oft/migration-pin.yaml`. On the first route the group then
  fails for that unit until a marker covers it. On the second no marker ever
  does: the group passes only once the base pins its tree with a deferred
  check and its `dev/stream/data/corpus-checks.tsv` records a `pass` of each
  planned part at its key, which the plan job answers before it reads a
  marker;
- in any other pull request's run, no merge queue checks the change after the
  run, so every unit stays with the run's check jobs, as before this rule.

The units of the `cluster` that a pull request's run leaves to the group leave
`plan.json` by `oft plan-drop`, with the base's tools: the plan is not dealt
again (`plan.drop_units` says why), and a job left with no unit goes. The plan
job hands `required` these outputs:

- `planned`, the units the plan step planned;
- `units`, those left to the check jobs, which start when it is not 0 and
  `checked_elsewhere` is not `true`;
- `checked_elsewhere`, `true` when a check of record stands for the run, and
  its note, one line that names each marker;
- `cluster_skipped`, one `<unit><TAB><route>` line for each unit of the
  `cluster` that a pull request's run left to the group.

`required` fails a plan that left more units than it planned, or fewer with no
check of record and no unit of its `cluster` for the rest. With a check of
record it fails a run whose `check` or `fetch-drafts` job ran, since the plan
file is empty there, and prints the note, `checks not run here: <n> harnesses
planned; ...`, in its log and its summary.

## A project or a harness at its own model

Any project may name its own model commit and its own checker image in its
`project.yaml`, in place of release.yaml's: a public project as well as a
`release: private` one. Any one fuzz target may name its own in its
`harness.yaml`, in place of its project's. A file names both blocks or
neither.

In a `project.yaml`, the two blocks stand where the schema lists them, after
`status` and `release` and before `enrolled`, and the enrollment keeps them
there:

    semantics:
      name: rocq-linux-process-semantics-core
      version: unreleased
      repository: https://github.com/theorem-labs/rocq-linux-process-semantics
      commit: <the model commit, 40 hex>
      published: true
    images:
      checker: ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>

In a `harness.yaml`, the two blocks are the last two top-level entries of the
file, after every other entry. The enrollment writes `semantics` first, and
lint takes the two in either order. A blank line and a comment line can stand
directly above them:

    # this fuzz target's own model and checker, in place of its project's
    semantics:
      name: rocq-linux-process-semantics-core
      version: unreleased
      repository: https://github.com/theorem-labs/rocq-linux-process-semantics
      commit: <the model commit, 40 hex>
      published: true
    images:
      checker: ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>

`semantics` has the form of release.yaml's `semantics`. Its `name` is
release.yaml's, because a file's own model is the same package at another
commit. Its `repository` is the public repository of the model, the one value
that the schema allows. `published` is there when the model is public at that
commit. `images` holds the checker, by digest: the image that
[images.yml](../.github/workflows/images.yml) built at that model commit, and,
in a `project.yaml` and a `harness.yaml` alike, the record of its build when
the checker is a build of Theorem's fork of Rocq (below). It holds no runner:
the runner image stays release.yaml's. The commit has a line in
[tools/oft/model.yaml](../tools/oft/model.yaml) (step 1 below).

The model of a fuzz target is that of the first of these three files that
names both blocks: its `harness.yaml`, its project's `project.yaml`, and
release.yaml. So the blocks of a `harness.yaml` are in force for that fuzz
target alone, and the blocks of a `project.yaml` are in force for each other
fuzz target of the project.
[tools/oft/unitmodel.py](../tools/oft/unitmodel.py) gives each unit its model
in this order, and names the file whose blocks are in force. It fails closed.
It refuses a file that names one block without the other, names that file,
and never reads another file's model in its place. It refuses every fuzz
target of a project whose `project.yaml` it refuses, whatever the
`harness.yaml` of the fuzz target names. It reads each field whole, and
refuses, naming the file, a checker that is not one image by digest
(`<name>@sha256:<64 hex>`, with no space or line break) and a
`semantics.commit` that is not 40 lower-case hex, in a `harness.yaml`, a
project's `project.yaml`, and release.yaml alike. Its command line prints one
line per unit, so a value with a line break in it could print a line for
another unit. It gives no record of the checker's build (below): the record's
readers read `images.checker_build` from the block itself.

The lint rule `model-field` holds this form in each `project.yaml` and each
`harness.yaml`, on every lint ([tools/oft/README.md](../tools/oft/README.md)).
It refuses one block without the other, a `semantics.name` that is not
release.yaml's, a checker of another form, and a top-level key that the
schema does not list and whose name reads as a model's, such as `model:` or
`checker:`. It also holds two rules of spelling and place:

- In both files, the key of each block is a line that is `semantics:` or
  `images:` and nothing else, at column 0: no quote, no escape, no indent,
  and nothing after the colon on that line, so `images: {...}` on one line is
  refused. Lint checks that line alone, not the form of the mapping below it.
  The resolver parses a `harness.yaml` only when its bytes hold `semantics` or
  `images`, so lint passes no spelling of a block that the resolver can miss.
- In a `harness.yaml`, the two blocks are the last two top-level entries of
  the file. The key and the view of each other unit of the project
  hold the file without them (below), and that cut takes whole lines at the
  end of the file. A `project.yaml` has no such rule, because no key cuts its
  blocks.

When release.yaml's checker is a build of Theorem's fork of Rocq, with its
record `images.checker_build`, the own checker of a project or of a fuzz
target is a fork build too, and the `images` of its `project.yaml` or its
`harness.yaml` holds its record as `checker_build`, in release.yaml's form, as
the images.yml run that built the checker prints it. Its `contexts.lps.commit`
is the file's `semantics.commit`, and its `contexts.lps.paths` and
`contexts.lps.tree_sha256` are the pathspecs and the `sha256` of that
commit's line of [tools/oft/model.yaml](../tools/oft/model.yaml). Before the
switch to the fork's Rocq, release.yaml holds no record, and no file may hold
one: no period has two checkers deciding a verdict. Each reader of the record
reads a `harness.yaml`'s as it reads a `project.yaml`'s. `model-field` holds
each value that the record copies to the value it copies. It holds the four
values that it copies from defaults of `toolchain/checker.Dockerfile` with
`oft lint --release` only, and it does not hold `rocq.opam_version`, because
a project or a fuzz target has no `rocq.version`. It refuses the own checker
of a `project.yaml` or a `harness.yaml` with no record beside release.yaml's
record and a record beside none, and refuses two records for one checker
image, in two files or in a file and release.yaml. `oft revisions` takes the
fork that the record of the file in force names as part of the model of the
fuzz target's statements ([versioning.md](versioning.md)). The plan job of
pr.yml counts a change of the record as a move of the checker, and the
`lps_pin` job holds a moved checker to the record's packages and labels
(below).

A release keeps the two blocks of each file that it publishes, while their
model commit is public
([A release with units at several models](#a-release-with-units-at-several-models)).

What each reader does with a unit at its own model, a fuzz target whose
`harness.yaml` or whose project's `project.yaml` names both blocks:

- Before the unit, `oft check` prints
  `<unit>: model <commit>, checker <ref> (projects/<p>/project.yaml)`, or
  `<unit>: model <commit>, checker <ref> (projects/<p>/<h>/harness.yaml)`
  when the fuzz target names its own model: the line names the file whose
  blocks are in force. `oft check` checks the unit in the image that it runs
  in, so run it in the checker that this line names.
- The content key of each build part of the unit holds the checker of the
  unit ([tools/oft/keys.py](../tools/oft/keys.py)). So a check in another
  checker never counts for the unit. The key holds the blocks of a fuzz
  target by its statement folder, which holds its `harness.yaml` whole, and
  the blocks of its project by `project.yaml`. Every key of a project also
  holds each `harness.yaml` of the project, and holds one whose bytes hold
  `semantics` or `images` as its filtered copy: its text without its two
  blocks, and without the comment and blank lines directly above them
  (`unitmodel.strip_model`). The view of a unit holds the same filtered copy
  of the `harness.yaml` of each other unit of the project
  (`python3 -m oft.unitpaths --siblings-to`), so a check reads no file that
  its key does not hold. So the model of one fuzz target moves the keys of
  that fuzz target, and no key of another fuzz target of its project. A
  `harness.yaml` that holds neither word is keyed and mounted whole, as
  `project.yaml` is.
- The fingerprint of each statement hashes the `semantics.version` of the
  model of its unit, and `oft revisions` marks the statements of a unit
  model-changed when the model of that unit changes
  ([versioning.md](versioning.md)).
- The page of the fuzz target, when it has a published build, names, in its
  section "Check it", the model commit and the checker image that its check
  needs, and the file that names them.
  The README names each project and each fuzz target at its own model;
  `PROOFS.md` names each proved fuzz target at its own model.
- A `harness.yaml` or a `project.yaml` whose two blocks are release.yaml's
  model (its name, version, repository and commit) and checker puts the fuzz
  targets that take them at no other model, so they are checked in
  release.yaml's checker. Their pages, the README and `PROOFS.md` name them at
  the default model, as they name a fuzz target whose files name neither
  block. Only in a project at another model is a `harness.yaml` of this kind
  named, by that file, with release.yaml's model commit and checker: the
  project's model is not the model of its fuzz target.
- The lint rule `model-import` refuses a `Require` of a file that is checked
  at another model, such as a file of another fuzz target at another model,
  of the same project or of another. So two fuzz targets of one project at
  two models meet in no proof. With `--release`, the rule `model` holds each
  model commit that a `project.yaml` or a `harness.yaml` names to its line of
  [tools/oft/model.yaml](../tools/oft/model.yaml), and the rule `pins` holds
  that commit to a branch or tag of the public repository of the model.
- The plan job of pr.yml finds each `project.yaml` and each `harness.yaml`
  whose blocks the change moves (below). A change of the blocks of one fuzz
  target moves the keys of the parts of that fuzz target alone, so the plan
  checks that fuzz target and no other fuzz target of its project. CI's check
  jobs run each unit in its own checker, which the resolver gives them with
  the file that names it
  ([tools/oft/ci/check-units.sh](../tools/oft/ci/check-units.sh)). The
  `lps_pin` job, by the base's copy of its action
  [tools/oft/ci/project-models](../tools/oft/ci/project-models/action.yml),
  holds each model that a `project.yaml` or a `harness.yaml` names to its line
  in [tools/oft/model.yaml](../tools/oft/model.yaml), verifies the
  attestation of its checker, and compiles `theories/Shapes.v`, `Images.v`,
  `Driver.v` and `ClassifierShapes.v` in it. Each message of those steps
  names the file. For a checker that a change moves, it also holds the
  image's opam packages to `toolchain/checker.Dockerfile`'s, or, where the
  file's `images.checker_build` records a fork build, to the list that the
  record names, and it holds the image's `oss-fuzz-theorems.rocq.*` labels to
  the record's `rocq` values: an image with those labels needs a record, and
  a record needs an image with those labels. The digest of such an image
  names one image manifest, never an image index or a manifest list, read
  from the manifest's own bytes as for release.yaml's checker.
- [images.yml](../.github/workflows/images.yml) builds two checkers, the
  stock one and one from Theorem's fork of Rocq, for each model commit that a
  `project.yaml` or a `harness.yaml` names and that has a line in
  `tools/oft/model.yaml`. Its verify-pins job verifies the attestation of
  each checker image that a `project.yaml` or a `harness.yaml` names.
- The weekly run makes the ELF snapshots of each unit with the
  `elf-snapshot` of the model of that unit.
- In Theorem Labs' internal repository, the build cluster submits each build
  job of such a unit in the checker that its `harness.yaml` or its
  `project.yaml` names, by digest (from the run's `--image` when that has the
  same digest), and never in release.yaml's checker. The stage step of the
  build cluster's N6 driver records the checker of each unit with the file
  that names it, and the view of a pod holds the filtered copy of the
  `harness.yaml` of each other unit of the project, as the view of a
  CI check does. The check-of-record tool counts a check of such a unit only
  when it ran in the checker of the unit (`dev/stream/docs/n6-runs.md`,
  `dev/stream/docs/check-of-record.md`).
- The paired run's `dev/evals/paired-run/check/ship-cluster.sh` takes the
  checker of a unit at its own model. It asks the resolver of the checked
  commit for the checker of the unit, and submits the check in that checker.
  It stops, and names the unit, when the resolver refuses a file. The lane's
  VM route, which read release.yaml's checker for every unit, also for a unit
  at its own model, is retired: OSSV-665 removed it with the lane's folder.
- The enrollment (`tools/enroll/`) makes the segments of the binaries of each
  fuzz target in the checker of its unit, with one container for each
  checker (`tools/enroll/segments.sh`). A fuzz target that the base has takes
  the base's answer for its unit, and a new fuzz target takes its project's.
  The facts that the enrollment writes keep the blocks of each `project.yaml`
  and of each `harness.yaml` as the base branch has them, with the blocks of
  a `harness.yaml` as its last two entries, whether the fuzz target is
  carried or rebuilt. The enrollment sets the system-call statuses of a unit
  only when the system-call check ran at the unit's own model commit: the
  commit of the manifest's `binary_checks.model`
  ([tools/enroll/facts.py](../tools/enroll/facts.py)). That check runs in the
  public checker, at the model of the public release, so a unit at another
  model commit gets no system-call statuses from an enrollment. The
  description of the facts pull request says when they set none.

`lps_pin` runs when a change moves the `semantics` or `images` of a
`project.yaml` or a `harness.yaml`, those of a new file among them, or changes
`tools/oft/model.yaml`. The checker of a file whose `semantics` changes must
hold the files of the new model, or the change is refused. A checker image
that a change moves, release.yaml's or one that
a `project.yaml` or a `harness.yaml` names, is held to the change's own build
definition ([above](#what-ci-runs)), which the workflows call the rollback
rule: so no change rolls a checker back to an image of an older reviewed
definition, such as one of stock Rocq 9.2.0, which accepts public proofs of
False. The plan job compares each `project.yaml` and each `harness.yaml` that
the change lists with the base's, read from git, by the base's
[tools/oft/ci/model-projects.py](../tools/oft/ci/model-projects.py) and the
base's PyYAML, since that job runs no code of the change; release-check runs
the pushed commit's own copy, as its plan runs that commit's tools. It names
a moved `project.yaml` by its project, and a moved `harness.yaml` by its
unit, `<project>/<harness>`. A file that cannot be read on either side counts
as moved.

The base's tools hold the steps that check the model of a project or a
harness, and the rollback rule
([tools/oft/ci/project-models](../tools/oft/ci/project-models/action.yml)).
A base without them (the change that brings them, its merge queue group and its
push, and on the public repository the release push that first carries them)
leaves `lps_pin` nothing it trusts to run them, so the job fails closed there: a
`project.yaml` or a `harness.yaml` that names either block fails it, and so
does a repin of release.yaml's checker. On the public repository such a repin
passes, as the action's rollback rule passes there: that repository holds no
attestation, so it knows no commit an image was built at, and the repository
whose images.yml built the image held it to the rule. A base without
`model-projects.py` counts each `project.yaml` and each `harness.yaml` that the
change lists as moved, so `lps_pin` runs and this rule applies.

Only `theories/Shapes.v`, `theories/Images.v`, `theories/Driver.v` and
`theories/ClassifierShapes.v` compile at every model. A unit is at another
model when its model or its checker is not release.yaml's, so a project or a
harness that names release.yaml's model commit with another checker is at
another model ([tools/oft/unitmodel.py](../tools/oft/unitmodel.py),
`at_another_model`). `oft check` of such a unit builds only those four files
of `theories/`, and the content key and the CI view of its build hold only
them and `theories/dune`, so a change to `theories/Premises.v` re-checks no
such unit; a unit at release.yaml's model builds, keys and views all of
`theories/`. A unit at its own model that needs the premise lemmas keeps its
own copy, at its model, in its proof library, and the lint rule
`model-import` refuses a `Require` of a file that is checked at another model.
The shared proof library `common/` compiles at every model, since a unit at
any model may require it: `model-import` refuses a `Require` in it of a file of
`theories/` other than those four.

To name a model for a project or for one fuzz target:

1. Add the model's line to [tools/oft/model.yaml](../tools/oft/model.yaml) in
   its place by age (the lines run newest first), with its commit, its git
   tree, the `sha256` of its cut, and `cut: toolchain/lps-core.paths`, or the
   cut's pathspecs under `paths:` when its cut is not the one that file lists.
   The pull request's checks and review judge the change.
2. When that change is on `main`, run images.yml on `main` with the `model`
   input set to the commit:

       gh workflow run images.yml --ref main -f image=checker -f model=<commit>

   It cuts the model as its line says and builds two checkers from it, the
   stock one and one from Theorem's fork of Rocq, each with the line's
   `sha256` as `LPS_TREE_SHA256`. It pushes and attests both, and its summary
   prints the record of the fork build.
3. Set the two blocks, in the form and the place above: in the project's
   `project.yaml`, or as the last entries of the fuzz target's
   `harness.yaml`. `semantics` is at the commit. Before the switch to the
   fork's Rocq (release.yaml holds no `images.checker_build`),
   `images.checker` is the digest of the stock checker that step 2 pushed,
   with no record. From the switch on, in either file, `images.checker` is
   the digest of the fork checker, and `images.checker_build` is the record
   that the run's summary prints for it, copied whole. A release of the
   project carries the file once the model commit is public
   ([below](#a-release-with-units-at-several-models)).

### A release with units at several models

A release keeps the `semantics` and `images` blocks of each `project.yaml`
and each `harness.yaml` that it publishes, while their model commit is public
(below). So one release can hold fuzz targets at several models. Its
release.yaml names the default model and checker: those of each fuzz target
whose `harness.yaml` and whose project's `project.yaml` name neither block.
`oft release-tree`
([tools/oft/release_tree.py](../tools/oft/release_tree.py)) keeps every other
byte of a `project.yaml` that it edits. A `harness.yaml` that it writes again
keeps the order of its keys, so its blocks stay its last two entries.

A project that the release holds back whole carries its held form, which
names no model. The release does not carry a fuzz target that
`private_harnesses` holds.

The release states the model of each fuzz target in these places:

- [index/harnesses.tsv](../index/harnesses.tsv) has one row for each fuzz
  target. Its last two columns, `model` and `checker`, give the model commit
  and the checker image of that fuzz target. Each row has them, also the row
  of a fuzz target at the default model.
- The page of a fuzz target at its own model that has a published build,
  `projects/<project>/<harness>/README.md`, names its model commit, its
  checker image and the file that names them, in its section "Check it".
  The page of a fuzz target at the default model says that the check needs
  the checker image that release.yaml names.
- The Versions table of the README names each project and each fuzz target
  at its own model, and `index/PROOFS.md` each proved fuzz target at its own
  model, with its model commit and its checker image.
- The page, the README and `index/PROOFS.md` name a fuzz target whose file
  names release.yaml's model (its name, version, repository and commit) and
  checker at the default model
  ([above](#a-project-or-a-harness-at-its-own-model)).
- The resolver gives the model commit and the checker of each fuzz target,
  and the file whose blocks are in force. Run it in the top folder of the
  release, with PyYAML installed, as `./oft` needs it:

      PYTHONPATH=tools python3 -m oft.unitmodel --json --all

  It prints one JSON object for each fuzz target. Its key `where` names the
  file whose blocks are in force. Its key `from` names that file as a word:
  `harness`, `project` or `release`.

To check a fuzz target at its own model, use the command of its page. Run
`./oft fetch <project>` and the `pip install` command of the README's
section "Check a proof" first. Then run the `docker run` command of the page
in the top folder of the release. `oft check` checks a fuzz target in the
image that it runs in. So a check in the checker that release.yaml names is a
check at another model. Before the fuzz target, `oft check` prints the model
commit, the checker and the file that names them (above).

The command on the page uses `--parts statements,proofs` for a fuzz target
with a proof and `--parts statements` for one with statements alone. Omitting
`--parts` also runs each counterexample under qemu. The checker image has no
qemu ([above](#what-oft-check-does)).

Before a release publishes a checker image that a `project.yaml` or a
`harness.yaml` names, and that the public repository does not name yet, the
gate of the release holds that image as it holds release.yaml's checker
([trust.md](trust.md)):

- It builds the image again from the release's
  `toolchain/checker.Dockerfile`, with the cut of the model commit that the
  model's line of [tools/oft/model.yaml](../tools/oft/model.yaml) gives, and
  with that line's `sha256` as `LPS_TREE_SHA256`, as images.yml builds it.
  When the `images` block that names the image holds the record of its fork
  build (`checker_build`), the build also takes that record's
  `rocq-opam-released` context and `OPAM_PACKAGES`.
  It compares each file that the build installs with the published image.
- It compares the hash of the cut of the model commit with the `sha256` of
  the line.
- It scans every byte of the layers that the published image adds to its
  base image.
- It holds the model commit to a branch or a tag of the public repository of
  the model.

The gate checks each fuzz target in its own checker. It builds the `.vo`
files of the fuzz targets of one checker in that checker. At a model other
than release.yaml's, it builds only the four files of `theories/` that
compile at every model (above). A checker is built from one model, so the
gate stops when two models name one checker.

A release publishes a fuzz target at its own model only when its model
commit is public: the `main` branch of the public repository
rocq-linux-process-semantics holds the commit, or one of the tags of that
repository is the commit. Until then, a publication keeps the fuzz target as
the public repository has it:

- A fuzz target that the public repository has keeps its files and its entry
  in `project.yaml` as the public repository has them.
- A fuzz target that the public repository does not have gets no folder. Its
  entry in `project.yaml` gets the status `not-included` and the reason
  `not-yet-included`: "built, but not included in this release yet". When
  every fuzz target of the project is of this kind, the project is not
  published, because it has no binary to publish.
- A `project.yaml` whose model commit is not public keeps the `semantics`
  and `images` blocks of the public repository, or no blocks when the public
  repository has none.
- A fuzz target that keeps its published files also keeps its published
  build record, which names the release archives of its project by their
  SHA-256. So when those archives would change, the whole project waits until
  the model commit is public. The other projects publish.

Both routes of a release ([trust.md](trust.md)) carry fuzz targets at their
own models. In Theorem Labs' internal repository, the publication of a
project is `publish.yml` with its gate `publish-gate.yml`, and a platform
release is `platform-release.yml`, which calls the same gate. Each reads the
tree with the tools of the public repository, so while those tools cannot
read a fuzz target's own model (their `tools/oft` has no `unitmodel.py`), a
release whose tree has a fuzz target at a model other than release.yaml's
stops before those tools read the tree: `plan.py` and `verify` stop with
`P's tools read no unit model: a platform release ships them first`. So the
first platform release with these tools has no such fuzz target, and the
releases after it may. A file names another model when its `name`,
`version`, `repository`, `commit` or checker is not release.yaml's.
