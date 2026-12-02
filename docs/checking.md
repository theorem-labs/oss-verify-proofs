# How a proof is checked

The verdict on a proof is one command, `oft check`, run in the checker image
that [release.yaml](../release.yaml) names (`images.checker`), or in the one
that a project or a harness names for its own model
([A project or a harness at its own model](#a-project-or-a-harness-at-its-own-model)).
This page says what that command does, which Rocq it uses, how it audits
axioms, and what CI runs.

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
   `Statements.v` and `Characterise.v`. For a fuzz target whose halts statements
   split at the counting bit, `Statements.v` also imports that target's
   `ScriptedShapes.v`.
3. builds the harness's proof library,
   `projects/<project>/<harness>/proofs/lib/`, if it has one (once), with dune
   from the `lib/dune` file that `oft generate` writes, and refuses a library
   with any other build file. Then dune builds the harness's proof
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
checker image and `--parts counterexamples` in the runner image.

In CI, `oft lint`, `oft plan` and `oft check` always run from the base branch
of a pull request, never from the pull request. The statements also come from
the base branch, except in a release pull request, which changes the facts on
purpose ([pr.yml](../.github/workflows/pr.yml)).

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

A proof may not declare an `Axiom` or a `Parameter` or end in `Admitted`, nor
declare an axiom another way: `Declare Instance`, `Declare Module`, or a
`Variable`, `Hypothesis` or `Context` outside a Section. It may not carry a
`deprecated` or `warn` attribute, whose note Rocq prints wherever the theorem
is used, or go back in the file with `Reset`. `oft lint` refuses these on
sight. An `Admitted` lemma is an axiom, so the audit would refuse a proof that
uses one in any case, and it refuses every one of these axioms too.

## `rocqchk`

`rocqchk` is not part of the verdict, and CI does not run it. `oft check
--rocqchk` adds it as an independent second check of the compiled libraries:
`rocqchk -o -bytecode-compiler no`, once per harness over its statements and
once per harness over the wrappers of all its proofs and their closure, with
every axiom that it reports checked against the allowed list. Without its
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
| [pr](../.github/workflows/pr.yml) | each pull request, each merge queue group, and each push to `main` | `oft lint`, `oft generate --check`, the tests of `tools/oft`, the controls in `tests/`, and `oft check` on each part of each harness that the change affects. A change that touches `release.yaml`, `toolchain/`, `theories/` or `tools/oft/model.yaml`, or a project's or a harness's `semantics` or `images` ([its own model](#a-project-or-a-harness-at-its-own-model)), also passes the LPS pin check (the `lps_pin` job), which holds the model's two pins to one hash — `release.yaml`'s `semantics.commit`, cut to `toolchain/lps-core.paths` and hashed as the image build hashes it, is `toolchain/checker.Dockerfile`'s `LPS_TREE_SHA256` —, verifies that the checker and runner images `images.checker` and `images.runner` name carry the attestation images.yml made on `main`, holds an image the change repins to the change's own build definition (below), and, when `theories/` changes or the checker image moves, compiles the change's `theories/` in that image; it waits for the plan alone, so a draft runs it too, and `required` fails such a change when the job did not pass. The job `made_from` runs `made_from.py --check` of each unit that holds a `made_from.py` or a `made-from.tsv` under its `proofs/provenance/` at the change's head, when the change touches any path there or the unit's `images/dune`. It fails such a unit, and runs no code of it, when the unit holds a `made_from.py` or a `made-from.tsv` under its `proofs/provenance/` anywhere but `evidence/licence/`, or one of the two there without the other. A change that deletes both files of a unit, or moves both out of its `proofs/provenance/`, names no unit, so the job does not check that unit. It checks every unit with a record when the change touches `dev/licence/`, `tools/oft/rocq.py`, the job itself, the reach step's `MADE_FROM_READS` line, a `.gitattributes` or a path git quotes, or when the run has no base to compare with, with the tests of `dev/licence/` in that case. When the plan's hold is `none` (in a merge queue group, on a push, and on a pull request that is no draft and has the label `check`), the job also checks each unit with a `made-from.tsv` under its `proofs/provenance/` whose `proofs/` the change touches outside `proofs/provenance/`. `made_from.py --check` exits 3 when the record names no path twice, and every row that differs is one a run gives again, for a file that the record holds in no row of another kind. Exit 3 fails a unit as exit 1 does. For a unit that this last reason alone names, exit 3 is a warning. That warning gives the number of rows that differ and the first 20 of them. Exit 5, a defect of the generator's own code, fails every unit. With base tools that have content keys, a part is checked when its key differs from its key at the base; the key holds the statements the run checks, the change's proofs, counterexamples and findings (each harness's `proofs/`, `counterexamples/` and `findings/` folders), and the base's tools, which the check jobs run, so a change to the tools or the workflows checks no part here. A pull request that is not a release is checked on the base's facts and tools with its harnesses' `proofs/` and `counterexamples/` folders, whose generated files, `dune-project` among them, the base's tools render again. A merge queue group runs no check job when five things hold: every path of its diff from the group's base is a file of a unit's own `proofs/` folder in either layout, which only that unit's build reads and whose id that unit's build key holds, `CHANGELOG.md`, a file of `tools/` that `keys.not_the_checker` names, a file of `dev/enroll/` (the enrollment scripts), of `dev/licence/` (the shared licence-record generator), of `dev/gateway-model/` (the model gateway's formal model), of `dev/evals/` (the tools that run the evals) or of `dev/stream/` (the stream's operational tools), or the gateway model's workflow `.github/workflows/gateway-model.yml` or the paired run's workflow `.github/workflows/paired-run.yml`, which no check opens, or the shared Rocq build service's release-test workflow `.github/workflows/rocq-release.yml`, which `oft check` does not open, or a fuzz target's or a project's generated `README.md`, which no key holds; the `keys.checker` of the tree the group checks is its base's, since a change is not judged by its own checker, and a change that moves it keeps the route of a deferred check in `tools/oft/migration-pin.yaml`; every pull request of the group carries merge-pr.sh's `<!-- vm-evidence head=<its head> mode=... -->` comment for its own head now, edited by nobody but the app; every part the plan marks for checking is of a kind an evidence line can record (`plan.HANDLED_PARTS`: a unit's `build` and its `counterexamples`) and its content key here, by the base's tools, equals the key that comment recorded for that part at its check of record (`<!-- vm-evidence-key unit=<name> key=<64 hex> -->`, the name being the unit alone for its build and `<unit>:<part>` for any other part, `plan.evidence_unit`), so nothing that part's check reads — its proofs folder included — moved between the two trees; and every comment names the checker its check of record ran under on its own line (`<!-- vm-evidence-checker id=<64 hex> -->`), the `keys.checker` of the tree this run checks, since a key says nothing about the tools that computed it. The equal keys, not the paths, are what makes the skip safe. Then `required` passes naming each comment. A planned part of a kind no evidence line records, `findings` today, leaves the group its checks, and so does a planned part with no line of its own, and a comment with no checker line, with more than one, or with another checker's id. A key that differs from the one the group's last entry recorded leaves it nothing: the plan job fails, naming that pull request, the unit and the two keys, so the queue takes that entry out instead of holding every entry behind it for a check of a tree its owner never measured, and its owner measures it again at its new head and queues it again. A failing group takes out the entry its branch names and no other, so an earlier entry's key that differs leaves this group its checks and is taken out by the group that entry's own branch names. A pull request's own run that is not a draft runs no check job by the same five rules, with the pull request as the one entry: its own comments for the head its merge commit merges, and the plan's keys over that merge commit; a key that differs there leaves it its checks, and the run does not fail, since no queue entry is there to take out. When the markers do not stand, the run checks every planned unit, except a unit no hosted job can check in the time it may run, which the plan names in its `cluster` (`pack.cluster_units`): one whose check in the hosted sweep took more than `pack.HOSTED_CAP`, 240 minutes, finished or cut, and one with no finished hosted reading whose longest build-cluster check on 16 CPUs or more in `tools/oft/templates/cluster-times.tsv`, projected to the runner's 16, took more. A merge queue group whose plan holds such a unit then fails in minutes, before any check job starts, naming the unit, why the markers do not stand and the unit's route: the command that checks it on the build cluster, the stream's queue check of pull request `<n>`, and then a new enqueue, or, for a change no marker can cover (one that changes a path a check reads, or that moves `keys.checker`), a deferred check in `tools/oft/migration-pin.yaml`. The run of a pull request into a `main` that merges through a merge queue leaves such a unit to the group, with the label `check` or without it, and `required` names it, with that route, on a line of its own: `checks skipped: <unit> is checked on the build cluster before the merge queue (<route>)`. The queue check checks such units on the build cluster and posts the marker as the app, through the secrets broker. A merger runs it from its issue pod, under the merger's rules in `legion/instructions/ossv.md`, which the line of such a unit names. Into a base other than `main`, and on theorem-labs/oss-verify-proofs, no merge queue checks the change after the run, so every unit stays with the run's check jobs |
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
cannot change the result. Nothing that one check compiles is shared with
another: dune's cache is off, and the view's directory is removed after each
check.

Two parts of a harness's build record are in neither its key nor its view: its
prose, `provenance/PROVENANCE.md`, and its licence evidence,
`provenance/evidence/licence/`. No rule a check runs and no build opens
either, so a change to them leaves every recorded pass standing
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
A change to `release.yaml` or `toolchain/` that leaves an image's pin as its
base pins it (for release-check, as `main` pinned it before the push, or, on a
run by hand, as the commit's parent pins it) has that digest's attestation
verified and nothing more: the digest was held to its definition when it was
pinned, and `toolchain/` lands on `main` before an image built from it can be
pinned.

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
file, or a build file in a directory above it.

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
refused for the wrong reason. CI runs the controls for the two scripted halts
forms with [tests/scripted/check.sh](../tests/scripted/check.sh) in the checker
for LPS `3de439ea`, whose filesystem model can resolve the input file's path.

### unread_tables

The job runs the numeral-table ratchet of `dev/stream/bin/` and its baseline
test (R6 of Dispatch issue OSSV-299). A change fails when it adds, to a fuzz
target that it touches, a numeral table that no reader names and that the
fuzz target's baseline does not hold. A fuzz target with a `.v` file under its
`proofs/` and no baseline fails too. The ratchet was first a step of the check
job. That step was removed before it merged, since the check job is skipped
for a merge queue group whose checks are of record elsewhere, the path by
which proof changes merge: pull request #2484 merged that way and added two
such tables to libreac/fuzz_identity. So this job reads no output of the plan
job but its base and its legs, and `required` needs it. It runs on a pull
request and a merge queue group of the internal repository, the one that has
`dev/stream/` (a release cuts it out), after lint, so a draft skips it. The
plan packs the fuzz targets with a `.v` file under `proofs/` that the change
touches into legs, from the bytes of each one's `.v` files: the time of a
ratchet follows those bytes, so a count of fuzz targets does not bound a leg.
With 8 fuzz targets in each leg, leg 0 of run 45319297134 took 11 minutes,
and jsoncons/fuzz_json_encoder (867 MB of `.v` files) took 246 s of it. Each
leg's estimated work stays at 300 s or under, so it ends near 6 minutes, and a
fuzz target over that gets a leg of its own, up to 256 legs, GitHub's limit of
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
`tools/oft/tests/test_unread_tables_job.py`. They are in `tools/oft/tests/`
so that the tests job runs them for every change under `.github/`; the
stream tools' job runs `dev/stream/tests/` only for a change under
`dev/stream/`. The tool's own tests stay in `dev/stream/tests/`.

The sections below give the reasons for the job's lines in `pr.yml`, and for
the plan job's lines that make its legs. A line
`# why: docs/checking.md#<anchor>` in `pr.yml` names each one. Each section
starts with the text of the comments that were in `pr.yml`, word for word,
without their `# ` marks; the paths that hold `<p>` are in backticks.

#### unread_tables: the plan's legs

unread_units, a JSON list of lists of fuzz targets, leg i's share at place i: each fuzz target with a .v file that
the change touches is in one of them, and it is `[[]]` when the change touches none.  unread_legs, the job's
matrix, is [0, 1, ..., n - 1] for those n lists (the reach step says how it packs them).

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
largest estimate first and then by name, each into the first leg whose estimate stays at 300 s or under with
it, or else into a new leg (first fit, decreasing).  A leg of more than one fuzz target then ends near 6
minutes, and one fuzz target of over 300 s gets a leg of its own, as each did before (but past 256 legs, below).
The same tree gives the same legs.  The plan's checkout holds no blob under proofs/lib/, and git reads a blob's
size only from the blob, which a blobless checkout fetches one at a time.  So the step reads the sizes from the
GitHub API: one recursive read of the tree of each fuzz target's proofs/ (`git/trees`), eight at a time, with the
plan job's token (contents: read), in the step's environment as GH_TOKEN.  A read that fails, or a tree that the
API truncates, gives -1, and that fuzz target gets a leg of its own.

A change that touches no such fuzz target gets one leg, leg 0, and reads no tree.  GitHub runs 256 jobs of a
matrix at most: past 256 legs, leg i takes the lists i, i + 256, and so on of the packing, so such a leg can hold
more than 300 s of estimated work, and more than one fuzz target over 300 s or of unknown size.

#### unread_tables: the job

The numeral-table ratchet of dev/stream/bin/ and its baseline test (R6 of Dispatch issue OSSV-299): the base's
copies of the tool, its test and its configuration over the change's tree, with the change's baselines.  required
needs it.  It runs in the internal repository alone, after lint, whatever the plan's checked_elsewhere.
docs/checking.md, "unread_tables", says why.

#### unread_tables: when the job runs

as the tests job: !cancelled() and plan's and lint's own results (that job says why)

#### unread_tables: the legs

one leg for each list of the plan's unread_units (its reach step, "unread-tables legs", says how it packs them
by the bytes of the fuzz targets' .v files).  Each leg judges its own list.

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

#### unread_tables: the step overlay

or nothing, where neither the base's pr.yml nor a workflow file it calls has the job unread_tables (docs/checking.md
says why)

#### unread_tables: the step install

as the farm_tests job installs it (the stream_tools job's install step says why uv is pinned here)

#### unread_tables: the step baseline

-c: the base's dev/stream/pyproject.toml is the configuration, so no other file is read as one

#### unread_tables: the step ratchet

each listed fuzz target with a .v file, judged whole against its baseline (the tool's header says why whole);
a missing baseline's message gives the command that writes it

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
plan's keys over that merge commit: #1478 was proved on the farm, and its run
otherwise checked it again for two hours.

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
posted markers whose keys were computed with `main`'s tools while its farm
runs had executed the older tools of the pull requests' heads, from before
#2109 moved `keys.checker`: the keys matched, although no run had used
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
commit. `images` holds the checker only, by digest: the image that
[images.yml](../.github/workflows/images.yml) built at that model commit. The
runner image stays release.yaml's. The commit has a line in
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
`harness.yaml` of the fuzz target names.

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
  the file. The key and the view of each other fuzz target of the project
  hold the file without them (below), and that cut takes whole lines at the
  end of the file. A `project.yaml` has no such rule, because no key cuts its
  blocks.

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
  of the `harness.yaml` of each other fuzz target of the project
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
  names the file.
- [images.yml](../.github/workflows/images.yml) builds a checker for each
  model commit that a `project.yaml` or a `harness.yaml` names and that has a
  line in `tools/oft/model.yaml`. Its verify-pins job verifies the
  attestation of each checker image that a `project.yaml` or a
  `harness.yaml` names.
- The weekly run makes the ELF snapshots of each unit with the
  `elf-snapshot` of the model of that unit.
- In Theorem Labs' internal repository, the build cluster submits each build
  job of such a unit in the checker that its `harness.yaml` or its
  `project.yaml` names, by digest (from the run's `--image` when that has the
  same digest), and never in release.yaml's checker. The stage step of the
  build cluster's N6 driver records the checker of each unit with the file
  that names it, and the view of a pod holds the filtered copy of the
  `harness.yaml` of each other fuzz target of the project, as the view of a
  CI check does. The check-of-record tool counts a check of such a unit only
  when it ran in the checker of the unit (`dev/stream/docs/n6-runs.md`,
  `dev/stream/docs/check-of-record.md`).
- Of the lane tools in `dev/stream/lane/`, only `tools/ship-farm.sh` takes
  the checker of a unit at its own model. It asks the resolver of the checked
  commit for the checker of the unit, and submits the check in that checker.
  It stops, and names the unit, when the resolver refuses a file. The four
  tools of the lane's VM route, `tools/ship-vm.sh`, `kit/ows.sh`,
  `tools/ns.py` and `tools/merge-pr.sh`, read release.yaml's checker for every
  unit, also for a unit at its own model. That route is retired, and OSSV-667
  removes `dev/stream/lane/`.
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
`tools/oft/model.yaml`, which is code-owned. Neither `project.yaml` nor
`harness.yaml` has a code owner, so a change of `semantics` alone is held too:
the checker of the file must hold the files of the new model, or the change
is refused. A checker image that a change moves, release.yaml's or one that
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

To name a model for a project or for one fuzz target:

1. Add the model's line to [tools/oft/model.yaml](../tools/oft/model.yaml) in
   its place by age (the lines run newest first), with its commit, its git
   tree, the `sha256` of its cut, and `cut: toolchain/lps-core.paths`, or the
   cut's pathspecs under `paths:` when its cut is not the one that file lists.
   The file is code-owned, so a member of @theorem-labs/engineering reviews
   this change.
2. When that change is on `main`, run images.yml on `main` with the `model`
   input set to the commit:

       gh workflow run images.yml --ref main -f image=checker -f model=<commit>

   It cuts the model as its line says, builds the checker with the line's
   `sha256` as `LPS_TREE_SHA256`, pushes the image and attests it.
3. Set the two blocks, in the form and the place above: in the project's
   `project.yaml`, or as the last entries of the fuzz target's
   `harness.yaml`. `semantics` is at the commit, and `images.checker` is at
   the digest that step 2 pushed. A release of the project carries the file
   once the model commit is public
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
