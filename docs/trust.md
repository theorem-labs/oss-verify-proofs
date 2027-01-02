# What you have to trust

A proof that `oft check` and `oft lint` both accept shows that a statement
holds, if you trust these things:

- **The kernel of Theorem's fork of Rocq 9.2**, as `rocq compile` runs it in
  the checker image, with its bytecode machine (`vm_compute`). This fork, and
  not an official release of Rocq, checks the proofs, but for the targets that
  [the section on the fork](#the-fork-of-rocq) excepts. The fork's kernel has
  changes that no official release has. It also still has known bugs. That
  section names both. Its source is public at
  [theorem-labs/rocq](https://github.com/theorem-labs/rocq). The
  record of each checker image with the fork (`images.checker_build`, in
  [release.yaml](../release.yaml) or beside a project's or a fuzz target's own
  image) names the commit.
- **The axioms** in [toolchain/allowed-axioms.txt](../toolchain/allowed-axioms.txt):
  the primitive 63-bit integer, array and string types of Rocq, their
  operations and their specifications, and six axioms of the standard library
  (`classic`, `functional_extensionality_dep`,
  `constructive_indefinite_description`, `propositional_extensionality`, and
  `sig_forall_dec` and `sig_not_dec` of `ClassicalDedekindReals`). A proof whose
  `Print Assumptions` lists anything else is refused. For now `oft lint` also
  refuses `propositional_extensionality` ([checking.md](checking.md#axioms)).
  `rocqchk` is an optional second check, not part of the verdict
  ([checking.md](checking.md)).
- **LPS**, at the commit of the model of each statement. The checker image
  of that model is built from it. That commit is the one that
  [release.yaml](../release.yaml) names (`semantics.commit`), unless the
  project names its own commit and checker image in its `project.yaml`, or
  the fuzz target its own in its `harness.yaml`
  ([checking.md](checking.md#a-project-or-a-harness-at-its-own-model)).
  [index/harnesses.tsv](../index/harnesses.tsv) gives the commit and the
  checker image of each fuzz target. You trust LPS's instruction semantics,
  its rules for system calls and for process start-up,
  its definition of a run, and the definitions that the statements use
  ([semantics.md](semantics.md)). The `_is_lps` lemmas in `Shapes.v` prove that
  the agreement, halts and classifier definitions in that file are the
  definitions of LPS. They do not prove that LPS is right about Linux.
- **The counting-mode premise of a scripted driver's halts statements.** The
  fuzz target's `ScriptedShapes.v` adds `counting_requested` to the budget
  halts shape for one half, and its negation for the other. You trust this
  predicate to read the counting bit from the file the driver would open.
  LPS supplies the path and file operations it uses.
- **The two definitions that `Shapes.v` makes itself**, `disagrees_at_most` and
  `agreement_decidable`. They are built from LPS definitions, but no lemma says
  that they equal one. You trust them as written, for the bound and
  decidability statements.
- **The classifier shapes of `ClassifierShapes.v`, which are COPIES.** They
  are the yes / no / maybe definitions of an LPS release that is not public
  yet, which the LPS pinned in release.yaml does not have; the public model
  carries these names from a later release. The file carries that LPS text
  verbatim at its end and proves each shape equal to it by
  `reflexivity`; `oft lint` pins the copied bytes
  (`rules.LPS_CLASSIFIER_NAMES_COPY`). So you trust that the copy is the LPS
  text. Until that release is public, only a reader with access to it can
  compare the copy with it. The pin fixes the text of this yes / no / maybe
  layer only: the model under it comes from the pinned LPS, as for every
  shape. When release.yaml pins an LPS that has these names, each shape gets
  its `_is_lps` lemma and the copy goes (the follow-up named in the file's
  header). The classifier statements are stated with these shapes.
- **The tools that turn an ELF file into a memory image**: LPS's
  `elf-snapshot`, and `rocq-read-file` 0.0.2, an OCaml plugin that reads the
  image's bytes at compile time. They are outside the kernel. `Images.v`
  checks by computation that each image is well formed. This rules out an image
  so malformed that every statement about it holds for no reason:
  `theories/Premises.v` proves that for every well-formed image the entry and
  input premises of each shape in `theories/Shapes.v` hold together, so a
  `halts_may_fail` statement, which has no other premise, is never vacuous.
  `Premises.v` is checked at release.yaml's model only: at a model that a project or a fuzz
  target names for its own, only a copy in the fuzz target's proof library
  shows this. The budget premise of the other halts and agreement statements
  reads the run, and is shown
  satisfiable only on toy images. The controls at `tests/proofs/toy/ebreak/`
  cover the shared shapes. The refutations at `tests/scripted/` give a toy
  run that meets the budget and input premises for each half of the split.
- **`oft check`** ([tools/oft/check.py](../tools/oft/check.py)): the wrapper
  that it writes to give a proof the type of its statement, and its reading of
  `Print Assumptions`. A wrong wrapper or a wrong reading could accept a proof
  of something else.
- **`oft lint`** ([tools/oft/lint.py](../tools/oft/lint.py) and
  [tools/oft/proofrule.py](../tools/oft/proofrule.py)): its rules on the
  text of a proof. A few known bugs of the checker let a proof of `False` pass
  `oft check`, and only these rules refuse the commands that such a proof needs
  ([below](#the-fork-of-rocq)). A rule that misses one would let it through.
- **The statement text.** `oft generate` renders it from the facts with the
  templates in `tools/oft`, so anyone can render it again and compare.

These are not in the trusted base, and nothing is claimed about them: the
compiler, the build, and any relation between a binary and its source code. A
statement is about the bytes that its SHA-256 names. Nor are the proofs, their
libraries (`lib/`) and the shared proof library (`common/`) in the trusted
base: the kernel checks them, and no statement reads them.

Before a release, a gate rebuilds each build that a recipe built
from the published recipe and source archives, and compares its SHA-256 with
its pin. It rebuilds each original (harness.yaml `originals`) in the same way,
with the recipe's patches (`patches/series.tsv`) left out, and compares it
with its pin. That rebuild gives an original only where the recipe lays out
the harness from the source archive: for a modified harness of which the
recipe holds its own copy, no rebuild gives the upstream harness source, and
the gate fails the original. It fails an original too for a modified harness
whose harness.yaml does not record how the recipe lays out the harness
(`deviation.harness_origin`). A classifier (`classifiers`) is not rebuilt,
because no recipe builds one yet. The gate checks it as a pinned file, its
bytes and SHA-256 in the release archive against its pin, so you trust its
bytes as they were built. When a recipe that builds the classifiers exists,
the change that adds it adds their rebuild. For a project that the OSS Verify
port builds, the gate rebuilds each original from the published port archive
with every patch left out (the `patch` lines of the project's `sources`, its
`series` and its `.patch` files), and compares it with its pin. It checks each
classifier as a pinned file of the release archive, as for a recipe-built one.
An original whose harness has no upstream form (a modified `vendored` or
`extended` harness, or one with no `deviation.harness_origin`) fails, as for
a recipe-built unit. For a unit that the unpublished internal recipe built (a
build record with `fallback`), no job checks its originals and classifiers,
and the gate fails them. A harness with no build record (no
`provenance/PROVENANCE.yaml`) whose `harness.yaml` names its builds and whose
`proofs/` folder holds a proof or its build's provenance
(`provenance/recipe/`), of a project that publishes a binary archive, that the
OSS Verify port does not build and that the gate does not hold back, is rebuilt
from what the tree holds in place of the record: the recipe that the project's
`assets.bin.recipe` names, which `release.yaml` lists; that recipe's target,
whose pin names the source commit and the flags; the builder image that
`build.builder` names, which must be `release.yaml`'s `images.builder[0]`;
and the harness patches in that target's folder, the patches its binaries
were built with. The target is the one folder under the harness's
`provenance/recipe/targets/`. A harness with no such folder has no harness
patch, and the gate's job finds its target in the recipe as the build route
that built it does (`ossv-buildroute`'s `lib/resolve.py`): `<project>-<harness>`
when the recipe has that target, else the project's target whose pin builds
the harness's `source.from.path`, else the one that builds a file with the
base name of one of its `source.files`. The gate applies each patch, in
order, where that build applied it: the first of the library's tree, the
recipe's target folder and the recipe root where `patch -p1 -F0` fits. It
compares each rebuilt build with its pin, and rebuilds the originals from the
published recipe with no harness patch. It fails such a harness when the tree
lacks one of those inputs, naming it, when the recipe has no such target or
more than one, naming them, or when a patch fits in none of those places. A
guard row fails each harness with no build record of a published project whose
builds differ from public main's and that is not rebuilt so, so a release
publishes no new binary that no row checks. Any other harness with no build
record is one whose builds public main already has, whether the OSS Verify
port builds its project or not. It has no build of record to rebuild, so the
gate does not rebuild its builds: you trust their bytes as they were built, in
the release archive whose digest the gate checks against its pin. It still
checks what such a harness publishes beside them: each classifier as a pinned
file of the release archive, and, for a project that the OSS Verify port
builds, each original rebuilt from the project's port archive with every patch
left out. For any other project, the gate fails a harness with no build record
that publishes an original, naming the missing `PROVENANCE.yaml`, whether or
not it rebuilds that harness from the tree's inputs: those rebuilds do not
change the check of build records.

A release takes one of two routes, and the gate of each makes these checks:
the gate of a project's publication, and the release gate of a platform
release, which publishes the binary archive of each project too. In Theorem
Labs' internal repository the first is `tools/publish/plan.py` with
`tools/publish/gate-job`, and the second is
`.github/workflows/platform-release.yml`, which runs the same `plan.py` and,
through `publish-gate.yml`, the same `gate-job`.

## The fork of Rocq

The fork left Rocq's own 9.2 branch in March 2026, before the release of 9.2.0.
At commit `8e74a4db` it has 490 commits that 9.2.0 does not have, and it lacks
22 commits of 9.2.0
([the comparison](https://github.com/rocq-prover/rocq/compare/V9.2.0...theorem-labs:rocq:8e74a4dbcac8c4fda4c245ca2a3c5cb32fd7930e)).
At least 59 of the 490 are copies of commits in Rocq's own later branches. In
its folder `kernel/`, the fork changes 67 files of 9.2.0 and adds 8. The
changes are for:

- **Speed.** The largest change: the bytecode machine runs common functions on
  numbers, such as addition, multiplication and comparison, as C code. It finds
  them by their definitions, not by their names. You trust that code too.
- **Fixes**, for example in the check that a fixpoint ends. That check also
  accepts some fixpoints that 9.2.0 refuses.
- **Added features.** Some let the kernel accept definitions that 9.2.0
  refuses ([21773](https://github.com/rocq-prover/rocq/pull/21773), below).
  Another one skips the kernel's check of a proof at `Qed`.
  The Rocq in the checker images is built so that `rocq compile` refuses it
  ([checking.md](checking.md#rocq)).

**Bugs that the fork fixes.** Official Rocq 9.2.0 accepts a proof of `False`
from each of these nine bugs, and the checker images of this commit refuse it.
This release of the fork adds the fixes of six:
[21970](https://github.com/rocq-prover/rocq/issues/21970),
[22761](https://github.com/rocq-prover/rocq/issues/22761),
[22763](https://github.com/rocq-prover/rocq/pull/22763),
[22921](https://github.com/rocq-prover/rocq/issues/22921),
[22924](https://github.com/rocq-prover/rocq/issues/22924) and
[22930](https://github.com/rocq-prover/rocq/issues/22930). The other three
needed no new fix in the fork:
[22651](https://github.com/rocq-prover/rocq/issues/22651),
[22760](https://github.com/rocq-prover/rocq/issues/22760) and
[22772](https://github.com/rocq-prover/rocq/issues/22772). The proof for 22763
also uses the axiom of propositional extensionality. The one for 22772 uses
Rocq's primitive integers and arrays, which `Print Assumptions` lists. A project
or a fuzz target whose own `images` block has no `checker_build` is still
checked with the official Rocq 9.2.0, which has these bugs.

This release also fixes four faults from which we know no proof file that
proves `False`: the kernel accepts a primitive record with indices
([21494](https://github.com/rocq-prover/rocq/issues/21494), where a proof of
`False` is known through Rocq's programming interface), the bytecode machine
handles large blocks wrongly
([13439](https://github.com/rocq-prover/rocq/issues/13439) and
[22870](https://github.com/rocq-prover/rocq/issues/22870)), and it can crash on
OCaml 5 ([22868](https://github.com/rocq-prover/rocq/issues/22868)).

**Bugs that the fork still has.** We know of no false proof that passes both
`oft check` and `oft lint` because of one of the bugs below. The list is not
complete: Rocq's [issue tracker](https://github.com/rocq-prover/rocq/issues)
has more bugs of the kernel and of the bytecode machine. Rocq has no fix yet
for 16891, 12155 and 16646. It has fixed 22947 for its version 9.4. 21773 is
the fork's own.

- [16891](https://github.com/rocq-prover/rocq/issues/16891): a tactic can
  give the bytecode machine an ill-typed term. Running it can corrupt the
  memory of `rocq compile` and, by Rocq's report, take over its run. A proof
  file can do this, and `oft lint` has no rule against it. We know of no false
  proof that was made this way.
- [12155](https://github.com/rocq-prover/rocq/issues/12155) and
  [16646](https://github.com/rocq-prover/rocq/issues/16646) let a file that
  uses `Unset Universe Checking` pass the audit of its axioms. `oft lint`
  refuses that command in a proof. So a proof must pass the audit and
  `oft lint` ([checking.md](checking.md#axioms)).
- [22947](https://github.com/rocq-prover/rocq/issues/22947): the kernel can
  overlook a use of a universe inside a cumulative inductive type, so that a
  term can lose its type when it is computed. We know of no proof of `False`
  from it, and `oft lint` refuses the cumulative types that it needs.
- [21773](https://github.com/rocq-prover/rocq/pull/21773): the fork holds a
  change that Rocq never merged, in a form that its developers had shown to be
  inconsistent. With it, a file that declares a cumulative inductive type can
  prove `False`. No official release of Rocq has this change. No proof here
  declares such a type. The audit of the axioms does not show such a proof, but
  `oft lint` refuses the type, so here too a proof must pass both. We take the
  change out with a later release of the fork.

Five more bugs are in the fork's code, and Rocq has fixed them since. The
settings of the checker images or the rules of the check keep proofs away from
them. [22935](https://github.com/rocq-prover/rocq/issues/22935),
[22936](https://github.com/rocq-prover/rocq/issues/22936) and
[22938](https://github.com/rocq-prover/rocq/issues/22938) are in the native
compiler, which the images turn off.
[22827](https://github.com/rocq-prover/rocq/issues/22827) needs an option for
rewrite rules, which the check refuses.
[22462](https://github.com/rocq-prover/rocq/issues/22462) needs an axiom that
is not in the allowed list.
