# Proving or refuting a statement

A proof is a directory `projects/<project>/<harness>/proofs/<statement>/`
holding a `Proof.v`, any helper `.v` files beside it, and a `proof.yaml`;
`oft generate --skip-shared` adds its `dune` file. Files that several proofs of
a harness share go in `projects/<project>/<harness>/proofs/lib/`. Files that
the proofs of many harnesses share go in `common/`, the library
`OSSVerify.Common`, which no statement requires; a maintainer changes it, and
no definition, lemma or tactic in it holds an address, an offset, a size or
another number of one binary. Once `common/` holds a `.v` file,
`oft generate` writes `common/dune` and adds the library's package,
`rocq-oss-verify-common`, to `dune-project`; before that, neither exists. A
harness whose proofs require a module
of it holds an empty file `projects/<project>/<harness>/proofs/uses-common`;
then `oft generate --skip-shared` lists `OSSVerify.Common` in its proofs'
and its library's `dune` files. Such a harness requires each module of it in
one of the two forms that can name nothing but `common/`:
`From OSSVerify.Common Require Import X.` or
`Require Import OSSVerify.Common.X.`. `oft check` counts no other form as a use,
and `oft lint` does not look at it. So a harness whose only `Require` of the library is
`From OSSVerify Require Common.X.` (which Rocq could also find as the
harness's own `lib/Common/X.v`) is refused while it holds `uses-common`. Every
`.v` file of `common/` is held to the same rules as a proof (below). `Proof.v`
ends in a theorem named after the statement:

    From OSSVerify.zlib.checksum_fuzzer Require Import Statements.

    Theorem plain_halts_holds : Statements.plain_halts.
    Proof. (* ... *) Qed.

A bound proof names its bound, `Theorem asan_disagrees_at_most_holds :
Statements.asan_disagrees_at_most (1 # 1000).`, and records it in `proof.yaml`
as `bound: 1/1000`. The bound is below 1: `b = 1` holds of every program, so
the rules refuse a proof that names 1 or more for every statement that takes a
bound (a bound statement, a classifier-bound statement, and a classifier-maybe
statement of a harness with a distribution). A refutation is a
`Refutation.v` ending in
`Theorem plain_halts_refuted : ~ Statements.plain_halts.`, with `refutes:`
instead of `proves:`.

`proof.yaml` ([schema](../tools/oft/schemas/proof.yaml)) tells the checker which
statement the proof is of, and pins it to that statement's published
fingerprint:

    schema: oss-fuzz-theorems/proof/1
    proves: zlib/checksum_fuzzer/plain_halts
    fingerprint: <the statement's fingerprint in index/statements.tsv>

The fingerprint must be the statement's current one, so a proof is always of the
statement as published. `check:` (wall time and peak memory), when present, is
written by CI or a maintainer, never by the author. The file names no author.

The proof library of a whole program ([facts.md](facts.md#a-whole-program))
may also hold two files that are not Rocq files
([facts.md](facts.md#a-whole-programs-proof-library)). A proof pull request
may change both:

- `proofs/lib/top-lemmas.txt` lists the top lemmas of the library, one
  `<module>.<lemma>` on each line. `oft check` compiles each listed lemma and
  audits its axioms, whether the unit has statements or not
  ([checking.md](checking.md#a-whole-programs-top-lemmas)). So a lemma that no
  proof of a statement uses yet is checked when the list names it. A whole
  program's library must have the list, and an empty list names no lemma.
- `proofs/lib/dependencies.yaml` names the dependencies that the proofs of the
  unit may read. The one dependency that it may name is the model gateway's
  formal model, `dev/gateway-model` (below), which the tree does not hold today.

## What a proof may use

Only Rocq's own libraries (Corelib, Stdlib, Ltac2), the library of this
repository, the LPS core library (`LinuxProcessSemantics`) and the libraries it
builds on (stdpp, Flocq, rocq-read-file). A proof of a whole program may also
use the model gateway's formal model, the theory `GatewayModel` of
`dev/gateway-model/theories/`, when the unit names the model in
`proofs/lib/dependencies.yaml`. The `dune` files that `oft generate` renders
for its proof library and its proofs then list `GatewayModel`
([checking.md](checking.md#the-model-as-a-dependency)). The `dune` files of
any other unit do not list it, so its proofs cannot load it. A proof
may not declare an `Axiom` or `Parameter`, end in `Admitted`, admit an
obligation (`Admit Obligations`), declare an axiom another way (`Declare
Instance`, `Declare Module`, or a `Variable`, `Hypothesis` or `Context` outside
a Section, where lint does not count a Section or Module that has a `#[...]`
attribute as one, although Rocq opens it: use one with no such attribute),
carry a `deprecated` or `warn` attribute (`#[...]` or the
`Attributes` command), go back in the file with `Reset`, load a plugin, touch
files or switch a checker off; `oft lint` refuses those on sight (its
`proofs` rule). `oft check` checks every entry that the wrapper's
`Print Assumptions` lists against
[toolchain/allowed-axioms.txt](../toolchain/allowed-axioms.txt). A proof must
pass both ([trust.md](trust.md)). For now lint refuses one axiom of the allowed list,
`propositional_extensionality`, and the library file that states it,
`PropExtensionality`: it takes neither name in any Rocq file of the repository,
outside comments and strings ([checking.md](checking.md#axioms) says why).
`PropExtensionalityFacts` does not load the axiom, and passes.
Lint's limit on attributed Sections and Modules has two more
effects, both intended. For lint, the `End` of an attributed one closes the
Section or Module around it, so lint can refuse a `Variable`, `Hypothesis` or
`Context` after that `End`, also one that Rocq reads inside a Section. And lint
can then refuse each `Parameter` of a sealed tie (below), wherever the tie
stands in the file. One kind of `Parameter` is no axiom and passes: a field of a
sealed tie, `Module Type X_seal_t` of `Parameter` lines alone, which
`Module X_seal : X_seal_t` of the same file ascribes opaquely (`:`, not `<:`)
and defines field by field, the type's name standing nowhere else in the file.
Each `Parameter` names one field (`Parameter a : T.`). The module defines each
field itself, by a `Definition`, `Fixpoint`, `Lemma` or `Theorem`, not in a
module or Section inside it. The module's opening sentence comes right after
the type's `End`, with only comments between (an `Import` there could give the
type's name another meaning), in the same file or module (Rocq allows no
module inside a Section). No `Module` sentence of the file has both `with` and
`:=`, but one under `Fail` or `Succeed`, which defines nothing. Neither
`Module` sentence, neither `End`, no `Parameter` and no field's
definition carries a control flag or an attribute (`#[...]`, `Local`,
`Program`, `Time` and the like).
Rocq checks each field against the type, so the seal adds no axiom.
`oft check` still audits the theorem's `Print Assumptions`.
Lint also refuses an `Include` (including `Include Type` and `Include !`),
a `Module Type` sentence holding `:=`, or any sentence holding `<+`, when any
name's last part is on `LIBRARY_MODULE_TYPES` in `tools/oft/proofrule.py` or ends
in `_seal_t`: those module types can declare their Parameters as axioms.
It reads the whole sentence, ignoring comments and strings but not `@{...}`
universe annotations, and joins qualified names across Rocq's blanks around
dots. So it also refuses a listed name that includes nothing there and adds
no axiom: one used bare in a term (`S` in `Module Type U := Base with
Definition n := S O.`), a universe (`t@{Typ}`) or the type of a functor's
parameter (`Typ` in `Module Type T (X : Typ with Definition t := nat).`). For
a term, define it first in a `Definition` of its own and name that definition
in the sentence.
In every `.v` file of the repository, `with Definition` may stand only in a
sentence that begins with `Module Type`. After `Module M : T with Definition
x := c.`, a `vm_compute` that reaches `M.x` can stop with Rocq's anomaly
"Missing VM index"
([rocq#22449](https://github.com/rocq-prover/rocq/issues/22449)). Name the
type first (`Module Type T' := T with Definition x := c.`), then use `T'`
(`Module M <: T'.`). Where `c` names a functor's own parameter, give the named
type that parameter too: `Module Type U' (X : T) := U with Definition y :=
X.x.`, then `Module F (X : T) <: U' X.` Lint also refuses `with Definition` in
places that give no anomaly: after `<:` and in a functor's parameter, which it
cannot tell from a type that seals, and in an `Include`, so that the rule asks
for the first words of a sentence alone. A type on `LIBRARY_MODULE_TYPES`
cannot be narrowed by `with Definition` in a proof, because lint refuses the
`Module Type` sentence that would name it.

In every `.v` file of the repository, `Module M : T`, which makes a sealed
module, is refused, and so is a functor whose result has a type after `:`, also
after `Import` or `Export` and with `with Definition` or `with Module`. Write
`Module M <: T`. No proof needs one but the sealed tie described above. Without
it, each lemma's proof stands where a reviewer looks for it.

Rocq works out the universes of a proof by itself, so a proof declares none. A
cumulative inductive type is refused for now: Theorem's fork of Rocq has a
change to such types, taken from
[rocq#21773](https://github.com/rocq-prover/rocq/pull/21773), and that change
has an open bug. In every `.v` file of the repository, outside comments and
strings, lint refuses:

- `Cumulative` and `Cumulativity` anywhere;
- the commands `Universe`, `Universes` and `Constraint`;
- `Polymorphic`, `Monomorphic` and `NonCumulative` before a command;
- `Set` and `Unset` of an option whose name holds `Universe`, `Universes`,
  `Polymorphic` or `Polymorphism`, `Printing Universes` among them;
- `polymorphic` and `cumulative` in an attribute (`#[...]` or the `Attributes`
  command), with any value (`#[universes(template)]` passes);
- `@{...}` after a name, where the name is declared (`Definition f@{u}`) and
  where it is used (`f@{Set}`, `Type@{u}`), and any `@{...}` that holds a `<` or
  a `=`.

Leave the annotation out. `Type@{L}` passes where L is one full name that begins
with `OSSVerify.Proofs.` stdpp's `x =@{T} y` passes; where the type `T` holds a
`<` or a `=`, give that type a name first.

In every `.v` file, a comment starts after a blank or right after another
comment, because lint and Rocq can read it in two ways otherwise. For the same
reason, no string of a `Notation`, `Infix` or `where` holds a `"`, a `(` inside
a token (but right after `.`, a backquote or `:`), or a token that ends in `.`
(but `..`). In a `Tactic Notation` and a `Ltac2 Notation`, each string is one
token. `tools/oft/lint-exceptions.yaml` lists the comments that stood without
the blank before this rule: after a change adds the blank to one, lint reports
its entry as unused, and a maintainer removes the entry.
A goal selector before a brace names one goal, with no blank in the name,
because lint and Rocq can read it in two ways otherwise.
Nor may a proof set a wall-clock limit, which can fail a check on a loaded
machine: no `Set Default Timeout`, no `Timeout` command, no
Ltac `timeout` tactical, no Ltac2 `Control.timeout` or `Control.timeoutf`
(under any qualifier or import, so no use of the name `timeout` or `timeoutf`
at all). The same rule refuses those in every Rocq file of the repository
(`projects/`, `theories/`, `tests/` and the `.v` templates of
`tools/oft/templates/`), except on a line that ends with a comment
of the form `(* timeout-ok: <why> *)`. The reason must say why an expiry
cannot fail the check: for example, the `timeout` is in a `first` arm, and a
later arm proves the same goal in a different way, so the limit changes only
the speed. Reviewers examine each reason.

An Ltac2 `@external` can give any plugin primitive, `"timeout"` among them, a
new name. So in the same files each `@external` must bind a primitive on a
short allowlist, `EXTERNAL_ALLOWED` in `tools/oft/proofrule.py`. Today the
list has one entry: `"rocq-runtime.plugins.ltac2" "string_get"`. A
`timeout-ok` comment does not allow another primitive. To add one, change the
list in the same pull request and say there why the primitive cannot depend on
time or on the machine.

A contract file of a unit with a symbol fact (`<fn>_c.v` under
`lib/Prog/`, `lib/U/Prog/`, `lib/A/Prog/` or `lib/B/Prog/` of its proofs
folder) names each function, data object and section from the unit's
`Symbols.v` ([facts.md](facts.md)): a function or a data object as
`Symbols.<Build>.s_<name>`, a section as `Symbols.<Build>.Sec.s_<name>` (the
name less its leading `.`), and data inside one as that and an offset; never by
its address, so that a rebuild that moves it changes `Symbols.v` and not the
contract. `oft lint` (its `contract-literals` rule) refuses a numeral there,
hexadecimal or decimal (`0x132a0` and `78496` alike), outside comments and
strings, whose value lies inside an allocated section of one of the unit's
builds, and a name that the build's `Symbols.v` does not define. A
numeral that no section holds (a count, a size, an offset, the image's base, a
division's magic multiplier, a stack bound) passes, and so does one that is not
an integer.

In a fuzz target, a name that two or more functions or data objects of a build
share has no identifier in `Symbols.v`. In a whole program, several functions
may share a name: static functions of different files, such as musl's
`dummy`. A whole program's symbol fact names the object file of each function
(revision 4, [facts.md](facts.md#projectsprojectharnesssymbolsbuildtsv)). So
`Symbols.v` gives each function whose name other functions share an identifier
of its name and its object file, `s_<name>__<object>`, with each character of
the object file outside `[A-Za-z0-9_]` written `_`. A name that one function
alone has keeps `s_<name>`. Data objects and sections keep the rule of a fuzz
target. The toy whole program of the tests
([tools/oft/tests/fixtures/program/](../tools/oft/tests/fixtures/program/))
has three static functions named `shared`, one in `a.o`, one in `b.o` and one
in the member `c.o` of the archive `libtoy.a`, and two functions named `dup`,
one in `a.o` and one in `b.o`. A contract names them like this:

    Definition B : Z := Symbols.Plain.s_shared__b_o.
    Definition C : Z := Symbols.Plain.s_shared__libtoy_a_c_o_.
    Definition D : Z := Symbols.Plain.Size.s_dup__a_o.

`c_entry`, a name that no other function has, stays
`Symbols.Plain.s_c_entry`. The name alone, `Symbols.Plain.s_shared`, names no
function: `oft lint` refuses it in a contract file, and its finding gives the
identifier of each function of that name. The identifier holds no address, so
a rebuild that moves a function keeps it. A rebuild that adds a second function
of a name changes the identifier of the first one, so each proof that names it
no longer compiles, which shows the change.

A proof file whose numerals were read out of a published binary says so in a
comment of its own, which the start-up tools write:

```
(* Read from: <file> (<project>/<harness> <build>) sha256 <hex>; unstripped twin sha256 <hex> *)
```

`oft lint` (its `read-from` rule) holds that comment to the facts: `<file>` is
the `file` of a build the fuzz target's own `harness.yaml` records, and every
SHA-256 the comment holds is the one `harness.yaml` pins for that build, beside
the size. A digest that is not the pin is a finding naming the file, the line
and both digests; a comment that names a binary that is no build of this fuzz
target, or that holds no digest of the binary at all, is a finding too.

Two digests are not read. The unstripped twin's: it is the same link without
`--strip-all`, read for its symbol names, and no `harness.yaml` pins it, so its
clause is cut out of the comment first. And a withheld build's, since
`harness.yaml` shows none for one. A build record's copy of someone else's
proof text (`provenance/recipe/`, `provenance/port/`) is not read either: it
ships as it is and describes the donor's image.

A proof relocated from another fuzz target keeps the donor's `Read from:` line
and adds one of its own: rewriting the donor's line would make the file say
something false to satisfy a check. The donor's line names another fuzz
target's binary, and it passes only where the same file also carries a
`Read from:` naming a build of its **own** fuzz target whose name and SHA-256
are the pin that unit's `harness.yaml` gives in the tree being linted. A name
that is no build of any fuzz target the facts record is still a finding, a
donor line with no line of this fuzz target's own beside it is still a finding,
and a pin that cannot be read clears nothing. `oft lint` counts the lines it
exempts and prints them, one line per fuzz target with its count, or each one
with `--list-donors`.

## Where to start

- [tests/](../tests/) has toy binaries of a few instructions (generated by
  `tests/toy/make_elf.py`), their statements, finished proofs of the halts,
  halts-may-fail and agreement shapes, refutations, and proofs that must be
  refused. [tests/scripted/](../tests/scripted/) gives a refutation for each
  half of a scripted driver's halts statement.
- The smallest published plain images are about 42 KB
  ([index/binaries.tsv](../index/binaries.tsv) lists every size). Statements about
  them still need the start-up code of musl and the driver to be reasoned about.
  The published proofs do this for their own binaries, in their `lib/`. The
  shared library for it is `common/` (`OSSVerify.Common`). It holds general
  lemmas and tactics, and models such as those of a process's start and of
  musl's `malloc`.
- A refutation is often one concrete execution, and a good first result. So is a
  counterexample to a halts statement: a failing input for the real binary,
  which goes in `projects/<project>/<harness>/counterexamples/<statement>/` with
  `input.bin`, a nearby `control.bin` that exits with a status the statement
  allows, and `expect.yaml` ([schema](../tools/oft/schemas/counterexample.yaml)).
  For a statement split at the counting bit, both files must select the half
  the statement covers.

A counterexample that shows a memory-safety bug in a library goes to that
library first ([SECURITY.md](../SECURITY.md)). Checking a proof needs LPS and
the checker image of the model of its fuzz target, both public. The page of
the fuzz target names that image
([checking.md](checking.md#a-release-with-units-at-several-models)).

## Checking a proof locally

    ./oft fetch zlib
    python3 -m pip install --require-hashes --target "$HOME/oft-pydeps" -r tools/oft/requirements.txt
    docker run --rm --network none --ulimit stack=-1:-1 -u "$(id -u):$(id -g)" -e HOME=/tmp -e PYTHONPATH=/pydeps \
      -v "$HOME/oft-pydeps:/pydeps:ro" -v "$PWD:/work" -w /work <checker image of the harness page> \
      ./oft check zlib/checksum_fuzzer --parts statements,proofs

`<checker image of the harness page>` is the checker image that the page of
the fuzz target, `projects/zlib/checksum_fuzzer/README.md`, names in its
section "Check it". For most fuzz targets it is the one that
[release.yaml](../release.yaml) names (`images.checker`). The page of a fuzz
target at its own model names its own checker image, and gives the whole
command with it.

The check that counts for a pull request is the one that CI runs, or a check
of record that CI takes in its place ([checking.md](checking.md#what-ci-runs));
these commands run the same check on your own machine. A proof must also pass
`oft lint`. Step 3 of [adding-a-proof.md](adding-a-proof.md#steps) gives its
command.

`--ulimit stack=-1:-1` gives Rocq the stack it needs ([checking.md](checking.md#stack-size)).

`oft check` builds the images and statements, checks every proof of the harness
(counterexamples are checked in the runner image, with `--parts counterexamples`)
through a wrapper that it writes itself, and checks every assumption the wrapper
prints against the allowlist ([checking.md](checking.md)). `--rocqchk` adds an
independent re-check with `rocqchk`, which can take hours for one proof.

For a whole program, add `lemmas` to `--parts` to check the top lemmas that its
`proofs/lib/top-lemmas.txt` lists. A unit with no proof takes
`--parts statements,lemmas`, since `--parts proofs` fails a unit with no
proof.
