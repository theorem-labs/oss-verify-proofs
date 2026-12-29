# The whole-program fixture of OSSV-980

The toy is the whole program that the tests of a whole-program unit read (OSSV-980: `tools/oft` takes a unit that is a
whole program, with no fuzz driver and one `plain` build).  It is a static riscv64 program with no C library, built
from four sources, and it has each case of a function's name that the symbol fact of a whole program must tell apart:

- `a.c`: a local `shared` and a global `dup`.
- `b.c`: a local `shared`, a local `dup`, and the global `b_entry`, through which the program reaches the two.
- `c.c`, the one member of the archive `libtoy.a`: a local `shared`, and the global `c_entry`, aligned to 16 bytes,
  which calls `shared`, `dup` of `a.c` and `b_entry`.
- `start.S`: `_start`, in assembly, with a function type and no size, as musl's is, the first byte of its input
  section; it calls `c_entry` with `argc` and ends with the Linux `exit` system call.

So three local functions are named `shared` (in two plain objects and one archive member), a global and a local
function are named `dup`, and `_start` is a function of size 0.  Each function is `noinline`, or is global, so each
stays a function of its own; each is reached from `_start`, so `--gc-sections` keeps it; each is in an input section
of its own (`-ffunction-sections`).  `b_entry` is there because a local function of `b.c` can only be reached from
`b.c`.  The program has no line table and no debug section.

The ELF files are kept as hex text, not as ELF files: `lint.ELF_FIXTURES` lists each ELF file git may hold, and
`pr.yml` lints a change by its base's rules, so a new ELF file needs a pull request of its own first.  The suffix is
`.hex.txt` because lint takes a `.hex` file for a derived file (`lint.DERIVED_SUFFIXES`).  Each line holds 32
lower-case hex digits (16 bytes), the last one fewer if the file's size is not a multiple of 16, and each line ends with
a newline.  The bytes are `bytes.fromhex(text.replace("\n", ""))`.

## The build

`build.sh` builds the toy and writes `toy.map`, `toy.unstripped.hex.txt` and `toy.stripped.hex.txt` into this folder:

```sh
sh build.sh
```

It runs these commands in a new folder under `$TMPDIR`, with relative paths, so the map names `a.o` and
`libtoy.a(c.o)` and no path of the machine, and with `UV_CACHE_DIR`, `ZIG_GLOBAL_CACHE_DIR` and `ZIG_LOCAL_CACHE_DIR`
under `$TMPDIR` unless they are set:

```sh
Z='uvx --from ziglang==0.13.0.post1 python -m ziglang'
for f in a.c b.c c.c start.S; do
    $Z cc -target riscv64-linux-musl -mcpu=baseline_rv64-c -mabi=lp64d -O2 -g0 -ffunction-sections \
        -fno-asynchronous-unwind-tables -c "$f" -o "${f%.*}.o"
done
$Z ar rcs libtoy.a c.o
$Z ld.lld -static --gc-sections -Map=toy.map start.o a.o b.o libtoy.a -o toy.unstripped
$Z ld.lld -static --gc-sections --strip-all start.o a.o b.o libtoy.a -o toy.stripped
```

and writes each ELF file as hex text with `od -An -v -tx1 FILE | tr -d ' \n' | fold -w 32`, then a newline.

It was built on 2026-11-27 in an x86_64 Linux pod, with uv 0.13.5 and the PyPI package `ziglang` 0.13.0.post1: zig
0.13.0, whose `cc` is clang 18.1.6 (`zig-bootstrap` commit `98bc6bf4fc4009888d33941daf6b600d20a42a56`) and whose
`ld.lld --version` prints `LLD 18.1.6 (compatible with GNU linkers)`.  The `.comment` section of both ELF files holds
`Linker: LLD 18.1.6` and that clang version.  A second run of `build.sh` from a copy of the four sources and the script
in a new folder, with new zig caches, wrote the same three files, byte for byte.

This departs from the way `tests/fixtures/elf/two.*` were built: that was in the C and C++ toolchain image, and this is
in the pod, with a pinned zig, because the pod has no riscv64 clang, `ld.lld` or Docker, and no build-cluster Job may
run for OSSV-980 before OSSV-551 is done.  The link is two.*'s (static, `--gc-sections`, no C library), here with
`ld.lld` itself, which links a static program at a fixed address with no `-no-pie`.  The compile flags differ: two.*
took `-march=rv64g -mabi=lp64d -Os -g -ffunction-sections -fdata-sections -fno-stack-protector -Wdate-time`, and the
toy takes `-mcpu=baseline_rv64-c -mabi=lp64d -O2 -g0 -ffunction-sections -fno-asynchronous-unwind-tables`: zig takes
`-mcpu` and not `-march`, and its `cc` writes a line table unless it is given `-g0`.  Both give rv64g code (no
compressed instructions) with the lp64d ABI.

| file | bytes | sha256 |
|---|---|---|
| `toy.unstripped` (the bytes of `toy.unstripped.hex.txt`) | 2096 | `52dbc84d6b0c6916267f910be50319c01fe8fc452195ab0bc65bcb3b6a8c4d17` |
| `toy.stripped` (the bytes of `toy.stripped.hex.txt`) | 1160 | `98c116a12f9a5cc7527b346c404d13d118b867b8a03e30bec27681392bc8bf36` |
| `toy.unstripped.hex.txt` | 4323 | `0da3ff3ad3e6f46f1796be349ffc93c08011c18a91bd4c0baef0e7dff6475a16` |
| `toy.stripped.hex.txt` | 2393 | `0cf65a27cee810d5351aac13f6017815e2cfd045606ab20ec04cdd8233e4d81f` |
| `toy.map` | 2581 | `27168c5094082d985cdf0ea5c9e5cb0d5af76fb63222199fe9f6899ae90672ed` |

What GNU readelf 2.44 shows of `toy.unstripped`:

- `readelf -h`: `Flags: 0x4, double-float ABI` (the lp64d ABI, and no `0x1`, so no compressed instructions), entry
  point `0x11160`; every object file has the same flags.
- `readelf -A`: `Tag_RISCV_arch: "rv64i2p1_m2p0_a2p1_f2p2_d2p2_zicsr2p0"`, `Tag_RISCV_stack_align: 16-bytes`.
- `readelf -SW`: the sections `.text` (at `0x11160`, `0x104` bytes, aligned to 16), `.riscv.attributes`, `.comment`,
  `.symtab`, `.shstrtab` and `.strtab`, and no debug section.  `toy.stripped` has `.text`, `.riscv.attributes`,
  `.comment` and `.shstrtab`.

Its functions, as `oft.elf.Elf("toy.unstripped").symbols()` gives them (with `readelf -sW`'s object file, from the
`FILE` symbol before each local one, and the map):

| name | address | size | binding | object |
|---|---|---|---|---|
| `_start` | `0x11160` | 0 | global | `start.o` |
| `dup` | `0x11174` | 32 | global | `a.o` |
| `shared` | `0x11194` | 16 | local | `a.o` |
| `b_entry` | `0x111a4` | 32 | global | `b.o` |
| `dup` | `0x111c4` | 32 | local | `b.o` |
| `shared` | `0x111e4` | 16 | local | `b.o` |
| `c_entry` | `0x11200` | 84 | global | `libtoy.a(c.o)` |
| `shared` | `0x11254` | 16 | local | `libtoy.a(c.o)` |

The program has no data object.  The input sections of the map that hold a function are `start.o:(.text)`,
`a.o:(.text.dup)`, `a.o:(.text.shared)`, `b.o:(.text.b_entry)`, `b.o:(.text.dup)`, `b.o:(.text.shared)`,
`libtoy.a(c.o):(.text.c_entry)` and `libtoy.a(c.o):(.text.shared)`, each with the Align `4` but `c_entry`'s, whose
Align is `16`: lld 18 writes Align in decimal.  Size is hex (`dup`'s 32 bytes are `20`).

## The unit's records

The tests place the toy as the unit `toy/prog` of a copy of the fixture tree (`helpers.program_tree`): these files go
to `projects/toy/` and `projects/toy/prog/`, and the bytes of `toy.stripped` to `projects/toy/bin/prog/toy`, where
`oft fetch` puts a binary.

- `harness.yaml`: the unit, marked `whole_program: true`, with no field of a fuzz target's driver
  (`facts.WHOLE_PROGRAM_FIELDS`), no statement, and one build, `plain`, whose file is the program's own name, `toy`.
  Its `segments` are one for each of the two `PT_LOAD` segments of `toy.stripped`.
- `project.yaml`: the project `toy`, `release: private` (a whole program is private), built by the OSS Verify port.
  Its archives (`assets`) are stand-ins that no release holds.
- `NOTICE`: the notice of the project's proof files, as a private project's proof files are under one.
- `proofs/lib/Closed.v` and `proofs/lib/top-lemmas.txt`: the unit's proof library, which the variants `lemmas`,
  `shapes` and `full` of `helpers.program_tree` lay into `lib/` of its proofs folder: one lemma, `oss980_closed`, closed
  by `Qed` and assuming nothing, and the list of top lemmas (`tools/oft/lemmas.py`) that names it,
  `Closed.oss980_closed`, which `oft check --parts lemmas` compiles and audits.  The variant `bare` has neither, as the
  first facts of a whole program have no hand-written file.
- `proofs/lib/dependencies.yaml`: the unit's dependency file (`tools/oft/dependencies.py`), which names the model
  gateway's formal model, `dev/gateway-model`, and which the variants `shapes` and `full` lay into `lib/` beside the
  list, with the stand-in of the model below.
- `dev/gateway-model/theories/`: a stand-in of the model's theories (the theory `GatewayModel`), which the variants
  `shapes` and `full` lay into `dev/gateway-model/theories/` of the tree: `Trace.v` (a small inductive `event`),
  `TraceProps.v` (`P_toy` and `P_deadline`, two properties `list Trace.event -> Prop`) and `Extract.v`, which runs
  `Extraction` and writes `trace.ml` and `trace.mli`, as the model's own `Extract.v` writes `gwmodel.ml`: the
  registry's `exclude` names it, so no check builds it.  The three compile with the model's own command,
  `rocq compile -w -register-all,+comment-terminator-in-string -Q theories GatewayModel`, in the pod's Rocq 9.2.  The
  real model is this tree's `dev/gateway-model/theories/`; no test reads it.
- `shape/Shape.v`, `shape/Events.v` and `shape/TrustBase.v`: the unit's shape files, stand-ins of the definitions of an
  `until-stopped` statement's shape (OSSV-976's kind doc, sections 3(a) to 3(e)), which the variants `shapes` and
  `full` lay into `projects/toy/prog/shape/`: `Shape.v` defines `assumption`, `until_stopped : Z -> list assumption ->
  (list GatewayModel.Trace.event -> Prop) -> Image -> Prop` and the four conjuncts `no_crash`, `own_objects`,
  `within_budget` and `closes_each_connection : Z -> list assumption -> Image -> Prop`, each with a small body;
  `TrustBase.v` defines `openssl_contract` and `clock_advances : Shape.assumption`; `Events.v` defines `abs` and
  `inputs` and requires `GatewayModel.Trace`, so that a compile of the shape alone builds a module of the model.
  `Shape.v` and `TrustBase.v` require their siblings by the short name (`Require Events.`), which the statement
  theory's `-R` binding takes in any namespace.  The variant `full` adds three statements to `harness.yaml`: the
  halting `plain_halts_may_fail` and the two `until-stopped` statements `plain_until_stopped_toy` (property
  `GatewayModel.TraceProps.P_toy`, no `assumes`, no `also`) and `plain_until_stopped_deadline` (property
  `GatewayModel.TraceProps.P_deadline`, `assumes: [openssl_contract, clock_advances]`, `also: [no_crash, own_objects,
  within_budget, closes_each_connection]`, the entry whose `Definition` the kind doc's section 3(d) gives at version 7).
  With the repository's theories, the rendered `Statements.v` of `full` compiles in the pod's Rocq 9.2 (`oft check
  --parts statements,lemmas toy/prog`).
- `symbols/plain.tsv`: the symbol fact of the build, revision 4, as `oft symbols` writes it from `toy.unstripped`,
  `toy.stripped` and the map `toy.map`, with no line table (below): each function names its object file (the table
  above), the section `.text` names none (`-`), and `lines` is `-` in each row.  So `Symbols.v` names each function:
  a name that other functions share by the name and the object file (`s_shared__a_o`, `s_shared__b_o`,
  `s_shared__libtoy_a_c_o_`, `s_dup__a_o`, `s_dup__b_o`), and any other name by itself (`s__start`, `s_b_entry`,
  `s_c_entry`).

The fact was written on 2026-11-28 in the pod, from `tools/` of the checkout, into a new folder that holds the unit's
`harness.yaml` alone (which says `whole_program: true`, so `oft symbols` takes `--map` and no `--lines`), with the two
ELF files decoded from their hex text:

```sh
F=oft/tests/fixtures/program
S=$(mktemp -d -p "$TMPDIR")
mkdir -p "$S/tree/projects/toy/prog" && cp -- "$F/harness.yaml" "$S/tree/projects/toy/prog/"
for b in unstripped stripped; do tr -d '\n' < "$F/toy.$b.hex.txt" | tr a-f A-F | basenc --base16 -d > "$S/toy.$b"; done
uv run --no-project --with-requirements oft/requirements.txt python -B -m oft --root "$S/tree" symbols \
    --unstripped "$S/toy.unstripped" --stripped "$S/toy.stripped" --map "$F/toy.map" --harness toy/prog --build plain
cp -- "$S/tree/projects/toy/prog/symbols/plain.tsv" "$F/symbols/plain.tsv"
```

`oft symbols` printed `projects/toy/prog/symbols/plain.tsv: 8 functions, 0 data objects, 1 sections`; the file has
1634 bytes, sha256 `a02f138f7c0737f9d1de0cf3d76598d9f22cb560cf86d53ae04a5282f1fc53ce`.  `test_symbols.py` holds it to
what `oft symbols` writes (`Symbols.test_revision_4_round_trips`,
`Symbols.test_a_fuzz_target_refuses_the_map_and_a_whole_program_needs_it`).

## toy-lld20.map

A second lld map, of another lld version: the toy's four sources compiled and linked again with LLVM 20.1.8, the
objects in the folder `obj/` and the archive named by the absolute path `/tmp/toy/lib/libtoy.a`, so that the map names
each input section by a path with folders, as a build in folders of its own does (`obj/a.o:(.text.dup)`,
`/tmp/toy/lib/libtoy.a(c.o):(.text.c_entry)`).  `test_symbols.py` reads it beside `toy.map`: lld 20 writes the same
columns as lld 18, and names each mapping symbol `$x` where lld 18 numbers them (`$x.0`, `$x.1`, `$x.2`).

It was made on 2026-12-21 in a container of the C and C++ toolchain image that `tests/fixtures/elf/README.md` names
(`ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b`),
whose `clang --version` prints `Alpine clang version 20.1.8` and whose `ld.lld --version` prints
`LLD 20.1.8 (compatible with GNU linkers)`, from a folder that holds a copy of the four sources:

```sh
rm -rf /tmp/toy && mkdir -p /tmp/toy/obj /tmp/toy/lib
cp a.c b.c c.c start.S /tmp/toy/ && cd /tmp/toy
for f in a.c b.c c.c start.S; do
    clang --target=riscv64-unknown-linux-musl -march=rv64g -mabi=lp64d -O2 -g0 -ffunction-sections \
        -fno-asynchronous-unwind-tables -c "$f" -o "obj/${f%.*}.o"
done
llvm-ar rcs lib/libtoy.a obj/c.o
ld.lld -static --gc-sections -Map=toy-lld20.map obj/start.o obj/a.o obj/b.o /tmp/toy/lib/libtoy.a -o toy-lld20
```

The commands ran twice, each time in a new `/tmp/toy`, and wrote the same map and the same ELF file, byte for byte.
`toy-lld20.map` has 36 lines, 2615 bytes, sha256 `04253c066c2a340b07eda226887fec8788bc853c92885f79d3e3fff1addb584e`.
No test reads the ELF file, so the folder does not keep it.  The compile flags are those of the toy, with clang's own
target name and `-march=rv64g` in place of zig's `-target riscv64-linux-musl` and `-mcpu=baseline_rv64-c`: rv64g code
with the lp64d ABI.  clang 20 gives other code than zig's clang 18, so the functions have other addresses: `c_entry`,
still aligned to 16 bytes (Align `16`), is at `0x111f0` with 72 bytes.

## assumptions/

What `Print Assumptions` writes, in the form of `oft check`'s wrappers (`check.py`: `Set Printing Fully Qualified`,
then `Redirect "<name>" Print Assumptions <lemma>.`, which writes `<name>.out` in the working directory of the
compile), for a closed lemma, a lemma that uses `proof_irrelevance`, an `Admitted` lemma and a name the library does
not define, in one wrapper that requires the library and holds one lemma a line.  Captured on 2026-11-27 in the pod,
whose `rocq --version` prints `The Rocq Prover, version 9.2` and `compiled with OCaml 4.14.3` (the checker pins
`rocq-runtime.9.2.0`).

`lib/L.v`:

```coq
From Stdlib Require Import ProofIrrelevance.

Lemma closed_one : 1 + 1 = 2.
Proof. reflexivity. Qed.

Lemma axiom_one : forall (P : Prop) (p q : P), p = q.
Proof. intros P p q. apply proof_irrelevance. Qed.

Lemma admitted_one : 2 + 2 = 5.
Admitted.
```

`wrap/Wrapper.v`:

```coq
Require Lib.L.
Set Printing Fully Qualified.
Redirect "closed" Print Assumptions Lib.L.closed_one.
Redirect "axiom" Print Assumptions Lib.L.axiom_one.
Redirect "admitted" Print Assumptions Lib.L.admitted_one.
Redirect "missing" Print Assumptions Lib.L.nothere.
```

Run in a new folder that holds those two files:

```sh
rocq compile -Q lib Lib lib/L.v
cd wrap
rocq compile -w -all -Q ../lib Lib -Q . OftLemmas Wrapper.v > missing.err 2>&1   # exits with status 1
```

The first compile prints nothing.  The second writes `closed.out`, `axiom.out`, `admitted.out` and `missing.out` in
`wrap/`, and fails on line 6; `missing.err` is what it printed, all of it to standard error (standard output is
empty), as `oft check` keeps a compile's output in its log:

| file | bytes | sha256 | what it holds |
|---|---|---|---|
| `closed.out` | 32 | `188ff29b8a0705f491438ebf47623e533fe60658944f3f1f58e1f9b5badb1bcf` | `Closed under the global context` |
| `axiom.out` | 99 | `317dd8023b5ed83435c30f973ba0e3686292eb38984d8a4a178ee8482dfbd6d5` | `Axioms:`, `Stdlib.Logic.ProofIrrelevance.proof_irrelevance :`, and its type on an indented line |
| `admitted.out` | 39 | `a9a675a3e3efc4b2ab9df930766023647a4f3763e7e172b34e601b221f128e3e` | `Axioms:`, `Lib.L.admitted_one : 2 + 2 = 5` |
| `missing.out` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | nothing: `Redirect` makes the file before the command fails |
| `missing.err` | 124 | `6fd3718c51b177e966163dedb42bb1afe3b22137086ad0858003657936e5b637` | `File "./Wrapper.v", line 6, characters 37-50:`, `Error: The reference Lib.L.nothere was not found in the current environment.`, an empty line |

The error names the wrapper as the compile was given it: `oft check` gives an absolute path, which its log then names.
Without `Set Printing Fully Qualified`, Rocq 9.2 prints the shortest names instead (`L.admitted_one`, and
`ProofIrrelevance.proof_irrelevance : forall (P : Prop) (p1 p2 : P), p1 = p2` on one line).

## dune-shape-error.txt

What dune 3.23.0 prints when a shape file does not compile: the build of the default alias of the toy's `shape/`
folder, inside its statement theory (the harness `dune` of `oft generate`: `(include_subdirs qualified)`, and no dune
file in `shape/`), with the line `Definition broken : nat := true.` added to the end of `shape/Shape.v`.
`Check.test_a_shape_file_that_does_not_compile_fails_and_is_named` of `test_fetch_check.py` has its stand-in dune
print it.  Captured on 2026-11-28 in the pod (`dune --version` prints `3.23.0`; `rocq --version` prints
`The Rocq Prover, version 9.2` and `compiled with OCaml 4.14.3`), in a scratch tree of the fixture tree with the toy
of the variant `shapes` (`helpers.program_tree(t, "shapes")`), under the repository's own names
(`helpers.rename_namespace(t)`, then `t.generate()`), with the repository's `tools/`, `theories/` and
`toolchain/allowed-axioms.txt` copied in.  From the tree's root:

```sh
# passes, and writes the model's dune file
PYTHONPATH=tools python3 -m oft --root . check --parts statements,lemmas toy/prog
rm -rf _build
printf 'Definition broken : nat := true.\n' >> projects/toy/prog/shape/Shape.v
dune build @@projects/toy/prog/shape/default > dune-shape-error.txt 2>&1   # exits with status 1
```

The first command writes `dev/gateway-model/theories/dune`, the model's dune file, as `oft check` renders it before it
builds.  `dune-shape-error.txt` has 7 lines, 1131 bytes, sha256
`c3a9ad2985243c2c6962ad0b9ff57f12ef2c62565c417894940bbc651268206d`.
dune runs the `images/` rule first (it reads the statement theory's modules together), then the compile of `Shape.v`,
which fails: `File "./projects/toy/prog/shape/Shape.v", line 27, characters 27-31:`, `Error:`, and the type error.
The compile's command shows the binding `-R projects/toy/prog OSSVerify.toy.prog` of the statement theory, by which
`Shape.v` requires `Events` by its short name.
