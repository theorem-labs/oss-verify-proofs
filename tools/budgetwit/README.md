# budgetwit — budget-premise witness twins

Standard-library-only Python 3 tools for reading a released Rocq library as text,
selecting the startup and wrong-argument-count usage path for an image, and
emitting proof twins over a carrier that records that the budget grants each step.
These tools run no Rocq. The build cluster, not this parser, judges the generated proofs, and
Rocq on the build cluster, not the group census's text rules, decides each budget-premise
witness the census counts (layer 2: "The group census", step 4).

The Rocq back end reuses the text-copying approach of the curl `fuzz_fnmatch`
budget-premise witness.

A released statement can assume `~ run_scfg_budget_refused cfg image lim en inp`
without establishing that this premise is satisfiable. The witness uses an input
with argc different from 2: the CLI driver writes its usage diagnostic to fd 2
and exits 2, without allocation. This tool copies the relevant released proof;
it does **not** synthesize grant proofs, a top-level witness, or a replacement
statement. Those remain proof work. No released files are changed by discovery.

## Running

Run from the repository root, or pass `--repo /path/to/repository` to any
subcommand. The executable and `python3 -m tools.budgetwit` expose the same CLI.
Python 3.10 or newer is required; no dependencies beyond the standard library.

```bash
./tools/budgetwit/budgetwit detect --unit libreac/fuzz_knock
./tools/budgetwit/budgetwit detect --unit libreac/fuzz_knock --image ubsan
./tools/budgetwit/budgetwit census --unit libreac/fuzz_knock --out /tmp/twins.tsv
./tools/budgetwit/budgetwit genall --unit libreac/fuzz_knock --out-dir /tmp/bw
./tools/budgetwit/budgetwit gen --unit libreac/fuzz_knock \
  --module Reusable.YN3e --names src0_start --out /tmp/StartB.v
./tools/budgetwit/budgetwit gen --unit libreac/fuzz_knock \
  --module Reusable.YN3e --names src0_start --admit --out /tmp/StartProbeInput.v
./tools/budgetwit/budgetwit image --unit libreac/fuzz_knock \
  --from plain --to ubsan --out-dir /tmp/bw-ubsan
./tools/budgetwit/budgetwit probe --unit libreac/fuzz_knock \
  --twin /tmp/bw/YN3eB.v --r1-module Reusable.YN3e \
  --out /tmp/Probe.v --map /tmp/probe.json
# Build the twin and probe on the build cluster, then:
./tools/budgetwit/budgetwit about --map /tmp/probe.json --log outputs/dune.out
```

`--root DIR` selects an external proof-library tree instead of locating it from
`--unit PROJECT/HARNESS`. It still reads the library's `dune`; the surrounding
harness metadata is used when present. There is no hard-coded default tree or
logical package. The package comes from the named `rocq.theory` in `proofs/lib/dune`,
which must use `(include_subdirs qualified)`, read as dune reads the file
(`units.dune_forms`: no spacing or comment changes it). Images and their Rocq modules come
from `Images.v`, checked against `harness.yaml`'s build keys and `images/dune`'s
generated targets. The image `.v` files themselves are build outputs, not inputs.
Statement names come
from `Statements.v` and `harness.yaml`; exported theorem aliases are read from
`proofs/lib/Theorems.v`. Missing released proofs are not invented.

Discovery is per **(unit, image)**, defaulting to `plain`. It records declaration
names, paths and source line numbers, including relevant section hypotheses and
statement aliases. Multiple candidates are a refusal, not a ranking by an opaque
score. Use repeated/comma-separated `--start MODULE.NAME` and `--usage MODULE.NAME`
to resolve an ambiguity. Certificate paths may need more than one usage root:
the top certificate node and the lemma supplying its argc premise. `--roots A.x,B.y`
replaces discovery for a census/generation run. An explicit override is a human
choice, not evidence that the named declaration proves the intended property.

`census --out twins.tsv` also writes `twins-ltacs.tsv`. `genall` writes the twins,
`Rzb.v` rendered from the carrier's template, both census tables, and a
`budgetwit.json` manifest mapping original names to twins. `gen` accepts `--tsv`,
`--ltacs`, `--names`, `--identity`, `--twin-module`, `--overrides`, and `--note`.
Without `--twin-module`, a single-file generation uses the output filename stem.
Use the manifest or `--tsv` when writing probes. Probes refuse an unpairable twin
name rather than asking About for a nonexistent original. A fully-qualified
`--r1-module` lets `probe` find its unit without `--unit`.

`--admit` is only for statement-check build-cluster builds. Generated admissions must not
be committed. `genall` is not a finished witness: discharge every HAND obligation,
write the usage-to-budget soundness application and concrete input witness, and
check the discharged statements and assumptions on the build cluster.

## Carrier families

The initial harness census suggested these families. Reading a particular
**image path** wins over that classification: imported algebras are not proof
that the usage walk is expressed in their relation. `carriers.py` records the
constructors and indices actually present, with declaration evidence.

| Family | Carrier | Cut-like constructors | Index/configuration |
|---|---|---|---|
| YK15 | `Reusable/YK15.v`, `realizes` | `rz_cut` | Some variants bind `AllocMode`; others fix ACFG |
| ShapeAlg | `ShapeAlg.v`, `realizes` | Inspect the actual constructors; some variants have none | Configuration can be fixed by the module, not an inductive index |
| SpinAlg | `SpinAlg.v`, `srealizes0` / `srealizes` | Inspect the actual constructors | Some variants mention scfg; not universal |
| RealizesCfg | `RealizesCfg.v` or `ShapeAlgCfg.v`, `realizes_cfg` and `node_ok_cfg` | None in the inspected base carriers | Section configuration over `sstep_cfg` |
| FwSafety | `Fw/Safety`, `star_cfg` through `star_a`, `syscall_spec_ns` | None | Configuration fixed by Refusable |
| ITree | `impl` / `implM` / `tree_ok` | Not applicable | Bridge route, **not** a twin |

A carrier is found by its file's name alone. A larger file can hold a carrier file whole, as a module of the
file's name (`Module ShapeAlg.` to `End ShapeAlg.`): `detect` does not find that one, and can then say ITree or
another family. The index also resolves no name through a module of a file (`rocqparse.Index`), so a census
over such a library can leave out twins.

Corrections to the initial table, from this repository tree:

- `libreac/fuzz_knock/proofs/lib/Reusable/YK15.v:209` has `rz_cut` at :222
  and the AllocMode-parametric consequence rule. `libreac/fuzz_identity`'s
  counterpart at :208 has the fixed-ACFG rule and `rz_cut` at :221; these are
  not identical carrier signatures.
- `msgpack-c/unpack_pack_fuzzer/proofs/lib/Common/ShapeAlg.v:349` has only
  `rz_node`, `rz_halt`, `rz_conseq`; `node_ok` at :344 uses a module-fixed fcfg.
  `openssl/bndiv/proofs/lib/VCommon/ShapeAlg.v:255` likewise has no cut.
- `openssl/pem/proofs/lib/Common/SpinAlg.v:24` has only `srz_node`,
  `srz_halt`, `srz_conseq`, no scfg index. Its soundness lemmas at :89 and
  :109 refer to `kit_cfg`; that is not an index on `srealizes`.
- pem's **plain** usage statement is `P/Drv_main_defs.v:129`, over `implM`;
  its startup theorem is `P/Startup.v:184`, over `impl`. The plain tree is
  ITree, even though it also imports ShapeAlg and SpinAlg. Detecting it must
  report the bridge route and fail rather than generate a misleading twin.
- bndiv's **plain** startup is likewise `P/Startup.v:182` over `impl`,
  and `P/Drv_main_defs.v:114` states the usage walk over `implM`. Its
  imported `VCommon/ShapeAlg.v` is not the plain usage carrier.
- `yajl-ruby/json_fuzzer/proofs/lib/Common/ShapeAlgCfg.v:172` has
  `rz_node_cfg`, `rz_halt_cfg`, `rz_conseq_cfg`;
  `fast_float/from_chars/proofs/lib/Common/RealizesCfg.v:34` calls them
  `rzc_node`, `rzc_halt`, `rzc_conseq` instead.
- `tinyobjloader/fuzz_tobj_c/proofs/lib/Fw/Safety.v:50` defines `wsteps`;
  `Fw/Refusable.v:223` defines `star_a := star_cfg ... ACFG`, and :235
  defines `syscall_spec_ns`.
- The inspected boost-json ShapeAlg (`boost-json/fuzz_parse`, :141) has no
  cut. The inspected leptonica ShapeAlg (`paintcmap_fuzzer`, :366) also has
  only the three node/halt/consequence constructors; the initially reported
  `rz_refused`/`rz_side` at :418/:423 are not constructors in this revision.

Each detected YK15 profile records its `node_step`: the actual `sstep_cfg`
configuration, the soundness mode, file:line evidence from `node_ok`, and
`node_ok`'s top-level conjuncts (`detect` prints them). A template is selected
by the soundness mode and the conjuncts it was written for: the steps and their
completeness over the configuration (`YK15.v.in` at `MayFail`, `YK15Fixed.v.in`
fixed), and those with LPS 727298f3's third conjunct `sys_rob segs c`
(`YK15FixedRob.v.in`, fixed over `ACFG`). A `node_ok` with any other conjunct
has no template: `gen`, `genall` and `census` refuse it rather than render one
written for another `node_ok`.
`carriers/YK15FixedRob.v.in` is ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer's
build-cluster-checked `BudgetWit/Rzb.v` at LPS 727298f3 with its unit-specific parts as
substitution points. Its header is the carrier file's own leading lines (its
licence and Modified lines) and then one Modified line saying what the file is
made from. Its node obligation is `budget_ok c`: a pending syscall is none of
`Run.alloc_mark_sysnos` (and so, by `budget_ok_transparent`, every step is an
`ACFG` step); `node_not_refused` also excludes `Run.budget_refused_at`'s vDSO
clause; `rzb_exit` passes `RomBase.sys_rob_exit`; and `rzb_wrom`,
`rzb_app_tail`, `rzb_run_segments` and `rzb_run_init` lift an `rzb` walk to the
run's segment list as `RomStable.run_init` lifts `realizes`. Rendering checks
that the carrier's directory holds `RomBase.v` and `RomStable.v`.
`carriers/YK15.v.in` is the AllocMode-parametric reference from the shipped
`libreac/fuzz_knock` BudgetWit library. Its non-refusal theorem is specialized
at `MayFail`, not every AllocMode. `carriers/YK15Fixed.v.in` is the fixed-ACFG
instance generalized from the build-cluster-checked zlib witness. Its node obligation
is `budget_ok`: the grant check **and** `cfg_transparent segs c`. It supplies
`budget_ok_instr`, `budget_ok_no`, and `budget_ok_exit`; rendering checks that
the target's `cfg_transparent` covers the configuration used by `node_ok`.
Both templates have package/module substitution points.
The build-cluster-checked identity witness also demonstrates a grant-only fixed-ACFG
proof that derives filtered-step completeness from `Cfg.acfg_nonspurious`.
The generator currently retains the zlib joint-predicate template and its
shared segment-indexed introduction-lemma API; it does not silently normalize
the identity witness's different `grant_ok c` API.

The other five files remain explicit one-line **carrier-prover owner stubs**,
not proofs. Both `gen` and `genall` validate the carrier template before writing
any output and refuse a stub. ITree always refuses the twin route. Unknown
parameterized node configurations are refused rather than treated as fixed or
silently specialized to `MayFail`.

Templates use `{{package}}`, `{{carrier_directory}}`, `{{carrier_module}}`,
`{{cfg_module}}`, `{{prelude_module}}`, `{{support_modules}}`, and
`{{carrier_header}}` (the carrier file's leading comments). Rendering
requires every placeholder and every referenced support module. Templates are
handwritten proof assets; a text substitution is not a soundness check.

## The census rule

A declaration needs a twin when it is **R-typed** and the selected usage route
**reaches** it.

- R-typedness is the least set containing the carrier profile's seeds, closed
  under a Definition/Fixpoint/Inductive/Record/Class/Let whose type **or body**
  names an R-typed declaration, and a Lemma/Theorem/etc. whose **statement**
  names one. A theorem whose statement does not change is reused from release.
  YK15 also seeds `knode`, `SR`, `mreal`, whose bodies need not name `realizes`.
  Local notation aliases are followed back to their seeds.
- Reachability follows statement **and proof** references from the discovered
  startup and usage roots, but only into R-typed declarations. It stops at a
  reused non-R lemma. These are usage roots, not the scratch tool's argc=2
  MayFail application/allocator/contract roots.
- Tactic bodies count: an Ltac binds names where it is defined. The census
  follows called tactics transitively. It also follows every sibling tactic
  that generation replays because it mentions a twin, including siblings not
  called by the entry proofs. Declaration and copied-tactic dependencies close
  together until neither adds another twin.
- The must-exit `TraceHalting*` / `ZTraceSpec*` side is excluded by unit policy.
  A skipped declaration is neither R-typed nor walked into. Carrier cuts are
  skipped: removing their escape hatch is the point of the strengthened carrier.
- The census records released tactics and node-builder sites. The family profile
  supplies builder names and rename rules; generated sites owe a grant argument
  a person must prove. They are marked `(* HAND: grant *)`.

YK15 names follow the scratch rule: `realizes -> rzb`, `rz_x` / `realizes_x ->
rzb_x`, `SR -> SRb`, `mreal -> mreal_b`, `knode -> knode_b`, preserving suffixes;
other names gain `_b`. YK15 file `X.v` becomes `XB.v`. Other profiles flatten
the relative module path into a twin module, preventing same-basename lane
collisions; `genall` refuses any remaining collision. A TSV override can name a
specific twin module and declaration or skip one:

```text
Reusable.YK15.realizes\tRzb.rzb\t1
Reusable.SomeModule.*\tskip
```

The third column `1` marks a handwritten/existing twin. Module-wide `M.* -> XB`
mappings are supported. Overrides are caller-supplied per unit: the old curl
allocator-pinned skip decisions are not silently applied to another harness.

## What gen_v.py writes

1. The source header comments and a provenance line naming the released file.
2. Its Require/Import commands verbatim, then the released module itself, then
   the required twin modules. Rocq short names resolve to the **last** import.
3. Every enclosing Section needed by copied declarations, replaying Variables,
   Contexts, Hypotheses, Lets, notation, tactics, Open Scope, Set/Unset and
   Existing Instance commands in order. Unused sections and binders are dropped.
4. Declarations in source order, preserving **Proof using**: it controls section
   discharge and must not be guessed from a theorem's visible statement.
5. Copied released tactics under their released names, with references renamed.
6. Local notation aliases repointed to their twins.

Only code is rewritten. A resolved twin reference becomes `XB.twin_name`, or a
bare twin name in its own file. Retyped section hypotheses gain twin names.
Replayed section variables, hypotheses, Lets and intro-pattern names stay bound.
A non-copied declaration from the same released file needs special handling:

- A Definition/Fixpoint/Record is qualified and supplied the explicit section
  arguments its type/body transitively uses. Implicit Context binders are
  omitted, because the twin binds them too; section Lets discharge as let-ins.
  The statement names the **released** constant, making About meaningful.
- A section Lemma/Theorem is copied transitively instead. Without Proof using,
  its discharged argument list depends on the elaborated proof, not just text.
- A section Let has no discharged constant, so it stays bare and is replayed.
- In unfold and constant-name lists such as cbn/cbv/simpl/delta `[names]`, the
  reference stays a constant name, not an application. `fold` accepts terms.
- A section with only implicit Contexts needs no extra argument application.

## Image substitution

Image and sibling modes use the same `retarget.py` identifier/import rewriter,
released-source code checker, address-consistency checks, reviewed-rename
checks and output renderer. The image mode adds no carrier changes and applies
no manual patches.

A decimal is never classified as an address on its own, nor a lineage's own
name (cgif's plain `src2segs` against ubsan `ubs2segs`) as an image name.
`--renames FILE` gives such changes as reviewed renames in sibling's format
(`from`, `to`, `reason`, `reviewed_by`; see below), decimals and whole
identifiers alike: each named token must occur in the code of the paired
released sources or the twins and in the target's code, and every occurrence
in code is renamed (a comment or a string keeps its text), so a token that
changes in one place and stays in another still refuses the run, as does any
other code difference. The run lists each line of a written twin that a
reviewed rename changed as `FILE:LINE: reviewed rename FROM -> TO`, for the
person who reviews the file to see each place: a short decimal (`8 -> 16`) that
a twin also uses for another reason, in a `(* HAND: grant *)` obligation say,
changes there too. A rename whose two tokens occur on neither side (a
unit's full file on a run over some of its twins) is not applied and is listed
as `N reviewed renames unused (in no selected pair): FROM -> TO, …`; one whose
tokens occur on one side only refuses the run: a twin's own name that no
target released file holds (cgif's `src2_start_b`) cannot be checked this way.
A manual patch in the file is refused, and so is a rename of a carrier-profile
name (`grant_ok…`, `budget_ok…`, `AllocMode`): image mode reads no carrier
profile.

`image` reads the already-written twins of the source image, every `.v` file
below its twin directory except the other images' twin directories (the plain
set is `BudgetWit` without `U`, `AW` and `BW`), and except another image's witness
files kept beside the plain twins: a file that imports another image's twins
(`BudgetWit/AsanWitness.v` imports `BudgetWit.AW`), or imports such a file, is
left out and listed as `left out (another image's witness)`. `--source-dir`
overrides the directory. It derives corresponding released modules from their
imports and provenance, follows their dependencies, and pairs a module of the
source image's lane with the one module of the target image's lane that has its
basename or, where the lane renames its files, the renamed basename: the
asan_ubsan lane's `YB13` for the asan lane's `AB13` (in `B`, `AU`, `Reusable`
or `R/B`), a flat ubsan lane's `UH04` for the plain lane's `YH04`. A unit's
own renaming is the caller's: `--lane-prefix FROM=TO`, repeatable, adds the
renamed basename `TOx` for a file `FROMx` (`--lane-prefix Es0=Eu0` for
jsoncons/fuzz_ubjson_encoder's flat ubsan lane, `Eu0Exit.v` for `Es0Exit.v`).
Where the target lane has none of these, a plain lane module is paired with the
ubsan lane module named by its basename and `_u` (jsoncons's `U/Pm10Exit_u.v`
for `Pm10Exit.v`). That name is a last resort: a lane that keeps basenames can
have a file of its own by it (simdjson's `U/Od_pstr_u.v` is `P/Od_pstr_u.v`'s
counterpart; `P/Od_pstr.v`'s is `U/Od_pstr.v`). The same
relative path wins, then the longest shared folder suffix; two counterparts
refuse the run, and so does none unless the released import lists give one
(below). A module's lane is the images it imports, directly or
through its imports; a module that itself imports several images (decode's
`Reusable/YImgTop.v` for asan and asan_ubsan) is shared, and gives its importers
none of them. A referenced module whose lane holds the source image and another
image but not the target (boxreg's `A/ACfl.v`, asan and plain) is refused:
kept as it is, it would bring the source image into the target's twin.

The correspondence is read from the whole library, not only from the files the
selected twins reach, so one twin alone is paired as in a run over all of them:
each source-lane module's one counterpart, the folder map those pairs give
(`A` to `B`), and the modules whose counterpart the released import lists name
(decode's `A/AB01.v` imports `Reusable.YK09` where `B/YB01.v` imports `B.YK09`),
followed to a fixpoint. A referenced module of no single image is paired with its
counterpart by those import lists or, under the folder map, by the same names
(`A/AE2k.v` with `B/YE2k.v`, `Reusable/YA0c.v` with `B/YA0c.v`) and checked like
any pair; a target module that is another module's counterpart is not one. Two
counterparts, or one for a module that imports several images, refuse the run:
kept as it is, the twin would keep the source image's text. A source-lane
module no target-lane file is named for is paired by its place in those lists:
code-range files are named by addresses that move between builds
(jsoncons/fuzz_ubjson_encoder's `Es0Exit.v` imports `Es0_code_r1ff24_20000`
where `Eu0Exit.v` imports `Eu0_code_r20174_21000`). Every known pair whose
source imports it must have import lists that agree at every other place and
name the same target-lane module at its place, a module that no list names for
another module and that is no other module's counterpart; else the run is
refused, and the refusal says what each such pair's lists name there or how
they differ. A
counterpart with another basename renames the short module name in import
lists and in qualified references in code (`AB13.t` becomes `YB13.t`); comments
keep theirs. A twin's provenance line `made from A/AB01.v for …` names the
released file the twin copies; that file is checked like an import, so its
addresses relocate in the twin even where the twin does not import it. A
made-from sentence that is not a file list (`made from this unit's
Reusable/YK15.v as …:`) gives the files it names and is not refused here; a
sibling port still needs its walk owners as a file list. It checks
the **code** of every pair before writing anything, every whitespace-separated
token of it (a string literal is one token): the token sequences must agree, and
differences may only be mapped module/image references or hex literals.
Comments are not code, and neither is how much whitespace or which line break
separates two tokens: a provenance line only one side has, or two sentences on
one line against the same two on two lines, is no difference. Nor is one number
spelled in hex on one side and in decimal on the other (`0x8` against `8`): it
counts as that hex literal staying where it is.
A non-address difference reports the two paths and the offending lines and
refuses the entire run. Conflicting address mappings and a literal that both
relocates and stays unchanged are likewise refused. An import command whose
modules go to several directories becomes one command for each run of modules
that go to one directory, in the order they were imported, and a module with
no counterpart stays where it was: jsoncons/fuzz_json_cursor's plain
`From lib Require Import … Frame Pm10StdioDefs …` becomes
`From lib Require Import … Frame. From lib.U Require Import Pm10StdioDefs_u …`,
as its `U/Pm10Exit_u.v` has it. A released target file that splits it another
way differs in code and refuses the run.
A released file whose only sentence is `From P Require Export M.` stands for M
on either side of a pair: the pair compares what the two export, and nothing
when that is one module (plugin-hostd's `U/Reusable` re-exports much of
`Reusable` this way). The twin imports the wrapper as the released target does,
and a qualified reference to M keeps M's name.

A twin made from one released file (its header holds one line `made from
A/AB01.v for …`) gets the header of what it now is: the paired target released
file's leading comments word for word (licence lines first, and its data lines,
which describe the numbers the twin now holds), the source twin's own added
Modified lines, one line `(* Modified by Theorem Labs, YYYY-MM: made from
AU/YB01.v for the asan_ubsan build, by tools/budgetwit image from
BudgetWit/AW/AB01_w.v. *)`, the target file's other leading comments, then the
source twin's other added comments (`cut to …`). A twin of a file both images
share keeps its header with that line in place of its made-from line. A twin
made from several released files, or whose header has no one-line `made from
X.v for …` (cgif's plain `RunB.v`, `made from YQ0k.v, YQ04.v, YQ05.v, YO3k.v and
YO3v.v: …`, four files both builds share and one image file), keeps its header
unchanged: the licence lines it carries from the shared files stay, no Modified
line is added, and its made-from line is listed as a comment not mapped when it
names a paired source file (`YO3k.v`), for a person to write that line.

Below the header a twin keeps the source twin's comments; module names in them are renamed,
addresses and short module names are not. The run lists each twin comment line
that still names the source image, its twin directory (`lib/BudgetWit/AW`), a
relocated source address or a paired source file as
`FILE:LINE: comment not mapped (WHY): COMMENT`, for a person to fix: comments
are not proof, so the tool neither checks nor rewrites their prose. The image is
its lowercase name as the unit writes it (`fuzz_fnmatch.asan`, `knock asan
ofl_head`) or a capitalised one next to an image word (`the ASan build`, `ASan
run`, `ASan tree`); the runtime is not the image, so a symbol (`asan.module_dtor`),
`ASan's fprintf` or `the ASan target limit`, and the target's own name
(`asan-ubsan`, `ASan+UBSan`), are not listed.

The derived released-module imports must move to the corresponding target
namespace as well as the image module and `Images.plain` references, and with
them every name the unit's `Images.v` derives from the image's name when it
defines the target's too (`Images.asan_wf` becomes `Images.asan_ubsan_wf`;
`Images.asan_ubsan` in an asan twin stays). These
renames are checked against the paired released sources, not inferred from
letters such as U/A/B. The run reports replaced literal occurrences and rename
occurrences (module and image names, short module names, declared decimals and
identifiers). Numeric constants without a changed, corresponding-source
literal are left alone. This is deliberately not a general sanitizer port:
non-address-only twins require a fresh proof walk.

Each image's twins live in one directory: `BudgetWit` for plain,
`BudgetWit/U` for ubsan, `BudgetWit/AW` for asan and `BudgetWit/BW` for
asan_ubsan. A twin's imports of other twins move with it, from
`lib.BudgetWit.AW` to `lib.BudgetWit.BW` or from `lib.BudgetWit` to
`lib.BudgetWit.U`, whatever the depth of the released sources; `--out-dir` is
where the files are written, so give it the target image's directory.

## Sibling-harness ports

`sibling` ports selected already-written walk twins between two harness trees.
`--unit` / `--root` selects the source; `--to-unit` / `--to-root` selects the
target. Both images default to `plain`; `--from` / `--to` can select them.
Pass a reviewed rename file even when its `renames` list is empty:

```json
{
  "renames": [
    {
      "from": "mcfg_nonspurious_no",
      "to": "acfg_nonspurious_no",
      "reason": "the fixed target configuration uses the corresponding acfg helper",
      "reviewed_by": "the person or agent who checked this rename"
    }
  ],
  "manual_patches": []
}
```

Every explicit identifier/decimal-token rename needs a reason and reviewer.
The named tokens must occur in corresponding source/target code. A declaration
that contradicts profile-derived budget renames or context handling is refused.
The profiles derive only the mechanical MayFail-to-fixed changes: remove the
AllocMode context and rename `grant_ok` and its three introduction lemmas to
`budget_ok`. Other helper renames are explicit, not guessed from spelling.

Example of a **checked attempt**, not a claim that this pair is address-only:

```bash
./tools/budgetwit/budgetwit sibling --unit libreac/fuzz_knock \
  --to-unit zlib/checksum_fuzzer --renames reviewed.json \
  --files StartB,UsageB,RunB,WritevF,WritevG --out-dir /tmp/bw-sibling
```

The released owners of each copied file come from its `made from ...v:`
provenance. A combined list such as `Reusable/YP0n.v, YP03.v and YN35.v`
inherits its explicitly written directory and checks **all** named owners.
Corresponding target modules prefer the same relative path, then the longest
shared suffix; ties are errors. Every difference in the code of those complete
released walk files (comments and line breaks are not code, as in image mode)
must be a checked hex-literal pair, a namespace/profile
change, or a declared reviewed rename. Decimal changes are not silently
classified as addresses. A source literal cannot both relocate and remain
unchanged elsewhere in the checked files.
Hexadecimal text in comments or strings is not an address literal and is never
relocated. Profile-requested context removal likewise applies only to code.

Unaccounted changes refuse the whole run before any witness `.v` is written.
The JSON report lists all unaccounted files and complete diagnostic hunks under
`manual/*.patch`; those patches are **not applied**. In particular, the measured
knock-to-zlib port has shape-changing proof hunks and requires manual work.
`manual_patches` records the names of patches applied outside this mechanism;
it is not a whitelist and bypasses no check. Successful reports record address
pairs and evidence, module/identifier renames, profile consequences, removed
contexts, and each file's counts. `--report` overrides the report path.

A reviewed rename changes every occurrence of its token in every selected twin,
comments and strings included. After its summary line the run lists each line
of a written twin whose code (a string in it included) a reviewed rename changed
as `FILE:LINE: reviewed rename FROM -> TO`, as image mode does, for the person
who reviews the renames file to see each place. A successful report records the
same lines under `reviewed_rename_lines`, each as `file` (relative to the output
directory), `line` and `renames` (a list of `[from, to]`). With `--three-way` the
lines are those of the written twin, the declared-change result a clean
candidate must equal, not of a merge candidate.

### Three-way candidates

Add `--three-way` to `sibling` to run `git merge-file --diff3 -p` for each
selected twin. This needs the Git executable, but changes no repository index,
branch, input proof, or working copy. The existing twin is ours; its released
source is the base; the corresponding target release is theirs. Namespace,
profile, and declared renames are applied to ours and the base first. Combined
twins concatenate their explicitly named released owners in provenance order.

Candidates are retained under `merge/*.merge`, including Git's three-sided
conflict markers. The JSON report records their paths and Git exit codes.
Git's positive exit code indicates conflicts and is not treated as success.
A clean Git merge does not override the declared-change gate: unaccounted
released-source differences still require named manual patches, and a clean
candidate must equal the result allowed by the shared relocation checker.
No candidate becomes a witness `.v` when either check refuses it. Resolve and
review manual proof work outside this mechanism, then run the build cluster and About
checks; the tool never silently applies it.

```bash
./tools/budgetwit/budgetwit sibling --unit libreac/fuzz_knock \
  --to-unit zlib/checksum_fuzzer --renames reviewed.json --three-way \
  --files StartB,UsageB,RunB,WritevF,WritevG --out-dir /tmp/bw-merge
```

Select walk twins with `--files`; write the target top and render its carrier
from the target profile, rather than blindly copying these proof assets.
After a text port, run the target build-cluster build and About check. No sibling-mode
text result by itself claims a completed witness.

## The About check

A twin is the released theorem over the strengthened carrier only when its
**discharged** statement is the released statement with the appropriate names
replaced. Wrong section discharge can still build. A probe Requires both
modules, prints About original and About twin for each pair, and surrounds each
answer with uniquely module-tagged marker definitions and Print commands.
Repeated answers to a marker in one log are refused.

`about` compares the printed type and Arguments after renaming relevant original
names, preserving qualifiers for names not renamed. Verdicts are `SAME`, `DIFF`
(first differing word and context), `ALLOWED` (`--allow REGEX` signs off a
particular difference), or `NOREAD`. A renamed section binder is allowed in the
Arguments line. An empty map is refused. NOREAD/DIFF exit nonzero.

Build a generated `--admit` statement-check twin on the build cluster before spending
proof work on it. That is a probe input, never a proof to ship. The port itself
runs no `coqc`, `lean`, `lake`, or `dune` and starts no build-cluster job.

## Shipped-witness source control

Compare a generated walk with a shipped witness before sending it to the build cluster:

```bash
./tools/budgetwit/budgetwit genall --unit libreac/fuzz_knock \
  --roots Reusable.YN3e.src0_start,Reusable.YL0y.src0_usage \
  --out-dir /tmp/bw-pinned
python3 -m tools.budgetwit.control --unit libreac/fuzz_knock \
  --reference origin/main --reference-entry BudgetWitness.usage_rzb \
  --pin StartB.src0_start_b=Reusable.YN3e.src0_start \
  --pin UsageB.src0_usage_b=Reusable.YL0y.src0_usage \
  --generated /tmp/bw-pinned --out /tmp/bw-control.json
```

The reference entry and pins use names relative to `BudgetWit`; released pins
are relative to the unit's package. Each reference pin must be reachable from
the entry. Compared reference and released source files must match the named
Git ref byte for byte. The JSON records both declaration sets, required versus
unused reference-only declarations, generated-only declarations, and original
R-typed references retained in generated declarations or tactics. Missing
required declarations, unpairable declarations, or retained R-typed references
fail the check; unused reference helpers and extra generated helpers do not.

The reference is the set of twin files the named entry reaches, not every file
under `BudgetWit`. One twin directory can hold several witnesses: other images
of the same harness, and walks this entry never reaches. The run prints each
such file as `NOT_REACHED_BY_ENTRY` and records them under
`reference_modules_not_reached`. Within a file the entry does reach, every
declaration must still pair with a released one.

This is a source dependency comparison, not Rocq elaboration, a grant proof,
or a semantic reachability check. It cannot establish that either witness is
complete. Keep the build-cluster build and About check.

## The group census

`groups` lists every (harness, image) group of the release whose statements have a
budget premise, and which groups a proof-library theorem witnesses:

```bash
python3 -m tools.budgetwit groups --rev REV --cost-table cost.tsv --out groups.tsv \
  [--verdicts verdicts.tsv] [--routes routes.tsv] [--kinds halts,agreement]
```

It reads everything from Git at `REV` (one `git cat-file --batch` process), never
from the checkout, and runs no Rocq itself: layer 1 (step 3) reads text, and layer 2
(step 4), which decides every witness layer 1 counts, runs only in the internal
repository:

1. **Groups.** Each `proved` row of `index/statements.tsv` of a kind in `--kinds`
   (`halts`, `agreement` or both, comma-separated; any other name, or none, stops it).
   A `halts` row joins its build's group (`asan-ubsan` is `asan_ubsan`); an
   `agreement` row joins the harness's `plain` group, the build its premise is on.
   A `may-fail` `halts` row (shape `halts_may_fail`) has no budget premise and is
   left out. A `bound` or `decidability` row has no budget premise either, whatever
   `--kinds` says: its `Definition` must take a shape `NO_PREMISE` lists for its kind
   (`disagrees_at_most` or `disagrees_at_most_rv64gc`, `agreement_decidable` or
   `agreement_decidable_rv64gc`). Another shape stops it, and so does a `proved` row of
   a kind other than `halts`, `agreement`, `bound` and `decidability`, whatever
   `--kinds` says.
2. **Premise.** The statement's `Definition` in `Statements.v` gives its shape
   and arguments: refusal relation, configuration, limit, image and input
   predicate (`SHAPES` in `groups.py`, after `theories/Shapes.v`). Limits and
   configurations are compared after the aliases `LIMITS` and `CONFIGS` list;
   images by `Images.<img>`, which must be the harness's own. Any other shape, or
   a definition the tool cannot read, stops it. The census reads
   `theories/Shapes.v` at `REV` too: each declaration a table rests on
   (`SHAPES_V_DIGESTS`) must be declared there once, with the text the table is
   written for (comments removed and whitespace joined, compared with the SHA-256
   the table's digests keep). These are each shape in `SHAPES`; the lemmas
   `standard_budgets` and `asan_budgets` (`LIMIT_VALUES`); the module aliases
   `Budgets.Standard` and `Budgets.Asan` of `Module Budgets` (`LIMITS`); the
   Definitions `Env.may_fail` and `Env.forced_only` (`CONFIGS`) and
   `Env.alloc_forced_only` (`ALLOC_ONLY`) of `Module Env`; `halts_may_fail` (`LEFT_OUT`); and
   the shapes `NO_PREMISE` lists, with the `classifies` and `classifies_rv64gc` that
   two of them state. A name is qualified by the modules it is declared in:
   `Env.may_fail` is a `may_fail` in a module `Env`, never one at the top or in
   another module. A missing declaration, a second one, or another text stops it;
   the message names each such declaration and gives its text at `REV`. These
   files' declarations, like the proof library's, are found after each command's
   lead (step 3): one under `Fail` or `Succeed` declares nothing.
3. **Coverage.** A command starts after its lead (`COMMAND_LEAD_RE` in
   `rocqparse.py`, as in `tools/oft/lint.py` but for white space, which is Rocq's
   here (`ROCQ_BLANK`) and Python's `\s` there): a byte-order mark at a file's
   start, bullets and braces, the control
   flags `Time`, `Instructions`, `Profile`, `Redirect "<file>"`, `Timeout <n>`,
   `Fail` and `Succeed`, attributes `#[...]`, and the legacy attributes `Local`,
   `Global`, `Export`, `Polymorphic`, `Monomorphic`, `Cumulative`,
   `NonCumulative`, `Private` and `Program`, in any order (`Export` before a name
   is the `Export` command, as Rocq reads it too). Its first word is a whole Rocq
   identifier: a letter (Lu, Ll, Lt, Lm, Lo), `_` or the non-breaking space
   U+00A0, then also `'`, numbers (Nd, Nl, No) except the superscript digits
   (`¹²³⁰⁴-⁹`), and marks (Mn, Mc, Me) except U+111C9.
   Only space, tab, CR and LF are blanks in the lead. `Qed\u0323` and `Qed\u00a0`
   are names, never `Qed`, as `Lemmaα`, `Lemma'` and
   `Abortα` are names, never `Lemma` or `Abort`. The census reads each name it
   reports so too, a candidate's and a declared one (`Definition Falseα := True.`
   declares no `False`, a `Lemma wα` candidate is named `wα`), after space, tab,
   CR and LF only (`Definition \u00a0False` declares `\u00a0False`, and a
   `Theorem w\u00a0x` candidate is named `w\u00a0x`). Where the census compares
   such a name with text that Python's white space or the ASCII tokenizer reads
   (a statement, `DECLARED`, a module, an `Arguments` path, a coercion's class, an
   `Implicit Types` name, a scope key), a name with a mark or a non-breaking
   space may be each run of it that holds neither, which is what `normalize`
   and the tokenizer show of it (`groups._words`: `False\u00a0`, `\u00a0False`
   and `False\u0323` may be `False`); a name without one is itself (`α`). A
   Definition's marked name, a marked field (a definitional class's too) and a
   marked scope key are their own, as Rocq 9.2 reads them (`Definition
   False\u0323` and `Class C := False\u0323 : Prop.` declare no `False`). The
   census accepts, read as above, text that `coqc` 9.2 rejects: a letter newer
   than Rocq 9.2's table in a name; a mark that Rocq 9.2 calls Unknown (Mc, Me
   and some Mn: U+0903, U+20DD, ...) in a Definition's, a field's or a scope
   key's name, as in `Definition False\u0903 := True.` (exit 1: `Not
   considering unicode character "ः" of unknown lexical status as part of
   identifier "False"`, then `Syntax Error: Lexer: Undefined token`); a
   superscript digit, or another character that is neither an identifier
   character nor a Rocq blank, right after a command word, which ends the word,
   as in `Definition\u00b2False := True.` and `Qed\u00b2.` (exit 1: `Syntax
   Error: Lexer: Undefined token`); and a non-breaking space between words where
   Rocq reads no identifier, as `with\u00a0False` in a Fixpoint (exit 1: `Syntax
   error: '.' expected after [gallina]`). This is safe: the gate compiles each
   file budgetwit reads, so a reading of a file that `coqc` rejects counts for
   nothing. A
   candidate whose statement holds a non-breaking space, or other white space
   that Rocq does not read, is unread, since `normalize` reads `False\u00a0` as
   `False`; a command of a rule of layer 1 that holds a vertical tab, a form
   feed or U+2003, where Rocq fails, is refused, and any command that holds one
   may declare each identifier in it. `Require M\u00a0N.` is a Require that the
   census cannot read and refuses (`required_names`); `Proof using\u0323.` is
   `Proof <term>.`, with no `Proof using` list. These refusals may leave a whole
   file or unit unread. The rule of a command's lead and first word says
   where a declaration starts (`Time Lemma w : ...`) and where its proof ends: at
   the first sentence that is, after its lead, `Qed`, `Defined`, `Admitted`,
   `Abort` or `Save`, or `Proof <term>.` (Rocq's `Proof. exact <term>. Qed.`).
   Under `Fail` or `Succeed` Rocq runs a command and undoes it, so it declares
   nothing and ends no proof: `Succeed Qed.` leaves the proof open. A declaration
   under the harness's `proofs/lib` is a candidate when its keyword states a
   theorem (Theorem, Lemma, Corollary, Proposition, Fact, Remark, Property, and
   Example and Definition, which prove their type) and its statement, its text
   up to a `:=` body, has `valid_entry` and a negated refusal (`~ R ...`, `not (R
   ...)` or `R ... -> False`; the tool reads `not X` and `X -> False` as `~ X`). The
   tool reads `not` and `False` spelled any way that names Rocq's constant: through
   parentheses, a `%scope`, `@`, the qualified names Rocq 9.2.0 gives them
   (`Logic.False`, `Init.Logic.False`, `Corelib.Init.Logic.False` and the deprecated
   `Coq.Init.Logic.False`, `LOGIC_QUALIFIERS`; there is no `Stdlib.Init.Logic`) and a
   cast to the constant's own type (`(False : Prop)`, `(not : Prop -> Prop)`). It
   reads no other cast through, since a cast may insert a coercion: `(False :
   Type)`, or a cast argument of a refusal or of `valid_entry`, leaves the candidate
   unread. Every statement whose term the parser reads holding a negated refusal is
   a candidate, however it spells it; for a statement it cannot read, `REFUSED_RE`
   finds the spellings above in the text. The tool reads `False` and `not` (which
   `~` denotes), lps's names (bare or `Run.`), the configurations (`CONFIGS`,
   `ALLOC_ONLY`, and the `false` it reads `Run.alloc_only_cfg` applied to,
   `ALLOC_ONLY_ARGUMENT`; it reads `true` nowhere), the limits (`LIMITS`) and the
   binder types `ExecEntry`, `ProcInput`, `SpuriousCfg` and `Z`
   (`VARIABLE_TYPES`; after `Definition SpuriousCfg := unit.` and a coercion,
   `forall (cfg : SpuriousCfg) ...` is over one configuration) by their spelling
   (`READ_NAMES`), so each must mean the constant the tool takes it for: after
   `Definition false := true.` or `Notation "'false'" := true.` Rocq 9.2 proves
   `alloc_only_cfg false = alloc_only_cfg true`. A binder of one, or of
   `True` (`SPELLED`), wherever the parser reads binders (`exists (False : Prop),
   ...`, `forall (valid_entry : ...), ...`, `exists en inp (forced_only_cfg :
   SpuriousCfg), ...`, `exists (false : bool), ...`, `Theorem w (not : Prop ->
   Prop) : ...`) makes it mean anything, so the candidate is listed as `unread`.
   The tool does not read `True`
   (a conjunct `True` is one it passes over, a hypothesis `True` one it cannot
   read), but a statement that binds it does not state what it reads as to the
   person who reviews it, so it is refused all the same. The parser never reads
   `exists2`, `fun`, `let`, `fix` or `match`.

   **Layer 1: what a proof library may hold.** A proof library may give what
   the census reads another meaning in ways no spelling rule closes. Layer 1 is
   a filter that fails closed: it admits only the sentences of the kinds the
   table below lists, and leaves a candidate unread for any other sentence its
   statement can see. It decides no witness: an admitted sentence may give a
   statement another meaning too, so a candidate layer 1 counts is a witness
   only when layer 2 passes it (step 4). Some of its refusals are also layer
   2's preconditions (step 4). A statement sees the sentences of the
   candidate's *import closure*, its own file
   and every file it requires, transitively, of its unit's `proofs/lib` or of
   its harness's theory (`Library`). A `From P Require [Import|Export] N ...`
   or `Require [Import|Export] N` whose full name `P.N` starts with the logical
   name of the unit's `proofs/lib` loads each file of it whose logical name
   (that name, then the file's directories and stem) starts with `P` and ends
   with `N`; a name with an import filter (`Require Import N(f, g).`, `N(T(..))`
   in a list) loads the whole of `N`, of which the filter narrows only what is
   imported (`required_names`). Rocq 9.2 loads a file whose logical name is
   the full name before a file of the `proofs/lib`, which dune gives rocq by
   `-R`, whose logical name the full name only ends: `Require
   OSSVerify.p.h.C.` loads the harness's `C.v`, not a `proofs/lib` file
   `OSSVerify/p/h/C.v`, even with that one compiled first
   (`w6-evidence/probes/require-exact`). So the census reads, for a name with
   no `From`, the file of its `proofs/lib` the name ends only where no file
   the census reads has the name, and an image module the harness's
   `images/dune` builds is the one it models (`Library.resolve`). For a name of
   a modelled library it reads such a file of the `proofs/lib` too: it does
   not know which names an installed library holds, and `Require Import
   Stdlib.ZArith.` loads a file `Stdlib/ZArith.v` of the `proofs/lib`
   (Stdlib's is `Stdlib.ZArith.ZArith`), and `From Stdlib Require Import
   ZArith.` Stdlib's (`w6-evidence/probes/require-suffix`). Where more than
   one file may be meant, it reads them all. The census reads the logical
   name of the unit's `proofs/lib` from its `proofs/lib/dune` as dune reads the
   file (`units.dune_forms`, after dune 3.23's lexer: white space, comments and
   quoted strings as dune takes them, so that `(include_subdirs qualified )`
   and `( rocq.theory` are the file `oft generate` writes): the name of its one
   `rocq.theory`, beside `(include_subdirs qualified)` (`units.dune_package`,
   `lib_dune`; at the census's revision every census unit's is
   `OSSVerify.Proofs.<project>.<harness>.lib`, and no `_CoqProject` exists
   under `projects/`). In a logical name `<project>` and `<harness>` stand for
   the names as `oft generate` writes them there, as identifiers: each
   character outside `[A-Za-z0-9_]` written `_`, and `h_` before a leading
   digit (`harness_path`, `ident`, after `tools/oft/names.py`'s `ident`; the
   project `a-b` and the harness `fuzz.utf-8` give `OSSVerify.a_b.fuzz_utf_8`,
   the harness `9lives` `OSSVerify.p.h_9lives`); in a path, for the
   directories' own names (`projects/a-b/fuzz.utf-8/`,
   `bin/fuzz.utf-8/fuzz.utf-8.plain`). A `Require` of a modelled library
   (`MODELLED`: `LinuxProcessSemantics`, `OSSVerify.Core`, `Stdlib`,
   `Corelib`, `Coq`, `stdpp`, `Ltac2`, `Flocq`) adds nothing to the closure,
   and nor does a `Require` of a module under the `images/` directory of the
   harness's theory `OSSVerify.<project>.<harness>` (harness.yaml's `rocq`,
   which `tools/oft/facts.py` holds to that name) that the generated
   `images/dune` builds (below): `elf-snapshot` makes each from the binary
   `harness.yaml` pins when the theory is built, and it is never stored. That
   theory takes every other
   `.v` file under the harness's directory (its dune file's `(include_subdirs
   qualified)`) but those under its `proofs/` and its `counterexamples/`,
   which barrier dune files keep out of it, so a `Require` of any other module
   of it (`Statements`, `Images`, `Characterise`, `Distribution`, `Symbols`,
   an added `Evil.v`, a file `Images/X.v`) loads the file so named, by the
   same rule
   (`projects/p/h/Sub/X.v` is `OSSVerify.p.h.Sub.X`, which `From
   OSSVerify.p.h Require X.` loads too), and the census reads that file as a
   file of the closure, as it reads one of the `proofs/lib`: every sentence by
   layer 1, its own `Require`s, and the exact rule (below: `a module of the
   harness's theory it requires declares ...`). It reads such a file only once
   a file it reads requires it (`read_units`, `Library.required`). Of
   `Statements.v` and `Images.v` it models only the names, the statements
   `definition` reads and the images `Images.<img>` (`HARNESS_MODELLED`):
   neither is a file the refusal of a file refuses for its stem (`Images` is a
   head, below), and the path rule reads `OSSVerify.<project>.<harness>.Images`
   as the module the census reads.

   **What the census does not read, it does not count.** What Rocq loads for a
   statement is its closure and the modelled libraries, compiled as dune says;
   nothing else is taken on trust. So a `Require` that loads no file the
   census reads is refused where it counts (below), its reason naming it: one
   under the unit's logical name that names no file of its `proofs/lib` in git
   (a `.v` file a dune rule makes, say), one under the harness's theory that
   names none of its files (a module that is not there, a file under its
   `proofs/`) and is no module the census models (a module under `images/`
   the generated `images/dune` does not build), one the census cannot read
   (an import category, `Require Import -(notations) M.`), and one of another
   unit's `proofs/lib` or of a library the census does not model. And
   a unit leaves every candidate `unread`, its reason naming the first cause
   (`read_units`: `the census reads no candidate of its unit, since
   projects/p/h/proofs/lib/dune holds ...`; a verdict on the candidate is given
   for every cause, `--verdicts`), when the census cannot read how
   dune compiles its proof library or its harness's theory:
   - its `proofs/lib/dune` does not exist, or gives no logical name as above
     (dune reads no form of it, it has no `rocq.theory`, or two names, or
     `(include_subdirs no)`), or holds anything but `(include_subdirs
     qualified)` and one `rocq.theory` whose fields are its `name` and its
     `package`, each one atom, and its `theories`, each field at most once
     (`lib_dune`). Another field is one the census does not read (`(flags
     (:standard -ri M -l F.v))` makes rocq require, or load and run, code that
     no `Require` names, and `-set` sets an option such as Program Mode;
     `modules`, `plugins`, ...), and so are another stanza (a `rule`), a quoted
     value, and a theory beyond the ones `oft generate` writes into each unit's
     (`LIB_THEORIES`: `tools/oft/generate.py`'s `proof_lib_dune` writes `Stdlib
     stdpp ReadFile Flocq LinuxProcessSemantics OSSVerify.Core Ltac2` and the
     harness's theory `OSSVerify.<project>.<harness>`, the list each census
     unit's holds at the census's revision). Fewer theories, or no package, are read;
   - the dune file of its harness's theory (`projects/<project>/<harness>/dune`),
     which compiles the statements, the images and the harness's modules a
     `Require` loads, does not exist, or is one the rule above does not read
     (`harness_dune`): its `rocq.theory` must be named the harness's theory
     `OSSVerify.<project>.<harness>`, and its theories be among the ones `oft
     generate` writes there (`HARNESS_THEORIES`: `tools/oft/generate.py`'s
     `harness_dune` writes `theory_deps(namespace)`, `Stdlib stdpp ReadFile
     Flocq LinuxProcessSemantics OSSVerify.Core`, the list each census unit's
     holds at the census's revision). `(flags (:standard -l F.v))` there would load and run
     `F.v` in each module of the theory, the statements too;
   - an entry under its `proofs/lib` is a symbolic link (git mode 120000: its
     blob is the path of its target, not the text Rocq reads through it, so
     that a link `Other.v` to a file named `(* x *)` would read as a comment),
     a submodule (160000: its files are not in the repository), or a dune file
     (`dune`, `dune-file`, `dune-project`, `dune-workspace`) below the
     library's own `proofs/lib/dune`, whose stanzas the census does not read
     (`Git.entries`, `lib_entry_refused`);
   - a dune file (`dune`, `dune-file`, `dune-project`, `dune-workspace`:
     `DUNE_FILES`, `tools/oft/layout.py`'s) on the path from the repository's
     root to its `proofs/lib`, or anywhere in the harness's directory, is not
     one `oft generate` writes, as `tools/oft/check.py`'s `_lib_targets`
     checks a proof library's (`read_units`). Above the harness's directory
     (the repository's root, `projects/`, `projects/<project>/`) only the
     root's `dune-project` is read, and only with the stanzas it holds at
     the census's revision: `(lang dune 3.23)`, `(using rocq 0.13)`, `(name oss-verify)`
     and `package` stanzas whose fields are `name`, `synopsis`, `license`,
     `depends` and `allow_empty` (`project_dune`); the census's revision holds no
     `dune-workspace`, so none is read. In the harness's directory only its
     `dune` (above), the barriers `proofs/dune` and `counterexamples/dune`
     (`BARRIER_DIRS`, `tools/oft/layout.py`'s `barrier_dirs`), each exactly
     `(include_subdirs no)` (`barrier_dune`; a `proofs/` or a
     `counterexamples/` with none is refused, since the theory then takes what
     it holds, and what is below either is outside the theory), and
     `images/dune` (below) are read, with its
     `proofs/lib/dune`. Any other leaves every candidate of the unit unread,
     and so does one dune reads as no forms (`units.dune_forms`; one whose
     first line is `(* -*- tuareg -*- *)` dune runs as OCaml, which computes
     its stanzas): an `env` stanza sets the flags (`-l`, `-ri`, `-set`), the
     environment and the binaries of the rocq that compiles each directory
     below it; a `rule` or a `subdir` stanza writes a `.v` file into the proof
     library or the theory, and with `(mode promote)` over a file git holds
     dune 3.23 compiles the rule's text, not git's; `(include F)` reads
     another file's stanzas; a `dune-workspace`'s `context` sets the `PATH`
     dune finds `rocq` by; `(accept_alternative_dune_file_name)` in a
     `dune-project` makes dune read a directory's `dune-file`. A directory of
     its `proofs/` other than `lib/` is outside the theory, below the barrier,
     and its dune files (a proof's own theory) reach nothing the census reads:
     dune 3.23 refuses a `subdir` stanza's path out of the dune file's
     directory (`(subdir ../lib ...)`: `path outside the workspace`), and
     builds a rule's targets and applies an `env` stanza in that directory and
     below it only (`w6-evidence/probes/dune-scope`);
   - an entry in the harness's directory is no file the census reads (a
     symbolic link, which may stand for a directory and the dune files in it;
     a submodule), or is an entry of its `images/` but its dune file: the
     modules there are made by the rules of `images/dune`, which must be the
     ones `oft generate` writes (`images_dune`), one per build module `M` of
     `Plain`, `Ubsan`, `Asan` and `AsanUbsan` (`IMAGE_MODULES`), each at most
     once, as dune reads them, the unit's names in place: `(rule (targets M.v
     M_seg_000.hex ...) (deps (:elf
     %{project_root}/projects/<project>/bin/<harness>/<harness>.<build>))
     (action (run elf-snapshot %{elf} M.v --prefix M --module-name M
     --namespace OSSVerify.<project>.<harness>.images)))`, the ELF of `M`'s own
     build (`IMAGE_BUILDS`: `plain`, `ubsan`, `asan`, `asan-ubsan`), as
     `oft generate` names it and every rule at the census's revision reads it (a `Plain`
     rule from `<harness>.asan` would make `Images.plain` the ASan build's
     image). The census models each module
     so built, `OSSVerify.<project>.<harness>.images.M`, and no other;
   - a dune file stands in the directory of its binaries,
     `projects/<project>/bin/<harness>/`, where a rule may write the ELF file
     its `images/dune` reads: dune 3.23 runs a rule whose target is that file
     when none was fetched there, and refuses the build when one was
     (`w6-evidence/probes/rule-reach`).

   And every unit leaves every candidate `unread` for what dune reads
   anywhere else in the repository that a unit's build may load
   (`repository_refused`, over one `git ls-tree` of the whole revision; the
   reason names the first file in the listing's order, after any cause of the
   unit's own, and each is a cause of every unit). dune 3.23 finds a theory of
   the workspace by its name before an installed one, and refuses two of one
   name: a library that lists `stdpp` is compiled against a `(rocq.theory (name
   stdpp))` in any
   other directory, in a `subdir` stanza, or in a directory a symbolic link
   leads to, outside the repository too (`w6-evidence/probes/theory-shadow`).
   So it is refused:
   - a theory (`rocq.theory`, `coq.theory`) whose name is, begins or extends
     the name of a theory a census unit's build loads (`related_theories`:
     `stdpp`, `stdpp.base`, `OSSVerify`), but that theory in its place: the
     libraries the census models and those the generated dune files list
     (`MODELLED`, `LIB_THEORIES`: `Stdlib`, `Corelib`, `Coq`, `stdpp`, `Ltac2`,
     `Flocq`, `LinuxProcessSemantics`, `ReadFile`), installed, so in no place
     of the repository; the core `OSSVerify.Core`, from `theories/dune`
     (`CORE`); each unit's harness theory, from its harness's `dune`, and its
     proof library, from its `proofs/lib/dune`. A theory whose name the census
     cannot read is refused too. dune takes no prefix or extension for the
     theory (`stdpp.base` leaves `stdpp` the installed one), but Rocq reads a
     logical name by its components, so neither is let stand;
   - a `theories/dune` that is not the core's as at the census's revision (`core_dune`):
     one `rocq.theory` named `OSSVerify.Core`, its fields as a harness's, its
     theories among `HARNESS_THEORIES` but the core. Its flags would compile
     into the core, which the census models;
   - a dune file anywhere that holds a stanza but those `tools/oft/keys.py`
     lets a hand-written one hold (`REPOSITORY_STANZAS`: `rule`, `alias`,
     `rocq.theory`, `coq.theory`, `include_subdirs`, `data_only_dirs`,
     `dirs`), each of which acts in its own directory and below it, or a rule
     that promotes its targets into another directory (`(mode (promote (into
     ../lib)))` writes `lib/X.v` into the source tree:
     `w6-evidence/probes/rule-reach`). Among the others, `include` reads
     another file's stanzas and `subdir` may declare a theory; and `install`,
     or a `library` or an `executable` with a public name, puts what it
     installs first on the `PATH` and the `OCAMLPATH` of every rule's action,
     so that the generated `images/dune`'s `(run elf-snapshot ...)` runs a
     program the workspace installs under that name
     (`w6-evidence/probes/workspace-binaries`), and Rocq may find a plugin a
     modelled library loads (ReadFile's `rocq-read-file.plugin`) there;
   - a dune file anywhere that is no file the census reads (a symbolic link),
     that dune reads as no forms (one in OCaml syntax, which may compute any
     stanza), a `dune-project` but the root's, a `dune-file` and a
     `dune-workspace`; a submodule, whose files dune reads and the census does
     not have; and a symbolic link whose target is no file of the revision,
     which may lead to a directory and its dune files.

   At the census's revision (the census commit of generation 1, which OSSV-573's run
   record names) none of these holds of any of the 94 census units (OSSV-573's
   `w6-evidence/survey`; and, of the 95 units with a `proofs/lib/dune`, its round-2
   survey of the units): each `proofs/lib` holds only files of
   mode 100644, `.v` files and its `dune`, whose `theories` are the generated
   list; the dune files on the paths above are the root's `dune-project` and,
   in each harness's directory, its `dune`, its barrier `proofs/dune` and its
   `images/dune`, each one the rules read, every `images/dune` building the
   four modules, each from its own build's ELF (as each of the 8718 rules of
   the 2183 harnesses' `images/dune` files reads its build's:
   the survey of OSSV-573's round-6 review); no census unit has a
   `counterexamples/` (8 other harnesses do, each behind its barrier); each
   `images/` holds only its dune file; no unit has a dune file in its
   binaries' directory; and the 588 dune files of proof directories below the
   barriers are outside it. The harness dune file of
   each census unit is the one `oft generate` writes, its theory named the
   harness's (OSSV-573's round-3 survey of the harness dune files). The
   repository holds 5165 dune files, each of them a file of mode 100644 that
   dune reads as forms, with only `rule`, `rocq.theory`, `include_subdirs` and
   `data_only_dirs` stanzas and the root's `dune-project`; no submodule; and
   three symbolic links, each to a file beside it. Of its 2868 theories, 189
   are the theories the census units' builds load, each in its place
   (`theories/dune`'s core, the 94 harness theories and the 94 proof
   libraries), and the other 2679 (the other harnesses' theories, the proof
   directories', `OSSVerify.Tests`) may stand for none of them
   (`w6-evidence/theories`). Layer 1 refuses no sentence of any `.v` file of
   their harness theories, 315 files, `Statements.v` and `Images.v` among them
   (`w6-evidence/survey/harness-layer1.tsv`).

   Layer 1 reads every sentence of every file of the closure, in a proof and
   out of one (`library_commands`, over each file's bytes lexed from its start,
   so that a comment or a string holds none; a blob that several files are, of
   a `proofs/lib` or of a harness's theory, is read once). A sentence ends
   where Rocq 9.2 ends one: at a `.` before white space, alone or the last of
   `...` (`split...`, which `Proof with` completes, ends a sentence, and a
   command after it in the proof is read as one: `w6-evidence/probes/sentences`),
   never the second of `..` (`x .. y`). A sentence's command is its first word
   after its lead, a whole word wherever no identifier character stands next to
   it (including a mark or U+00A0). The lead skips space, tab, CR, LF and a
   byte-order mark, never a non-breaking space; a sentence under
   `Fail` or `Succeed` is undone, and admitted. The words a command of Rocq 9.2
   may start with are `COMMAND_WORDS`: the first token of each rule of its
   command grammar with every plugin of `rocq-runtime` loaded, as `Print
   Grammar vernac.` and `Print Grammar query_command.` print them (the entries
   `command`, `gallina`, `gallina_ext`, `syntax_command`, `query_command` and
   the token entries they start with), and the three ReadFile's plugin adds,
   `ReadFileBytes`, `ReadFileInt63` and `ReadFileString`, each of which declares
   a constant (`ReadFileString "x" As lim_source.`): lps's `Bridge/Exit.v` loads
   it (`From ReadFile Require Import ReadFile.`), and after `From ReadFile
   Require ReadFile.` `Print Grammar vernac.` prints no other new first word
   (`w6-evidence/probes/readfile`). The list is complete for a closure: a
   modelled library loads no plugin but these (each of its `Declare ML Module`s
   names one of `rocq-runtime`'s, or ReadFile's `rocq-read-file.plugin`), and a
   closure loads no other, since a `Require` of another library is refused and
   `Declare ML Module` is not admitted. So a sentence whose first word is none
   of them, or is a qualified name (`Z.lt_le_incl.`), is no command: in a proof
   Rocq reads it as a tactic (a capitalized one an `Ltac` defines runs, and one
   nothing defines fails: `The reference Frobnicate was not found`), and out of
   one it is an error. A proof runs, as layer 1 reads it, from a declaration
   that opens one (a theorem's keyword, `Goal`, or a declaration of `DECL_KW`
   with no `:=` that nests in nothing, in no bracket, `match ... end` or `let
   ... in`, as rocqparse's `outer_text` reads nesting, so that `Definition d :
   let x := 0 in nat.` opens one, or with
   `#[refine]`) to the sentence that ends it (`Qed`, `Defined`, `Admitted`,
   `Abort`, `Save`, or `Proof <term>`), and a declaration in a proof opens one
   in it. `parse_file`, which finds where a candidate's proof ends, reads a
   `:=` by brackets only and no `#[refine]`; layer 1 reads a proof by its own
   rule, and uses `parse_file` only for `_misread`'s question about a `Module
   Type` that a head names (below). A tactic
   is admitted in a proof and refused out of one. A command is admitted, in a
   proof and out of one
   (Rocq 9.2 takes a `Notation`, a `Coercion`, a `Definition`, an `Arguments`,
   a `Require` and the others but `Module` and `Section` inside a proof, and
   keeps their effect after its `Qed`), only when it is of a kind the table
   below lists and its rule there does not refuse it. The table is one in the
   code, `COMMAND_RULES`, keyed by a command's leading words, each entry with its
   rule and where its refusal counts (below): a command takes the entry of the
   longest key its words start with (`command_rule`), and the table below names
   the same keys, which a test checks (`Create Rewrite HintDb` is a key of three
   words, `Export Set` one of two, `Export` one of one). Every other sentence, a
   command under `Program` or `#[program]`, and a text after a file's last
   sentence, leaves every candidate whose closure holds it `unread`,
   where it counts (below), its reason naming the command (its text after its
   lead), its file and its line (`its import closure holds a command the census
   does not read, ... (projects/p/h/proofs/lib/Other.v:4)`, the command `Bind
   Scope positive_scope with Z` in its place), and after it each other refusal
   of the closure that counts (`; and ... (<file>:<line>)`), so that a verdict
   on the candidate (`--verdicts`) is given for every one, and for all of each
   sentence. A command under an attribute `bypass_check`
   (`#[bypass_check(guard)]`, `positivity`, `universes`), which turns a check
   of Rocq's off for the declaration it carries, is read as that command: the
   bypasses are layer 2's, wherever they are declared: Print Assumptions lists
   each declaration so checked that the witness relies on (`<name> is assumed
   to be guarded.`, `<name> is assumed to be positive.`, `<name> relies on an
   unsafe hierarchy.`), and layer 2 refuses each line (step 4).
   Among those that are not admitted:
   `Bind Scope`, `Generalizable`, `Function`, `Functional Scheme`, `Derive`,
   `Obligation`, `Next Obligation`, `Load`, `Declare ML Module`, `Declare
   Custom Entry`, `Primitive`, `Register`, `Universe`, `Constraint`,
   `Typeclasses`, `Add` but `Add Zify`, `Cd`, `Extraction` and its kin, `Number
   Notation`, `String Notation` (`Numeral Notation` is no command of Rocq 9.2),
   `Enable Notation`, `Symbol`, `Rewrite Rule`, `ReadFileBytes`,
   `ReadFileInt63`, `ReadFileString` and every flag the table does not list
   (`Set Program Mode`, `Unset Guard Checking`, `Set ReadFile MaxArrayLength`,
   ...).

   **Where a sentence counts.** A sentence of the candidate's own file counts
   when it stands before the candidate (at its line or above), whatever its
   reach; one after it cannot change how Rocq reads the statement, which it has
   read already. A sentence of another file of the closure counts only where
   its effect crosses a `Require`: Rocq 9.2 keeps some commands' effect in
   their file (the locality of a command's entry in `COMMAND_RULES`, `_local`;
   `w1-evidence/probes/scoping`, a file B that
   requires and imports the file A that holds the command). `Implicit Types`
   never crosses (`Implicit Types lim : bool.` in A leaves `fun lim => lim`
   untyped in B, and Rocq refuses `Global`, `#[global]`, `#[export]` and
   `#[local]` on it). `Set`, `Unset` and `Generalizable` cross only under
   `Global`, an attribute list with an item `global` or `export` (`#[global]`,
   `#[export]`, `#[global, warnings="-deprecated"]`: each item is read, its name
   before any `=` or `(`, `rocqparse.Lead`), or as the `Export Set` command
   (`Set Program Mode.` in A leaves `Test Program Mode.` off in B, `#[export]
   Set Program Mode.` and `#[global, warnings="-deprecated"] Set Program Mode.`
   turn it on: `w6-evidence/probes/attributes`; so for `Universe Polymorphism`
   and `Generalizable All Variables`). `Notation`, `Infix`, `Abbreviation`,
   `Reserved Notation`, `Reserved Infix`, `Coercion`, `Identity Coercion`,
   `SubClass`, `Arguments`, `Bind Scope`, `Delimit Scope`, `Undelimit Scope`,
   `Number Notation` and `String Notation` cross, but not under `Local` or an
   item `local` (`#[local]`, `#[local, warnings="-deprecated"]`; `Local Notation
   "'FOO'" := 0.` in A leaves `FOO` unknown in B, and so does `#[local,
   warnings="-deprecated"] Notation "'FOO'" := 0.`, `Local Coercion` leaves `S
   true` ill-typed, `#[local] Arguments k {x}.` leaves `k`'s argument
   explicit). Every other sentence is taken to cross, each by the longest key
   its words start with: `Local Reserved Foo.`, `Local Identity Foo.` and
   `#[local] Bind Foo.` start no key (`Reserved`, `Identity` and `Bind` alone
   are none), so they cross, as `Implicit Arguments f.` does, which is no
   `Implicit Types`. So in another file of the closure `Implicit
   Types`, a flag or `Generalizable` without `Global`, and a local notation,
   coercion, `Arguments` or scope command are read, and in the candidate's own
   file before it each counts as the table says. An `Implicit Types` there
   counts for a statement that holds, as an unqualified identifier, a name it
   gives a type, as Rocq 9.2 reads one: the name, then digits, primes and `_`
   (after `Implicit Types e : bool.` the binders `e`, `e1`, `e'` and `e_1` are
   `bool`, `en` and `e1a` are not; `implicit_holds`); it reaches no other
   (`Implicit Types (s : nat) (P : nat -> Prop) ...` leaves the statements as
   they were, and `Implicit Types inp : nat.` makes them fail to type).

   The census reads only a statement's conjuncts `valid_entry`, the input
   predicate and the negated refusal, and the structure around them (`exists`,
   `forall`, `/\`, `->`, `~`, parentheses and binder types), by their spelled
   tokens and names; a counted existential may hold other conjuncts it does
   not read (`error_free_unkilled (run_scfg ...)`), and dropping a conjunct of a
   proved conjunction is sound whatever that conjunct means. Layer 1 admits the
   kinds below, each for the reason beside it, with the Rocq 9.2 probes under
   OSSV-573's evidence (`w1-evidence/probes/rocq`, which print the statements
   above with `Set Printing All`), and refuses every other. A reason says what
   OSSV-573 found a kind to do to the statements it probed; it is no proof that
   the kind cannot give a statement another meaning, and OSSV-573's review
   6003507003 showed four of them false (an `Import` of a modelled library's
   module, `Disable Notation`, `Arguments` over `ex`, `and` and `or`, and `Open
   Scope`: their rows say how). So layer 1's refusal of every other command is
   one of layer 2's preconditions, except the refusal of `Declare ML Module`,
   which the load path and findlib path of layer 2's verdict job make unneeded
   (precondition 3 of `dev/stream/budgetwit-layer2/LAYER2.md`, in the internal
   repository). For the kinds it admits, layer 1 only filters, failing closed,
   and layer 2 decides each witness layer 1 counts (step 4):

   | Kind | Commands | Rule | Why layer 1 admits it (layer 2 decides) |
   |---|---|---|---|
   | Proof sentences | `Proof` (with `using`, `with`, `Mode`, a term), `Qed`, `Defined`, `Admitted`, `Abort`, `Save`, `Unshelve` | Admitted; they end a proof as above. `Save <name>` and `Defined <name>` declare the proof as `<name>`, which the exact rule reads (`Defined False.` makes a file that requires it prove `1 = 0 -> False` by `exact I`: `save_use.v`). | They open and close the proof of a declaration and run nothing but its tactics; they declare no name but the declaration's own, or `Save`'s and `Defined`'s, which the exact rule reads. |
   | Tactics | a sentence whose first word is no command word | Admitted in a proof, refused out of one. Refused anywhere when its code holds `abstract` or `transparent_abstract` with a later `using`, Ltac2's `Control.abstract` given anything but `None`, or `abstract (Some ...)` (`_ABSTRACT_RE`), in a tactic, an `Ltac`, `Ltac2` or `Tactic Notation` body or a `Hint Extern` alike. | A tactic acts on the goal of the proof it is in. What stays after the proof is that proof's term, and the lemmas `abstract` declares: `abstract ... using <ident>` names one, and the ident may be an Ltac variable, so no name check closes it (`transparent_abstract (exact True) using False.` makes a requiring file prove `1 = 0 -> False` by `exact I`: `abstract_use.v`). |
   | Declarations | `Theorem`, `Lemma`, `Corollary`, `Proposition`, `Fact`, `Remark`, `Property`, `Goal`, `Definition`, `Example`, `Instance`, `Scheme`, `Combined` (`Combined Scheme`), `Existing` (`Existing Instance(s)`, `Existing Class`), `Canonical`, `Parameter`, `Parameters`, `Axiom`, `Axioms`, `Conjecture`, `Conjectures`, `Variable`, `Variables`, `Hypothesis`, `Hypotheses`, `Context` | The exact rule: a name of `DECLARED`, by its full path, wherever the declaration stands, in a proof too; it reads no `Variable(s)`, `Hypothesis`, `Hypotheses` or `Context`, which are admitted for the reason beside. | A declaration adds a constant, which changes a read conjunct, a binder's type or a connective only where the statement spells its name: the exact rule. An instance acts only where elaboration resolves a class argument; no head the census reads takes one (`Arguments run_scfg_budget_refused cfg img lim%_Z_scope en inp`, `Arguments valid_entry img en inp`), and an untyped binder takes its type from `valid_entry`'s arguments (`hint_instance.v`: the same statement). `Canonical`: no read name is a projection (survey probe). `Variable`, `Hypothesis` and `Context` bind a section's names, and a candidate under them is unread already. At the top of a file Rocq 9.2 refuses each by default (the warnings `declaration-outside-section` and `context-outside-section` are errors), and with the warning off it is a `#[local] Parameter` (or `Axiom`): a file that requires the file keeps Rocq's name (`Locate False` there gives `Corelib.Init.Logic.False` first, the local one only as `A.False`), and a candidate after it in its own file is under its binder, so unread already (`context_use.v`; `w6-evidence/probes/variables`). |
   | Implicit Types | `Implicit Type`, `Implicit Types` | Read in another file of the closure; in the candidate's own file before it, refused for a statement that holds, as an unqualified identifier, a name it gives a type (the name, then digits, primes and `_`; `implicit_holds`). | It never crosses a `Require` (`w1-evidence/probes/scoping`), and in its own file it types only the binders its names reach (`implicit_types_names.v`, `implicit_types_other.v`): an untyped binder `exists en inp,` changes only under one over `en` or `inp`. |
   | Types and fixpoints | `Inductive`, `CoInductive`, `Variant`, `Record`, `Structure`, `Class`, `Fixpoint`, `CoFixpoint`, `Let` (`Let Fixpoint` too) | A field whose name is one of `DECLARED`, a field with a `where` notation, a field it cannot read (`record_fields`, `refused_field`); a `where` clause whose string holds a numeral or a name of `DECLARED` (`where_strings`, `notation_refused`); a coercion field (`f :> T`) as a coercion, below; names, constructors and `with` blocks by the exact rule. | A type or a fixpoint adds constants (the exact rule) and its fields (a field is a constant under its short name), and its `where` clause is a notation, read as notations are. |
   | Sections and modules | `Section`, `End`, `Module` (`Module Type`, functors and aliases too), `Declare Module`, `Include` (`Include Type` too), `Import`, `Export` | The path rule below. | A rebinding of a name the census reads through a module path that holds a head (below) is refused. An `Import` of another module of a modelled library may still rebind a bare name (after `From Stdlib Require Import ZmodDef.`, `Import Zmod.` rebinds `not` to `Zmod.not`: review 6003507003); layer 2, whose premise no such `Import` reaches, refuses the witness then. |
   | Require | `Require`, `From` (`From ... Require`) | The closure; a `Require` that loads no file the census reads refused (above and below). | A modelled library, and the modules under the harness's `images/` its generated `images/dune` builds, are what the census reads a name from; what else a `Require` loads is a file of the closure (of the `proofs/lib`, or a module of the harness's theory, its `Statements` and its `Images` too), read here. |
   | Notations | `Notation`, `Abbreviation`, `Infix`, `Reserved Notation`, `Reserved Infix`, `Disable Notation`, `Tactic Notation` (and `Ltac2 Notation`, an `Ltac2` command: below) | A string that holds a numeral or a name of `DECLARED`, an abbreviation named by or over one (below); the exact rule (`SPELLED_TOKENS`, symbols Rocq lexes whole). | A notation of the proof library changes a statement only through a token it holds: the exact rule and the refusal of a numeral. `Disable Notation` takes one away, and another scope's notation of the same symbol may then show through (review 6003507003), which layer 2 refuses. `Tactic Notation` and `Ltac2 Notation` extend a tactic grammar, not the terms': a symbol or a numeral one declares only makes a statement that holds it fail to parse (`Tactic Notation "bar" "0x400000000" := idtac.` makes the statement a syntax error: `tactic_notation.v`). |
   | Arguments | `Arguments` | Refused for a constant whose last component is one of `READ_SHORT_NAMES`, one named by a notation's string or one the census cannot read (below). | It changes how terms that apply that one constant are read. Over the constants behind `/\` and `exists`, `Arguments and {A} B.`, `Arguments ex A P.` and `Arguments and A%_N_scope B%_N_scope.` give the same statement: the limit keeps lps's own scope (`arguments_and.v`, `arguments_ex.v`, `arguments_scopes.v`). A scope given to the body of `ex` or to the arguments of `and` or `or` (`Arguments ex A P%_s`) may let that scope's notations give the statement another meaning (review 6003507003), which layer 2 refuses. |
   | Coercions | `Coercion`, `Identity Coercion`, `SubClass`, a coercion field | Refused when its target class may reach a position the census reads (`COERCION_TARGETS`, closed under the modelled libraries' coercions and the closure's own), or is one the census cannot read (below). | Rocq inserts a coercion only where a term's type is not the type expected; one whose target reaches no read position's type changes no read term. |
   | Scopes | `Open Scope`, `Close Scope`, `Declare Scope`, `Delimit Scope`, `Undelimit Scope` | `Delimit Scope s with K` is refused for a statement that spells the key (`%K`, `% K`, `%_K`); `Undelimit Scope s` for a statement that spells any key. | The limit argument `lim : Z` of each refusal takes `Z_scope`, the scope bound to `Z` (lps's `Run.v:3054` and `:3063`, as review 6003507003 reads them), not one an `Arguments` of lps's gives it, and `Open Scope N_scope.` gives the same statement (survey probe). An opened scope's notation may still give a connective another meaning (after `Notation "'exists' x , p" := (forall x, p) (at level 200, x binder, right associativity) : evil_scope.` and `Open Scope evil_scope.`, `exists n, V n /\ ~ R n` is `forall n, ...`: review 6003507003), which layer 2 refuses (OSSV-573 round 9's `l2-evidence/coqc`: `No matching clauses for match`). A key changes only a statement that spells it: after `Delimit Scope positive_scope with Z.` and coercions `positive >-> N >-> Z`, `0x400000000%Z` is `Z.of_N (bad 17179869184%positive)` while `0x400000000` is unchanged (`delimit_chain.v`). |
   | Flags | `Set`, `Unset`, `Export Set`, `Export Unset` | Admitted when the identifiers after the command name one of these flags (`ADMITTED_FLAGS`): `Warnings`, any `Printing ...`, `Default Proof Using`, `Default Proof Mode`, `Default Goal Selector`, `Generate Goal Names`, `Keyed Unification`, `Implicit Arguments`, `Hyps Limit`, `Suggest Proof Using`, `Elimination Schemes`, `Kernel Term Sharing`, `Primitive Projections`, `Ltac Backtrace`, `Ltac Profiling`, `Lia Cache`, `Nia Cache`, `Nra Cache`; any other flag (`Set Program Mode`, `Unset Guard Checking`, ...) is refused, where its refusal counts (below). | `Warnings` and `Printing` change messages and display; `Default Proof Using`, `Default Proof Mode`, `Default Goal Selector`, `Generate Goal Names`, `Keyed Unification`, `Ltac Backtrace`, `Ltac Profiling` and the caches change how proofs and tactics run; `Implicit Arguments`, `Elimination Schemes` and `Primitive Projections` change the constants declared after them, whose names the exact rule reads; `Hyps Limit`, `Suggest Proof Using` and `Kernel Term Sharing` change no term (`flags.v`: the same statement). These are the flags the census units' proof libraries set at the census's revision. |
   | Tactic language and databases | `Ltac`, `Ltac2` (all its commands), `Hint` (all its forms), `Create HintDb`, `Create Rewrite HintDb`, `Remove Hints`, `Add Zify`, `Opaque`, `Transparent`, `Strategy`, `Collection`, `Optimize Proof`, `Optimize Heap` | Admitted (but `abstract`, above). | They define tactics and fill databases that tactics read (a `Hint` into `typeclass_instances` is an instance, above). `Opaque`, `Transparent` and `Strategy` change which conversions are tried; each read position's term has its expected type by declaration, so elaboration needs none there (`opaque.v`: the same statement). |
   | Queries | `Print`, `Eval`, `Compute`, `Check`, `About`, `Locate`, `Search`, `SearchPattern`, `SearchRewrite`, `Show` | Admitted. | They print. |

   The rules the table points to:
   - a field of a `Record`, `Structure` or `Class` (a definitional `Class C := f
     : T.` too), or of an `Inductive`, `CoInductive` or `Variant` with a record's
     syntax, whose name, read as a whole identifier after any attributes (`{
     #[canonical=no] False : Prop }`) where it nests in nothing in the field
     block, is one of `DECLARED`, the short names the census reads (a Rocq field
     is a constant under its short name, so a field `lim_source` counts although
     the census reads `Budgets.Standard.lim_source`); a field with a `where`
     notation; and a field it cannot read (`record_fields`, `refused_field`);
   - a `Module`, `Declare Module` or `Module` functor named by a head
     (`MODULE_HEADS`), or one whose text holds a path with a head in it (an
     alias's body, a binder, its type), and a `Module Type` whose text holds
     one, or that a head names where the census does not know its scope
     (below); an `Include`, `Include Type`, `Import`
     or `Export` of such a path; a file whose stem is a head (`Run.v`,
     `Logic.v`: a file is a module; but the harness's `Images.v`, whose
     `Images` is the census's, above); and a file under a directory that is a
     head standing before the last component of a qualifier
     (`DIRECTORY_HEADS`: `Budgets`; `Budgets/Asan.v`), the components of the
     library's logical name counting as directories too (each file of a
     library named `OSSVerify.Proofs.p.h.Budgets`). Rocq reads a partly
     qualified `A.B.c` as a name whose full path ends with `A.B.c`, so a
     rebinding of it must pass through a module path that holds every
     component of its qualifier, in order, and refusing a module named by any
     one component of each qualifier the census reads a name under (the keys of
     `LIMITS`, `CONFIGS` and `ALLOC_ONLY`, lps's `Run.`, `Images.`,
     `SHAPE_QUALIFIERS` and `LOGIC_QUALIFIERS`) is enough. The heads are each
     qualifier of one component (`Env`, `Images`, `Logic`, `Run`,
     `SanitizerBudgets`, `Shapes`, `ShippedBudgets`), then the first component
     of each qualifier that holds none of them (`Budgets`, for `Budgets.Asan`
     and `Budgets.Standard`); `Coq.Init.Logic`, `Corelib.Init.Logic`,
     `Init.Logic`, `Equivalence.ShippedBudgets` and `OSSVerify.Core.Shapes`
     hold one already, so a file `Init.v` or an `Import Equivalence.` is read.
     A directory holds only file modules and no constant, so it counts only
     where a component follows it in a qualifier: `Run/X.v` is the module
     `Run.X` and rebinds no `Run.valid_entry`, and a directory `Logic/` no
     `Logic.False`. A full path from the root of the unit's `proofs/lib` names
     a file of it, refused as a file (its logical name's components all
     count), and then the file's modules (`Import
     OSSVerify.Proofs.p.h.lib.Budgets.Asan.` is refused, `Import
     OSSVerify.Proofs.p.h.lib.Run.X.` not where `Run/X.v` is a file of it, and
     `Import OSSVerify.Proofs.p.h.lib.Run.X.Budgets.` is), and a full path from a
     modelled library's root names the module the census reads
     (`path_refused`): `From LinuxProcessSemantics.LinuxProcessSem Require
     Import Run.` and `Import LinuxProcessSemantics.LinuxProcessSem.Run.` are
     not refused, `Import Run.` is. A module type's own name is none of
     these: Rocq gives a name declared in a module type no meaning outside it
     (after `Module Type Logic. Parameter False : Prop. End Logic.`, Rocq 9.2
     reads `Logic.False` as Corelib's `False`), so `Module Type Logic.` and
     `Module Type Logic := T.` are read outside the type (a candidate declared
     inside it is unread, below), while `Module Type Budgets := Run.` is
     refused for its path `Run`, a head, as any module command whose text
     holds one is. This holds only where the census knows the type's scope:
     in a file whose scopes and proof extents the parser reads as Rocq 9.2
     does (`_misread`); in another, the type is read by its name, as any
     module command. The parser may take a command into a proof extent at a
     declaration whose keyword is no theorem's, with no `:=` outside brackets
     (parse_file's `_find_top`), which it reads as one that opens a proof up
     to the next terminator while Rocq 9.2 may open none (`Inductive E :
     Prop.`, a Definition whose `:=` a notation nests), and at a proof extent
     that holds a command other than its `Proof` and its end (Rocq 9.2 takes
     an `Include`, a `Definition` or a `Notation` there, whose effect stays
     after the proof). Of the sentences that start with `Section`, `Module`
     or `End`, it reads only these as Rocq does: with no lead, one that opens
     a scope to it under its whole name, with no `<` but in `<:` (Rocq 9.2
     refuses `Module M <<: U.`), and an `End` whose whole name is the
     name it stored for the scope open innermost, of the same kind; and a
     module alias, with one `:=` that nests in nothing and no `with`. A `:=`
     may be a constraint's, which it reads as an alias's while Rocq 9.2 opens
     a scope (`Module M (X : T with Definition t := nat).`); it opens no scope
     at `Module éM.`; it stores a name's ASCII prefix (`Logic` at `Module
     Logicé.`); and a file may end with a scope open to it. What a module
     type declares is read as
     any declaration is, since an `Include` of it declares it again;
   - a `Notation`, `Infix`, `Reserved Notation` or `Reserved Infix`, or a
     `where` clause of a type or a fixpoint (`Let Fixpoint` and `Let
     CoFixpoint` too), whose string
     holds, as a token (what white space separates, its quotes stripped), a
     numeral or a name of `DECLARED`, quoted or not (`"0x400000000"`, `"x +
     0x80000000"`, `"'valid_input' x"`; `notation_refused`), and an
     abbreviation (`Notation` or `Abbreviation` with no string) whose name or a
     parameter is one of `DECLARED` (`Notation valid_input := ...`). A numeral
     is Rocq's number syntax, the census's `NUMERAL_RE`, by which `lexed` reads
     one too (decimal or hexadecimal, with `_`, a fraction and an exponent),
     after an optional `-`. The census reads a limit by its numeral
     (`LIMIT_VALUES`), and a notation gives a numeral its own value: after
     `Notation "0x400000000" := 2%Z : Z_scope.` Rocq 9.2 proves `(0x400000000 :
     Z) = 2%Z` by reflexivity, and so it does of `17179869184`,
     `0x4_0000_0000` and `(-0x400000000)%Z` after a notation of each. Every
     other notation is left to the exact rule below, since proof libraries
     hold many. An `Enable Notation` is not admitted: it turns on a notation a
     library declared and disabled, where the census does not read it (after
     `Notation "0x400000000" := 2%Z : Z_scope.` and `Disable Notation
     "0x400000000" : Z_scope.` Rocq 9.2 proves `(0x400000000 : Z) =
     17179869184%Z`, and after `Enable Notation "0x400000000" : Z_scope.`
     `(0x400000000 : Z) = 2%Z`), and nor is a `Number Notation` or a `String
     Notation`, which gives the numerals or strings of a type other values;
   - an `Arguments` command whose constant's last component is one of
     `READ_SHORT_NAMES`, the last components of `READ_NAMES` (`valid_entry`, the
     input predicates, the refusals, the configurations, `false`, the limits,
     `False`, `not` and the binder types), bare, qualified or after `@`, or that
     names its constant by a notation's string, which may denote any constant
     (`Arguments "~" _%_fk_scope.` gives Rocq 9.2's `not` the scope), or by what
     the census cannot read (`_ARGUMENTS_RE`); and an abbreviation whose body is
     such a constant's name (`Abbreviation rr :=
     (@Run.run_scfg_budget_refused).`, `_ALIAS_RE`), by which an `Arguments` may
     name the constant too (Rocq 9.2 rejects one of an abbreviation that
     applies it, `rr2 c := (Run.run_scfg_budget_refused c)`). `Arguments` gives
     a constant's arguments scopes and implicit statuses: after `Declare Scope
     fk_scope.`, `Notation "0x400000000" := 2%Z : fk_scope.` and `Arguments
     run_scfg_budget_refused _ _ _%_fk_scope _ _.` Rocq 9.2 proves
     `run_scfg_budget_refused cfg img 0x400000000 en inp <->
     run_scfg_budget_refused cfg img 2%Z en inp` by reflexivity, of lps's own
     refusal, while `(0x400000000 : Z) = 17179869184%Z` still holds, and the
     same after `Arguments rr ...`. An image, a limit and a configuration but
     `alloc_only_cfg` are constants of no argument (`Image`, `Z` and lps's
     `SpuriousCfg` are no product types): Rocq 9.2 takes only flags for one
     (`simpl never`, or `extra scopes`, which scopes arguments the constant
     does not take, so that no statement that types is changed) and rejects an
     implicit argument (`Arguments forced_only_cfg {x}.`), so an `Arguments`
     over one changes no statement. The census refuses one of a limit or a
     configuration all the same, by the one rule over `READ_SHORT_NAMES`, and
     reads one of an image (`Arguments OSSVerify.p.h.Images.plain : simpl
     never.`), whose name is no name the census reads by its spelling: it
     reads an image by `Images.<img>`;
   - a `Require` that loads no file the census reads: one under the unit's
     logical name that names no file of its `proofs/lib`, one under the
     harness's theory that names none of its files and no module the census
     models (`images.M` for a module `M` its `images/dune` builds), one the
     census cannot read, one of another unit's `proofs/lib` (any other
     `OSSVerify.Proofs.*`), and one of a library the census does not model,
     which a name that is no full path and ends no file's logical name is
     taken for (`Require Import Lia.`);
   - a `Coercion` or `Identity Coercion` whose target after `>->`, a
     `SubClass` whose body, or a field coercion (`f :> T`) whose type, is a
     class of `COERCION_TARGETS` by its head's last component (`Z` and
     `BinNums.Z` alike), or one the census cannot read (`Coercion f.`, `@list`;
     `coercion_class`). Rocq inserts a coercion only where a term's type is not
     the type expected, and each position the census reads has a type lps or
     `Shapes.v` fixes: `ExecEntry`, `ProcInput`, `SpuriousCfg`, `Z`, `Image`,
     and `Prop` for a conjunct; so the targets are these, `Sortclass`, and the
     sorts `Set`, `Type`, `SProp`, by which a field's type or a SubClass's body
     names `Sortclass`. They are not `Funclass`, nor a product type (`forall`,
     or `->` outside brackets), whose class `Funclass` is: Rocq inserts a
     coercion to `Funclass` only at an application whose head is not a
     function, and each head the census reads applied (`valid_entry`, the input
     predicates, the refusals, `not`, `Run.alloc_only_cfg`) is a name layer 1
     and the exact rule protect, as they do the names and the numerals at those
     positions. A coercion into another class chains on through the coercions
     already declared, so `COERCION_TARGETS` holds too each class from which a
     coercion of a modelled library reaches one of these: Rocq 9.2's `Print
     Graph.` after `Require Import` of every module of Corelib, Stdlib, stdpp,
     Flocq, Ltac2 and LinuxProcessSemantics gives `N`, `nat`, `mag_prop` and
     `radix` (Flocq's `Z.of_N`, `Z.of_nat`, ... `>-> Z`), `t` (stdpp's
     `fin_to_nat`), `bool` (`is_true`, `Is_true`), `option`, `sum`, `sumbool`
     and `sumor` (ssrbool's `>-> bool`), `predArgType`, `predType`, `tele`,
     `call_of` and `type` (`>-> Sortclass`); `theories/` declares none. A
     coercion of the closure into a class from which another coercion of the
     closure reaches one of them is refused too (`A >-> B` with `B >-> Z`;
     `Library.refusal`). With `Definition to_z (n : N) : Z := 0%Z.`, `Coercion
     to_z : N >-> Z.` after `Arguments run_scfg_budget_refused cfg img
     lim%_N_scope en inp.` (refused too, above) makes the limit `to_z
     2147483648`; `Coercion u_fix : Univ >-> list.` is read.

   After layer 1, a candidate is listed as `unread`,
   its reason naming each file and line (the first in its sentence, every other
   after it, `; and ... (<file>:<line>)`), when a file of its unit's
   `proofs/lib`, or a module of its harness's theory that a file read requires
   (above), may give one of these names, or a token the parser reads
   by its spelling, another meaning (`redefinitions`), and the candidate's statement
   holds that name or token (`redefinition`): a command that declares the name
   (the name after a declaration keyword, `Let` or `Let Fixpoint`, an abbreviation
   `Notation False := ...` or `Abbreviation`, `Parameter`, `Axiom` or `Conjecture`
   and their lists, `Canonical Structure`, `Coercion`, `Scheme` or `Primitive`, and
   after the `Save` or `Defined` that ends a proof, which declares the proof under
   that name; a
   constructor or a field of a type; a `with` block of a mutual type, fixpoint,
   theorem or `Let Fixpoint`, each where it nests in nothing, not inside brackets,
   a `match ... end` or a `let ... in`; a field as the refusal of a field reads it,
   by the one reader of a type's fields, `rocqparse.py`'s `record_fields`, which
   parse_file reads a record by too: after any attributes, a definitional class's
   one field, a field of an `Inductive` with a record's syntax, and not a field's
   body), a module named by a head (`MODULE_HEADS`;
   `Module`, a functor, an alias, `Declare Module`; a `Module Type` is none where
   the census knows its scope, above), which a
   rebinding of a name the census reads must pass through (above), and the only
   module the byte prefilter parses a file for, or a notation (`Notation`, `Infix`,
   `Reserved Notation` or `Reserved Infix`; a `where` clause of a type, a fixpoint,
   a `Let Fixpoint` or a `Let CoFixpoint`), wherever it stands, inside the proof
   of a declaration too (at any depth of nested proofs, as one of that
   declaration's modules: Rocq 9.2 takes a `Definition False := True.` or a
   notation there, and keeps it after the proof), but no command under
   `Fail` or `Succeed`, whose string starts with one
   of the names, quotes one (`"x -> 'False'"`), holds anywhere, quoted or not, a
   token of `SPELLED_TOKENS`: the connectives `/\`, `\/`, `->`, `<->` and `~`, the
   quantifiers `forall`, `exists` and `exists2`, and `:`, `@` and `%` (`"x /\ y"`,
   `Infix "/\"`, `"x ~ y"`, `"'exists' x , p"`, `"x : y"`, `"@ x"`, `"x % 'type'"`),
   or declares a symbol Rocq then lexes whole (`lexed`). Rocq 9.2.0 lets a notation
   give each token of `SPELLED_TOKENS` another meaning: after `Notation "x : y" :=
   True (at level 100)` it proves `1 = 0 -> (False : Prop)` by `intros _; exact I`.
   A token is what white space separates, as Rocq splits the string, its quotes
   stripped. One that is a symbol and none of the tokenizer's own
   (`TOKENIZER_TOKENS`: `OPS` and the brackets), such as `/\~`, `%type`, `-->`,
   `~~>`, `/\/` or `~x`, Rocq lexes whole, longest match first, in any text, where
   the tokenizer splits it: after `Notation "x /\~ y" := (x \/ y) (at level 80)`
   Rocq reads `True /\~ False` as `True \/ False`, and after `Notation "x %type"
   := (x /\ True) (at level 1)` `False%type` as `False /\ True`, where the census
   reads `/\ ~` and `% type`. A numeral (the `2` of `"x ^ 2"`, which the refusal
   of a notation over a numeral refuses in the import closure) and an identifier
   (`'φ'`) are no symbol: a declared identifier is a keyword only where a whole
   identifier is it, which matters only for the names above. A declared token of
   the tokenizer's own changes no
   split: after `Notation "x <- y"` Rocq still lexes `<->` whole. The parser reads
   `,`, `(` and `)` by their spelling too, but after `Notation ","`, `Notation "x ,
   y"` or `Notation "( x )"` Rocq still reads `exists n, n = 0`, `forall (n : nat),
   n = 0` and `(False)` as before. The string is the one after `Notation` or
   `Infix`, past the command's lead, which may hold a string of its own (`Redirect
   "file"`), or each of a `where` clause's, after each `where` and each `and` of the
   command's code, so that one in a string is none (`String.eqb s "where" where "~ x"
   := (f x)`, `(g "and" x) and "~ x" := ...`; `where_strings`). Rocq 9.2 takes a
   `where` clause after a `Let Fixpoint` or a `Let CoFixpoint` as after a `Fixpoint`:
   after `Let Fixpoint f (n : nat) : Prop := True where "~ x" := (f x) : type_scope.`
   it proves `~ 0` by `exact I`. A
   section's `Variable`, `Context` or `Hypothesis` is
   none: a candidate under them is unread already. A redefinition changes only a
   statement that holds its name or token, so a statement that holds none of its
   unit's is read as before. A statement holds what `tokenize` reads in it after
   the declaration's name (`Header.tokens`; `read_header` reads a header once). A
   declaration matters only when its
   name is one of `DECLARED` (the last component of each name the census reads:
   `forced_only_cfg`, `may_fail`, `lim_source`, ...), and it is compared by its
   full path (`Declared`): the library's logical name, its file's directories and
   stem under `proofs/lib`, its modules, its name. It rebinds a name the statement
   spells (one of `SPELLED`, or an image `<qualifier>.Images.<img>`) whose
   components end that path, and a module rebinds one a prefix of whose components
   ends its path: `Budgets.Asan.lim_source` after a `Module Budgets` anywhere,
   `Images.plain` after a `Module Images`; a `Module Coq` that holds no `Init.Logic`
   is no `Coq.Init.Logic.False`, and a module `Logic` in it is one of the heads.
   `Definition lim_source` at the top of `Other.v` is `Other.lim_source`, which
   `Budgets.Standard.lim_source` does not name, and a `lim_source` of a file
   `Budgets/Standard.v` is; `Definition False` is no `Logic.False`, since Rocq
   names a declaration by its full path, and `Logic.False` only one whose path
   ends with `Logic.False` (Rocq 9.2.0 proves no `1 = 0 -> Logic.False` by `exact
   I` after `Definition False := True.`). A notation's name or token is held by
   its last component (`Logic.False` holds the `False` of `Notation "'False'"`),
   so its header's `:` too, and a symbol Rocq lexes
   whole wherever its text there holds it, as it is written up to its body,
   comments removed (what Rocq lexes: `0x400000000 % Z` holds no `%Z`); a
   statement it cannot read into tokens holds them all. The tool reads every file
   of the proof library so, with a byte prefilter (`may_redefine`) before it parses
   one. A file whose notations declare no name or token but symbols Rocq lexes
   whole (`;;`, `.+`, `let?`, common in proof libraries) is parsed only when that
   text of a candidate statement of its unit holds one of them. It reads so,
   too, each module of the harness's theory a file read requires, `Statements.v`
   and `Images.v` among them, and not the libraries the census models (lps,
   `theories/`, the modules under the harness's `images/`). A
   `Definition P : Prop := ...` defines a predicate, and a Definition with no type
   states none, so neither is a candidate. Only a proof that `CLOSED` lists counts:
   one closed by `Qed`, `Defined` or `Proof <term>.`, or a body. A theorem closed by
   `Abort` declares nothing, and one closed by `Admitted` declares an axiom, so
   neither is a candidate. `Save` is left out of `CLOSED` on purpose: `Save
   <name>.` declares the proof under that other name, not the theorem's, so the
   theorem is listed as `unread`. So is a `Program` declaration (`Program` or
   `#[program]`), whose obligations `Admit Obligations` can close where the census
   does not read; a candidate whose proof extent holds a sentence that starts a
   declaration, a `Section`, a `Module` or an `End` (a nested proof, or an end the
   rule does not read), or whose proof no sentence ends ("proof extent
   unreadable"); a candidate statement inside another declaration's proof
   extent, at its own line; and a candidate declared inside a `Module Type`
   named by a head, at any depth, in a file whose scopes and proof extents
   the parser reads as Rocq 9.2 does (above): inside it Rocq reads a name
   through the type's own name, one an `Include` gives it too (in `Module
   Type Logic. Include T.`, `Logic.False` is `T`'s `False`). A candidate
   covers a statement when it is `exists E I
   ..., valid_entry IMG E I /\ PRED I /\ ~ REFUSAL [CFG] IMG LIM E I /\ ...` over
   the entry and input it binds, or `forall E I, valid_entry IMG E I -> PRED I ->
   forall cfg lim, ~ REFUSAL ...` with no other hypothesis, at the statement's
   image, predicate, relation, configuration and limit (a quantified
   configuration or limit matches any). A candidate the rule cannot read (another
   hypothesis, a side condition on the limit, a concrete input, section binders, a
   bare image name, `let`/`match`, ...) is listed as `unread` with its reason.
   Every candidate of a file that holds a hidden binder is unread too
   (`hidden_binder`): a sentence of the file, a proof's too, whose first word
   after its lead is `Variable`, `Variables`, `Hypothesis`, `Hypotheses` or
   `Context`, under no `Fail` or `Succeed`, that `parse_file` reads as no
   `Variable`, `Context` or `Hypothesis` item: a sentence in a proof extent (it
   reads it as the proof's), or a binder that it reads as another command
   (`Context(H : False).`). Rocq 9.2 binds its name in both. A file whose
   declaration extent holds a `Section`, `Module` or `End` sentence under no
   `Fail` or `Succeed` is unread too: `parse_file` reads no scope there (a
   declaration with no `:=`, as `Inductive E : Prop.`, opens a proof extent),
   and the `End` of a hidden `Section` pops the frame of a visible binder. The
   reason names the line of the binder or of the scope sentence; it follows the
   reason the candidate's own sentence gives (a proof extent, `Save`,
   `Program`), if any, and comes before layer 1's reason and a redefinition's.
   The candidate is then not read, so in such a file a binder `parse_file`
   reads gives it no reason of its own.
4. **Layer 2.** A statement layer 1 counts covered (a candidate covers it, or a
   verdict says one does) is covered only when layer 2, Rocq on the build cluster,
   passes one of its pairs; layer 2 runs only in the internal repository
   (`dev/stream/budgetwit-layer2/LAYER2.md` there). Without it each statement layer
   1 counts is unread (`layer 2 has no result for <theorem>: no --layer2-jobs were
   given`), and its group's notes say so (`layer 2: <statement> (<reason> | <reason
   of its next pair> ...)`).
5. **Status.** A group is `witnessed` when every statement is covered, `partial`
   when some are, `none` when none are, and `unread` when a statement is unread:
   one layer 1 counts that layer 2 does not cover (step 4), or an uncovered one that
   an unread candidate without a verdict may cover, one with a refusal over the
   statement's image, or over an image the tool cannot read.

`--verdicts` (TSV `file line theorem unread_sha256 covers reason reviewer`)
settles unread candidates by hand. A verdict names one theorem by its file, the
line its declaration starts on and its name, and settles only the unread
candidate with all three; `covers` is the comma-separated statement ids the
theorem covers, or `-` (an empty cell, or an empty id in the list, stops the
census). A verdict that matches no unread candidate stops the census, so a stale
file is seen; so does one whose file and name match an unread candidate at
another line, and the message names both lines.

A verdict is given for one statement and one reason, and for what the reason is
read from. A reason stays short so that its `# unread` row can be read: it
shows the first 100 characters of each command it names, comments included
(`_shown`), and, for a unit the census reads none of, the first cause only. So
the candidate also has a basis (`Candidate.basis`), what the reason is read
from, which no row prints: all of each sentence a refusal of layer 1 names, its
lead too, with its comments blanked, its strings kept and its white space joined
as `bytes.split` splits the file's bytes (`_sentence`); all of each declaration
the exact rule names (a declaration's proof too), as `normalize` joins a
statement (comments removed, strings kept, white space joined as `str.split`
splits it), in UTF-8, from the file's text read with each byte that is no UTF-8
as U+FFFD (`redefinitions`), so that a change there between a space and other
white space `str.split` splits on (a non-breaking space, U+001C to U+001F,
U+0085, U+2028), or from one byte that is no UTF-8 to another, leaves its digest
as it was; and for a unit the census reads none of, every cause
of it, in a fixed order (`read_units`: its proofs/lib's entries, its
proofs/lib/dune, the dune files above its harness's directory and in that of its
binaries, its harness's directory's, the repository's), each with the git object
it is about (a symbolic link's target, another entry's object id). Its
`unread_sha256` is the SHA-256, in lowercase hex, of the candidate's statement,
the reason it is unread for (each in UTF-8, as its `# unread` row prints them,
below) and each item of its basis, in that order, each of them as the decimal
number of its bytes, a newline (`\n`) and its bytes, so that no two lists of
items hash the same bytes. The statement is the declaration's sentence after its
lead, from its keyword to its final `.`, or, for one with a body (`:= ...`) the
census finds, to the body and then a `.`; comments removed and each run of white
space made one space. The reason's white space is joined once, where the census
sets it (`candidate`): each run of white space but spaces is made one space, so
that no reason holds a tab or a newline (a raw path, a link's target), and its
spaces stay as its parts give them. A verdict whose `unread_sha256` is not the
candidate's now stops the census (exit 2); the message names the verdict's line,
the theorem and the
reason it is unread for now. The reason names every refusal and every
declaration that leaves the candidate unread, not the first only, and the basis
holds all of each and every cause of the unit, so a new or a changed reason
(another refusal in its import closure, or one in place of another), a change
to a sentence the reason names past what it shows or behind a comment, a link
retargeted, another cause of the unit, or another statement at the same line,
voids the verdict until a reviewer gives it again: judges the theorem for the
reason its row gives now and copies the row's digest. A verdicts file without
the column stops the census too.

A verdict that covers a statement (`covers` is not `-`) makes its theorem a
candidate that covers the statement, which layer 2 then decides as it decides any
other (step 4): the statement is covered only where a bound verdict job passes
the pair. This is the rule of OSSV-573's architect (comment d34975fa, and the
ruling of comment 6ff9c09d that layer 2 decides every counted witness). A verdict
`-` counts no witness.
`reason` and `reviewer` are required columns, the record for people; the tool
does not read their values, and the output records the file's path and SHA-256.
`--routes` (TSV `project harness image route`, one row per group) gives the
route of a group that is not witnessed; otherwise the cost table's `route` is
used. Each row must name a group of the census that is not witnessed, since the
route of any other row would never be used, and its route must not be empty.

The output starts with `#` lines naming the revision, the tool commit, the kinds
grouped (`--kinds`, in `KINDS` order), the input files' SHA-256 (`--verdicts`,
`--layer2-jobs`, `--routes`, the cost table) and the counts, then one row per
group, then layer 2's jobs (`# layer2 jobs`, none without layer 2: step 4), the
left-out statements, the groups missing from the cost table and
vice versa, and the unread candidates. An unread candidate's row is
`file:line theorem verdict reason unread_sha256 statement`: `verdict` is its
verdict's `covers`, or `no verdict`, and `unread_sha256` is the digest a verdict
on it is given for, beside the reason and the statement it is over, so a
verdicts file is written by copying it. Exit status: 0 when every group is
decided; 1 when a file named on the command line cannot be read, the output
cannot be written, or the census breaks an invariant of its own (a candidate
with points paired with a statement none of them covers: `groups.layer2_pair`'s
`ValueError`); 2 when the census cannot be taken, among other
cases: an unknown shape, an unreadable definition, a declaration of
`theories/Shapes.v` that a
table rests on and that is missing, declared twice or not the text the table is
written for, a `bound` or `decidability` statement whose shape is not one
`NO_PREMISE` lists, a `proved` statement of a kind the census does not know,
a `--kinds` value it does not read, a route for a group the census does not list
or for a witnessed group, an empty route, a verdict whose line is not a number,
that matches no unread theorem or more than one, whose `unread_sha256` is not its
theorem's, or whose `covers` names a statement of another harness or is not
statement ids or `-`, an input table's header that lacks a column the tool
requires or names one more than once, a row of
`index/statements.tsv` or of an input table with the wrong number of fields, a
second row for one group or theorem, and a layer-2 option (`--layer2-jobs`,
`--layer2-probes`) where this tree has no layer 2 (step 4); 3 when a group is
`unread` (the output is still written).

## Known limits

All the scratch tool's limitations still apply; parameterising paths does not
make this a Rocq parser or an elaborator.

### rocqparse.py

1. Text, not Rocq: the build cluster is the judge.
2. Resolution uses module/import/export order and the require graph, but local
   binders are not tracked by the index. A shadowing identifier can add a
   spurious reference or make a Definition R-typed through a let in its body;
   it cannot make a theorem R-typed through its proof alone.
3. Local notation/tactics, and section-local ones, are not exported. A Global
   Ltac inside a section is retained.
4. A sentence ends where Rocq 9.2's lexer ends one: at a dot followed by
   whitespace, alone or the last of `...` (`split...`, which `Proof with`
   completes); `..`, qualified names and `.(` do not end it. Module Type,
   functors and Include are treated as plain modules; mutual/with blocks are one
   declaration.
5. Declaration extents are textual: from the start of the declaration's
   sentence, its lead (`COMMAND_LEAD_RE`) included (the keyword is found after
   it), through the first sentence that is, after its lead,
   Qed/Defined/Admitted/Abort/Save or `Proof <term>.`, or the end of a `:=`
   sentence; a sentence under `Fail` or `Succeed` ends nothing and declares
   nothing. A command's first word is a whole Rocq identifier (Unicode letters
   and marks, as in `Qed\u0323`, U+00A0 and `'` too), so `Lemmaα` or `Qed'` is
   no keyword. Superscript digits are symbols: `(3)%nat²` spells the scope key
   `nat`, then `²`. A preceding doc comment is not part
   of a declaration.
6. parse_file and the index read an identifier with a non-ASCII letter by its
   ASCII prefix (`Lemma wα` is named `w`, `Variable Σ` binds no name), names and
   references alike, so they agree; the group census reads the names it reports
   whole (`groups.py`'s `declared_name`, `_NAME_RE`).

### census.py

1. Line counts describe released source, not generated twins.
2. R-typedness is a least fixed point. A seedless mutual cycle can be missed;
   the scratch documentation knew no such case in its source tree.
3. Section hypotheses contribute when Proof using or the statement names them.
   Without Proof using, every name in the proof script is conservatively counted,
   because discharge depends on a proof term text cannot predict. This may twin
   more than necessary (the scratch YL0q/YN1* examples).
4. Reachability is only as good as the roots. Re-run with --roots when the route
   changes, rather than editing a generated table by hand. Discovery cannot
   elaborate opaque Ltac2-compressed statements or prove semantic reachability;
   ambiguous/unsupported patterns need explicit evidence-backed overrides.

### gen_v.py

1. Only code is rewritten; comments and strings retain released names.
2. Bound-name inference is conservative: an over-approximated binder is not
   renamed. That normally produces a loud build error, not a corrected proof.
   Statement inference handles binder groups/forall/fun; proof inference also
   includes intros, as, set, eqn and related patterns.
3. Proof text is copied. HAND grant markers do not supply arguments; extra grant
   hypotheses in a twin statement also require handwritten work. Generated
   twins are not expected to compile before that work.
4. Definition discharge is only as good as the text parser. Variables reached
   through unexpanded notation can be missed; transitively reached section
   constants may or may not discharge in the elaborated term. An `@name` is
   left with a HAND diagnostic because implicit arguments must also be supplied.
   Destructed section variables are replaced by unification holes in proofs.
5. A discharged Definition inlines section Lets while a copied proof names the
   replayed Lets. `lia` can then see different atoms; unfolding those Lets in
   the proof fixes that mismatch (scratch YN0i WDm over nx/sp).
6. Copying section lemmas/tactics can create cross-twin import cycles. Split
   them by hand if this occurs.
7. One released file / one twin module at a time. No automatic semantic file
   splitting or allocation among several twin modules; use overrides.
8. Output goes only to paths the caller supplies. A caller can explicitly point
   it at a worktree; the tool does not choose an integration path by itself.
9. A copied non-R section lemma can discharge extra variables because its
   renamed proof uses them. About then reports DIFF (scratch YN1e rsvT/YN1s
   rsv2 had three extra binders). This is not a weakened R-typed theorem, but
   it must be reported rather than hidden.

### about_check.py

1. It compares printed terms. Different terms that print identically, for example
   through a notation hiding an argument, can compare SAME.
2. A probe build must reach About. An earlier error gives NOREAD, not DIFF.
3. Renamed constants lose their qualifiers on both sides: the wrong module's
   strengthened carrier can still compare SAME. Unrenamed qualifiers stay.
4. Renames are per file, not per declaration. Restating a name in one statement
   but reusing it in another can hide a difference. Split the file or check
   with a manual --rename mapping.
5. About prints only a Definition/Inductive's **type**, not its body. SAME does
   not validate bodies; inspect them or use Print on the build cluster. The scratch
   census had 76 such twins among 410 at its recorded revision.
6. ALLOWED examines only the **first** difference. A later difference can be
   hidden. Manually diff the complete types of every ALLOWED row.
