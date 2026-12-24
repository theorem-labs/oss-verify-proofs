# The facts files

`oft generate` renders the README, the index, every project and harness page,
and every `Statements.v`, `Images.v` and `Characterise.v`, from YAML facts:
`release.yaml`, each `project.yaml` and `harness.yaml`, and the `proof.yaml`
and `expect.yaml` files in the `proofs/` and `counterexamples/` folders of each
harness (plus `notes/<project>.md` where one exists). It renders only the
header of `Distribution.v`. It renders a harness's `Symbols.v`, the address and
size of each function, data object and allocated section of each build, from
the symbol facts `symbols/<build>.tsv` that `oft symbols` writes beside
`harness.yaml`. The pages under `docs/` are written by hand. The exact schemas
of the facts are in [tools/oft/schemas/](../tools/oft/schemas/).
This page says what the fields that a reader needs mean; the schemas list every
key.

## `projects/<project>/project.yaml`

| field | meaning |
|---|---|
| `status`, `reason`, `reason_args` | the project status ([status.md](status.md)) and the typed values its sentence is filled from |
| `description`, `homepage` | the public project summary and its homepage |
| `language` | the language OSS-Fuzz's own `project.yaml` records for the project, or the language this repository records when OSS-Fuzz has no project for it |
| `budgets` | the project's own memory budgets for its agreement statements, in the shape of the public `project.yaml`: `agrees.undefined` (against the UBSan build) or `agrees.address` (against the ASan and ASan+UBSan builds), each `[plain, sanitizer]` with sizes such as `2GiB`. The plain budget is at least 4096 bytes and the sanitizer budget at least the plain one. An agreement statement of that sanitizer then names no `budgets`, its term carries the two sizes as literals (so they are in its fingerprint), and its text names both budgets; the project's notes say why. A pair equal to the default (`[16GiB, 512GiB]` for `undefined`, `[2GiB, 512GiB]` for `address`) changes nothing. Absent for most projects |
| `oss_fuzz` | OSS-Fuzz's project directory at release.yaml's pinned commit; absent when OSS-Fuzz has no such project |
| `library` | the library the fuzz targets are built against: repository, commit (or release archive), version and licence; `patch_count` is how many patches were applied to it, where that is published |
| `patches` | public build patches: each entry gives its text's `file`, a file name in the project's patches folder (`projects/<project>/patches/`, or `patches/<project>/` in the old layout), its summary and upstream state. What the entries must agree with is under "Public patches" below |
| `withheld` | what the project holds back, by reason only: `source_bundle` (GPL or LGPL builds waiting for their source bundle), `unpublished` (builds or statements not in this release yet) |
| `release` | `private` when no public release carries the project: `oft release-tree` writes the held form of a project OSS-Fuzz has (status `held`) and removes a project OSS-Fuzz does not have whole, with the statements, proofs and binaries of either. Absent for every project a release publishes |
| `semantics` | in any project, public or `release: private`, with `images`: the model that its units are checked at, in place of release.yaml's, but for a fuzz target whose `harness.yaml` names its own; in the form of release.yaml's `semantics` (`name`, which is release.yaml's, `version`, `repository`, `commit`, and `published` when the model is public). Its `version` is the one that the fingerprints of those units' statements hash. Its `commit` has a line in [tools/oft/model.yaml](../tools/oft/model.yaml), a code-owned file ([checking.md](checking.md#a-project-or-a-harness-at-its-own-model)). The lint rule `model-field` refuses one block without the other. A release keeps the two blocks of each `project.yaml` that it publishes, while their model commit is public ([checking.md](checking.md#a-release-with-units-at-several-models)). Absent for most projects |
| `images` | with `semantics`: `checker`, the checker image of that model by digest (`ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>`), in place of release.yaml's `images.checker`. It holds no other image: the runner image stays release.yaml's |
| `enrolled` | `true` when the project's maintainers take part. An `open` finding of an enrolled project holds back only the statements it breaks, with each held agreement's bound, decidability and classifier statements and each twin of a held statement. A held counting twin also holds its first statement and that statement's other twins. Any other unpublished finding, and an `open` one of a project that is not enrolled, holds the whole project (`facts.hold`). So does an `open` one whose hold would leave a harness with no statement, or a harness that publishes a build with only withheld statements, or of a project with a proof library (`projects/<p>/<h>/proofs/lib/`, which ships unchecked), or of a project that publishes a binary `projects/<p>/unpatched.yaml` does not pin as the one its findings run on, since that build may carry the fix. A private project is held whole either way. Absent for a seeded project, and `false` is never written: absence is the negative. The enrollment writes the field, from one file: the maintainers' own `project.yaml` in each build record's copy of the port (`projects/<p>/<h>/proofs/provenance/port/<path>/projects/<p>/project.yaml`), where a `primary_contact` that is a person, and not `n/a`, makes the project enrolled. `oft lint` reads that copy again on every run and refuses a field that disagrees with it. This field is not the enrollment list: the list is `projects/` in theorem-labs/oss-verify, and a project of it is here only once its facts are written |
| `harnesses` | every fuzz target OSS-Fuzz runs and every one OSS Verify builds (the API drivers among them: every DSL fuzz target, whatever its name), included or not, with the reason for each one that is not, and the held `api-driver` placeholder where the project has one. For a project OSS-Fuzz does not have, the project's own fuzz targets are `upstream` entries. An `oss-verify` entry is a fuzz target the port built, so it takes no reason that says it was not built (`not-attempted`, `build-system`, `harness-framework`, `dependency`) |
| `private_harnesses` | the fuzz targets of the project, by harness name, that no public repository may hold while the rest of the project publishes. A name may come before the fuzz target's files exist. `oft generate` writes each name as `<project>/<harness>` to `tools/publish/private-harnesses.txt`, in a tree that has `tools/publish/`. `oft release-tree` removes each named fuzz target from a release: its folders in both layouts, its `harnesses` entry, its proofs, and its files and lines in each build record's copy of the port. It also removes this field. Where the project builds from the internal copy of the OSS Verify port, it writes `none` as the port repository in `build.oss_verify` and in each build record that the release keeps. `oft lint` refuses a name that is not of the form `[a-z0-9][a-z0-9_-]*`, has fewer than 8 characters, is listed more than one time, or is a harness of another project. It also refuses a name that is in the name of another harness or of a project, of any project and the project's own included, where no letter, digit or `_` is next to it: the scanners would find the held name there too. More widely, it refuses every held name that the release's search or the scanners of the publication find in the name, the path or the Rocq module of a fuzz target that any project keeps (a Rocq module is read with case ignored and `-`, `.` and `+` read as `_`), or in a project's name, in any case: zlib may not hold `url_fuzzer` while json keeps `url-fuzzer`, or `parse_cbor_x` while json keeps `PARSE_CBOR_X`. A person holds such a fuzz target with its whole project instead (`release: private`). `oft lint` also refuses a field that holds every fuzz target of the project that has a published build, when the project has one and is not `release: private`: the release would then keep no binary of the project. To hold all of them, a person holds the whole project (`release: private`); a `release: private` project may hold all of them, because the release holds the whole project back. Absent for a project that holds no fuzz target, and in every release |
| `assets` | the release archive of the published binaries (`bin`), which names the build recipe its binaries were built with (`bin.recipe`, one of release.yaml's `recipes`, or, for a `release: private` project, a recipe of its own that no public release carries, pinned by its release, bytes and sha256 under a file name that no listed recipe has, and that another private project's own recipe has only if it is the same recipe) unless the project is port-built; the upstream source trees they were built from (`src`, required when any build is GPL or LGPL); `src_manifest`, which says where the build lays each tree down; and, for a port-built project that attaches its source trees, its port archive (`port`) |
| `build` | the library's build system, the clang version, and the builder image; `oss_verify`, when present, names the `theorem-labs/oss-verify` port, commit and path (`projects/<project>`, this project's directory there) that built every binary of the project in place of a build recipe. Its port archive contains the source of the linked `infra/base-builder/driver/` and the other port files. |

When an enrollment repacks the same build into different archives, the new
`assets` release names include a digest of the repack. The suffix is the first
12 hex digits of the SHA-256 of the project name, built port commit and four
archive pins in the format defined by `tools/enroll/drafts.py --repack`. Two
repacks of the same build with different archive bytes get distinct names.

### Public patches

A finding *holds its project back* while it is `open`, `patched` or `reported`.
A `pruned` or `not-a-defect` finding holds nothing back, so the build its
project ships may still carry its patch.

- A `public` finding has the `patches` entry named by its slug, with its
  summary, its report URL as `url` and its patch bytes. No other finding has
  an entry named by its slug.
- The entries of a fuzz target's public findings come in the order of its
  findings `series` (`projects/<project>/<harness>/findings/series`, or
  `findings/<project>/<harness>/series` in the old layout).
- For a port-built project that can ship, the build record of each fuzz
  target, `projects/<project>/<harness>/proofs/provenance/` (old layout:
  `proofs/<project>/<harness>/provenance/`), ships whole with its proofs.
  Its copy of the port's project directory:
  - has a `series` only when the project has build patches, as in the port; a
    missing `series`, or a missing copy, lists nothing;
  - lists in that `series` each patch it carries, and each public finding's
    patch, so the record of a fuzz target with a public finding copies that
    directory. Each patch it lists has an entry of identical text, or the
    record's own `port.patches` names it: an item with the patch's `file`,
    its `sha256` and, when the patch is of one fuzz target, that `harness`.
    So the record names every patch that reaches a build, also a build-only
    patch that no finding discloses. The enrolment writes `port.patches` from
    the port's `series`, and `upstream.patch_count` is how many items it has;
  - has no `*.patch` that its `series` does not list beside it, and no
    symbolic link on the way to it.

  Each port patch names its source. Each item of the record's `port.patches`
  has the bytes of a `patches` entry of the project's `project.yaml`: the
  SHA-256 of that entry's file in the project's patches folder is the item's
  `sha256`, whatever file the entry names. That entry is a fix disclosed
  upstream (`upstream` `reported` or `fixed-upstream`, with a `url`), or
  build glue (`upstream: not-a-defect`). So a build-only patch has an entry of
  its own with `upstream: not-a-defect`, and a public finding's patch passes
  through the entry named by its slug. The rule reads no finding, so a
  release, which holds none, gets the same answer. The record's
  `port.patches` lists, in order, the patches that its copy's `series` lists,
  and a record that lists a patch has that `series`. Every `oft lint` checks
  these two rules (rule `records`), with or without `--release`.

A project ships when the hold (`facts.hold`) does not hold it whole: it is not
`release: private`, and no finding holds it back whole. A project that does not
ship has none of the port-record requirements until it can ship. A project that
holds back only some statements or some fuzz targets (`private_harnesses`)
ships, and has them all.

The patch text and the build records are files the release keeps, so
`oft release-tree` reads them in its search for what the release holds back,
as it reads every other file it keeps. It refuses a copy of the evidence of a
finding that holds its project back in the forms of the closed list in
[`tools/oft/README.md`](../tools/oft/README.md) (`./oft release-tree`), and
looks for no other form.

## `release.yaml`

| field | meaning |
|---|---|
| `counts` | what the tree this file is in holds: its projects, those that are available, their fuzz targets and their published binaries. `binaries` counts each harness's published builds (`builds`) and no classifier or original, though `harness.yaml` pins those too. The rendered pages and the index say the same numbers. `oft release-tree` writes the release's own counts into the cut, where a private project is held or absent |
| `oss_fuzz.projects` | the number of project.yaml files that have `oss_fuzz`: projects OSS-Fuzz has at the pinned commit. The cut carries the number the release tree has |
| `namespace` | the Rocq namespace of this release's theories: each harness's theory is the namespace followed by the project's and the harness's Rocq identifiers (each character that is not a letter, a digit or `_` written as `_`), and the core is `<namespace>.Core`. A capital letter, then letters and digits. Absent: the namespace of every release before the field (`NAMESPACE_DEFAULT` in [`tools/oft/names.py`](../tools/oft/names.py)). A fingerprint reads it as one fixed name, so a release that changes it moves no fingerprint ([versioning.md](versioning.md)) |
| `opam_stem` | the stem of the package names in `dune-project`: `rocq-<opam_stem>-core`, `rocq-<opam_stem>-<project>` and `rocq-<opam_stem>-<project>-proofs`, and the dune project's name. Lower-case words of letters and digits joined by single dashes. Absent: `oss-fuzz-theorems` (`OPAM_STEM_DEFAULT`) |

## `projects/<project>/<harness>/harness.yaml`

| field | meaning |
|---|---|
| `rocq` | the harness's theory: release.yaml's `namespace` followed by the project's and the harness's Rocq identifiers; derived, and the rules hold it to that name |
| `origin` | `oss-fuzz` (the fuzz target is OSS-Fuzz's file), `upstream` (the project's own, in its repository: one OSS-Fuzz builds, or, for a project OSS-Fuzz does not have, one OSS-Fuzz does not run), `this-repository` (only the held placeholder of the API driver `api-driver` in project.yaml, which has no harness.yaml), `oss-verify` (OSS Verify builds it and OSS-Fuzz does not run it; the API driver `api-driver` has it: OSS Verify builds it as a DSL fuzz target, entry `target_run`) |
| `summary` | what the harness does, from a survey of its source |
| `entry` | the function the driver calls, normally `LLVMFuzzerTestOneInput`; `target_run` for a DSL fuzz target, and only a fuzz target of origin `oss-verify` may have it (the API driver always does) |
| `source` | the copy of the fuzz target in `source/`, exactly as it was built: where it came from (`from`), whether it differs from that file (`modified`), its licence; `pending` when the copy is not in this release yet |
| `library` | as in project.yaml, for this harness's builds |
| `modifications` | how this program differs from what OSS-Fuzz runs, or, for a fuzz target OSS-Fuzz does not run (an `oss-verify` target, or an `upstream` one of a project OSS-Fuzz does not have), from a libFuzzer build of that fuzz target |
| `builds` | the builds (four for most harnesses, two for some, and one, `plain`, for a whole program). A published build has `bytes`, `sha256`, `segments` (how many files each loadable segment's memory image is split into when it is generated; `images/dune` lists them) and `uninstrumented` (the code linked into it that no sanitizer instruments). A withheld build has only its file name and `withheld`, the reason |
| `licence` | the SPDX expression of the binaries, or `NOASSERTION` while it is not recorded |
| `checks` | each check recorded for the harness beyond not crashing (below). The record is not complete yet: some harnesses with proofs make checks that it does not list ([exploring.md](exploring.md)) |
| `rejects` | each place where the fuzz target turns an input away by returning a value other than 0 or -1 (the driver's status 78), with its lines. An explicit list of halts exit statuses includes 78 exactly when the harness lists `rejects`. A counting twin allows 78 as a count, and `exits: any` allows every status ([statements.md](statements.md#halting-build_halts-build_halts_may_fail)) |
| `failure_handlers` | whether code linked into the binaries can end a failed check with a status of its own: `none`, `present` or `unknown` (below). Absent is `unknown` |
| `distribution` | the input distribution in `Distribution.v`, in words (bound statements only) |
| `classifiers` | the classifier programs of a pair, keyed by the sanitizer build of the pair (below). The binaries job of each of the two gates, a project's publication and a platform release, checks each published one as a pinned file, its bytes and `sha256` in the release archive, since no recipe builds a classifier yet ([trust.md](trust.md)); for a project that the OSS Verify port builds, its port job does the same |
| `originals` | the originals, keyed by build: each built by the same recipe as its build, with the same driver and modifications, but with none of the project's library patches (project.yaml `patches`, `library.patch_count`) and from the upstream harness source where `source.modified` is true. Each is pinned as a build is (`file` `<harness>.original-<build>`, `bytes`, `sha256`, `segments`, or `withheld`), and its image is `Images.<build>_original`. The binaries job of each of the two gates, a project's publication and a platform release, rebuilds each published one from the recipe with its patches (`patches/series.tsv`) left out and compares it with this pin ([trust.md](trust.md)); for a project that the OSS Verify port builds, its port job rebuilds it from the published port archive with every patch left out (the `patch` lines of the project's `sources`, its `series` and its `.patch` files) |
| `model_gap` | features the binaries use on ordinary inputs that LPS does not cover: every statement is "blocked by the model" |
| `deviation` | what the builds are, also where they differ from what OSS-Fuzz builds. Optional. It has these fields: `library_commit` (the library commit the builds use, equal to `library.commit`), `tls_backend` (the TLS library the binaries link: `none`, `openssl`, `gnutls`, `mbedtls` or `wolfssl`), `enable_debug` (true when the library is built with its `ENABLE_DEBUG` setting), `unittests` (true when the library is built with its `UNITTESTS` setting), `sanitizer` (the sanitizers of each build: `none`, `address`, `undefined` or `address+undefined`, with one entry for each build in `builds` and no other entry), `harness_origin` (`upstream`, `patched`, `vendored` or `extended`) and `architecture` (`riscv64`). Lint compares `tls_backend` with the TLS scans of the published builds. When every build is withheld, no published build has a scan: lint takes each of the five values of `tls_backend`, and the harness README says that no check reads the value. `upstream` means that the harness source is the upstream file with no change. `patched` means that the build applies a patch to the harness source. `vendored` means that the harness source is a kept copy and the target has no upstream harness source. `extended` means that the harness source is a kept copy beside an upstream harness source of the same target |
| `excluded_scenarios` | the scenarios of the upstream fuzz target that these binaries do not run. Optional. Each entry has a `name` (lower-case letters, digits, `_` and `-`, 80 characters or fewer) and a `reason` (one line, 200 characters or fewer). Two entries cannot have the same name |
| `debug_additions` | the functions that the harness calls and that only the debug configuration (`ENABLE_DEBUG` with `UNITTESTS`) makes callable from outside their file: a `UNITTEST` definition, which is `static` unless `UNITTESTS` is defined, or a definition that only `ENABLE_DEBUG` (`DEBUGBUILD`) compiles. Optional. Each entry has a `function` (its C name) and a `source` (the file of the library that defines it, as a path from the top of the library's tree at `library.commit`, for example `lib/bufq.c`). A harness lists them only when `deviation.enable_debug` or `deviation.unittests` is true |
| `statements` | the statements (below) |
| `semantics`, `images` | the fuzz target's own model and checker, in place of its project's (project.yaml's own, else release.yaml's), in project.yaml's form (above): both blocks or neither, as the last two top-level entries of the file ([checking.md](checking.md#a-project-or-a-harness-at-its-own-model)). The fingerprints of the fuzz target's statements hash this `semantics.version`. A release keeps the two blocks of each `harness.yaml` that it publishes, while their model commit is public ([checking.md](checking.md#a-release-with-units-at-several-models)). Absent for most fuzz targets |
| `whole_program` | `true` when the unit is a whole program, a program with no fuzz driver ("A whole program", below). Absent for a fuzz target |

### A whole program

A whole program is a unit that is a program of its own, such as the model
gateway's binary. No fuzz driver reads its input, and nothing calls into it.
`whole_program: true` in its `harness.yaml` marks it. Each rule that only a
fuzz target needs reads this mark, so no rule of a fuzz target changes. This
table gives what each field is to a fuzz target and to a whole program
(`WHOLE_PROGRAM_FIELDS` in [tools/oft/facts.py](../tools/oft/facts.py)). The
facts refuse a field that the table refuses, and a missing field that the
table requires.

| field | fuzz target | whole program |
|---|---|---|
| `schema`, `project`, `harness`, `rocq`, `summary`, `library`, `licence` | required | required |
| `origin` | required | required, and only `oss-verify`: OSS Verify's port builds every whole program |
| `builds` | required | required, and only `plain` |
| `builds.<build>.file` | `<harness>.<build>` | the program's own file name: letters, digits, `.`, `_`, `+` and `-`, with no `.` first |
| `builds.<build>.uninstrumented` | optional | optional, with no entry of kind `driver` |
| `entry`, `source`, `modifications`, `checks` | required (`checks` may be `[]`) | refused |
| `rejects`, `failure_handlers`, `distribution`, `classifiers`, `originals`, `excluded_scenarios`, `debug_additions` | optional | refused |
| `model_gap`, `deviation`, `semantics`, `images` | optional | optional |
| `deviation.harness_origin` | required in `deviation` | refused |
| `statements` | required | optional: absent is no statement |
| `instance` and `binds_checks` of a statement | optional | refused |
| `whole_program` | absent | `true` |

For a fuzz target of a project that `shapes.REQUIRED` names, lint requires
`deviation` and the `instance` of each statement. For a whole program, it
requires neither. A whole program's halts statement does not allow status 78
in a finite exit set: 78 is the driver's status for an input that a fuzz
target turns away.

A whole program is private. Lint (its rule `whole-program-private`) refuses
`whole_program: true` in a project whose `project.yaml` does not say
`release: private`, because no public release takes a whole program yet:

- `oft lint --release` wants all four builds of a public unit.
- `tools/publish/release_pins.py` wants the file of each build named
  `<harness>.<build>`.
- The release cut removes `dev/gateway-model/`, so a public unit that reads
  the model cannot compile in a release.

`oft lint --release` takes the one `plain` build of a whole program of a
`release: private` project.

A whole program may hold no statement. `oft generate` then renders its
`Images.v`, `images/dune`, `dune` and `README.md`, and its `Symbols.v` when it
has a symbol fact, but no `Statements.v`. The plan still gives it a build
part, and `oft check` builds its images and its `Symbols.v`
([checking.md](checking.md#a-whole-program)).

Its symbol fact is of revision 4
([below](#projectsprojectharnesssymbolsbuildtsv)). Its proof library may hold
a list of top lemmas, `top-lemmas.txt`, and a dependency file,
`dependencies.yaml` ([below](#a-whole-programs-proof-library)). It may hold
`until-stopped` statements ([below](#an-until-stopped-statement)).

### A check

`kind` (what sort of property), `strength` (`full`, `partial` or `weak`: how
much of the property the check pins down; a weak check may be trivially true),
`stops_with` (how a failed check ends the process: `panic` for a Rust or Go
panic, `raise` for an uncaught Python exception other than `SystemExit` or
`MemoryError`, and `fail` for `t.Fatal`, `t.Error` or `t.Fail` in a Go fuzz
test, which only a Go harness may use; the OSS Verify port ends all three with
status 79, a Go one on the fuzz target's goroutine (80 on another)
([Rust](building.md#rust-fuzz-targets),
[Python](building.md#python-fuzz-targets), [Go](building.md#go-fuzz-targets))),
`where` (the lines in the source copy, the call that ends the process included,
and in a C or C++ source the comment directly above them, as
`source/<file>:<first>` or `source/<file>:<first>-<last>`, with a first line of
1 or more and no more than the last), `what` (the property in words),
`exit_status`, `exit_reaches_guard` (both below), and `live`, which says whether
the check was found in the binary. It has four values:

- `true` when the check's text (the message it writes right before its stop,
  or an assert's expression) is, in every build, passed to a call in the
  function the check's lines compile into, after which every path ends the
  process with that stop, each call on the way one that comes back to its
  caller unless it never ends. The text is one that no other literal of the
  build's sources may hold, and it occurs once in each published binary.
  tools/enroll's facts.py reads each build's unstripped binary and line table
  for this.
- `false` when a person read the build as compiling the check out and the
  bytes agree (facts.py never writes it).
- `code` when the check stops with a trap (`stops_with: trap`), prints no text
  before the trap, and was found in the binary's code (below: only a release
  pull request records it).
- `unknown` otherwise. `unknown` is not "compiled out": often the check has no
  text that can be traced (a bare `abort()`, say).

Where the build has a link record, a call of `abort`, `exit` or `__assert_fail`
is the stop only at that name's own definition in a toolchain image member.
With an old-format record (or none, which only a Go or Rust fuzz target's run
reads, as a C or C++ one's run stops then), it is the stop only where the link
binds the name to the C library's object of that file name.

Every file of the build tree counts with its literals of known bytes. Only the
files the fuzz target's builds may read also count with their literals of
unknown bytes and as copies of the harness's file: where each build's link
record of the fuzz target is whole and build.sh's trace shows each compile it
took (of a source whose bytes are the tree's, with no `-working-directory`,
overlay or words facts.py cannot read), `headers.<build>.txt` is whole and
names no path under `/src` that headers.py's copy did not take as the compiler
read it (in an older list, no path whose `..` follows a linked directory), and
the tree holds each C or C++ file of them under `/src`: every header, the files
`headers.<build>.txt` lists (by their text, `//` as `/`) and those sources;
else every file but a `.c`, `.cc`, `.cpp`, `.cxx` or `.c++` file, never a
header, that no compile record names, by path or bytes, and whose base name no
`#include` of the tree, and no `-include` or `-imacros` of a compile record or
of a shim's or a config file's of the toolchain's, ends with; and every file
where a build has no compile record, or where a compile record, a shim or a
config file of the toolchain's names what facts.py cannot read (a response
file, a config file that `toolchain.json` does not record, whose text facts.py
cannot read or that it names twice, a `--config-user-dir` or
`--config-system-dir`, an `-Xarch_` or `-Xopenmp-target`, an option passed on
to cc1 whose value is past the words passed on with it, clang's cl mode), so
that the files its `-include` and `-imacros` force in are not known, or a
`-working-directory` or a file overlay, so that the file it compiles is not. A
file that facts.py reads for its macros alone, and a source file that only a
macro's `#include` names, are none of them. The cases below leave a check
`unknown`, or are gaps.

A literal whose bytes facts.py cannot read may hold any text, and facts.py's
log names each such literal of the build tree. These are such literals, or
make a file hold one, so that no text is alone in a tree where a file the
builds may read has one:

- an escape that clang refuses; in a `.c` file, any literal of a raw prefix
  such as `R"` (an ISO C mode reads the prefix as a word of code, a GNU mode
  as a raw literal's); in any file, a raw literal that no `)delimiter"`
  closes;
- a trigraph that counts (`??/`, `??'` or `??=` anywhere; `??(`, `??)`, `??!`,
  `??<`, `??>` or `??-` inside a string or character literal or a header name
  as facts.py reads it, and none in the raw text of a `#warning` or a
  `#pragma mark`), since a mode with trigraphs on (`-std=c99` or `-std=c11`,
  say) reads such a file otherwise than facts.py, which reads none; and a file
  whose end leaves a conditional group open, which clang refuses;
- a line that a build may read otherwise than facts.py: a `#warning` or
  `#pragma mark` whose text, read as tokens, each `'` both as a quote and as
  C++14 and C23 read it, holds a `/*` comment or a raw literal that runs past
  the line's end; an `#include` outside an `#if 0` block, or an `#if` or
  `#elif` that a build which compiles its group evaluates, whose line, read as
  tokens from its first `<...>` header name (one token after `__has_include`,
  `__has_include_next` or `__has_embed` and its `(`), ends elsewhere, each `'`
  read either way, or that holds one of those three names after its first `'`
  that facts.py would read as a digit separator in code; the first `'` of a
  line, in code or an `#if 0` block, that facts.py reads as a digit separator,
  where the line read with the quote of C17 and C++11, or as C++14 and C23 read
  it, ends at another newline or holds a string literal that facts.py's reading
  lacks, and a directive's first `'` that facts.py would read so in code, where
  the line read as C++14 and C23 read it does so (a `'` after a number that a
  `$`, a byte of 0x80 or more, a `}` (or `??>`, one in a mode with trigraphs
  on) or a line splice comes right before counts as another line end); a `%:`
  directive (a C89 mode has no digraphs);
- where a compile may run in a C89 mode (below), each `//*` (but `*/` then
  `/*`); and where a compile record shows one, or a shim or a config file of the
  toolchain's may set one, each other `//` line whose `/*` runs past the line,
  the line read with no `//` comment, and from its first `'` that facts.py
  reads as a digit separator, or its first closed raw literal outside a `.c`
  file, with each `'` a quote and no raw literal (clang reads such a `//` as a
  line comment where it compiles, but as two `/` where it writes preprocessed
  output, `-E` or `-save-temps`, so the `/*` opens a comment).

A `u`, `U` or `u8` literal of any file may also hold the bytes of the ordinary
literal from its quote where a build before C11 and C++11 reads the prefix as a
word that a macro names (`#define u (const char *)`); so may a closed raw
literal outside a `.c` file, where a build that reads no raw literal
(`-std=c11`, say) reads its `R` as such a word (`#define R (const char *)`).
A `u`, `U` or `u8` literal is so read in the widest width of its run (narrow
unless the run holds an `L` literal), and so is each stretch of the run that
such a macro may end it at (`#define u ,` makes `L"" u"..."` two strings);
neither reading holds bytes that cannot be decoded, or a literal that its
line's end leaves unclosed, which such a mode refuses.

A compile may run in a C89 mode (`-std=c89`, `-std=c90`, `-std=iso9899:1990`,
`-std=iso9899:199409`, `-ansi` in a C compile, or `-traditional-cpp`, also
inside a `-Wp,` argument, after `-Xclang`, `-Xpreprocessor` or `/clang:`) where
a compile record shows one, or where its words may hide one: clang's cl mode
(whose `/TC` compiles a `.cc` file as C), an `-Xarch_` or `-Xopenmp-target`, a
response file in any place, or a config file that `toolchain.json` does not
record or facts.py cannot read. Where a shim or a config file of the
toolchain's may set one, every build may. The compiles that count are those
each build's link of the fuzz target took, where its link record is whole;
else every compile record of the build, where its compile database is the
compile records, its link record has no problem and each piece it does not
record is an allocation-failure copy of an object that a compile record's
output names; and a build may run in a C89 mode where it has no compile
record, no link record, a link record with a problem or another piece it does
not record, or no whole record and only the trace for its compile database,
which may miss a compile. A C++ source file (`.cc`, `.cpp`, `.cxx`, `.c++`)
holds a C89 line only where such a compile compiles it, by path or bytes, or
forces it in, and reads it as C or Objective-C (an `-x c`, `--language c` or
`-ObjC` in force for its source), and every one where the names a compile
forces in, or its own file, are not known; one that a record compiles as C++
holds none.

facts.py expands no macro. A check has no text where a macro may stand for its
stop or for a word of its message's block (from its `{` to the call's end; a
word right before a quote, as `TAG` in `TAG"..."`, is one, but a literal's
prefix, as `u8`, is not): a `#define` or `#undef` of its own file up to its
last line (of the whole file where a build may read it a second time, which
reads a later `#define` before the check's lines) or of another of the
harness's sources; a `-D` or `-U` of a compile of the harness's sources; a
`#define` or `#undef` of a file that such a compile's `-include` or `-imacros`
forces in, or of a file of the build tree that a build reads (where build.sh's
trace shows the compile, the headers `headers.<build>.txt` lists and each
source file it lists that an `#include` of a file so read, or forced in, names
or may name; else the files that the `#include` chain of the harness's sources
reaches, by base name or a symbolic link's, and every file of the tree where an
`#include` of that chain is a macro's); or of the file of a compile whose
`#include` chain may reach a harness source, or whose `-include` or `-imacros`
forces in a harness source, such a file or one facts.py cannot read
(`wrap.c`'s `#define fputs(s, f) my_puts(s)`, then `#include "one.c"`), or
that its record names by a harness source's base name, `source_sha256` or copy
(the tree's file of that `source_sha256`, else the one its path names). A file
is read as often as the `#include` names of the files facts.py reads for their
macros that end with its base name (or its copy's, a file of its bytes, or a
symbolic link's to either) read it, each as often as that file is read: a
header once for each such name, a harness file once more at its compile where
a compile record names it, or a copy or a link of it, as its own file, a source
file once more in any case, a file forced in once for each list of words that
forces it in, and the source whose copy it is once more; a file that includes
itself, or is on a cycle, is read twice, and an `#include` name that is a
macro's may name any file. Where any of the harness's sources holds a line
that a build may read otherwise as directives (above), or a `//*` line, or a
`//` line whose `/*` runs past it, where a build of the fuzz target may run in
a C89 mode, every check of the harness has no text.

A check also has no text where the program may write other bytes than the
literal facts.py reads: its message's call names an array or pointer that the
block declares in a scope not its own, declares or uses again before the call,
or uses otherwise than as a whole argument or `sizeof`'s (`s.msg`,
`strcpy(msg, ...)`); its call statement is more than that one call (a comma,
`&&` or `||` may join one that writes the array first: `memset(msg, 'X', 4),
fputs(msg, stderr);`); its block up to the call holds a conditional directive,
an `#include` or a brace that a digraph or a trigraph spells (`<%`, `??<`); or
its block before the call holds a label. Nor has a check of a file that holds a
CR that is no CRLF's (clang ends a line there and oss-verify does not); a check
of a header or C++ file whose message is a closed raw literal (its reading as
the ordinary literal from its quote, above, is another literal that may hold
it); or a check whose lines, with the lines that line splices join to its
first, or the block of its message's call up to them, hold a universal
character name or a `\N{...}` name in code, or a line splice inside a word,
which clang reads as one identifier where facts.py's words cut it
(`x\N{...}msg`, or `x`, a splice, then a first line's `assert(...)`, read as
`xassert(...)`). Nor has a trap check a text where one of its lines, or a line
that a line splice joins to its first or its last line, names in code, not in a
comment or a literal, a macro whose `#define` or `#undef` in the harness's
sources names `__builtin_trap`, `__builtin_debugtrap` or
`__builtin_verbose_trap`. `oft lint` refuses `live: true` only on a range that
calls the bare trap macro, defined as the source part below says, since that
call prints no text. facts.py reads every such macro, which fails closed.

These are gaps: facts.py does not see them, so a `true` may be wrong. The
review reads the harness's sources, `build.sh` and the Dockerfile for them:

- a C89 mode that no compile record's arguments set: `CCC_OVERRIDE_OPTIONS` in
  `build.sh`'s environment; a default config file (`<triple>-<driver>.cfg`,
  else `<driver>.cfg` and `<triple>.cfg`; `<driver>` is `clang` or `clang++`)
  beside the compiler or in clang's user or system config directory
  (`/etc/clang20` for the builder's clang 20.1.8, which reads
  `x86_64-alpine-linux-musl.cfg` there, of the host's triple, in every
  compile); an edit that `build.sh` makes to a config file or a shim of the
  toolchain's; a Dockerfile edit to a shim's other lines, which run in each
  compile too and which no record holds (an argument rewrite, a `set --`, an
  exported variable); an `-E -traditional-cpp` run, which reads `//` as C89
  does whatever its `-std`;
- a C89 compile that reads a C++ source file as C through an `#include`, or
  that no record shows (for one that writes preprocessed output, `-E` or
  `-save-temps`, no `//` line whose `/*` runs past it counts);
- an allocation-failure copy of an object that a compiler no record sees
  wrote, under the name of one that a recorded compile wrote, which counts as
  that compile's;
- a second reading of a file that facts.py does not see: through a header
  outside the tree that an `#include` finds, through a compile's own file
  outside the tree that includes itself, through a compile of a copy that the
  build makes under another name whose record names no `source_sha256`, through
  a header the build makes, or through a file that a shim's words and a
  compile's own both force in;
- a macro that facts.py does not read: a `#define` or `#undef` of a header
  outside the tree (one the build makes, say; the toolchain's and the sysroot's
  headers do not count, since a macro of a C library name there has that
  function's meaning); of a compile's own file that neither its record's
  `source_sha256` nor its path names (one the build makes or copies in its
  container, or one outside `/src` that headers.py's copy did not take), or
  whose path names a file that the build rewrote after it compiled it; and the
  `//*` lines, and `//` lines whose `/*` runs past them, of a file read for its
  macros alone, which a C89 build reads otherwise;
- a compile that ran another build's shim (curl's asan builds run the plain one
  for some compiles), which facts.py reads with its own build's shim, since
  `toolchain.json` does not record each shim's path; and a `-D`, `-U` or
  `-fsanitize=` that no record's, shim's or recorded config file's words give
  (the same sources as for a C89 mode above);
- a literal of unknown bytes of a file that facts.py leaves out of the files
  the builds read and that a build reads nonetheless: one that a compiler no
  compile record sees compiles; that an `#include` in a file outside the tree
  (a unity build's, or one the build writes) or a macro names; that `build.sh`
  edits before a compile reads it; that a build copies or joins into a file it
  compiles; that is behind an allocation-failure link; that an `-include` or
  `-imacros` forces in by words that no compile record, shim or recorded config
  file gives (the same sources as for a C89 mode above); that only a compile
  the trace does not show reads; or that a compile reads by `build.sh`'s edits
  or its environment, which the `-M` run in the image does not list;
- a message that facts.py does not see as one literal: joined from a macro's
  literals and the code's (`fputs(T1 "the input is not empty\n", stderr)` with
  `#define T1 "demo T1: "`), across a preprocessor line, or made by `#x` of a
  macro's argument; or a literal of a file that facts.py does not read as C or
  C++ (`.def`, `.inl`, `.ipp`, `.tcc`, `.C`, `.H` or `.S`, say);
- a `'` that hides what follows, which facts.py reads as a quote and C++14 and
  C23 as a digit separator (after a number that starts with `.`, after a line
  splice, after an exponent's sign, after a UCN or a UTF-8 letter in the
  number, or after a number that follows a character literal), and a `<...>`
  that clang reads as one header name and facts.py as tokens (after
  `#pragma GCC dependency`, `#pragma include_alias`,
  `#pragma clang include_instead`, C++20's `import <...>;` or a macro that
  names `__has_include` in an `#if`): in a file facts.py reads for its macros,
  each `#define`, `#undef`, `#include`, `#endif` or `#else` they hide;
- a raw literal that hides where the build reads no raw literal: a header that
  a C file built with an ISO `-std`, `-ansi`, `-std=gnu89` (`-std=gnu90`) or
  `-fno-raw-string-literals` includes, a header that a C++ file built before
  C++11 includes, or a C++ file that such a build reads through an `#include`,
  may hold `R"(` up to a later `)"`, which hides each literal past the ordinary
  one from its quote, and each `#define`, `#undef` and `#include` between them
  from facts.py, and what the rest of its line, read with no raw literal,
  hides; in an `#if 0` block it hides each one after it up to a later
  `#endif` (a header's `R"x(";`, then `#define fputs(s, f) my_puts(s)`, then
  `// )x";` leave a check's text alone where a C file built with `-std=c11`
  calls `my_puts`; a header's `R"x(" /* ")x"` and then an `#if 0` hide the code
  after them that a C file built with `-std=c99` or `-std=c11` compiles, so
  that a copy of a check's message there leaves its text alone).

Some cases cost a check its text where no build reads the code otherwise (they
fail closed): a compile whose `#include` name only ends with a harness source's
base name counts as that source's; a file that a compile of another file forces
in, or a compile's own file, that facts.py cannot read leaves every check of
every fuzz target of the build no text, and so does a compile of any file of
the build whose `-include` and `-imacros` words facts.py cannot read (a
response file, `@args.rsp`, which may name one, or clang's cl mode); a file read
for its macros that facts.py cannot read (one listed that names no regular file
in the image; one of over 8 MiB, or past 32 MiB of such files for one fuzz
target; one that holds a trigraph that counts, as `??=define`, which `-std=c99`
reads as `#define`; a `.c` file, a file that a compile record compiles as C or
as C++ before C++11 whatever its name, or one read for its macros alone, whose
raw literal runs past its line's end) leaves each check that reads it no text;
where an `#include` of the harness's chain is a macro's, so that facts.py reads
every file of the tree for its macros, a file of the tree that no build reads
but that a build would read otherwise as directives leaves each check of the
fuzz target no text; a line of a harness source, or of a file read for its
macros, that a build may read otherwise as directives (a raw literal on one
line of a file but a `.c` file, whose line read with no raw literal ends at
another newline, is one), and a harness source's `//*` line (or `//` line whose
`/*` runs past it) where no compile of it runs in a C89 mode, leave every check
of the harness no text; and a harness file counts as read twice where no
compile reads it twice.

A callee that loops counts when every path out of it returns and the loop makes
no call, system call, load or store and does not move sp: a run that never
leaves such a loop never ends and is never refused memory (LPS refuses a
system call, and a load or a store of a lazy page, past the budget), so every
halts statement, which says that every execution exits (of each input whose run
is never refused memory, for `halts_within_budget`), is false on it as the stop
is (an agreement statement rules out no hang, and binds no check). An assert
whose call of `__assert_fail` the compiler shares with other asserts counts
when the path that sets its line passes its own expression.

Two assumptions hold `true` up. facts.py follows the text's address into a
stack slot, where the compiler keeps it over calls, only if the slot lies
outside every local object the function takes the address of (each ends at the
first slot above it that the prologue saves a register it gives back in, if
there is one), and at or above the stack pointer wherever its value may yet be
read (RISC-V has no red zone: a callee's frame, and on Linux a signal frame,
goes below the stack pointer); this rests on C's object model, in which a spill
slot is no object. And the few sanitizer runtime functions facts.py lists
(ASan's write interceptor among them) are taken to return, or to end the
process through the runtime's error report, `Die()`, which aborts: this
release's ASan runtime pins
`abort_on_error` (static-asan's `0012-sealed-init.patch`), and a halts
statement allows no signal. That holds only where the binary's line table puts
all of the function's code in compiler-rt's files, only in a sealed link (the
binary's symbol table defines `__sanitizer_sealed_init` as `--defsym` does, an
absolute value 1 of no type), and only where the build's link record shows the
function's code wholly inside one input section of a piece that is the
toolchain image's own file, at the place where that piece's own object defines
that very name (a `#line` can put compiler-rt's path on a project's own
function, and a `--defsym` can put a listed name on another function, so the
record decides: tools/enroll's compile_db.py tells each piece of the link by
its bytes). A check whose stop needs that trust is otherwise `unknown`, and a
build with an old-format link record (one with no `image_sections`) trusts
none.

The sections' addresses and sizes come from the text of the link's map, which
the build keeps with its records beside the port's `build.sh`, run as root. The
facts assume that the port does not edit those records and that no section of
the project's code lies over an image member's. A line of the port's `build.sh`
or Dockerfile that names the records, turns the linker's overlap check off
(`--no-check-sections` or `--noinhibit-exec`) or writes a linker script's
`OVERLAY` stops the facts of a project that is not Go whose build has a link
record; a linker script file of the tree is not read. A build with no link
record stops the run where it writes a C or C++ fuzz target whole (its
licence's LLVM component comes from the record), so only a Go or Rust fuzz
target whose sources hold a C or C++ file is read with none, trusting none.

Some code reads `unknown` though the check's stop is compiled: a jump through a
register whose jump table facts.py cannot prove (a computed goto too: its
function then trusts no stack slot), that has an entry out of the function, or
that no path from the function's entry reaches (in a landing pad, say), a `ret`
where `ra` may not hold the caller's return address, a stack offset or base
pointer that differs between paths that meet, or between the calls, jumps and
branches after which code no path from the function's entry reaches may run
(an exception's landing pad) where that code forms an address of the stack
frame, a stack slot whose value is kept where the stack pointer
may lie above it, a loop in the check's own function between the call and the
stop, or in a callee where it calls, makes a system call, loads, stores or
moves sp, a callee with a trap or a call facts.py cannot resolve, and a shared
`__assert_fail` call whose line no one instruction sets.

A check that the base's facts give `true` or `code` and a new enrollment's do
not give `true` is listed, with why, in that enrollment's facts pull request; so
is one of which no check of the new enrollment's is surely the same. facts.py
matches the two lists one to one, by place (the same `where`, then the most
lines in common, then the same `what`) and by wording; where the base's copy of
the source file is the new one byte for byte nothing moved, so only a new check
whose lines cover the base check's or lie inside them may be it. It never picks
between two checks that match equally well, and lists no base check it matches
to a live new check.

The facts' review (review.md) cannot read a binary, so it takes `live` as
facts.py gives it. For the review, a `live: true` has no text to find where its
`where` lines do not hold the check's message and its stop, and where the
harness's sources, `build.sh` or the Dockerfile show a case that this section
calls a gap: facts.py does not see such a case, so the text it found may not
be the check's. The facts pull request's reviewer, not this review, weighs the
**Checks no longer live** list of its description, since only a check that is
`true` or `code` may bind a halts statement. Each item gives the base's value,
`true` or `code`, so the reviewer tells a `code` loss from a `true` one without
opening the base's `harness.yaml`, and says for each check whether the loss
comes from the build (it compiles the check out, or the check's code changed),
from facts.py's rule failing closed (the code above that reads `unknown`, or a
literal it cannot read), or from facts.py never writing `code`: a check that
was `code` is on the list each time its fuzz target is judged again, and its
next release pull request records `code` again.

The evidence for `live: code` has two parts. A check that fails either part is
not `live: code`: it stays `unknown`.

First, the source. In the source copy, the file that the check's `where` names,
and the `where` range in it, have this plain form. `oft lint` reads only this
form, and refuses every other:

- The file is a `.c` file, which the build compiles as C. It is a regular file
  that `oft lint` can read whole.
- Outside comments and string and character literals, the file holds only
  these characters: ASCII letters, digits and `_`, spaces, tabs, line feeds (a
  carriage return just before a line feed is part of the line end), and the
  punctuator characters `[ ] ( ) { } . - + & * ~ ! / % < > = ^ | ? : ; , #`.
- Its tokens are those of C11's translation phase 3, in these forms only:
  - a name of ASCII letters, digits and `_`;
  - a number: a digit, or `.` and a digit, then letters, digits, `_`, `.` and
    `e+`, `e-`, `E+`, `E-`, `p+`, `p-`, `P+` or `P-`, with no `'`;
  - a punctuator, but no digraph (`<:`, `:>`, `<%`, `%>`, `%:`);
  - a comment that ends, and a `//` comment with no `/*` in it;
  - a string or character literal that ends on its line, with no encoding
    prefix (`L`, `u`, `U`, `u8`), no raw string, and no letter, digit or `_`
    directly after it.
- The file holds no directive but `#define` and `#include`, anywhere in the
  file. So the null directive (`#` alone on its line), a conditional
  directive (`#if`, `#ifdef`, `#ifndef`, `#elif`, `#elifdef`, `#elifndef`,
  `#else`, `#endif`), `#undef`, `#pragma`, `#line`, a line marker, `#error`,
  `#warning`, `#embed`, `#include_next`, `#import` and every other directive
  are refused.
- The names `_Pragma`, `__has_include`, `__has_include_next` and
  `__has_embed` stand nowhere outside comments and literals, in code or in a
  directive. `_Pragma` makes a pragma, and each of the other three takes a
  header name, as `#include` does.
- An `#include` holds `#include` and one plain header name. Only blanks
  stand between the two, and only blanks and comments stand after the header
  name. A plain header name is `<...>` or `"..."` of one or more ASCII
  letters, digits, `_`, `-`, `.` and `/`, with no `//` in it. So the file is
  refused when an `#include` names a macro in place of a header name, or
  holds a comment between `include` and the header name or a token after it.
  A compiler reads a header name as one token, so a `/*` or `//` in it starts
  no comment to the compiler. A token after the header name can hide the code
  below it: in its GNU modes, gcc reads `R"(` as the start of a raw string that
  runs over the next lines. In place of a header name, a macro name stands for
  the text of the macro, which `oft lint` does not expand.
- In a `#define`, no `##` stands at the start or at the end of the replacement
  list. `oft lint` finds some names by their spelling, and it does not see a
  name that `##` makes. So a paste chain, such as `x ## y ## z`, is judged by
  the left operand of its first `##`. The file is refused when that operand is a
  parameter of the macro (`__VA_ARGS__` and a `__VA_OPT__` group count too), a
  punctuator that can begin a longer one (`& ## &` makes `&&`, and `< ## %`
  makes `<%`, which is `{`), a number (`0 ## x0` makes the constant `0x0` of a
  name), a literal prefix (`L`, `u`, `U`, `u8`, `R`, or one of the first four
  with `R` after it: `R ## x` makes a raw string in the GNU modes), or a name
  that begins one of the names that `oft lint` finds by their spelling:
  `_Pragma`, `__has_include`, `__has_include_next`, `__has_embed`, the trap
  builtins, `abort`, `__builtin_abort`, `assert`, `if`, `else`, `while`, `for`,
  `do`, `switch`, `return`, `goto`, `break`, `continue`, `exit` and the other
  calls that do not return, `_Noreturn`, `noreturn`, `__noreturn__`,
  `__attribute__`, `__attribute`, `__declspec`, each name that the file
  `#define`s (the name of this `#define` too), and each name that a `(` follows
  in the code, also with a line end, a comment or a directive between them, or
  inside one `#define`, such as a function that the file defines, declares or
  calls (`#define BOOM bo ## om()` makes a call of `boom`). It is also refused
  when the left operand begins `defined`, a name that the preprocessor itself
  reads by its spelling in an `#if` or an `#elif`, as it reads `__has_include`.
  The file holds neither directive, so a pasted `defined` does nothing in it.
  `oft lint` refuses it anyway, so that the rule has no exception. The left
  operand decides, because the name that `##` makes begins with the spelling of
  its left operand. A left operand that is a fixed name, and that begins none of
  those names, cannot make one of them. A parameter can be anything. For
  example, `cmd##n` in `#define CMD(n)` is taken. `a ## b` in
  `#define CAT(a, b)` is refused, because `CAT(_Pra, gma)` makes `_Pragma`.
  Every `##` of the file, the later ones of a chain too, is refused when its
  right operand is a string or character literal, which `##` can join with a
  literal prefix (`L ## 'a'` makes `L'a'`, a literal with a prefix).
- Anywhere in the file, also in comments and literals, there is no byte-order
  mark, no carriage return without a line feed after it, no trigraph, and no
  backslash with blanks after it at the end of a line. A backslash at the very
  end of a line, where it joins the next line, stands only on the lines of a
  `#define`.
- The file defines a function-like macro with one parameter as
  `do { if (!(c)) __builtin_trap(); } while (0)`, token for token, with the
  parameter in place of `c`. The parameter can have any name but `do`, `if`,
  `while` and `__builtin_trap`: with one of those names, the macro calls no
  trap. That `#define` is the file's only `#define` of the macro's name.
- No `#define` in the file names `do`, `if`, `while`, `__builtin_trap` or any
  other C keyword, which `oft lint` reads by its spelling (`#define else struct
  S` makes the reader's `else` none).
- A line of the range calls the macro. The call is below the `#define`, and no
  directive is between the macro's name and its `(`. Between the `#define` and
  the range's last line, the only directives are `#define`s of other names.
- No `(` is open at that call: inside a `(`, the call can be an argument of
  another macro. Each directive in the file closes each `(` that it opens,
  and no other `(`. For a `#define`, only the tokens after its name count.
  Each directive balances its `{` and `}` in the same way.
- The `(` and `)` of the file's code balance, and so do its `{` and `}`:
  those outside comments, literals and directive lines. A `)` that closes no
  `(` of the code can close a `(` that a macro of a header opens before the
  call. A `}` that closes no `{` of the code, or a `{` that no `}` closes,
  can pair with a `{` or a `}` that a macro opens or closes. Then `oft lint`
  closes another block than the compiler does, and the rules below read the
  wrong block.
- The range ends the process only through that macro. Outside comments,
  literals and directive lines, the range's lines hold none of these forms:
  - the names `__builtin_trap`, `__builtin_debugtrap` and
    `__builtin_verbose_trap`;
  - a call of `abort`, `__builtin_abort` or `assert`;
  - the name of a macro of the file, other than the trap macro, whose
    replacement names `__builtin_trap`, `__builtin_debugtrap`,
    `__builtin_verbose_trap`, `abort`, `__builtin_abort` or `assert`, with or
    without a `(` after the name;
  - a call of a function that the file defines whose body names one of these
    six names, with or without a `(` after it.

  `oft lint` follows the file's macros and functions as far as they go: a
  replacement or a body that names another macro or function of the file,
  whose replacement or body names one of these six names, counts too. A call
  of the trap macro is never another way, in the range or in a body or a
  replacement that `oft lint` reads: a range that calls a function of the
  file whose body calls `CHECK` is taken. `oft lint` reads one call form,
  `name (`, and one definition form, `<specifiers> name ( ... ) {`.
  The facts review flags a call or a definition in any other form: a K&R
  definition, a parenthesised declarator (`void (die)(void) { abort(); }`), a
  definition of a function that returns a function pointer, a definition
  whose name or whole text a macro makes (`void NAME(void) {` under
  `#define NAME die`), a function defined inside another (GNU C's nested
  functions: `oft lint` reads the definitions at the file's scope), and a
  parenthesised callee (`(abort)();`). Any other way to end the process, such
  as a trap through a macro or a function of a header, a call through a
  function pointer, `raise` or `exit`, is the facts review's.
- The range, and the lines of its function above the range, name no macro of
  the file, other than the trap macro, whose replacement holds `if`, `else`,
  `while`, `for`, `do`, `switch`, `return`, `goto`, `break`, `continue`, `?`,
  `&&` or `||`, a call that does not return (`exit`, `_exit`, `_Exit`,
  `quick_exit`, `longjmp`, `siglongjmp`, `__builtin_unreachable`, or a
  function that the file declares no-return, as the item "No call of the
  macro in the range follows a jump" below reads one), or the name of such a
  macro. Such a macro can make a call conditional, or end its block:
  `WHEN(b) CHECK(b);` is refused under `#define WHEN(c) if (c)`, and
  `DIE; CHECK(b);` under `#define DIE exit(1)`. Under `#define BAIL return 0`,
  a range `CHECK(b); CHECK(x);` is refused when `BAIL;` stands above it in
  its function, and taken when `BAIL;` stands only below it. A name in the
  arguments of a call of the trap macro does not count: `CHECK(b AND b);` is
  taken under `#define AND &&`.
- Each call of the macro in the range stands inside no `(` that the file
  shows, stands in a compound statement, and starts its statement:
  - No call of the macro may stand inside a `(` that the file shows. The
    macro's replacement is a statement, so a call of it can stand in an
    expression only inside a statement expression `({ ... })` or a clang
    block `^{ ... }`, where a `&&`, a `||` or a `?:` around it can keep it
    from running. This rule refuses each call in a statement expression
    whose `(` the file shows: `y = x && ({ CHECK(b); 1; });` is refused,
    whatever stands around it.
  - Each `{` around the call, at any depth, opens a compound statement: a
    function's body (a `{` at the file's scope after the `)` of a
    declarator), or a block that starts a statement (a `{` after `;`, `{`,
    `}`, the `:` of a label or a case, `else`, `do`, or the `)` of an `if`,
    `while`, `for` or `switch` head). Any other `{` can stand in an
    expression, in a clang block or in a statement expression whose `(` the
    file does not show. So the clang block
    `y = 0 && ^{ CHECK(b); return 1; }();` and
    `y = 0 && LP { CHECK(b); 1; } RP;`, under `#define LP (` and
    `#define RP )` in a header, are refused.
  - The token before the call is `;`, `{`, `}`, `else`, `do`, the `:` of a
    label (`name:`, `case ...:` or `default:`, not the `:` of `?:`), or the
    `)` that ends the head of an `if`, `while` or `for`. A label stands at the
    start of a statement in a block that opens a compound statement, and the
    name of a `name:` label is no keyword and no macro of the file, which can
    stand for any tokens: a bit-field `int : 3;` in a struct body, a designator
    `{ y: 1 }` in an initializer and `EN : int { A };` under `#define EN enum E`
    are no labels. So `x = 1, CHECK(b);` is refused, and so is
    `NEVER CHECK(b);`, where a header can define `NEVER` as `if (0)`.
    `do CHECK(b); while (0);` is taken.
- No call of the macro in the range stands under a constant condition that
  keeps it from running. A condition is constant when it holds only numbers,
  character and string literals, punctuators, names of object-like macros of
  the file, and calls of a constant function-like macro of the file. Such a
  macro is one that the file `#define`s once, whose replacement holds only
  numbers, character and string literals, punctuators and names of
  object-like macros of the file, and no parameter. The names in its
  arguments do not count, so `if (F(b)) CHECK(b);` is refused under
  `#define F(x) 0`. The call can stand there as the body of an `if` or of its
  `else`, of a `while`, of a `for` (its condition is the part between its two
  `;`) or of a `switch`. Each counts directly, through a label, another head
  or a `do`, and inside a block at any depth. So
  `if (0) do { CHECK(b); } while (0);` is refused. An `else` after a `do`
  statement pairs with the `if` that owns the `do`, so
  `if (1) do if (c) g = 1; while (a); else CHECK(b);` is refused. A `do`
  whose body is not a `{ }` block refuses the range when that body names any
  macro of the file other than the bare trap macro, in the range or its
  function's lines before it: `oft lint` does not expand the macro, so it
  cannot tell where the body ends (`#define SEMI ;`, then
  `if (1) do if (c) g = 1 SEMI while (a); else CHECK(b);`).
  - For an `if`, a `while` and a `for`, a condition of one integer literal,
    or of one object-like macro of the file whose replacement is one integer
    literal, decides by its value. `0` stops the body, and another value
    stops an `else`. So `if (0) CHECK(b);` and `if (1) ; else CHECK(b);` are
    refused, and `if (1) CHECK(b);`, `if (0) ; else CHECK(b);`,
    `while (1) { CHECK(b); }` and `while (ON) { CHECK(b); }` under
    `#define ON 1` are taken.
  - An empty `for` condition is not 0 (C11 6.8.5.3), so
    `for (;;) { CHECK(b); }` is taken.
  - Any other constant condition stops each branch, so `if (!"a") CHECK(b);`,
    `if (1 + 1 == 3) ; else CHECK(b);` and `if (ONE()) CHECK(b);` under
    `#define ONE() 1` are refused.
  - Any constant condition stops the body of a `switch`.
  - The condition of a `do` is not judged: its body runs at least once, so
    its condition cannot keep a call in it from running. So
    `do { CHECK(b); } while (0);` is taken.
  - A condition that holds any other name is not judged, so
    `if (sizeof (char) == 2) CHECK(b);` and `if (x && 0) CHECK(b);` are
    taken, and so is `if (G(b)) CHECK(b);` under `#define G(x) (x)`, whose
    replacement holds its parameter.
- No call of the macro in the range follows a jump in its block, or in a
  block around it. A jump is a `return`, `goto`, `break` or `continue`, or a
  call of `exit`, `_exit`, `_Exit`, `quick_exit`, `longjmp`, `siglongjmp`,
  `__builtin_unreachable`, or a function that the file declares with
  `_Noreturn`, `noreturn`, `__noreturn__` or `__attribute__((noreturn))`,
  directly or through a macro of the file that leads to one of these
  (`NORET void die(void);` under `#define NORET _Noreturn`). `oft lint` reads
  one declaration form, `<specifiers> name ( ... )`, with the mark in the
  specifiers (`_Noreturn`, `noreturn`, `__noreturn__`), in `[[ ]]` before the
  name (`[[noreturn]]`), or in an attribute in the specifiers or after its `)`
  (`__attribute__((noreturn))` or `__attribute__((__noreturn__))`, also as
  `noreturn()`, or with `__attribute` or `__declspec`). It reads one call
  form, `name (`. A name `noreturn` of a function (`int noreturn(int value)`)
  or of a parameter (`int gate(int noreturn)`) marks nothing, and neither does
  a member or a call named `noreturn` in a macro's replacement
  (`(f)->noreturn`, `noreturn(x)`). A `noreturn` that the file `#define`s
  counts only through its replacement: under `#define noreturn _Noreturn` or
  `#define noreturn __attribute__((noreturn))` it marks, and under
  `#define noreturn x` it does not. In a function's body, a declaration
  counts with `_Noreturn`, with `[[noreturn]]`, with an `__attribute__` or
  `__declspec`, or with a macro of the file that leads to a mark. A bare
  `noreturn` or `__noreturn__` there marks nothing, so the statement
  `noreturn = f(1);` declares nothing. A jump that is the body of an `if`,
  `else`, `while`, `for` or `do` does not count, whatever that head's
  condition, so `if (1) return; CHECK(b);` is taken. A jump that `oft lint`
  cannot place, as after a `,`, counts. A jump inside an inner block counts
  only in that block, so `if (b) { return; } CHECK(b);` is taken. The rule
  stops at any label: when a `case`, `default` or named label stands between
  the jump and the call, the call is not refused, so `break; case 2: CHECK(b);`
  is taken. This holds also for a named label that no `goto` names.

The binary part below has this limit on the range's code: it refuses the check
only when no line of the range has a branch that reaches a trap instruction.
So it can pass a range on the branch of another trap in the range, or on the
branch of another call of the macro when a call cannot run or another macro
can make it conditional, because such a call has no branch of its own. The
item "The range ends the process only through that macro" and the last four
items are there because of this limit.

The items above are a fixed list. `oft lint` refuses the forms that they
name, and it does not prove that each call of the macro can run. It reads the
failure path only through these items. Anything outside them is the facts
review's: any other way that the range can end the process or print, and any
other call that cannot run. Examples of such a call are:

- a call after a jump under a condition that always holds
  (`if (1) return; CHECK(b);`, `while (1) return 1; CHECK(b);`);
- a call after a jump that is a `do`'s body
  (`do return 1; while (0); CHECK(b);`);
- a call after a loop that never ends (`for (;;) ; CHECK(b);`);
- a call after an inner block or a `switch` whose every path jumps
  (`{ return; } CHECK(b);`);
- a call after a label that no `goto` names (`return; L: CHECK(b);`);
- a call before the first label of a `switch` body
  (`switch (x) { CHECK(b); case 1: ... }`);
- a call after a jump inside a statement expression
  (`y = ({ return 0; 1; }); CHECK(b);`).

A condition that the compiler folds to false, but that the file does not show
as constant (a `const` variable, an `enum` constant, `sizeof`, `x && 0`), is
left to the binary part and to the facts review, which reads it also when
another call of the macro in the range gives the binary part its branch. A
call that the compiler removes because its condition is always true can never
fail, so it makes no false claim: the facts review does not flag `live: code`
for it.

This part is read in the file alone. The file does not show what a header or
the compile command defines, and the rules above see only the `(`, `)`, `{`
and `}` that the file shows, and pair them only with each other. So the facts
review reads each header in `source/` that the file includes above the
`#define`, and the macros that the compile command defines (`-D`). A check is
not `live: code` when one of those headers, or the compile command, defines:

- a macro whose replacement does not balance its own `(` and `)` or its own
  `{` and `}`, whether that `(`, `)`, `{` or `}` pairs with one of another
  macro or with one of the file. Such forms are a statement expression `({ })`
  or a clang block `^{ }` whose opening and closing both come from macros
  (`#define SE_BEGIN ({` and `#define SE_END })`), a pair such as `NEVER_BEGIN`
  and `NEVER_END`, and `#define SKIP } if (0) {`, which closes a block of the
  file and opens another one;
- any C keyword, `__builtin_trap` or the macro's name: under
  `#define else (`, the file shows `else`, and `oft lint` reads it as the
  keyword;
- a macro whose replacement holds a jump (`return`, `goto`, `break`,
  `continue`), a label, a call that ends the process, or a control keyword
  (`if`, `else`, `while`, `for`, `do`, `switch`), only when the range, or the
  lines of its function before the range, use it: under `#define NEVER if (0)`
  in a header, `oft lint` takes `NEVER do CHECK(b); while (0);`, whose call
  cannot run.

The facts review flags a call, before a call of the macro in its function,
of a function that does not return but that the file does not declare so, or
that `oft lint` does not read as declared so: for example, a function that
loops forever. `oft lint` does not read as declared so a mark that reaches the
declaration only through an argument of a function-like macro
(`ATTR(noreturn) void die(void);` under `#define ATTR(x) __attribute__((x))`),
or a bare `noreturn` in a function's body that comes from `<stdnoreturn.h>`
(`noreturn void die(void);` in a block), or a bare `__noreturn__` there. It
flags too a no-return mark, or a call of a function declared so, in a form
other than the one declaration form and the one call form that the item "No
call of the macro in the range follows a jump" above names: a parenthesised
declarator (`void (die)(void)`), a function type from a `typedef` or
`typeof`, an attribute after the name (`void die [[noreturn]] (void)`), a
declared name from a macro, a struct body in the specifiers, a pointer
declared noreturn, a parenthesised callee (`(die)();`), and a call built in a
macro argument (`CALL(die);` under `#define CALL(f) f()`). The compiler can
drop a call of the macro for any of these reasons, and the binary part's limit
above then applies.

For these marks, `oft lint` uses the `#define`s that the file holds,
collected for the whole file, and not C's macro expansion at each
declaration. So a `#define` of `noreturn`, `__noreturn__` or `_Noreturn` in
the file can hide a real no-return mark from this reading. It does so even
when the `#define` is function-like and the mark does not invoke it
(`#define noreturn(x) x` with `__attribute__((noreturn))`, where no `(`
follows `noreturn`), and when it stands below the declaration
(`#define noreturn x` after `void die(void) __attribute__((noreturn));`).
The compiler still reads such a function as one that does not return, so a
call of it is one that the facts review flags as above, also when `oft lint`
takes the check: the facts review reads the declaration itself.

On the check's failure path, the range ends the process only through that
macro, and nothing on that path prints. So the check calls a trap instruction
in every build and prints no text.

Second, the binary. Each build without UBSan (`plain`, and `asan` where the
harness has it) has a line fact, `lines/<build>.tsv` beside `harness.yaml`. Its
first line names the `builds.<build>.sha256` that the facts pin. It holds each
sequence of the build's line table (`llvm-dwarfdump --debug-line` of the
build's unstripped binary) that has a row of one of the fuzz target's own
files: a file whose DWARF md5 checksum is the md5 of its copy under `source/`.
Each row of such a sequence gives its address, and its file and line when the
file is one of the fuzz target's own. A row of another file (an inlined header,
say) gives no file and no line. The end of each sequence has a row of its own.
An `asan` fact also gives the address of `__asan_handle_no_return`.

The statements part of `oft check` reads each line fact with the published
stripped binary (`tools/oft/binary_code.py`). It refuses the check for that
build when:

- the binary or the line fact is not the one the facts pin, or the build has
  no line fact;
- a row lies outside `.text`, or the rows of a sequence go back in address;
- a sequence does not start and end where one and the same frame record of the
  binary's `.eh_frame` starts and ends;
- no conditional branch whose row names the file of `where` and a line of the
  range has a target or a fall-through that reaches a trap instruction (`unimp`
  or `ebreak`), directly or through unconditional jumps and calls of
  `__asan_handle_no_return`. The row of a branch is the last row, of any file,
  at or before it in its sequence. A row with line 0 names no line.

A build with UBSan is left out of this part, because UBSan's own checks branch
to the same trap instructions. The `ubsan` and `asan-ubsan` builds have UBSan.
So does a `plain` or `asan` build when `deviation.sanitizer` gives it
`undefined` or `address+undefined`, because the recipe adds
`-fsanitize-trap=all` only with `-fsanitize=undefined`
([building.md](building.md#the-builds)). Such a build has no line fact, and
the statements part does not check it.

The evidence shows that the check's code is in the binary. It does not show
that each part of the check's condition is tested there. A part that the binary
does not test is one that the compiler proved true, for runs with no undefined
behaviour, as for a `live: true` check.

Only a release pull request records `live: code`. Its author writes the line
fact of each build without UBSan with `oft lines` (`tools/oft/README.md`), from
the build's unstripped binary and its `llvm-dwarfdump --debug-line` text.
Enrollment keeps both with the build's result for 30 days, and a build made
elsewhere is run again to make them. `oft lines` refuses an unstripped binary
whose `.text` is not that of the pinned stripped binary, and a fact whose
structure the tool check would refuse: each sequence must lie in `.text`, its
rows must not go back, and it must be one frame record of `.eh_frame`. The
tool check of each check's branch runs in `oft check`, not in `oft lines`.
`oft lines` leaves out a sequence whose rows are all outside `.text`: the
linker removed its code. A line fact is a fact: only a release pull request
changes it, and `oft lint` refuses one whose first line does not name its
build's pinned `sha256`.

`oft lint` checks the source part as far as a program can read it. Each
refusal says which item of the list above fails, and most refusals also give
the line where it fails. It refuses `live: code` on a check whose
`stops_with` is not `trap`. It refuses `live: true` on a trap check whose
range calls a macro defined as the source part says, because such a check
prints no text. For this refusal, a `#define` of a C keyword other than `do`,
`if` and `while` does not count: it does not change what the macro does. A
call above the macro's `#define` counts as such a call when an `#include`
stands above the call: the file that it reads can `#define` the macro first.
The statements part of `oft check` checks the binary part wherever a unit's
statements are checked: in CI, on the build cluster and in a check of record.

An enrollment's judge, the agent that writes each harness's checks, reads the
source and no binary, and does not set `live`. facts.py sets it for a new fuzz
target from the binaries, `true` or `unknown`, never `code`: a trap check that
prints no text has no text to trace, so it is `unknown`. A later enrollment of
the harness carries a fuzz target forward when each of its builds has the
SHA-256 that the facts pin. Such a fuzz target keeps its checks and its line
facts, `lines/`. A fuzz target whose binaries differ, or that has a build more
or less, is judged again and loses both: its checks are the judge's, with the
`live` that facts.py writes, and it has no line facts. A check that was `code`
is then `unknown` until its next release pull request writes the line facts and
records `code` again.

A check with `stops_with: exit` has two more fields:

- `exit_status`: the argument the source passes to `exit()`, as a C `int`, so
  `exit(-1)` is `-1` and `exit(256)` is `256`. It is what the source says, never
  an observed process status, which is one byte.
- `exit_reaches_guard`: `true` when the `exit()` runs during a call of the fuzz
  target, on the thread the driver calls, where the driver's guard ends the
  process with status 77 unless a handler registered after it ends the process
  first ("Failure handlers" below; [running.md](running.md), "What status 77
  needs"); `false` when it runs elsewhere, for example in
  `LLVMFuzzerInitialize`, where the status is the argument's low 8 bits;
  `unknown` when this was not read. A check that ends the process with
  `_exit`, `_Exit` or `quick_exit` is not `stops_with: exit`: the driver does
  not intercept those.

### Failure handlers

A failed check ends the process with the status `stops_with` gives only when
nothing in the binary takes over first. Code that installs one of these
handlers can end it with a status of its own, which can be one a halts
statement allows:

- a handler for `SIGABRT`, `SIGILL` or `SIGTRAP` that does not return (it calls
  `_exit`, `_Exit` or `exit`, or jumps out), installed at any time: it takes
  over `abort`, `assert` and `trap`;
- `std::set_terminate` with a handler that ends the process: it takes over
  `throw`;
- a Rust panic hook that does not call the hook it replaced: it takes over
  `panic`;
- an exit handler (`atexit`, `on_exit`, `__cxa_atexit`, or a C++ static object
  first built then) registered in `LLVMFuzzerInitialize` or during any call of
  the fuzz target, that itself ends the process (`_exit`, `_Exit`, `quick_exit`,
  `abort`, a jump out, or the `exit_group` system call): exit handlers run
  last-registered-first, so it runs before the driver's guard and takes over
  `exit`, on that call or on a later call in the same process.

Nothing takes over `raise`: the port's interpreter host ends the process with
`_exit` when a Python exception goes uncaught, so no exit handler runs, and no
signal is raised. A Python check still binds only when `failure_handlers` is
`none`, the same rule as every other stop.

`failure_handlers` records what was read about the whole of the code linked
into the binaries: the source copy, the library at its pinned commit with its
submodules and vendored code, the patches `project.yaml` applies, and every
other library the build links:

- `none`: all of it was read and has no such handler;
- `present`: some of it has one;
- `unknown`, or the field absent: not all of it was read.

[failure_handlers.tsv](../analyses/failure-handlers/failure_handlers.tsv)
gives, for each harness whose `failure_handlers` is `none`, what was read and
how ([README](../analyses/failure-handlers/README.md)).

A halts statement proves a check (`binds_checks`, computed in
`tools/oft/shapes.py`) only when the check is `live: true` or `live: code`, the
harness's `failure_handlers` is `none`, and, for `stops_with: exit`,
`exit_reaches_guard` is `true` and the statement's allowed statuses exclude 77.

### Classifiers

`classifiers.<build>` holds up to two programs for the pair of `plain` and the
sanitizer build `<build>`: `a`, about where the two originals agree, and `b`,
about where each build agrees with its original. Each is a static riscv64
(RV64G) Linux ELF that reads the same input file as the builds and exits 0 for
yes, 1 for no and 2 for maybe, and each is pinned as a build is: `file`
(`<harness>.classifier-<a or b>-<build>`), `bytes`, `sha256` and `segments`, or
`withheld` with none of them. Its image is `Images.classifier_<a or b>_<build>`,
and `Images.v` proves it well formed (`<id>_wf`), as it does each build, so no
statement about it can hold because it has no valid entry. The shapes of the
statements about classifiers are in
[theories/ClassifierShapes.v](../theories/ClassifierShapes.v); this release
names them. harness.yaml records no source for a classifier; where its
source is published is for the release that first publishes one. `oft lint`
refuses a classifier or an original that no statement names, a classifier
pair with neither `a` nor `b`, and an original whose `sha256` is not the one
the project's `unpatched.yaml` pins for that build; a statement whose
classifier or original is withheld must be withheld too, and for a reason one
of them is withheld for, as a statement of a withheld build must be. A
project that publishes a classifier or an original is held back whole while a
finding holds it (`facts.hold`).

### A statement

| field | meaning |
|---|---|
| `kind` | `halts`, `agreement`, `bound` (disagrees at most *b*), `decidability`, a classifier statement: `classifier-total`, `classifier-sound`, `classifier-maybe` or `classifier-bound` ([statements.md](statements.md#classifier-statements-_ca_total-_cb_total-_ca_sound-_cb_sound-_maybe_good-_maybe_diff-_bound_good-_bound_diff)), or `until-stopped`, a whole program's statement about runs that go on until something stops them ("An `until-stopped` statement", below) |
| `classifier` | classifier statements only: `a` or `b`, the program of `classifiers.<build>` it names |
| `originals` | `classifier-sound` only, required there: `unpatched` (name harness.yaml's `originals`) or `published` (name the published builds; allowed only where project.yaml gives `library.patch_count` 0 and lists no patches, and `source.modified` is false) |
| `builds` | the build it is about: for a pair statement, `plain` and the sanitizer build, and for an `until-stopped` statement, one build |
| `reading` | what the environment may refuse. `budget` (halts only): only what the process's state forces, for example a memory request past the budget or an open of a missing file. `may-fail`: every kind of call that LPS lets fail, at any time. `alloc-forced-only`: the same, except that a memory request fails only when the budget is spent or no address range is free. An `until-stopped` statement is read `may-fail` |
| `exits` | the allowed statuses of a halts statement. `any` allows every status. The explicit lists are `[0, 2]`, `[0, 2, 78]` for a harness that lists `rejects`, and `[0, 2, 3]` for a DSL fuzz target with entry `target_run` and reading `budget`. The last list covers inputs outside counting mode and requires a counting twin. Only that twin uses `count`, which allows 0 through 251 inclusive on inputs that request counting mode. |
| `budgets` | agreement only: `standard` (16 GiB for the plain build) or `asan` (2 GiB); absent when project.yaml `budgets.agrees` sets a pair for the statement's sanitizer |
| `abort` | agreement only: `signal` when `abort()` is read as death by SIGABRT rather than as a step that LPS does not interpret; the statement forbids it either way |
| `machine` | `rv64gc` when the process is told its machine has no vector unit |
| `twin` | how a second statement differs from its first. `any-exit` adds `_any_exit` to the name of a halts statement with the same build and reading and allows every status. `alloc-forced-only` adds `_alloc_forced_only` to the name of a `may-fail` agreement for the same build pair and changes its reading. `counting` adds `_counting` to the name of a halts statement with `exits: [0, 2, 3]` and covers inputs that request counting mode. Both halves are required. [Twins](statements.md#twins-build_halts_any_exit-build_agrees_alloc_forced_only-build_halts_counting) |
| `binds_checks` | halts only: whether a check of the harness that ends the process when it fails is excluded by this statement, so that a proof of the statement proves the check. A check binds only as "Failure handlers" above says. A whole program's statement takes none |
| `property` | `until-stopped` only, required there: the property of the model that the run's events meet, a definition of a module of the model's theory, `GatewayModel.<module>.<definition>` |
| `assumes` | `until-stopped` only: the parts of the trust base that the statement assumes, each the name of a `Definition` of the unit's `shape/TrustBase.v`. Absent for none |
| `also` | `until-stopped` only: the other conjuncts that the statement states, in order, each the name of a `Definition` of the unit's `shape/Shape.v`. Absent for none |
| `status` | the exported status; `proved`, `refuted` and `counterexample` are derived, never written |
| `basis`, `reason` | why a statement is suspected false (`basis` is always `reading`). A withdrawn statement also has a `reason` |
| `witness` | the run that shows a statement false (witnessed): the build, the input file (its bytes in hex, or its size and SHA-256), the memory request refused (which call, its position k in the run, counted as below, and its size; absent when nothing was refused), how the build ended (a signal, or an exit with a status the statement does not allow), and what ran it. A classifier statement takes no witness: a witness is a run of one build, which shows no classifier's answer. An `until-stopped` statement takes none either: a witness records how a run ends, and the statement reads the model's events of every first part of a run |
| `gap` | for a statement "blocked by the model" when the rest of its harness is not: the feature that LPS does not cover |
| `withheld` | why a withheld statement is withheld: `source-bundle` or `not-yet-published` |
| `instance` | one input on which every premise of the statement is to hold. A lemma `<statement>_instance` in `proofs/lib/Instances/<statement>.v` proves that the premises hold on it, and `oft check` checks that lemma. An instance with no lemma is recorded, not yet proved, and the harness README says so. `oft check` does not check the lemma of a `withheld` or `withdrawn` statement, so the harness README says that such an instance is not proved. Optional. A classifier statement and an `until-stopped` statement take none: their shapes have no instance form. No statement of a whole program takes one. It has these fields: `file` (the name of the input file in `proofs/provenance/evidence/instances/`), `sha256` (the SHA-256 of the file), `bytes` (the size of the file, from 0 to 67,108,863) and `path`. `path` is `refused-by-driver` when the driver exits with status 2 before it calls the harness, or `reaches-harness` when the driver calls the harness on the file. The input gives the program name and the input file name of the harness's `distribution` (`argv0` and `input_file`). When the harness has no `distribution`, the program name is the harness's name and the input file name is `input.bin` |
| `revision` | the statement's revision, 1 unless its meaning changed ([versioning.md](versioning.md)) |

A witness's position k counts only these calls of the run, in order:

- a `brk` that asks for new pages: its new break, rounded up to a page
  boundary, is above the old break rounded up the same way;
- an anonymous `mmap` without `MAP_FIXED` (`MAP_FIXED_NOREPLACE` counts);
- every `mremap`.

It does not count:

- `brk(NULL)`, which only reads the break;
- any other `brk` that asks for no new page: one whose new break rounds up to
  the same boundary as the old break, or one that shrinks the heap;
- a file `mmap`;
- a `MAP_FIXED` `mmap`, such as the `PROT_NONE` guard page that musl's
  allocator (mallocng) maps over the start of its heap.

So a count of every `brk` and `mmap` call gives another k. Each witness of
libarchive `libarchive_xar_fuzzer` refuses the 6th counted call. Before that
call, each run makes a `brk(NULL)` and a guard-page `mmap`: a count that takes
in both gives 8, and a count that takes in one of them gives 7. Those
witnesses were runs of the `plain` binary of `libarchive_xar_fuzzer` in
`libarchive-bin.tar.zst` of release v2026.10.0 (SHA-256
`36e020476d2f4b2c666d772aae7dcaa70c4336ab314bb3b4d18138c53ea0e30b`), built
before its fuzz harness was patched.

This list is the published definition of the count. It is the count of the tool
that recorded the witnesses: that tool's test takes every `brk` whose argument
is not NULL, it tests a call only when the call makes the emulator, qemu
10.0.11, map or remap memory, and qemu's `brk` maps memory only for a new page.

A witness is for a halts or an agreement statement only: one run cannot
refute a bound or a decidability statement. A witness that refuses a request
is for a `may-fail` statement only: under `budget` and `alloc-forced-only` a
memory request is refused only when the process's state forces it, which a
witness does not record. A witness that ends in an exit is for a halts
statement whose exit set leaves out its status. For either half of a counting
split, the witness gives its input bytes in `input_hex` so lint can check the
counting bit. `oft lint` refuses a witness from the other half.

### An `until-stopped` statement

A program such as a server runs until something stops it, so a halts
statement, which says that every run ends, does not hold of it. An
`until-stopped` statement says what each run does while it runs
([statements.md](statements.md#build_until_stopped_p)). Only a whole program
whose proof library names the model, `dev/gateway-model`, in its dependency
file `proofs/lib/dependencies.yaml` may hold one
([below](#a-whole-programs-proof-library)).

- `property` names a definition of the model, for example
  `GatewayModel.TraceProps.P_deadline`. Its first segment is `GatewayModel`,
  the theory of the model, and a module and a definition follow it. Rocq
  checks its type when `Statements.v` compiles.
- Each name of `assumes` is a `Definition` of the unit's `shape/TrustBase.v`.
- Each name of `also` is a `Definition` of the unit's `shape/Shape.v`.
- `builds` names one build, and `reading` is `may-fail`.
- It takes no `exits`, `budgets`, `abort`, `machine`, `twin`, `classifier`,
  `originals`, `binds_checks`, `instance` or `witness`.

Lint (its rule `schema`) refuses a statement that breaks one of these rules.
The name of the statement is `<build>_until_stopped_<p>`. `<p>` is the last
segment of `property`, without a leading `P_`, in lower case:
`GatewayModel.TraceProps.P_deadline` gives `plain_until_stopped_deadline`.

The shape of the statement is in the unit's shape files, the Rocq files
`shape/*.v` of its statement folder (`projects/<project>/<harness>/shape/`).
A person writes them. `Shape.v` defines `until_stopped`, the shape that each
statement applies, and each name of `also`. `TrustBase.v` defines each name
of `assumes`. A shape file is a fact (class `facts` in
[tools/oft/paths.py](../tools/oft/paths.py)), so only a release pull request
changes one. Lint (its rule `paths`) allows shape files only in a whole
program whose dependency file names the model, with or without an
`until-stopped` statement. Lint (its rule `proofs`) scans each shape file as
a proof file, so a shape file declares no axiom, writes no file, declares no
ML module and changes no load path. `oft check` compiles each shape file of
such a unit, also when no statement reads it. The build key of the unit holds
them, with the rest of its statement folder. The fingerprint of each
`until-stopped` statement hashes the code of each shape file of its unit and
of each `.v` file of the model's theories ([versioning.md](versioning.md)).

## `projects/<project>/<harness>/symbols/<build>.tsv`

The symbol fact of a published build. `oft symbols` writes it
([tools/oft/README.md](../tools/oft/README.md), `./oft symbols`), and
`oft generate` renders the build's module of `Symbols.v` from it. Its first
line names its revision and the SHA-256 of the stripped binary that
`harness.yaml` pins for the build. Then it has one row for each function, each
data object with a size and each allocated section of the build, in columns
that tabs separate.

- Revision 2 has eight columns: `name`, `kind` (`func`, `object` or
  `section`), `address`, `size`, `exact`, `masked`, `targets` and `lines`.
  The docstring of [tools/oft/symbols.py](../tools/oft/symbols.py) says what
  each one holds. A fuzz target's fact is of revision 2.
- Revision 4 adds a ninth column, `object`. A whole program's fact is of
  revision 4, and no other unit's fact is.

`object` is the object file of a function: the file of the input section that
holds the function's address in lld's link map of the build, which
`oft symbols --map` reads. The fact keeps the base name of the file and drops
its folders. An archive member is `<archive>(<member>)`, for example
`libcrypto.a(libcrypto-lib-bss_mem.o)`, and an object file is its base name,
for example `a.o`. A rebuild in another folder or with another sysroot moves
the folders, and it does not change these names. A data object and a section
have `-`. In a revision 4 fact, each function whose name another function of
the build has names its object file, and no two of them name one file. So
`Symbols.v` gives an identifier to each function whose name other functions
share ([proving.md](proving.md#what-a-proof-may-use)).

`oft generate` and lint (its rule `schema`) refuse a fact of revision 4 of a
fuzz target, a fact of an older revision of a whole program, and a revision 4
fact that does not tell two functions of one name apart. When the build of a
whole program has no line table, each function has `-` in `lines`.

## A whole program's proof library

A whole program's proof library is `projects/<project>/<harness>/proofs/lib/`
(`proofs/<project>/<harness>/lib/` in the old layout). Beside its Rocq files,
it may hold two files that a person writes. Each is class `contrib`, so a
proof pull request may change it.

`top-lemmas.txt` lists the top lemmas of the library. `oft check` compiles each
one and audits its axioms, whether the unit has statements or not
([checking.md](checking.md#a-whole-programs-top-lemmas)). For example:

    # the top lemmas of this library
    Closed.oss980_closed

- Each line names one lemma as `<module>.<lemma>`. The module is the path of
  a file of the library, with `.` for `/` and with no `.v`: `Closed` for
  `lib/Closed.v`, `Mem.Heap` for `lib/Mem/Heap.v`. That file defines the
  lemma.
- A line whose first character other than a blank is `#` is a comment. A
  blank line names nothing.
- Each line is UTF-8 text, each name has that form, and no name is in the
  list twice.
- An empty list names no lemma.

Lint (its rule `top-lemmas`) requires the list in a whole program's proof
library, and refuses it in a fuzz target's. A unit with no proof library needs
no list.

`dependencies.yaml` names the dependencies that the proofs of the unit read:

    schema: oss-fuzz-theorems/dependencies/1
    dependencies: [dev/gateway-model]

- The only dependency is `dev/gateway-model`, the model gateway's formal
  model. Its theory is `GatewayModel`, the Rocq files of
  `dev/gateway-model/theories/`. A closed table in code, `REGISTRY` of
  [tools/oft/dependencies.py](../tools/oft/dependencies.py), gives each path
  that the file may name.
- The file holds these two keys and nothing else, and it names no path twice.
- Only a whole program's library has one (lint's rule `dependencies`).

The proof library and the proofs of a unit whose file names the model get the
theory `GatewayModel`, and the build key of the unit holds
`dev/gateway-model/theories/`
([checking.md](checking.md#the-model-as-a-dependency)). Only such a unit may
hold shape files and `until-stopped` statements.

## `projects/<project>/<harness>/counterexamples/<statement>/expect.yaml`

The halts statement it refutes, the observed exit (and signal) of `input.bin`,
the control input that must exit with a status the statement allows, and a
note. For either half of a counting split, both files must belong to that half.
