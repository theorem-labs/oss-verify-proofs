# Licensing

## What we wrote

What this repository wrote is under the MIT licence ([LICENSE](../LICENSE)),
except the proof files of a project whose `project.yaml` says
`release: private` and whose folder holds a `NOTICE`: those that we wrote are
under that `NOTICE` and carry its two lines
([adding-a-proof.md](adding-a-proof.md), requirement 7).
That is the statements, `theories/`, `tools/`, the templates, `docs/`, the
distribution modules, the proofs that we wrote, and the build recipes (the
recipe archives that [release.yaml](../release.yaml) lists under `recipes`),
including the driver linked into every recipe-built binary (their `src/`). Each
recipe archive also carries some upstream files, which keep their own licences;
its `UPSTREAM-CARRIED.tsv` lists them. A port-built binary instead links the
driver in the OSS Verify port's `infra/base-builder/driver/`. Each of its files
says `SPDX-License-Identifier: MIT OR Apache-2.0`, and its source is in that
project's port archive; a Rust port-built binary also links the port's adapter
crate, `infra/base-builder/rust/oft-rust-rt/` (`Apache-2.0`), and a Python
port-built binary the port's interpreter host and `atheris` stand-in,
`infra/base-builder/python/` (`Apache-2.0`). A contribution is
under the MIT licence, apart from files made from the proofs below, which keep
their licence. The copies of three writing skills under `.github/review/skills/`
keep the licences of their sources: `ce-noslop` and `asd-ste100` are under the
MIT licence, whose text is the `LICENSE` file beside each, and
`write-to-maintainer` is Theorem Labs' text from theorem-labs/oss-verify, under
that repository's licence (Apache-2.0).

## Proofs made from Anthropic's proofs

We made some proofs from proofs that Anthropic wrote and licensed under the
Apache License 2.0 or the MIT licence, at the recipient's option, and adapted
them for this release ([origin.md](origin.md)). These files remain under
Apache-2.0 OR MIT:

- Each such file keeps its licence lines, and a file that we or a contributor
  changed has one more line under them that says so
  ([adding-a-proof.md](adding-a-proof.md), requirement 7). A file that restates
  the instruction words of a program, or holds data computed from one, begins
  with a one-line comment that says so instead of Anthropic's header; the
  program's code in it keeps the program's licences.
- The licence texts are
  [LICENSES/anthropic-proofs-LICENSE](../LICENSES/anthropic-proofs-LICENSE)
  (Apache License 2.0) and
  [LICENSES/anthropic-proofs-LICENSE-MIT](../LICENSES/anthropic-proofs-LICENSE-MIT)
  (MIT), and the notices that came with the proofs are
  [LICENSES/anthropic-proofs-NOTICE](../LICENSES/anthropic-proofs-NOTICE).
  These three files are copies, byte for byte, of the ones that came with the
  proofs.
- The build record of each such proof,
  `projects/<project>/<harness>/proofs/provenance/PROVENANCE.md`, names these
  three files as the licence texts of its Anthropic-licensed files.

## Proofs from other projects

Some proof files come from another project's proofs and keep that project's
licence. Each is a row of
[tools/oft/third-party-proofs.yaml](../tools/oft/third-party-proofs.yaml),
which pins its bytes by their SHA-256 and names the repository and commit it
came from, and `oft lint` accepts such a file only while its bytes are the
pinned ones ([adding-a-proof.md](adding-a-proof.md), requirement 7). Each
keeps its upstream author's notice and the line
`SPDX-License-Identifier: LGPL-2.1-or-later`, and a file that we changed has
one more line under them that says so.

- The files of the Huffman library that the table lists for the proofs of
  `zlib/compress_fuzzer` come from coq-community/huffman and are under
  LGPL-2.1-or-later. They come into the tree with their licence file,
  `LICENSES/coq-community-huffman-LICENSE`, a copy, byte for byte, of the
  `LICENSE` of that repository. [NOTICE](../NOTICE) and the
  [README](../README.md#licence) name these files, their licence and its text.

## Harness copies and binaries

Files under `projects/*/*/source/` are copies of fuzz targets exactly as they
were built, and keep their upstream licences. Each `harness.yaml` names the
licence under `source.licence`, or gives `NOASSERTION` where it is not recorded
yet. A harness with no `source/` directory has no copy under `projects/` yet;
the files it was built from are in the project's recipe archive
(`targets/<target>/`) or in the project's source archive.

A binary is a combined work under the licences of everything linked into it:
the library and its dependencies, the harness, the C library (musl, MIT), the
compiler's runtime libraries (Apache-2.0 WITH LLVM-exception), the patches of
[static-asan](https://github.com/theorem-labs/static-asan) to the sanitizer
runtime and to musl (MIT), and a driver: a recipe-built binary links this
repository's driver (MIT), a port-built binary the OSS Verify port's driver
(`MIT OR Apache-2.0`). A Rust binary also holds the Rust standard library and
the crates its fuzz target uses. The standard library's own crates are
`MIT OR Apache-2.0`, its `compiler_builtins` crate is
`MIT AND Apache-2.0 WITH LLVM-exception AND (MIT OR Apache-2.0)`, and the
crates it vendors keep their own licences (for example `memchr`,
`Unlicense OR MIT`, and `miniz_oxide`, `MIT OR Zlib OR Apache-2.0`), as each
crate's `Cargo.toml` states; a Rust harness's build record lists each one. A
licence that the Rust toolchain gives to one file of a crate adds to the
licence that the crate's `Cargo.toml` states, when the build compiles that
file. For example, the toolchain's `COPYRIGHT-library.html` gives
`core/src/unicode/unicode_data.rs` the licence `Unicode-3.0`. Thus the build
record gives `core` the licence `(MIT OR Apache-2.0) AND Unicode-3.0`, with
the `Unicode-3.0` text. The record does not examine each binary for code of
that file.
A Python binary holds CPython 3.11.13 (`Python-2.0`) with the third-party code
CPython incorporates (for example its copies of expat, `MIT`, and libmpdec,
`BSD-2-Clause`), the standard-library modules its fuzz target imports, as
bytecode, and the build image's libraries that CPython's built-in modules link
(for example zlib); a Python harness's build record lists each one. Each
project's binary archive, `<project>-bin.tar.zst`, carries the licence files of
every component compiled into its binaries, copied verbatim, as
`LICENSES/<component>/<file>`; `./oft fetch` unpacks them to
`projects/<project>/bin/LICENSES/`. Each proof's build record also lists these
components with their licence texts. No `harness.yaml` records the combined
licence of its binaries yet (`licence: NOASSERTION`).
The upstream licence file of each library of the build image whose source is
not in the release's `sysroot-src.tar.zst` is copied, byte for byte, into the
build record of each fuzz target that needs it, from the upstream source that
the record names. Each copy is under its own licence.

The same holds for the classifiers and the originals a harness publishes
(harness.yaml `classifiers`, `originals`; [facts.md](facts.md#classifiers)).
An original is a build of the same recipe without the patches, so it links
what its build links. A classifier is a static program of this repository
that links the C library and the compiler's runtime libraries, under the
licences above. Both go into the project's binary archive with the builds, and
the copyleft rule below applies to a harness as soon as it publishes any of
them. [NOTICE](../NOTICE) and the [README](../README.md#licence) say this of
them in one sentence. While a harness publishes a classifier or an original,
`oft lint` refuses a tree whose NOTICE does not hold that sentence
(`NOTICE_IMAGES` in [tools/oft/lint.py](../tools/oft/lint.py), rule
`licence`).

In Theorem Labs' internal repository, `tools/enroll/facts-tree.sh` packs an
enrolled project's binary archive again after `facts.py` writes the build
records (`tools/enroll/assets.py licences`, `repack`). The archive then holds
each licence text that the build records of its fuzz targets name, at
`LICENSES/<component>/<record file name>`, with the record's bytes
(`licence_set`). It holds no other `LICENSES/` member. `component_name` gives
the `<component>` name of each licence component of a record, by the first of
these rules that applies:

- The library takes the project's name, which is its `component`.
- A component that names no text takes its `component` text, with each run of
  characters outside `[A-Za-z0-9._+-]` made one `-` and the ends trimmed.
- A component whose texts all map to one name of `FIXED_TEXTS` takes that
  name: `musl`, `llvm`, `static-asan`, `oss-verify`, `go` or `oss-fuzz`.
- Any other component takes the longest common prefix of its texts' names,
  counted in `-`-separated tokens. A component of one text takes all the
  tokens of the text's name but the last. When that prefix rule gives an empty
  name (texts that share no first token, or one text whose name is one token),
  the component takes its `component` text made a name, as for a component
  that names no text.

Components with texts that get one name share one folder. A text that
components of two names share is in the folder of each. `licence_set` stops
the step when a component with no text and a component with texts get one
name. It also stops the step on a name outside the licence rule's pattern
`[A-Za-z0-9][A-Za-z0-9._+-]*`, and on one text name with two contents in two
records.

A record component that names no text gets no folder. Its row of
`tools/publish/licence-components-bin.tsv` has an empty `licence_files`
(`licence_rows`), so the licence rule (R11, `tools/publish/plan.py`
`licence_files_check`) refuses the archive. The one check of a binary archive
(`tools/enroll/ci/archive_check.py check`) runs that rule on the archive,
beside the member rule, in three places: the facts job on the new archive,
`tools/enroll/upload` before any upload, and the `archive_check` job of a pull
request that changes an input of the check. A failure of the licence rule
stops each of them for a public project. A person then supplies a licence text
in the judgement (`licence_texts`, or the `texts` of an `extra_components`
entry), or marks the project `release: private`.

The archive holds only the folders of the fuzz targets that `project.yaml`
lists as `included` and that are not held (`pack_bin`). Each component has its
own folder, as in Buildroot (`legal-info/licenses/<package>/`) and in Yocto
(`deploy/licenses/<recipe>/`). As in both, each component is declared, here in
the build record of each harness, and is not read from the link.

## Source captured as test data

The tests of the OSS Verify stream's tools keep some files of other
repositories as test data under `dev/stream/`: for example, libreac's source
files and its `LICENSE` that the test of the join of source lines reads, in
`dev/stream/tests/data/captured/join/`. Each such file keeps its upstream
licence and its bytes. A `-cmd.txt` file beside it names the repository it
came from, the commit, its path there, its git blob id and its licence. No
release carries these files: `oft release-tree` removes `dev/stream/` whole
before a release is cut (`INTERNAL` in
[tools/oft/release_tree.py](../tools/oft/release_tree.py)).

## Copyleft binaries

A binary under a GPL or LGPL licence is attached to a release only together
with its complete corresponding source: every module linked into it, the
permissive ones included ([reproducing.md](reproducing.md) lists the archives).
A binary counts as GPL or LGPL when one of these is under such a licence: the
binary's own licence, its library's, its harness source's, or a library that it
links from the build image (release.yaml's `image_libraries` records those). A
choice such as `MIT OR GPL-2.0` does not count. The source takes the project's
source archive and manifest, then, for a recipe-built project, the build recipe
its binary archive names, or, for a port-built one, the project's `assets.port`
archive. The port archive contains the port's driver source as well as its
build files. For a fuzz target whose `harness.yaml` says `source.modified:
true`, the source also takes its `source/` copy: the fuzz harness as Theorem
Labs changed it, which its binaries are built from. A project whose binaries
wait for that source says so on its page, and their statements are withheld
until then. Two parts are not in this release: the Dockerfile that adds the
libraries of the builder image, and the source of the Alpine packages that the
toolchain build installs ([reproducing.md](reproducing.md)).

This project is not affiliated with or endorsed by Google or the OSS-Fuzz
project. See [NOTICE](../NOTICE).

A Go binary is the exception to the list above: it holds no C library, no
compiler runtime and not the port's C driver. It is the library and the Go
modules its fuzz target uses (each under its own licence, pinned by the port's
`go.lock`), the harness, Go 1.27.1's standard library and runtime
(`BSD-3-Clause`), and the port's patches to that runtime and its Go driver,
which Theorem Labs, PBC wrote under the MIT licence (each Go harness's build
record lists them). They come from the port's Go toolchain image, not from the
port archive, so for a Go binary the port archive does not hold the driver's
source; a Go binary under a GPL or LGPL licence waits until a release attaches
that source too.
