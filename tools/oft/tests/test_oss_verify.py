"""OSS Verify-built fuzz targets and projects absent from OSS-Fuzz."""
import os
import unittest

from oft import lint, yamlio
from oft.tests.helpers import FIXTURE_RECIPE, build_record, older_shape, tree

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = (
    "/dune-project",
    "/projects",
    "/release.yaml",
    "/tools/oft",
    "/tools/oft/README.md",
    "/tools/oft/lint-exceptions.yaml",
    ".",
    "README.md",
)


PORT = {
    "repository": "theorem-labs/oss-verify",
    "commit": "d" * 40,
    "path": "projects/standin",
}


PORT_ASSET = {
    "release": "v2026.11.0",
    "file": "standin-port.tar.zst",
    "bytes": 1000,
    "sha256": "9" * 64,
}

# the stand-in project's archives, as its project.yaml pins them (add_standin)
STANDIN_ASSETS = {
    "bin": {"release": "v2026.11.0", "file": "standin-bin.tar.zst", "bytes": 1000, "sha256": "e" * 64},
    "src": {"release": "v2026.11.0", "file": "standin-src.tar.zst", "bytes": 1000, "sha256": "f" * 64},
    "src_manifest": {"release": "v2026.11.0", "file": "standin-src.MANIFEST.tsv", "bytes": 1000, "sha256": "0" * 64},
    "port": PORT_ASSET,
}

def add_standin(t, port=True):
    """Add a standalone OSS Verify-built stand-in project (a name no real project has), built like GNU make, to a fixture copy."""
    release = t.yaml("release.yaml")
    release["counts"]["projects"] += 1
    release["counts"]["available"] += 1
    release["counts"]["harnesses"] += 1
    release["counts"]["binaries"] += 1
    t.put_yaml("release.yaml", release)
    build = {
        "system": "make",
        "clang": "20.1.8",
        "builder": release["images"]["builder"][0],
    }
    if port:
        build["oss_verify"] = PORT
    t.put_yaml("projects/standin/project.yaml", {
        "schema": "oss-fuzz-theorems/project/1",
        "project": "standin",
        "description": "A build automation tool",
        "homepage": "https://www.gnu.org/software/make/",
        "language": "c",
        "status": "available",
        "library": {
            "name": "GNU make",
            "repository": "https://git.savannah.gnu.org/git/make.git",
            "commit": "a" * 40,
            "version": "4.4",
            "licence": "GPL-3.0-or-later",
        },
        "harnesses": [{"name": "standin_eval_fuzzer", "status": "included", "origin": "oss-verify"}],
        "assets": STANDIN_ASSETS,
        "build": build,
    })
    t.put_yaml("projects/standin/standin_eval_fuzzer/harness.yaml", {
        "schema": "oss-fuzz-theorems/harness/1",
        "project": "standin",
        "harness": "standin_eval_fuzzer",
        "rocq": "OssFuzzTheorems.standin.standin_eval_fuzzer",
        "origin": "oss-verify",
        "summary": "Evaluates an input makefile.",
        "entry": "LLVMFuzzerTestOneInput",
        "source": {
            "files": ["source/standin_eval_fuzzer.c"],
            "from": {"repository": "theorem-labs/oss-verify", "commit": "d" * 40,
                     "path": "projects/standin/standin_eval_fuzzer.c"},
            "modified": True,
            "licence": "GPL-3.0-or-later",
        },
        "library": {
            "repository": "https://git.savannah.gnu.org/git/make.git",
            "commit": "a" * 40,
            "version": "4.4",
            "licence": "GPL-3.0-or-later",
        },
        "modifications": ["The release driver passes the input file to the fuzz target."],
        "builds": {
            "plain": {"file": "standin_eval_fuzzer.plain", "bytes": 1000, "sha256": "1" * 64,
                      "segments": [1]},
        },
        "licence": "GPL-3.0-or-later",
        "checks": [],
        "statements": {
            "plain_halts": {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2],
                            "status": "open"},
        },
    })
    t.write("projects/standin/standin_eval_fuzzer/source/standin_eval_fuzzer.c", "int LLVMFuzzerTestOneInput(void) { return 0; }\n")


def add_json_oss_verify_target(t):
    """Add a target OSS Verify builds alongside an OSS-Fuzz project target."""
    release = t.yaml("release.yaml")
    release["counts"]["harnesses"] += 1
    release["counts"]["binaries"] += 1
    t.put_yaml("release.yaml", release)
    project = t.yaml("projects/json/project.yaml")
    project["harnesses"].append({"name": "fuzz-extra", "status": "included", "origin": "oss-verify"})
    project["build"]["oss_verify"] = dict(PORT, path="projects/json")
    del project["assets"]["bin"]["recipe"]   # the port built the archive, and no recipe
    project["assets"].update({
        "src": {"release": "v2026.11.0", "file": "json-src.tar.zst", "bytes": 1000, "sha256": "3" * 64},
        "src_manifest": {"release": "v2026.11.0", "file": "json-src.MANIFEST.tsv", "bytes": 1000,
                         "sha256": "4" * 64},
        "port": dict(PORT_ASSET, file="json-port.tar.zst"),
    })
    t.put_yaml("projects/json/project.yaml", project)
    t.put_yaml("projects/json/fuzz-extra/harness.yaml", {
        "schema": "oss-fuzz-theorems/harness/1",
        "project": "json",
        "harness": "fuzz-extra",
        "rocq": "OssFuzzTheorems.json.fuzz_extra",
        "origin": "oss-verify",
        "summary": "Exercises an additional parser entry point.",
        "entry": "LLVMFuzzerTestOneInput",
        "source": {
            "files": ["source/fuzz-extra.c"],
            "from": {"repository": "https://github.com/nlohmann/json", "commit": "9" * 40,
                     "path": "test/fuzz-extra.c"},
            "modified": False,
            "licence": "MIT",
        },
        "library": {"repository": "https://github.com/nlohmann/json", "commit": "9" * 40, "licence": "MIT"},
        "modifications": [],
        "builds": {
            "plain": {"file": "fuzz-extra.plain", "bytes": 1000, "sha256": "2" * 64, "segments": [1]},
        },
        "licence": "MIT",
        "checks": [],
        "statements": {
            "plain_halts": {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2],
                            "status": "open"},
        },
    })
    t.write("projects/json/fuzz-extra/source/fuzz-extra.c", "int LLVMFuzzerTestOneInput(void) { return 0; }\n")


def add_sqlpage(t):
    """Add a Rust project OSS-Fuzz does not have, whose own fuzz target (origin upstream) the port builds, as
    SQLPage's sql_file is: a plain and a UBSan build, one halts and one agreement statement."""
    release = t.yaml("release.yaml")
    release["counts"]["projects"] += 1
    release["counts"]["available"] += 1
    release["counts"]["harnesses"] += 1
    release["counts"]["binaries"] += 2
    t.put_yaml("release.yaml", release)
    repo, commit = "https://github.com/sqlpage/SQLPage", "b" * 40
    t.put_yaml("projects/sqlpage/project.yaml", {
        "schema": "oss-fuzz-theorems/project/1",
        "project": "sqlpage",
        "description": "A web server that runs applications written as SQL files",
        "homepage": "https://sql-page.com/",
        "language": "rust",
        "status": "available",
        "library": {"name": "SQLPage", "repository": repo, "commit": commit, "version": "0.47.0", "licence": "MIT"},
        "harnesses": [{"name": "sql_file", "status": "included", "origin": "upstream"}],
        "assets": {
            "bin": {"release": "v2026.11.0", "file": "sqlpage-bin.tar.zst", "bytes": 1000, "sha256": "5" * 64},
            "src": {"release": "v2026.11.0", "file": "sqlpage-src.tar.zst", "bytes": 1000, "sha256": "6" * 64},
            "src_manifest": {"release": "v2026.11.0", "file": "sqlpage-src.MANIFEST.tsv", "bytes": 1000,
                             "sha256": "7" * 64},
            "port": dict(PORT_ASSET, file="sqlpage-port.tar.zst"),
        },
        "build": {"system": "cargo", "clang": "20.1.8", "builder": release["images"]["builder"][0],
                  "oss_verify": dict(PORT, path="projects/sqlpage")},
    })
    t.put_yaml("projects/sqlpage/sql_file/harness.yaml", {
        "schema": "oss-fuzz-theorems/harness/1",
        "project": "sqlpage",
        "harness": "sql_file",
        "rocq": "OssFuzzTheorems.sqlpage.sql_file",
        "origin": "upstream",
        "summary": "Compiles the payload as a SQLPage SQL file for the database its first byte picks.",
        "entry": "LLVMFuzzerTestOneInput",
        "source": {
            "files": ["source/sql_file.rs"],
            "from": {"repository": repo, "commit": commit, "path": "fuzz/fuzz_targets/sql_file.rs"},
            "modified": False,
            "licence": "MIT",
        },
        "library": {"repository": repo, "commit": commit, "version": "0.47.0", "licence": "MIT"},
        "modifications": ["The fuzz target is linked as a static library with the driver, not with libFuzzer."],
        "builds": {
            "plain": {"file": "sql_file.plain", "bytes": 1000, "sha256": "8" * 64, "segments": [1]},
            "ubsan": {"file": "sql_file.ubsan", "bytes": 1000, "sha256": "9" * 64, "segments": [1]},
        },
        "licence": "NOASSERTION",
        "checks": [],
        "statements": {
            "plain_halts": {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2],
                            "status": "open"},
            "ubsan_agrees": {"kind": "agreement", "builds": ["plain", "ubsan"], "reading": "alloc-forced-only",
                             "budgets": "standard", "status": "open"},
        },
    })
    t.write("projects/sqlpage/sql_file/source/sql_file.rs", "fuzz_target!(|data: &[u8]| {});\n")


def add_python_target(t):
    """Add a Python project OSS-Fuzz does not have, whose fuzz target OSS Verify builds (origin oss-verify): four
    builds, a check that raises, a halts statement and three alloc-forced-only agreement statements."""
    release = t.yaml("release.yaml")
    release["counts"]["projects"] += 1
    release["counts"]["available"] += 1
    release["counts"]["harnesses"] += 1
    release["counts"]["binaries"] += 4
    t.put_yaml("release.yaml", release)
    repo, commit = "https://github.com/example/pyhtml", "c" * 40
    t.put_yaml("projects/pyhtml/project.yaml", {
        "schema": "oss-fuzz-theorems/project/1",
        "project": "pyhtml",
        "description": "A Python library that turns HTML into text",
        "homepage": "https://github.com/example/pyhtml",
        "language": "python",
        "status": "available",
        "library": {"name": "pyhtml", "repository": repo, "commit": commit, "version": "1.0.0", "licence": "MIT"},
        "harnesses": [{"name": "fuzz_html", "status": "included", "origin": "oss-verify"}],
        "assets": {
            "bin": {"release": "v2026.11.0", "file": "pyhtml-bin.tar.zst", "bytes": 1000, "sha256": "5" * 64},
            "src": {"release": "v2026.11.0", "file": "pyhtml-src.tar.zst", "bytes": 1000, "sha256": "6" * 64},
            "src_manifest": {"release": "v2026.11.0", "file": "pyhtml-src.MANIFEST.tsv", "bytes": 1000,
                             "sha256": "7" * 64},
            "port": dict(PORT_ASSET, file="pyhtml-port.tar.zst"),
        },
        "build": {"system": "custom", "clang": "20.1.8", "builder": release["images"]["builder"][0],
                  "oss_verify": dict(PORT, path="projects/pyhtml")},
    })
    t.put_yaml("projects/pyhtml/fuzz_html/harness.yaml", {
        "schema": "oss-fuzz-theorems/harness/1",
        "project": "pyhtml",
        "harness": "fuzz_html",
        "rocq": "OssFuzzTheorems.pyhtml.fuzz_html",
        "origin": "oss-verify",
        "summary": "Turns the payload into text with the library's HTML tokenizer.",
        "entry": "LLVMFuzzerTestOneInput",
        "source": {
            "files": ["source/fuzz_html.py"],
            "from": {"repository": "theorem-labs/oss-verify", "commit": "d" * 40,
                     "path": "projects/pyhtml/fuzz_html.py"},
            "modified": False,
            "licence": "Apache-2.0",
        },
        "library": {"repository": repo, "commit": commit, "version": "1.0.0", "licence": "MIT"},
        "modifications": ["The harness runs in a static CPython linked with the driver, not under atheris."],
        "failure_handlers": "none",
        "builds": {
            "plain": {"file": "fuzz_html.plain", "bytes": 1000, "sha256": "8" * 64, "segments": [1]},
            "ubsan": {"file": "fuzz_html.ubsan", "bytes": 1000, "sha256": "9" * 64, "segments": [1]},
            "asan": {"file": "fuzz_html.asan", "bytes": 1000, "sha256": "a" * 64, "segments": [1]},
            "asan-ubsan": {"file": "fuzz_html.asan-ubsan", "bytes": 1000, "sha256": "b" * 64, "segments": [1]},
        },
        "licence": "NOASSERTION",
        "checks": [{"kind": "invariant", "strength": "full", "stops_with": "raise", "live": True,
                    "where": "source/fuzz_html.py:2", "what": "The text comes back unchanged."}],
        "statements": {
            "plain_halts": {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2],
                            "binds_checks": True, "status": "open"},
            "asan_agrees": {"kind": "agreement", "builds": ["plain", "asan"], "reading": "alloc-forced-only",
                            "budgets": "asan", "status": "open"},
            "ubsan_agrees": {"kind": "agreement", "builds": ["plain", "ubsan"], "reading": "alloc-forced-only",
                             "budgets": "standard", "status": "open"},
            "asan_ubsan_agrees": {"kind": "agreement", "builds": ["plain", "asan-ubsan"],
                                  "reading": "alloc-forced-only", "budgets": "asan", "status": "open"},
        },
    })
    t.write("projects/pyhtml/fuzz_html/source/fuzz_html.py",
            "def TestOneInput(data):\n    _check(text(data) == text(data), \"P1: changed\")\n")


# the port's Go toolchain image, its row in the port's infra/toolchains.tsv
GO_IMAGE = ("ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain-go@"
            "sha256:bb18d9228adb8ffc003ab49c0ae39b485da9814d583f2c53324b95d69ebe54a8")


def add_go_target(t):
    """Add a Go project OSS-Fuzz does not have, whose fuzz target OSS Verify builds (origin oss-verify), as go-yaml's
    FuzzDecode is: the plain build only, a check that ends with t.Fatal, and one halts statement with exits {0, 2}."""
    release = t.yaml("release.yaml")
    release["counts"]["projects"] += 1
    release["counts"]["available"] += 1
    release["counts"]["harnesses"] += 1
    release["counts"]["binaries"] += 1
    release["images"]["builder"].append(GO_IMAGE)
    t.put_yaml("release.yaml", release)
    repo, commit = "https://github.com/example/goyaml", "e" * 40
    t.put_yaml("projects/goyaml/project.yaml", {
        "schema": "oss-fuzz-theorems/project/1",
        "project": "goyaml",
        "description": "A YAML library for Go",
        "homepage": "https://github.com/example/goyaml",
        "language": "go",
        "status": "available",
        "library": {"name": "goyaml", "repository": repo, "commit": commit, "version": "3.0.5", "licence": "MIT"},
        "harnesses": [{"name": "fuzz_decode", "status": "included", "origin": "oss-verify"}],
        "assets": {
            "bin": {"release": "v2026.11.0", "file": "goyaml-bin.tar.zst", "bytes": 1000, "sha256": "5" * 64},
            "src": {"release": "v2026.11.0", "file": "goyaml-src.tar.zst", "bytes": 1000, "sha256": "6" * 64},
            "src_manifest": {"release": "v2026.11.0", "file": "goyaml-src.MANIFEST.tsv", "bytes": 1000,
                             "sha256": "7" * 64},
            "port": dict(PORT_ASSET, file="goyaml-port.tar.zst"),
        },
        "build": {"system": "go", "go": "1.27.1", "builder": GO_IMAGE,
                  "oss_verify": dict(PORT, path="projects/goyaml")},
    })
    t.put_yaml("projects/goyaml/fuzz_decode/harness.yaml", {
        "schema": "oss-fuzz-theorems/harness/1",
        "project": "goyaml",
        "harness": "fuzz_decode",
        "rocq": "OssFuzzTheorems.goyaml.fuzz_decode",
        "origin": "oss-verify",
        "summary": "Decodes the payload as YAML and fails when a decoded value does not encode again.",
        "entry": "FuzzDecode",
        "source": {
            "files": ["source/fuzz_test.go"],
            "from": {"repository": "theorem-labs/oss-verify", "commit": "d" * 40,
                     "path": "projects/goyaml/fuzz_test.go"},
            "modified": False,
            "licence": "Apache-2.0",
        },
        "library": {"repository": repo, "commit": commit, "version": "3.0.5", "licence": "MIT"},
        "modifications": ["The fuzz test runs under the port's patched Go runtime and Go driver, not libFuzzer."],
        "failure_handlers": "none",
        "builds": {
            "plain": {"file": "fuzz_decode.plain", "bytes": 1000, "sha256": "8" * 64, "segments": [1]},
        },
        "licence": "NOASSERTION",
        "checks": [{"kind": "roundtrip", "strength": "partial", "stops_with": "fail", "live": True,
                    "where": "source/fuzz_test.go:3", "what": "A decoded value encodes again."}],
        "statements": {
            "plain_halts": {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2],
                            "binds_checks": True, "status": "open"},
        },
    })
    t.write("projects/goyaml/fuzz_decode/source/fuzz_test.go",
            "func FuzzDecode(f *testing.F) {\n\tf.Fuzz(func(t *testing.T, b []byte) {\n"
            "\t\tif err := check(b); err != nil { t.Fatal(err) }\n\t})\n}\n")


# a port-built build record in the shape docs/adding-a-proof.md gives: the port's project directory and the
# tools/check manifest under port/, in place of recipe/.  The port's project has no build patches, so its directory has
# no series, as in oss-verify (docs/project-yaml.md: `*.patch` and `series` are optional).  Its PROVENANCE.yaml names
# the stand-in's archives as its project.yaml pins them, which every lint compares (lint.check_records_every_lint)
MAKE_RECORD = {
    "PROVENANCE.yaml": "schema: x\n" + yamlio.dump({
        "binary_asset": {k: STANDIN_ASSETS["bin"][k] for k in lint.PIN},
        "source_asset": {k: {f: STANDIN_ASSETS[k][f] for f in lint.PIN} for k in ("src", "src_manifest")}}),
    "PROVENANCE.md": "# Build record\n",
    "port/manifest.yaml": "project: standin\n",
    "port/projects/standin/Dockerfile": "RUN fetch-commit $SRC/standin\n",
    "port/projects/standin/build.sh": "make\n",
    "port/projects/standin/sources": "git\tgnulib\thttps://github.com/coreutils/gnulib\t" + "2" * 40 + "\n",
    "LICENSES/standin-COPYING": "GPL\n",
}


def add_record(t, project, harness, files):
    """Write a build record under proofs/<project>/<harness>/provenance/."""
    for rel, text in files.items():
        t.write("proofs/%s/%s/provenance/%s" % (project, harness, rel), text)


class ProjectsOwnTargets(unittest.TestCase):
    """A project OSS-Fuzz does not have, whose own fuzz target (origin upstream) the port builds: SQLPage's case."""

    def render(self, statements=None, asan=False):
        with tree(render=False) as t:
            add_sqlpage(t)
            if asan:            # an ASan build too, as SQLPage's sql_file has
                release = t.yaml("release.yaml")
                release["counts"]["binaries"] += 1
                t.put_yaml("release.yaml", release)
                harness = t.yaml("projects/sqlpage/sql_file/harness.yaml")
                harness["builds"]["asan"] = {"file": "sql_file.asan", "bytes": 1000, "sha256": "a" * 64,
                                             "segments": [1]}
                t.put_yaml("projects/sqlpage/sql_file/harness.yaml", harness)
            if statements:
                harness = t.yaml("projects/sqlpage/sql_file/harness.yaml")
                harness["statements"].update(statements)
                t.put_yaml("projects/sqlpage/sql_file/harness.yaml", harness)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            return {rel: t.read(rel) for rel in (
                "projects/sqlpage/README.md", "projects/sqlpage/sql_file/README.md",
                "projects/sqlpage/sql_file/Statements.v", "projects/json/fuzzer-parse_bjdata/Statements.v",
                "projects/json/fuzzer-parse_bjdata/README.md", "projects/zlib/checksum_fuzzer/README.md",
                "projects/json/README.md", "index/projects.tsv", "index/STATUS.md")}

    def test_a_rust_ub_check_is_stated_as_an_exit_with_status_79(self):
        pages = self.render({"ubsan_halts": {"kind": "halts", "builds": ["ubsan"], "reading": "budget",
                                             "exits": [0, 2], "status": "open"}})
        rust = " ".join(pages["projects/sqlpage/sql_file/Statements.v"].split())
        self.assertIn("rustc's UB checks (status 79)", rust)
        self.assertIn("A failed rustc UB check writes its source location on standard error and exits with status "
                      "79, which is not allowed", rust)
        self.assertIn("a line the plain build, which makes no such check, does not write at that point", rust)
        self.assertNotIn("never writes", rust)
        for wrong in ("(they abort)", "A failed UB check aborts", "rustc UB check aborts"):
            self.assertNotIn(wrong, rust)


class PythonTargets(unittest.TestCase):
    """A Python project OSS-Fuzz does not have, whose fuzz target OSS Verify builds."""

    def render(self):
        with tree(render=False) as t:
            add_python_target(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            return {rel: " ".join(t.read(rel).split()) for rel in (
                "projects/pyhtml/README.md", "projects/pyhtml/fuzz_html/README.md",
                "projects/pyhtml/fuzz_html/Statements.v", "projects/json/fuzzer-parse_bjdata/Statements.v",
                "projects/json/README.md")}

    @staticmethod
    def doc(statements, name):
        at = statements.index("Definition %s " % name)
        return statements[statements.rindex("(**", 0, at):at]

    def test_a_check_that_raises_exits_with_status_79_and_binds_a_statement_that_excludes_it(self):
        pages = self.render()
        python = pages["projects/pyhtml/fuzz_html/Statements.v"]
        self.assertIn("[an uncaught Python exception (status 79); confirmed in the binary]", python)
        self.assertIn("an uncaught Python exception (status 79); confirmed in the binary.",
                      pages["projects/pyhtml/fuzz_html/README.md"])
        self.assertIn("Check (a) ends the process when it fails", self.doc(python, "plain_halts"))


class GoTargets(unittest.TestCase):
    """A Go project OSS-Fuzz does not have, whose fuzz target OSS Verify builds: go-yaml's case."""
    PAGES = ("projects/goyaml/README.md", "projects/goyaml/fuzz_decode/README.md",
             "projects/goyaml/fuzz_decode/Statements.v", "projects/json/fuzzer-parse_bjdata/Statements.v",
             "projects/json/README.md", "projects/pyhtml/README.md")

    def render(self):
        with tree(render=False) as t:
            add_go_target(t)
            add_python_target(t)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertEqual([str(f) for f in t.lint()], [])
            return {rel: " ".join(t.read(rel).split()) for rel in self.PAGES}

    def lint(self, project=None, harness=None):
        """The lint findings of the Go fixture with project.yaml and harness.yaml changed by the two functions."""
        with tree(render=False) as t:
            add_go_target(t)
            for rel, change in (("projects/goyaml/project.yaml", project),
                                ("projects/goyaml/fuzz_decode/harness.yaml", harness)):
                if change:
                    data = t.yaml(rel)
                    change(data)
                    t.put_yaml(rel, data)
            return [str(f) for f in t.lint()]

    def test_its_one_statement_is_a_halts_statement_with_exits_0_and_2(self):
        pages = self.render()
        go = pages["projects/goyaml/fuzz_decode/Statements.v"]
        self.assertEqual(go.count("Definition "), 1)
        self.assertIn("Definition plain_halts : Prop := halts_within_budget Budgets.Standard.lim_source "
                      "Exits.ok_or_refused", go)
        self.assertNotIn("agrees", go)
        self.assertNotIn("halts_may_fail", go)

    def test_a_failing_go_test_check_is_status_79_and_binds_the_halts_statement(self):
        pages = self.render()
        go = pages["projects/goyaml/fuzz_decode/Statements.v"]
        self.assertIn("[t.Fatal, t.Error or t.Fail (status 79); confirmed in the binary]", go)
        self.assertIn("Check (a) ends the process when it fails", go)

    def test_a_go_fuzz_target_has_no_agreement_statement(self):
        def agrees(h):
            h["builds"]["ubsan"] = {"file": "fuzz_decode.ubsan", "bytes": 1000, "sha256": "9" * 64, "segments": [1]}
            h["statements"]["ubsan_agrees"] = {"kind": "agreement", "builds": ["plain", "ubsan"],
                                               "reading": "may-fail", "budgets": "standard", "status": "open"}
        found = self.lint(harness=agrees)
        self.assertTrue(any("statements.ubsan_agrees: a Go fuzz target's one statement is plain_halts" in f
                            for f in found), found)

    def test_a_go_halts_statement_allows_exactly_0_and_2(self):
        for exits in ("any", [0], [0, 2, 79]):
            def change(h, exits=exits):
                h["statements"]["plain_halts"]["exits"] = exits
                h["statements"]["plain_halts"]["binds_checks"] = exits != "any"
            found = self.lint(harness=change)
            self.assertTrue(any("statements.plain_halts: a Go fuzz target's halts statement allows exactly the "
                                "statuses 0 and 2" in f for f in found), (exits, found))

    def test_a_go_halts_statement_with_no_reading_is_a_finding(self):
        """`reading` is optional in the schema: a Go halts statement without one is the finding shapes.term gives
        it, and the Go rule reads the missing reading as none and raises nothing."""
        found = self.lint(harness=lambda h: h["statements"]["plain_halts"].pop("reading"))
        self.assertTrue(any("statements.plain_halts: a halts statement has a reading" in f for f in found), found)
        self.assertTrue(any("statements.plain_halts: a Go fuzz target's one statement is plain_halts" in f
                            for f in found), found)


def add_json_api_driver(t, origin="oss-verify", name="api-driver"):
    """add_json_oss_verify_target's fuzz target as an API driver OSS Verify builds as a DSL fuzz target: named `name`
    (api-driver unless given), entry target_run, its halts statement of any exit status, with `origin`."""
    add_json_oss_verify_target(t)
    project = t.yaml("projects/json/project.yaml")
    project["harnesses"][-1].update(name=name, origin=origin)
    t.put_yaml("projects/json/project.yaml", project)
    os.rename(t.path("projects/json/fuzz-extra"), t.path("projects/json", name))
    rel = "projects/json/%s/harness.yaml" % name
    h = t.yaml(rel)
    h.update(harness=name, rocq="OssFuzzTheorems.json." + name.replace("-", "_"), origin=origin, entry="target_run")
    h["builds"] = {"plain": dict(h["builds"]["plain"], file=name + ".plain")}
    h["statements"]["plain_halts"]["exits"] = "any"
    t.put_yaml(rel, h)


class ApiDriverOrigin(unittest.TestCase):
    """The API driver (api-driver) is a DSL fuzz target that OSS Verify builds: origin oss-verify and entry target_run.
    Origin this-repository is left only on its held placeholder in project.yaml (status not-included, reason held),
    which has no harness.yaml; no other fuzz target has it, and entry target_run is only on a harness of origin
    oss-verify."""

    def test_an_api_driver_of_another_origin_is_refused(self):
        with tree(render=False) as t:
            add_json_api_driver(t, origin="upstream")
            t.generate()
            found = [f.msg for f in t.lint()]
        self.assertTrue(any("api-driver: the API driver has origin oss-verify (this-repository only on its held "
                            "placeholder), not upstream" in m for m in found), found)

    def test_entry_target_run_is_refused_on_a_harness_oss_verify_does_not_build(self):
        """entry target_run is a DSL fuzz target's, and OSS Verify builds every one: a harness of another origin (the
        fixture's json/fuzzer-parse_bjdata, origin upstream) that sets it is refused (rules._harness)."""
        rel = "projects/json/fuzzer-parse_bjdata/harness.yaml"
        with tree(render=False) as t:
            h = t.yaml(rel)
            self.assertEqual(h["origin"], "upstream")
            h["entry"] = "target_run"
            t.put_yaml(rel, h)
            t.generate()
            found = [str(f) for f in t.lint()]
        self.assertTrue(any(rel in m and "entry target_run is a DSL fuzz target's, and OSS Verify builds those: origin "
                            "oss-verify, not upstream" in m for m in found), found)


class Linting(unittest.TestCase):

    def test_an_oss_verify_origin_requires_the_port_that_built_it(self):
        with tree(render=False) as t:
            add_standin(t, port=False)
            found = t.lint()
        self.assertTrue(any("standin_eval_fuzzer: origin oss-verify requires build.oss_verify" in f.msg for f in found))

    def test_a_private_repository_cannot_be_a_source_link(self):
        with tree(render=False) as t:
            add_standin(t)
            harness = t.yaml("projects/standin/standin_eval_fuzzer/harness.yaml")
            harness["source"]["from"]["repository"] = "https://github.com/theorem-labs/" + "agent-infra"
            t.put_yaml("projects/standin/standin_eval_fuzzer/harness.yaml", harness)
            found = t.lint()
        self.assertTrue(any(f.rule == "links" and "theorem-labs/" + "agent-infra" in f.msg for f in found), found)

    def test_a_port_source_is_checked_for_private_repository_links(self):
        with tree(render=False) as t:
            add_standin(t)
            t.write("projects/standin/standin_eval_fuzzer/source/standin_eval_fuzzer.c",
                    "// https://github.com/theorem-labs/" + "agent-infra\n")
            found = t.lint()
        self.assertTrue(any(f.rule == "links" and "agent-infra" in f.msg for f in found), found)

    def test_every_github_host_spelling_of_a_private_repository_is_refused(self):
        for host, path in (("https://www.github.com/", "theorem-labs/" + "agent-infra"),
                           ("https://GitHub.com/", "theorem-labs/" + "agent-infra"),
                           ("https://github.com/", "Theorem-Labs/" + "Agent-Infra")):
            url = host + path
            with self.subTest(url=url), tree(render=False) as t:
                add_standin(t)
                project = t.yaml("projects/standin/project.yaml")
                project["homepage"] = url
                t.put_yaml("projects/standin/project.yaml", project)
                found = t.lint()
                self.assertTrue(any(f.rule == "links" and url in f.msg for f in found), [str(f) for f in found])

    def test_a_port_build_record_is_checked_for_private_repository_links(self):
        with tree(render=False) as t:
            add_standin(t)
            add_record(t, "standin", "standin_eval_fuzzer", dict(MAKE_RECORD, **{
                "port/projects/standin/build.sh": "# https://github.com/theorem-labs/" + "agent-infra\n"}))
            found = t.lint()
        self.assertTrue(any(f.rule == "links" and "port/projects/standin/build.sh" in f.where for f in found),
                        [str(f) for f in found])

    def test_a_port_build_record_does_not_name_the_build_host(self):
        with tree(render=False) as t:
            add_standin(t)
            add_record(t, "standin", "standin_eval_fuzzer", dict(MAKE_RECORD, **{
                "port/manifest.yaml": "project: standin\nrebuild:\n  kind: same-host\n  host: buildbox-7\n"
                                      "  result: identical\n"}))
            self.assertEqual(t.generate(), 0, t.last_output)
            found = [str(f) for f in t.lint()]
        self.assertTrue(any("port/manifest.yaml" in f and "host" in f and f.startswith("private-data") for f in found),
                        found)

    def test_a_port_project_exception_does_not_clear_a_host_path_or_url_user_information(self):
        # Only an e-mail address is clearable in a copied build script: a host path and a URL's user information,
        # which can be a credential (an address-shaped "token@host" after "//user:"), stay findings.
        rel = "proofs/standin/standin_eval_fuzzer/provenance/port/projects/standin/build.sh"
        for text in ("# built in /" + "data/someone/make\n",
                     "git clone https://oauth2:glpat-x1y2z3a4b5" + "@gitlab.example.com/g/r.git\n"):
            with self.subTest(text=text), tree(render=False) as t:
                add_standin(t)
                add_record(t, "standin", "standin_eval_fuzzer", dict(MAKE_RECORD, **{"port/projects/standin/build.sh": text}))
                self.assertEqual(t.generate(), 0, t.last_output)
                found = [f for f in t.lint() if f.where.startswith(rel + ":")]
                self.assertEqual(len(found), 1, [str(f) for f in found])
                t.put_yaml("tools/oft/lint-exceptions.yaml", {
                    "schema": "oss-fuzz-theorems/lint-exceptions/1",
                    "exceptions": [{"path": rel, "rule": "private-data", "key": found[0].key, "count": 1,
                                    "reason": "a test"}]})
                kept = t.lint()
                self.assertTrue(any(f.where.startswith(rel + ":") and f.rule == "private-data" for f in kept),
                                [str(f) for f in kept])
                self.assertTrue(any(f.rule == "paths" and "not used" in f.msg for f in kept),
                                [str(f) for f in kept])

    def test_a_port_build_record_refuses_private_links_and_keeps_upstream_ones(self):
        for url in ("https://dispatch.example.ts" + ".net/issues/1", "http:" + "//127.0.0.1:8080/x",
                    "http:" + "//buildhost/x", "https://github.com./theorem-labs/" + "agent-infra",
                    "https://GITHUB.COM:443/theorem-labs/" + "agent-infra",
                    "https:" + "//user" + "@github.com/theorem-labs/" + "agent-infra"):
            with self.subTest(url=url), tree(render=False) as t:
                add_standin(t)
                add_record(t, "standin", "standin_eval_fuzzer", dict(MAKE_RECORD, **{
                    "port/projects/standin/build.sh": "# %s\n" % url}))
                self.assertEqual(t.generate(), 0, t.last_output)
                found = [f for f in t.lint() if f.rule == "links"]
                self.assertTrue(any("port/projects/standin/build.sh" in f.where and url in f.msg for f in found),
                                [str(f) for f in found])
                self.assertFalse(any("port/projects/standin/sources" in f.where for f in found),
                                 [str(f) for f in found])

    def test_a_non_web_link_to_a_private_machine_is_refused(self):
        def f(lines):
            return [line.format(s="//", d=".") for line in lines]
        # The internal tokens are written in parts, as the host names above are: these lines publish, and a tailnet
        # address or a private repository name is a needle of the publication scan (ossv-binscan tailnet-ip,
        # private-repo). The strings the lint is given are the same.
        attacks = f(("# git:{s}gitmirror/gnulib.git", "# ssh:{s}git@100{d}88.1.2/gnulib.git",
                     "# ssh:{s}git@100{d}88.1/gnulib.git", "# git:{s}[fd7a:115c" ":a1e0::1]/make.git",
                     "# git+ssh:{s}buildbox-7/make.git"))
        controls = f(("# git:{s}git.savannah.gnu.org/make.git", "# ssh:{s}git@8{d}8.8/gnulib.git",
                      "# https:{s}github.com/coreutils/gnulib"))
        self.assertRefused("links", {self.PORT_DIR + "sources": (attacks, controls)})

    def test_a_private_host_or_a_private_repository_is_refused_even_as_a_fact(self):
        for url in (u.format(s="//", o="theorem-labs", d=".") for u in (
                "https:{s}dispatch.example.ts{d}net/make", "https:{s}github.com./{o}/agent-infra",
                "https:{s}github.com/google/oss-fuzz/../../{o}/agent-infra", "https:{s}10.1/",
                "https:{s}dispatch{d}localhost/x", "https:{s}raw.github.com/{o}/agent-infra/main/README.md",
                # GitHub's web editors open a repository too
                "https:{s}github.dev/{o}/agent-infra", "https:{s}vscode.dev/github/{o}/agent-infra")):
            with self.subTest(url=url), tree(render=False) as t:
                add_standin(t)
                project = t.yaml("projects/standin/project.yaml")
                project["homepage"] = url
                t.put_yaml("projects/standin/project.yaml", project)
                self.assertEqual(t.generate(), 0, t.last_output)
                found = [f for f in t.lint() if f.rule == "links"]
                for page in ("projects/standin/project.yaml", "projects/standin/README.md"):
                    self.assertTrue(any(page in f.where and url in f.msg for f in found), [str(f) for f in found])

    def test_a_host_idna_refuses_is_a_finding_not_a_crash(self):
        """A host that IDNA refuses (an invalid Punycode label, a mixed-direction label, a joiner): lint reports the
        link where the stand-in project's homepage puts it (the facts and the rendered page) and in a doc, and does not stop."""
        home = "https:{s}xn--github-abc.com/".format(s="//")
        doc = ["[home](%s)" % home, "[he](https:{s}\u05d0a.com/)", "[zwj](https:{s}github\u200d.com/)"]
        with tree(render=False) as t:
            add_standin(t)
            project = t.yaml("projects/standin/project.yaml")
            project["homepage"] = home
            t.put_yaml("projects/standin/project.yaml", project)
            t.write("docs/x.md", "".join("%s\n\n" % line.format(s="//") for line in doc))
            self.assertEqual(t.generate(), 0, t.last_output)
            found = [f for f in t.lint() if f.rule == "links"]
        for page in ("projects/standin/project.yaml", "projects/standin/README.md"):
            self.assertTrue(any(f.where.startswith(page + ":") and home in f.msg for f in found),
                            [str(f) for f in found])
        self.assertEqual({int(f.where.rsplit(":", 1)[1]) for f in found if f.where.startswith("docs/x.md:")},
                         {1, 3, 5})

    PORT_DIR = "proofs/standin/standin_eval_fuzzer/provenance/port/projects/standin/"

    def assertRefused(self, rule, files):
        """files: {path: (attacks, controls)}, written into a fixture tree with the stand-in project and its build record, a blank line
        after each line.  rule refuses every attack line and no control line."""
        texts = {rel: "".join("%s\n\n" % line for line in attacks + controls)
                 for rel, (attacks, controls) in files.items()}
        with tree(render=False) as t:
            add_standin(t)
            add_record(t, "standin", "standin_eval_fuzzer", MAKE_RECORD)
            for rel, text in texts.items():
                t.write(rel, text)
            self.assertEqual(t.generate(), 0, t.last_output)
            found = [f for f in t.lint() if f.rule == rule]
        wrong = {"%s:%d" % (rel, no): texts[rel].split("\n")[no - 1] for rel, (attacks, _) in files.items()
                 for no in {int(f.where.rsplit(":", 1)[1]) for f in found if f.where.startswith(rel + ":")}
                 ^ set(range(1, 2 * len(attacks), 2))}
        self.assertEqual(wrong, {}, "lines refused or let through wrongly")

    def test_a_private_name_is_refused_in_any_text_link_or_not(self):
        def f(lines):
            return [u.format(o="theorem-labs", O="Theorem-Labs", d=".") for u in lines]
        hosts = f(("the dashboard at dispatch{d}tail12ec1c.ts{d}net", "on WIKI{d}Example{d}CORP",
                   "buildbox-7{d}internal:8080", "printer{d}home{d}arpa", "dev{d}LOCALHOST"))
        repositories = f(("C:\\src\\{o}\\agent-infra", "path %2F{o}%2fagent-infra", "github{d}com:{o}/agent-infra.git",
                          "&#47;{o}&#47;agent-infra", "/{O}/Agent-Infra", "/{o}//oss-verify-proofs" "-internal"))
        # public repositories, an image (the GHCR rule's), the port named but not as a path, a proof's qualified names
        controls = f(("/{o}/oss-verify-proofs", "/{o}/rocq-read-file.git", "ghcr{d}io/{o}/oss-fuzz-theorems-checker",
                      "the repository {o}/oss-verify", "Lemma AW_Init{d}internal", "Mod_X{d}Sub{d}internal",
                      "www{d}gnu{d}org"))
        self.assertRefused("private-data", {
            "docs/x.md": (hosts + repositories, controls),
            self.PORT_DIR + "build.sh": (hosts + repositories, controls),
            # an upstream copy keeps its authors' host names, but names no private repository
            "projects/zlib/checksum_fuzzer/source/checksum_fuzzer.c": (repositories, hosts + controls),
        })

    def test_a_private_repository_named_as_owner_and_name_is_refused(self):
        def f(lines):
            return [line.format(s="//", o="theorem-labs", d=".") for line in lines]
        attacks = f(("Clone it with `gh repo clone {o}/agent-infra`.",
                     "The images are built by {o}/agent-infra.",
                     "    uses: {o}/agent-infra/.github/actions/setup@v1",
                     "![stars](https:{s}api.star-history.com/svg?repos={o}/agent-infra)",
                     "Tracked in {o}/oss-verify-proofs" "-internal#4.",
                     "https:{s}github.com/orgs/{o}/agent-infra"))
        controls = f(("the `{o}/oss-verify` port", "see {o}/rocq-read-file",
                      "ghcr{d}io/{o}/oss-fuzz-theorems-checker"))
        self.assertRefused("private-data", {
            "docs/x.md": (attacks, controls),
            "tools/oft/templates/x.md.tmpl": (attacks, controls),
            self.PORT_DIR + "build.sh": (f(("# docs: https:{s}{o}.github.io/agent-infra/",
                                             "# docs: https:{s}{o}.github.io.//agent-infra/")),
                                         f(("# https:{s}{o}.github.io/rocq-read-file/",
                                             "# https:{s}{o}.github.io.//rocq-read-file/"))),
        })
    def test_a_private_pages_project_link_is_refused(self):
        def f(lines):
            return [line.format(s="//", o="theorem-labs") for line in lines]
        self.assertRefused("links", {
            self.PORT_DIR + "build.sh": (f(("# https:{s}{o}.github.io/agent-infra/",
                                             "# git:{s}Theorem-" "Labs.GitHub.IO./agent-infra/")),
                                         f(("# https:{s}{o}.github.io/rocq-read-file/",
                                             "# git:{s}theorem-labs.github.io./rocq-read-file/"))),
        })


    def test_a_shared_address_or_an_azure_internal_name_is_private(self):
        def f(lines):
            return [line.format(s="//", d=".") for line in lines]
        host = "box-1.0123abcd.xx.in" + "ternal.cloudapp{d}net"
        self.assertRefused("private-data", {
            "docs/x.md": (f(("Built on %s." % host, "ssh sami@100{d}88.1.2")),
                          f(("www{d}gnu{d}org", "version 100{d}1.2"))),
        })
        self.assertRefused("links", {self.PORT_DIR + "build.sh": (f(("# https:{s}%s:8080/x" % host,)), [])})

    # Links that GitHub renders, each to a private theorem-labs repository or a machine on a private network as a
    # browser opens it (urls.parse); {s} is the // after a scheme and {o} the organisation, so that this file holds no
    # such link itself.
    ATTACKS = (
        # dot segments, plain and percent-encoded, in front of an allowed path or a public repository; a .. after an
        # encoded slash, which a browser resolves; an encoded climb, as a server that decodes %2F reads it; repeated
        # slashes
        "https:{s}github.com/google/oss-fuzz/../../{o}/agent-infra",
        "https:{s}github.com/google/oss-fuzz/%2e%2e/%2e%2e/{o}/agent-infra",
        "https:{s}github.com/rocq-prover/../{o}/agent-infra",
        "https:{s}github.com/{o}/oss-verify-proofs/../agent-infra",
        "[d](https:{s}github.com/google/oss-fuzz/(x)/../../../{o}/agent-infra)",
        "https:{s}github.com/{o}/oss-verify-proofs%2F/../agent-infra",
        "https:{s}github.com/google/oss-fuzz%2F..%2F..%2F{o}/agent-infra",
        "https:{s}github.com//{o}//agent-infra",
        # a host as a browser folds it: percent-encoded, full-width, IPv4 shorthand, hex and octal, localhost names
        "https:{s}githu%62.com/{o}/agent-infra",
        "https:{s}\uff47\uff49\uff54\uff48\uff55\uff42\uff0e\uff43\uff4f\uff4d/{o}/agent-infra",
        "http:{s}10.1:8080/",
        "http:{s}0x7f.1/",
        "http:{s}0177.0.0.1/",
        "http:{s}dispatch{d}localhost/",
        "https:{s}raw.github.com/{o}/agent-infra/main/README.md",
        "http:{s}[fd00::1]/x",
        # spellings GitHub renders as a link: an upper-case scheme, a protocol-relative link, a character reference,
        # backslash escapes, a bare URL GitHub links past a quote or a bar, a www. link, HTML, a scheme-relative path,
        # a reference definition, an image, a relative link that climbs to the organisation; and a bare URL written
        # with a character reference, which GitHub shows as the URL's text
        "HTTPS:{s}github.com/{o}/agent-infra",
        "[a]({s}github.com/{o}/agent-infra)",
        "[b](https&#58;{s}github.com/{o}/agent-infra)",
        "https&#58;{s}github.com/{o}/agent-infra",
        "[c](https\\:\\/\\/github.com\\/{o}\\/agent-infra)",
        'https:{s}github.com/google/oss-fuzz/"/../../../{o}/agent-infra',
        "https:{s}github.com/google/oss-fuzz/|/../../../{o}/agent-infra",
        "www.github.com/{o}/agent-infra",
        '<a href="HTTPS:\\\\github.com\\{o}\\agent-infra">e</a>',
        "<a href={s}github.com/{o}/agent-infra>f</a>",
        "[g](https:/{o}/agent-infra)",
        "[h](http:github.com/{o}/agent-infra)",
        "[r]: {s}github.com/{o}/agent-infra",
        '<img src="{s}github.com/{o}/agent-infra/raw/main/x.png">',
        "[i](" + "../" * 10 + "agent-infra)",
        "https:{s}user:pw" "@github.com/{o}/agent-infra",
        # a host IDNA refuses, which a browser may open: an invalid Punycode label, a mixed-direction label, a joiner,
        # and a label ending in a hyphen under a private suffix
        "https:{s}xn--github-abc.com/",
        "[he](https:{s}\u05d0a.com/)",
        "https:{s}github\u200d.com/",
        "https:{s}xn--github-.dispatch.tail12ec1c.ts{d}net/x",
    )
    # The same shapes, each to a public place: none is refused.
    CONTROLS = (
        "https:{s}github.com/{o}/oss-verify-proofs/../rocq-read-file",
        "HTTPS:{s}github.com/google/oss-fuzz/../oss-fuzz/projects/zlib",
        "[ok]({s}github.com/google/oss-fuzz)",
        "[up](" + "../" * 9 + "README.md)",
        "http:{s}0x7f.1.example.org/",
        "https:{s}\uff47\uff4e\uff55\uff0e\uff4f\uff52\uff47/software/make/",
        "www.gnu.org/software/make/",
        "[r2]: https&#58;{s}www.gnu.org/software/make/",
        # a host as a browser maps it (UTS #46, ß kept): plain, full-width, and as Punycode
        "https:{s}stra\u00dfe.de/",
        "https:{s}\uff53\uff54\uff52\uff41\u00df\uff45\uff0e\uff44\uff45/",
        "https:{s}xn--strae-oqa.de/",
    )
    # Absolute URLs in a file that is not Markdown, where only the URL pattern finds them.
    TEXT_ATTACKS = (
        "HTTPS:{s}github.com/{o}/agent-infra",
        "http:{s}[fd00::1]/x",
    )

    def test_a_link_is_judged_by_what_a_browser_opens(self):
        lines = [(u.format(s="//", o="theorem-labs", d="."), True) for u in self.ATTACKS] + \
                [(u.format(s="//", o="theorem-labs", d="."), False) for u in self.CONTROLS]
        text = "".join("%s\n\n" % line for line, _ in lines)
        refused = {2 * i + 1 for i, (_, attack) in enumerate(lines) if attack}
        script = "".join("# %s\n" % u.format(s="//", o="theorem-labs") for u in self.TEXT_ATTACKS)
        with tree(render=False) as t:
            add_standin(t)
            add_record(t, "standin", "standin_eval_fuzzer", dict(MAKE_RECORD, **{"port/projects/standin/NOTES.md": text,
                                                                          "port/projects/standin/build.sh": script}))
            self.assertEqual(t.generate(), 0, t.last_output)
            found = [f for f in t.lint() if f.rule == "links"]

        def flagged(name):
            where = "proofs/standin/standin_eval_fuzzer/provenance/port/projects/standin/%s:" % name
            return {int(f.where.rsplit(":", 1)[1]) for f in found if f.where.startswith(where)}
        self.assertEqual({no: text.split("\n")[no - 1] for no in flagged("NOTES.md") ^ refused}, {},
                         "lines refused or let through wrongly")
        self.assertEqual({no: script.split("\n")[no - 1] for no in flagged("build.sh") ^ set(
            range(1, len(self.TEXT_ATTACKS) + 1))}, {}, "lines refused or let through wrongly")


class PortBuiltRecipe(unittest.TestCase):
    """A port-built project's binaries were built by the OSS Verify port and by no recipe: its binary archive and its
    build records name none, in either shape of release.yaml."""

    def test_a_port_built_archive_names_no_recipe(self):
        with tree(render=False) as t:
            add_standin(t)
            project = t.yaml("projects/standin/project.yaml")
            project["assets"]["bin"]["recipe"] = dict(FIXTURE_RECIPE)
            t.put_yaml("projects/standin/project.yaml", project)
            found = [str(f) for f in t.lint()]
        self.assertTrue(any(f.startswith("schema projects/standin/project.yaml:")
                            and "assets.bin.recipe: build.oss_verify says" in f for f in found), found)

    def test_a_port_built_build_record_cannot_cite_a_recipe(self):
        for shape in ("recipes", "recipe"):
            with self.subTest(shape=shape), tree(render=False) as t:
                if shape == "recipe":
                    older_shape(t)
                add_standin(t)
                add_record(t, "standin", "standin_eval_fuzzer", dict(MAKE_RECORD, **{"PROVENANCE.yaml": build_record()}))
                found = [str(f) for f in t.lint()]
                self.assertTrue(any(f.startswith("schema proofs/standin/standin_eval_fuzzer/provenance/PROVENANCE.yaml:")
                                    and "build.oss_verify says the OSS Verify port built projects/standin's binaries" in f
                                    for f in found), found)


if __name__ == "__main__":
    unittest.main()
