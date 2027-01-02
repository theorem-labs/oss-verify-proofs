#!/usr/bin/env python3
"""The generator of the tool tests' build files: one Buck2 test target for each test file, whose input list holds the
modules that the test imports and the files that it declares; the export of each package that holds such a file; and,
last, buck2/python/BUCK, with the aggregates of the exports and the checks of every file that this writes.

  gen.py [--root DIR] [--out DIR] [--package PATH...] [--cut]
      write each named or every build file: a file that holds HEADER as its first line whole, and in a build file
      that a person writes (the root BUCK and those of OWN_EXPORTS) the part between BEGIN_GEN and END_GEN alone;
      remove each file with HEADER that no row renders any more (never under --out). A refusal writes nothing and
      exits 1, naming its cause: among them each target of a test file planned over bounds.bzl's CEILING_S, a part
      of its split, its -cases target or a run-input target, with its largest unit
  --check [--cut] [--literals] [--package PATH...] [--paths FILE...]
      write nothing; print `<path>: differs|missing|not rendered`, each test, module or file missing from or extra in
      a list, each literal skip reason that a test file does not declare, and each refusal of the render; exit 1 on
      any of them, and 2 for a package whose build file gen.py does not write. --cut compares each file with its render
      with the marked blocks taken out of both, as the release cut takes them out.
      --literals also fails each string of a test file that names a tree path that its declarations do not cover.
      --paths names the lists of the tree's paths, which stand for a listing of the tree by git: lines `path` or
      `path<TAB>kind`, as a check action writes them where the tree is not all present, or, in a list that holds a NUL
      byte, NUL-ended paths, as `git ls-tree -r -z --name-only` prints them
  --check --rest [--cut]
      the part of the check of the whole tree that no package's check holds: each build file that gen.py renders
      that the tree lacks, each file with HEADER that no row renders, each build file that a person writes without its
      one pair of lines around gen.py's part, the project lists against the tree, gen.py's row in stage 1's registry,
      where it has one, against the files that gen.py writes whole, each carriage return of a .bzl file outside
      projects/, and each label of a shipped build file whose target the cut removes
  --check-layout [--layout FILE] [--cut]
      the check of the tree's layout over the file that the layout rule writes, or over the tree itself
  --check-kept      KEPT_RECORDS against the places of the kept records over the tree
  --scan FILE...    each string of a test file that names a tree path, as a proposal of its declarations
  --list TEST       one JSON line for each target of TEST: what it lays out, and which of its cases it runs
  --list --declares              each test file whose declarations hold TEST_FIXED_COMMITS
  --list --pins     {path: a target}, in JSON, of each file of the tree that can hold a pin and that a test target lays
  --packages [--paths FILE...]   one package a line, `.` the root: each whose build file the render writes; with
                                 --check, before the check and under its audit, with --rest's checks of the registry and
                                 of outside.bzl's rows, as buck2/python's python_build runs it; there, without --cut, a
                                 tree with no registry fails too

It runs on the standard library alone, as `python3 -I -B -X pycache_prefix=DIR`, DIR a folder that holds no bytecode,
so that no bytecode in a __pycache__ of the tree runs in place of its source, and runs no code but its own checkout's
(CODE and SHARED_CODE), which it loads by path: a tree that holds a module file or a folder named as a module of that
code in a folder of it is refused. The tree that it renders is data, which it reads as text and with ast alone, each
file as the tree's own and never through a symbolic link. --check and --packages run under an audit hook once the tree
is listed: any other code that would run, a process that would start or a read through a symbolic link fails them,
named on stdout."""

import argparse
import ast
import bisect
import collections
import contextlib
import dataclasses
import fnmatch
import functools
import gc
import hashlib
import heapq
import importlib.machinery
import importlib.util
import json
import os
import posixpath
import re
import subprocess
import sys
import sysconfig

if __name__ == "__main__":
    # Stage 1's step runs this file as `python3 -I gen.py`, without the check actions' -B and -X pycache_prefix
    # (buck2/python/defs.bzl): no bytecode of its code is read from or written to a __pycache__ beside it, where an
    # unchecked hash-based .pyc would run in place of the source. The imports above are the library's alone.
    sys.pycache_prefix = "/nonexistent/ossv-pycache"
    sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.realpath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
PY = "buck2/python"
CASE_KEY_PY = "buck2/python/case_key.py"
_OWN = {}


def _own_module(rel, name=None):
    """The module rel of gen.py's own checkout, one of CODE or SHARED_CODE, loaded by path once a process; with name,
    put into sys.modules as name before it runs, so that an import of name takes it."""
    if rel not in _OWN:
        spec = importlib.util.spec_from_file_location(name or "ossv_gen_" + posixpath.basename(rel)[:-len(".py")],
                                                      os.path.join(REPO, *rel.split("/")))
        mod = importlib.util.module_from_spec(spec)
        if name:
            sys.modules[name] = mod
        spec.loader.exec_module(mod)
        _OWN[rel] = mod
    return _OWN[rel]


# case_key.py by its path, never from a folder on sys.path, where a package folder of its name comes before the module
# file; the import by name stays, which gen.py's analysis follows.
_own_module(CASE_KEY_PY, "case_key")
from case_key import case_key  # noqa: E402

HEADER = "# Written by buck2/python/gen.py. Do not edit."
BEGIN_GEN = "# Begin: written by buck2/python/gen.py"
END_GEN = "# End: written by buck2/python/gen.py"
# The release cut's marker words, built from parts: the cut stops on a line of a file under buck2/ but a build file
# that starts with one (tools/oft/release_tree.py, build_marker_lines).
BEGIN, END = "BEGIN-" + "INTERNAL", "END-" + "INTERNAL"

# The files that pytest reads by their names, and those that can hold its settings among others. A check action has the
# names of the tree's files and few of their contents, so a file of the second kind counts by its name too, but for
# those of NO_PYTEST_TABLE, which hold none of pytest's settings: the target `generator` gives each check their text.
PYTEST_FILES = ("conftest.py", "pytest.ini", ".pytest.ini", "pytest.toml", ".pytest.toml")
PYTEST_TABLE_FILES = ("pyproject.toml", "setup.cfg", "tox.ini")
NO_PYTEST_TABLE = ("buck2/python/pyproject.toml",)
# A line of such a file that opens pytest's table, or a table or key that can hold it, in each of TOML's spellings and
# as setup.cfg and tox.ini name it. A TOML reader compiles text as it loads, which the audit of --check and --packages
# refuses.
_PYTEST_TABLE = re.compile(r"""^\s*(?:\[?\s*["']?tool["']?\s*(?:[.:]\s*["']?pytest\b|[]=])|\[pytest\])""", re.M)
# The modules that Python runs at its start where it finds them: it has none of its own.
START_MODULES = ("sitecustomize", "usercustomize")

Folder = collections.namedtuple("Folder", "path package cwd pythonpath options group always subfolders",
                                defaults=(False,))

# One row for each folder that holds a test file, from the runner that runs it today: `cwd` and `pythonpath` are the
# working folder and the import path of that runner, `.` the root; `options` are pytest's (buck2/python/run_test.py
# adds its own); `always` holds each conftest.py and pytest configuration file on the folder's path. A row's package
# is its folder, but where a build file there would take files from a checker package's glob or a keyed folder, or
# where no file of the folder may change: then the package is a folder of buck2/python/ that holds the targets alone.
# container_cases.py reads these calls with ast, so each keyword argument is a literal.
FOLDERS = (
    Folder(path="tools/oft/tests", package="tools/oft/tests", cwd="tools", pythonpath=("tools",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="tools/publish/tests", package="tools/publish/tests", cwd=".",
           pythonpath=("tools/publish/tests", "tools"),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="tools/enroll/tests", package="tools/enroll/tests", cwd=".",
           pythonpath=("tools/enroll/tests", "tools"),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="tools/budgetwit", package="tools/budgetwit", cwd=".", pythonpath=(".",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="tools/budgetwit/lean", package="tools/budgetwit/lean", cwd=".", pythonpath=(".",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="dev/stream/tests", package="dev/stream/tests", cwd="dev/stream",
           pythonpath=("dev/stream/src", "dev/stream/bin"),
           options=("-c", "pyproject.toml", "-n", "4", "--dist", "loadgroup"),
           group="stream", always=("dev/stream/conftest.py", "dev/stream/pyproject.toml")),
    Folder(path="dev/stream/bin", package="dev/stream/bin", cwd="dev/stream",
           pythonpath=("dev/stream/src", "dev/stream/bin"),
           options=("-c", "pyproject.toml", "-n", "4", "--dist", "loadgroup"),
           group="stream", always=("dev/stream/conftest.py", "dev/stream/pyproject.toml")),
    Folder(path="dev/stream/branch-refs", package="dev/stream/branch-refs", cwd="dev/stream",
           pythonpath=("dev/stream/src", "dev/stream/bin"),
           options=("-c", "pyproject.toml", "-n", "4", "--dist", "loadgroup"),
           group="stream", always=("dev/stream/conftest.py", "dev/stream/pyproject.toml")),
    Folder(path="dev/stream/budgetwit-layer2", package="dev/stream/budgetwit-layer2", cwd="dev/stream",
           pythonpath=("dev/stream/src", "dev/stream/bin"),
           options=("-c", "pyproject.toml", "-n", "4", "--dist", "loadgroup"),
           group="stream", always=("dev/stream/conftest.py", "dev/stream/pyproject.toml")),
    Folder(path="dev/stream/proofgen", package="buck2/python/proofgen", cwd="dev/stream",
           pythonpath=("dev/stream/src", "dev/stream/bin"),
           options=("-c", "pyproject.toml", "-n", "4", "--dist", "loadgroup"),
           group="stream", always=("dev/stream/conftest.py", "dev/stream/pyproject.toml"), subfolders=True),
    Folder(path="dev/licence", package="dev/licence", cwd=".", pythonpath=("dev/licence",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="tests", package="buck2/python/root_tests", cwd=".", pythonpath=("tests",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="tests/zlib", package="tests/zlib", cwd=".", pythonpath=("tests/zlib",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="buck2/internal/ci/tests", package="buck2/internal/ci/tests", cwd=".",
           pythonpath=("buck2/internal/ci/tests",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="buck2/rules/release/tests", package="buck2/rules/release/tests", cwd=".",
           pythonpath=("tools",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="buck2/internal/proxy/tests", package="buck2/internal/proxy/tests", cwd=".",
           pythonpath=("buck2/internal/proxy/tests",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="workflow_steps/tests", package="workflow_steps/tests", cwd=".", pythonpath=("workflow_steps/tests",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="buck2/python/tests", package="buck2/python/tests", cwd=".", pythonpath=("buck2/python/tests",),
           options=("-n", "4", "--dist", "loadscope", "-p", "pytester"),
           group="tools", always=()),
    Folder(path="buck2/gen/tests", package="buck2/python/checker_tests", cwd=".",
           pythonpath=("buck2/gen/tests", "tools"),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="buck2/rules/base/tests", package="buck2/python/checker_tests", cwd=".",
           pythonpath=("buck2/rules/base/tests", "buck2/rules/base", "buck2/rules/rocq/tests", "buck2/gen", "tools"),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="buck2/rules/lint/tests", package="buck2/rules/lint/tests", cwd=".",
           pythonpath=("buck2/rules/lint/tests", "buck2/rules/lint"),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
    Folder(path="buck2/rules/rocq/tests", package="buck2/python/checker_tests", cwd=".",
           pythonpath=("buck2/rules/rocq/tests",),
           options=("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name",
                    "-n", "4", "--dist", "loadscope"),
           group="tools", always=()),
)

# Each other file that a job runs as a test at the base.
EXTRA_TESTS = (
    "dev/stream/tests/stream_lists_rows.py",
    "tools/oft/tests/findings_ledger_rows.py",
    "tools/oft/tests/public_before_hold_rows.py",
)

# The kept records under dev/stream/proofgen/ (OSSV-276's architect's places): files that the pattern of a test file
# matches and that are no test files, each with its place, (a) a file whose fleet-tools folder's SHA256SUMS records its
# name and SHA-256, (b) a script that a test under dev/stream/tests runs or loads, (d) one of the six files that HHHH2
# names by path. Place (c), any file under a unit's proofs/provenance/evidence/, is taken by its path (kept_record).
# --check-kept holds this literal to the places' rules over the tree.
KEPT_RECORDS = {
    "dev/stream/proofgen/fleet-tools/tools/af0m/3ffcfe4a8d29/tests/test_prog_static.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/bufq-asan-reloc/2026-11-06/test_guards.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/bufq-asan-reloc/2026-11-06b/test_guards.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/3ab45b29f174/tests/test_comment_decimals.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/3ab45b29f174/tests/test_encoding.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/3ab45b29f174/tests/test_head_literals.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/3ab45b29f174/tests/test_header_note.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/3ab45b29f174/tests/test_path_rename.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/3ab45b29f174/tests/test_refusals.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/72d3b26df4b0/tests/test_address_marks.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/72d3b26df4b0/tests/test_modified_by_note.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/72d3b26df4b0/tests/test_path_rename.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/72d3b26df4b0/tests/test_true_path.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/766c767dc307/tests/test_path_rename.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/766c767dc307/tests/test_true_path.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/8061b36278ed/tests/test_modified_by_note.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/8061b36278ed/tests/test_path_rename.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/derive_y/8061b36278ed/tests/test_true_path.py": "(a) (b)",
    "dev/stream/proofgen/fleet-tools/tools/exitdrv/c4a86fa61d82/test_header_only.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/exitdrv/c4a86fa61d82/test_rollback.py": "(a)",
    "dev/stream/proofgen/fleet-tools/tools/gen_ro_redzones/55074e3279be/test_gen_ro_redzones.py": "(a)",
    "dev/stream/proofgen/glue/analyses/libreac/fuzz_ctrl/glue-B/lay_block/test_gen_lay_on.py": "(d)",
    "dev/stream/proofgen/writers/cold-h-rw-gra-3-genfix/analyses/libreac/fuzz_ctrl/globs/test_ctrl_globs_A.py": "(d)",
    "dev/stream/proofgen/writers/cold-h-rw-gra-3-genfix/analyses/libreac/fuzz_ctrl/globs/test_ctrl_ro_globs.py": "(d)",
    "dev/stream/proofgen/writers/cold-h-rw-gra-3-genfix/analyses/libreac/fuzz_ctrl/glue-B/catalogue_match/"
    "test_gen_matchF_on.py": "(d)",
    "dev/stream/proofgen/writers/cold-h-rw-gra-3-genfix/analyses/libreac/fuzz_ctrl/glue-B/lay_block/"
    "test_gen_lay_on.py": "(d)",
    "dev/stream/proofgen/writers/cold-h-rw-gra-3-genfix/analyses/libreac/fuzz_ctrl/segs/test_gen_segs_u.py": "(d)",
}

# The packages whose build file a person writes and that hold no test file, so that no row of FOLDERS renders them:
# gen.py writes the part of each between BEGIN_GEN and END_GEN, the export of its own files, so that the aggregates
# hold them.
OWN_EXPORTS = ("buck2/rules/base", "buck2/rules/lint", "buck2/rules/release", "tests/zlib_controls")

Rows = collections.namedtuple("Rows", "folders extra_tests kept_records own_exports", defaults=((), {}, ()))
ROWS = Rows(FOLDERS, EXTRA_TESTS, KEPT_RECORDS, OWN_EXPORTS)

# The fixed inputs of the rules (buck2/python/defs.bzl names each through the export_file target of this name), and
# those of them that every test action lays beside its own files.
FIXED_INPUTS = (
    "buck2/python/bounds.bzl",
    "buck2/python/case_key.py",
    "buck2/python/declarations.bzl",
    "buck2/python/declared_skips.py",
    "buck2/python/gen.py",
    "buck2/python/git_objects.py",
    "buck2/python/listed_folders.py",
    "buck2/python/make_env.py",
    "buck2/python/run_test.py",
    "buck2/python/script_case.py",
    "buck2/python/select_cases.py",
    "buck2/python/uv.lock",
)
ACTION_INPUTS = ("buck2/python/case_key.py", "buck2/python/declared_skips.py", "buck2/python/git_objects.py",
                 "buck2/python/listed_folders.py", "buck2/python/run_test.py", "buck2/python/script_case.py",
                 "buck2/python/select_cases.py", "buck2/python/uv.lock")
# The .bzl files that the build files that this writes load.
DEFS = "buck2/python/defs.bzl"
LOADS = (DEFS,)

DECLARATIONS_BZL = "buck2/python/declarations.bzl"
BOUNDS_BZL = "buck2/python/bounds.bzl"
GROUPS_BZL = "buck2/python/groups.bzl"
OUTSIDE_BZL = "buck2/python/outside.bzl"
COMMIT_INPUTS_BZL = "buck2/python/commit_inputs.bzl"
WHEELS_PY = "buck2/python/wheels.py"
CHECKER_FILES_BZL = "buck2/checker_files.bzl"
RELEASE_TREE = "tools/oft/release_tree.py"
PATHS_PY = "tools/oft/paths.py"
LINT_PY = "tools/oft/lint.py"
CONTAINER_CASES = "buck2/internal/ci/container_cases.py"
COMMIT_INPUTS_PY = "buck2/internal/ci/commit_inputs.py"
COMMIT_ARCHIVE_PY = "buck2/internal/ci/commit_archive.py"
HTTPS_DOWNLOAD_PY = "buck2/internal/ci/https_download.py"
OUTSIDE_PY = "buck2/internal/ci/outside.py"
# The client pins, whose FILES gives each client row of OUTSIDE_BZL its SHA-256.
CLIENT_PINS_PY = "buck2/internal/ci/client_pins.py"
RUN_PY = "buck2/internal/ci/run.py"
TOOL_TEST_INPUTS = "tools/publish/tests/tool-test-inputs.tsv"
# The test file whose Graph.test_commit_inputs runs the commit_inputs check of buck2/python/BUCK, which reads each test
# file that declares TEST_FIXED_COMMITS (commit_inputs.py --declares): its list takes each of them (declaring), as an
# entry of its TEST_DATA would, so that a file that comes to declare a set takes no hand edit of its row.
COMMIT_INPUTS_TEST = "tools/oft/tests/test_tool_test_lists.py"
# The table of the named cases' run inputs, which run_input_table.py reads; each input lies at RUN_INPUTS_DIR/<name> of
# the action's tree, as run_test.py lays it.
RUN_INPUTS_TABLE = "tools/publish/tests/tool-test-run-inputs.tsv"
CHECK_RUN_INPUTS_TABLE = "buck2/rules/run-inputs.tsv"
RUN_INPUT_TABLE_PY = "buck2/internal/ci/run_input_table.py"
RUN_INPUTS_PY = "buck2/internal/ci/run_inputs.py"
HISTORY_INPUTS_PY = "buck2/internal/ci/history_inputs.py"
CI_BESIDE_PY = "buck2/internal/ci/beside.py"
RUN_INPUTS_DIR = "run-inputs"
# What a submission tool copies when it starts, or a test helper when it makes a copy of the tools: the files of the
# tools' list and those of the literal EXTRA of their bootstrap, whose keys that end in / are folders. TEST_TOOL_COPIES
# is {sources: cases}, sources a tuple of the words below, each alone or with the folder that the copy is cut to after a
# space ("list /dev/stream"), cases a tuple of cases or classes of the file.
TOOLS_LIST = "dev/stream/submission-tools.txt"
TOOLS_BOOTSTRAP = "dev/stream/bin/ossv_tools_bootstrap.py"
TOOL_SOURCES = ("list", "extra")
# The sets that a test action takes as one archive, in place of their files (buck2/python/defs.bzl's ossv_py_pack):
# TEST_FACTS' facts files and stand-ins, each folder of PACK_FOLDERS and each pattern of PACK_PATTERNS. pack.py writes
# each with run_inputs.py's archive, which only the internal tree holds, so each pack sits in a marked block and a cut
# tree's action lays the files themselves.
# A worker fetches each content that it does not hold yet in 1 to 2 ms, and the image's tar unpacks a file in less
# time than run_test.py's checkout_like takes to copy it. So a set pays where it holds hundreds of distinct contents.
# A pattern whose files repeat a few contents does not pay, as projects/*/*/proofs/dune (198 files, 1 content) and
# projects/*/*/*/*/*/*.yaml (101 files, 15 contents) do not.
PACK_FOLDERS = ("dev/stream/lean-proofs", "dev/stream/manifest.d", "dev/stream/owners.d", "dev/stream/proofgen")
PACK_PATTERNS = (
    "projects/*/BUCK",
    "projects/*/project.yaml",
    "projects/*/*.yaml",
    "projects/*/*/README.md",
    "projects/*/*/Statements.v",
    "projects/*/*/dune",
    "projects/*/*/harness.yaml",
    "projects/*/*/*.yaml",
    "projects/*/*/*/*/*.yaml",
    "projects/*/*/proofs/*/dune",
    "projects/*/*/proofs/*/proof.yaml",
    "projects/*/*/proofs/provenance/PROVENANCE.md",
    "projects/*/*/proofs/provenance/PROVENANCE.yaml",
    "projects/*/*/proofs/provenance/**",
    "projects/zlib/*/proofs/lib/Contracts/**",
)
PACK_PY = "buck2/python/pack.py"
PACK_FACTS = "//buck2/python:pack-facts"
# The suffix of the target that buck2/python/defs.bzl's ossv_py_test defines beside a target with run inputs, which gives
# its lists alone and is compatible with every platform: the package's check takes it, so that a build with the run
# inputs unset, which skips the target itself, still checks the package.
LISTS = ".lists"
STAGE1_LIST = "buck2/gen/projects.bzl"
# Stage 1's registry of the generators, whose writes CI takes for no checker files.
REGISTRY = "buck2/gen/generators.bzl"
PYTHON_BUCK = "buck2/python/BUCK"
CHECKER_TESTS = "buck2/python/checker_tests"
PY_TESTS = "buck2/python/tests"
GITIGNORE = ".gitignore"
LOCAL_CONFIG = ".buckconfig" + ".local"
TIMES = "test-times.tsv"
# The generator's own files, which each of its golden actions takes: lint.py and checker_files.bzl for the rows' check.
GENERATOR = (GITIGNORE, BOUNDS_BZL, CASE_KEY_PY, DECLARATIONS_BZL, "buck2/python/gen.py", GROUPS_BZL, PATHS_PY,
             RELEASE_TREE, LINT_PY, CHECKER_FILES_BZL)
# gen.py's own code beside itself: the modules that it runs and imports and those that it loads by path (_own_module),
# with theirs, but those of SHARED_CODE. Each comes from gen.py's own checkout, never from the tree that it renders: a
# check runs gen.py over a change's tree beside the runner's credentials.
CODE = (CASE_KEY_PY, RUN_INPUT_TABLE_PY, CLIENT_PINS_PY)
# The code that gen.py loads, as CODE, and that is child 1's projects generator's code too: each a checker file of
# buck2/checker_files.bzl and of the generator's code of buck2/gen/generators.bzl, which the golden checks run.
SHARED_CODE = (PATHS_PY,)

# Stage 1's packages, whose build file a person writes, with the filegroup there of every file of the package, tests/
# among them. Each loads nothing of buck2/python, since another repository copies buck2/rules/rocq, so its paths target
# is one of PY's (paths-<package>).
STAGE1_EXPORTS = {
    "buck2/gen": "//buck2/gen:py",
    "buck2/platforms": "//buck2/platforms:py",
    "buck2/rules/rocq": "//buck2/rules/rocq:py",
    "buck2/toolchains/rocq": "toolchains//rocq:py",
}
ROOT_EXPORT = "//:py_root"
EXPORTS_ALL = "//buck2/python:exports-all"
EXPORTS_PROJECTS = "//buck2/python:exports-projects"
FACTS_PROJECTS = "//buck2/python:facts-projects"
PY_PATHS = "//buck2/python:py.paths"
CHECKS_RULE = "ossv_checks"
WHOLE_TREE = 'read_config("ossv_tests", "whole_tree", "") == "true"'

# The paths that a unit's key holds or that stage 1's root globs read (the root BUCK's facts_root and dune_files, and
# a unit's folders); a package at or above a file they match would take it from them.
KEYED_GLOBS = ("release.yaml", "approvals.yaml", "dune-project", "theories/**", "toolchain/**", "notes/*.md",
               "projects/**", "**/dune", "**/dune-project", "**/dune-file", "**/dune-workspace")
# The one folder whose test files are planted trees' and no test of this tree.
PLANTED_TESTS = "dev/stream/tests/fixtures"
# Folders whose files are a test's data, not its tests.
DATA_FOLDERS = ("fixtures", "data")
# lint's cap of one file (tools/oft/facts.py MAX_BYTES).
LINT_FILE_CAP = 5 << 20

TEST_NAME = re.compile(r"test_[^/]*\.py")
PLACE_C = re.compile(r"projects/[^/]+/[^/]+/proofs/provenance/evidence/")
PROOFGEN = "dev/stream/proofgen/"
FLEET = "dev/stream/proofgen/fleet-tools/tools/"
STREAM_TESTS = "dev/stream/tests/"
WALKS = ("commit",)
COMMIT = re.compile(r"[0-9a-f]{40}")
# The fields of a row of declarations.bzl that set how its file runs, and those that a script row refuses.
RUNNER_FIELDS = ("group", "cwd", "pythonpath", "options")
NOT_WITH_SCRIPT = ("script_case",)
# The fields that only a row of declarations.bzl gives: `script`; `script_case`, (script, argument...), one more case
# of the file's action, which runs that script as `script` runs its file.
ROW_ONLY = ("script", "script_case")
# The bits of an entry that sit in a marked block: CUT, what the release cut removes (an internal path, or one that
# only an internal file reaches); PROJECT, what names a project, its facts or a set, which a block holds in an
# internal file too.
CUT, PROJECT = 1, 2

# The module-level literals of a test file's declarations, by the field of Declaration that holds each.
LITERALS = {
    "TEST_DATA": ("data", tuple), "TEST_FOLDERS": ("folders", tuple), "TEST_PATTERNS": ("patterns", tuple),
    "TEST_EXISTS": ("exists", tuple), "TEST_PATHS": ("paths", dict), "TEST_OUTSIDE": ("outside", dict),
    "TEST_FIXED_COMMITS": ("fixed_commits", dict), "IMAGE_CASES": ("image_cases", dict),
    "SKIP_REASONS": ("skip_reasons", tuple), "CUT_SKIP_REASONS": ("cut_skip_reasons", tuple),
    "NO_ACTION_SKIP_REASONS": ("no_action_skip_reasons", tuple),
    "TEST_NAMED": ("named", tuple), "TEST_FACTS": ("facts", bool), "TEST_CONTAINER_CASES": ("container_cases", tuple),
    "TEST_INNER": ("inner", tuple), "TEST_MADE_CASES": ("made_cases", tuple), "TEST_SCANS": ("scans", dict),
    "TEST_LISTS": ("lists", dict), "TEST_TOOL_COPIES": ("tool_copies", dict),
}
FIELDS = {field: (name, kind) for name, (field, kind) in LITERALS.items()}
SKIP_LISTS = tuple(name for name in LITERALS if name.endswith("SKIP_REASONS"))
Declaration = collections.namedtuple(
    "Declaration", "data folders patterns exists paths outside image_cases skip_reasons cut_skip_reasons named facts "
                   "fixed_commits container_cases inner made_cases no_action_skip_reasons scans lists tool_copies",
    defaults=((), (), (), (), {}, {}, {}, (), (), (), False, {}, (), (), (), (), {}, {}, {}))
Inputs = collections.namedtuple("Inputs", "files modules programs folders patterns exists")
Part = collections.namedtuple("Part", "lo hi ids seconds")
# A scan of TEST_SCANS as a target holds it: labels, the exports that give the files under its root; kinds, the names
# of the files that it takes, every file where none; excluded, {path or kind that it leaves out: its bits}; flags, the
# bits of its root.
Scan = collections.namedtuple("Scan", "labels kinds excluded flags")
CASE_PLATFORMS = {"checker": "-checker", "tests": "-cases"}
PART_INPUTS = ("data", "folders", "patterns", "exists", "paths", "scans")


def _image_ids(entry):
    """The cases of an entry of IMAGE_CASES."""
    return entry.get("cases") if isinstance(entry, dict) else entry


def _with_part_inputs(decl, entry):
    """decl with the inputs of entry, an entry of its IMAGE_CASES, joined to its own."""
    inputs = entry.get("inputs", {}) if isinstance(entry, dict) else {}
    return decl._replace(**{f: tuple(getattr(decl, f)) + tuple(inputs.get(f, ())) for f in PART_INPUTS
                            if f not in ("paths", "scans")},
                         paths=dict(decl.paths, **inputs.get("paths", {})),
                         scans=_both_scans(decl.scans, inputs.get("scans", {})))


class GenError(ValueError):
    """A tree, a row or a declaration that the generator writes no build file of, naming it."""


def _read_file(path):
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


def _starlark_file(rel):
    return rel.endswith(".bzl") or posixpath.basename(rel) == "BUCK"


# The syntax trees of the files read last: one test file's declarations, imports, cases and skip reasons are each read
# from its tree, one after another. The trees of every module at once would not fit in a pod's memory.
_tree_of = functools.lru_cache(maxsize=16)(ast.parse)


def _nodes(module):
    """The nodes of module in ast.walk's order, but for each name's Load, Store or Del, which says nothing here."""
    found = [module]
    for node in found:
        for field in node._fields:
            value = getattr(node, field, None)
            if isinstance(value, list):
                found += [v for v in value if isinstance(v, ast.AST)]
            elif isinstance(value, ast.AST) and not isinstance(value, ast.expr_context):
                found.append(value)
    return found


def _dotted(node):
    """The dotted name that node is, such as sys.path.insert; None for any other expression."""
    parts = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    return ".".join([node.id, *reversed(parts)]) if isinstance(node, ast.Name) else None


def _parse(text, where):
    try:
        return _tree_of(text)
    except (SyntaxError, ValueError) as e:
        raise GenError("%s: does not parse (%s)" % (where, e)) from None


def _assignments(module):
    """{name: value node} of each top-level assignment of module to one name."""
    out = {}
    for node in module.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            out[node.targets[0].id] = node.value
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value is not None:
            out[node.target.id] = node.value
    return out


def _literal(node, where, name):
    try:
        return ast.literal_eval(node)
    except (ValueError, TypeError, SyntaxError, MemoryError, RecursionError):
        raise GenError("%s: %s is no literal" % (where, name)) from None


def _summed(node):
    """node, an expression, with each sum of strings in it as the one string that it makes: the form that _q writes."""
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        parts = [_summed(node.left), _summed(node.right)]
        if all(isinstance(p, ast.Constant) and isinstance(p.value, str) for p in parts):
            return ast.Constant("".join(p.value for p in parts))
    elif isinstance(node, ast.Dict):
        return ast.Dict([k and _summed(k) for k in node.keys], [_summed(v) for v in node.values])
    elif isinstance(node, (ast.List, ast.Set, ast.Tuple)):
        return type(node)([_summed(e) for e in node.elts])
    return node


def _strings(node):
    """The string constants among the elements of node, a tuple or list display."""
    return tuple(e.value for e in getattr(node, "elts", ()) if isinstance(e, ast.Constant) and isinstance(e.value, str))


def strip_blocks(text):
    """text without its marked blocks, as tools/oft/release_tree.py's strip_internal_blocks reads them: each line from
    one that holds BEGIN through the next that holds END goes."""
    kept, inside = [], False
    for line in text.splitlines(True):
        if BEGIN in line:
            inside = True
        elif END in line:
            inside = False
        elif not inside:
            kept.append(line)
    return "".join(kept)


def _deep_tests(parts):
    """Whether a pattern of TEST_PATTERNS, by its parts, holds `**` right before a last part that begins with `test_`:
    the test files of that name at every depth under the rest, right in it among them."""
    return len(parts) > 1 and parts[-2] == "**" and parts[-1].startswith("test_")


def _stars_misplaced(pattern):
    """Whether pattern holds a `**` that is neither its last part nor right before a last part that begins with `test_`
    (_deep_tests), which TEST_PATTERNS refuses, as defs.bzl's pattern_matches does."""
    parts = pattern.split("/")
    kept = len(parts) - 1 if len(parts) > 1 and parts[-1] == "**" else len(parts) - 2 if _deep_tests(parts) else -1
    return any("**" in p for i, p in enumerate(parts) if i != kept)


def _pattern_regex(pattern):
    """A pattern of TEST_PATTERNS: `*` one part of a path, every other character itself, a last part `**` every path
    under each folder that the rest matches, and a `**` right before a last part that begins with `test_` any number of
    folders, none among them (_deep_tests)."""
    deep = pattern.endswith("/**")
    head = pattern[:-len("/**")] if deep else pattern
    lead, tests, name = head.rpartition("**/") if _deep_tests(head.split("/")) else ("", "", head)
    return re.compile(_star_regex(lead) + ("(?:[^/]+/)*" if tests else "") + _star_regex(name)
                      + ("/.+" if deep else ""))


def _star_regex(text):
    return "".join("[^/]*" if c == "*" else re.escape(c) for c in text)


def _under(path, top):
    """Whether path is top or under it; every path is under the root, ''."""
    return top == "" or path == top or path.startswith(top + "/")


def _parts_under(path, tops):
    """Whether path is at or under one of tops, a set of paths."""
    parts = path.split("/")
    return any("/".join(parts[:i]) in tops for i in range(1, len(parts) + 1))


def _norm(base, entry):
    """entry, a path of a declaration, from the root: a leading / means the root, else base; None where it leaves the
    tree."""
    joined = entry[1:] if entry.startswith("/") else posixpath.join(base, entry)
    joined = posixpath.normpath(joined) if joined else "."
    if joined == ".":
        return ""
    if joined == ".." or joined.startswith("../") or joined.startswith("/"):
        return None
    return joined


# The scans.

def _is_kind(entry):
    """Whether entry, what a scan leaves out, is a kind of files, a form of their names, and no path."""
    return "*" in entry


def _scan_problem(root, spec):
    """What is wrong with the form of spec, the scan of root in a TEST_SCANS; None where nothing is."""
    if not isinstance(root, str) or not root or not isinstance(spec, dict):
        return "is no dict of kinds and except"
    other = sorted(map(str, set(spec) - {"kinds", "except"}))
    if other:
        return "holds %s, none of kinds and except" % ", ".join(other)
    kinds, left = spec.get("kinds", ("*",)), spec.get("except", {})
    if not isinstance(kinds, tuple) or not kinds or not all(
            isinstance(k, str) and k.lstrip("!") and "/" not in k for k in kinds):
        return "holds the kinds %r, which are no tuple of names" % (kinds,)
    if not isinstance(left, dict) or not all(isinstance(e, str) and e and not (_is_kind(e) and "/" in e) for e in left):
        return "holds an except that is no dict of paths and kinds, each with its reason"
    bare = [e for e, why in left.items() if not isinstance(why, str) or not why.strip()]
    return "leaves out %s with no reason" % bare[0] if bare else None


def _scan_entries(scans, known=()):
    """Each path that scans, a TEST_SCANS, names: each root but those of known, and each path that a scan leaves out."""
    for root, spec in scans.items():
        if root not in known:
            yield root
        for e in spec.get("except", ()) if isinstance(spec, dict) else ():
            if not _is_kind(e):
                yield e


def _both_scans(mine, more):
    """The scans of a part that lays what the scans mine and those of more lay: of one root in both, the kinds of either
    and only what both leave out."""
    out = dict(mine, **more)
    for root in set(mine) & set(more):
        a, b = mine[root], more[root]
        out[root] = {"except": {e: why for e, why in a.get("except", {}).items() if e in b.get("except", {})}}
        if "kinds" in a and "kinds" in b:
            out[root]["kinds"] = tuple(dict.fromkeys(a["kinds"] + b["kinds"]))
    return out


def _row_scans(path, mine, theirs):
    """mine, the scans of the test file at path, with those of its row of declarations.bzl: of a root in both, the row
    gives only more that the scan leaves out."""
    out = dict(mine)
    for root, spec in theirs.items():
        own = mine.get(root)
        if own is None:
            out[root] = spec
            continue
        left = own.get("except", {})
        if not isinstance(spec, dict) or set(spec) != {"except"} or set(left) & set(spec["except"]):
            raise GenError("%s: its row of %s gives the scan of %s, which the file declares, something other than more "
                           "that it leaves out" % (path, DECLARATIONS_BZL, root))
        out[root] = dict(own, **{"except": dict(left, **spec["except"])})
    return out


def _kinds_regex(kinds):
    """The names of the files of kinds: `*` in a kind is any part of a name, and a kind that begins with `!` is every
    name that the rest of it is not."""
    return re.compile("|".join("(?!%s$)[^/]*" % _star_regex(k[1:]) if k.startswith("!") else _star_regex(k)
                               for k in kinds))


def _scan_takes(root, kinds, excluded):
    """The function that says whether the scan of root, of kinds and with excluded left out, takes a file, by its path;
    defs.bzl's scan_paths takes the same."""
    paths = [e for e in excluded if not _is_kind(e)]
    left = _kinds_regex([e for e in excluded if _is_kind(e)] or ["/"])
    wanted = _kinds_regex(kinds or ("*",))

    def takes(path):
        name = path.rsplit("/", 1)[-1]
        return (_under(path, root) and wanted.fullmatch(name) is not None and left.fullmatch(name) is None
                and not any(_under(path, e) for e in paths))
    return takes


def scan_files(tree, root, kinds, excluded):
    """The files of the tree that the scan of root, of kinds and with excluded left out, lays: test files and timing
    tables too, which no declared folder lays (laid_by_entry), since a test that scans the tree reads them."""
    return list(filter(_scan_takes(root, kinds, excluded), tree.files_under(root)))


def _packs_of_scan(root, kinds, excluded):
    """(kind, entry) of each folder of PACK_FOLDERS and pattern of PACK_PATTERNS whose every file the scan of root, of
    kinds and with excluded left out, takes by its declaration; none where it leaves out a kind, which any of them can
    hold. A pattern's last part is of a kind where the kind matches its text, since a `*` of the kind then takes
    whatever a `*` of the part does."""
    if any(_is_kind(e) for e in excluded):
        return
    named = _kinds_regex([k for k in kinds if not k.startswith("!")] or ["/"])
    for what, entry in [("folder", f) for f in PACK_FOLDERS] + [("pattern", p) for p in PACK_PATTERNS]:
        top, last = entry.split("/*", 1)[0], entry.rsplit("/", 1)[-1]
        if (_under(top, root) and not any(_under(top, e) or _under(e, top) for e in excluded)
                and (not kinds or what == "pattern" and last != "**" and named.fullmatch(last))):
            yield what, entry


def _scan(tree, test, entry, spec, resolve, present):
    """(the root, the Scan, the files that it lays) of entry, spec, one of the TEST_SCANS of test, with analyse's
    resolve and present. A check action's list lacks what a scan leaves out, so what a scan names is held to the tree
    over a whole listing alone."""
    def refuse(what):
        raise GenError("%s: TEST_SCANS of %s %s" % (test, entry, what))

    root, kinds, excluded = resolve("TEST_SCANS", entry), tuple(sorted(spec.get("kinds", ()))), {}
    whole = tree.listed_whole()
    if whole and present("TEST_SCANS", entry, root) and not tree.isdir(root):
        raise GenError("%s: TEST_SCANS names %s, which is no folder" % (test, entry))
    for left in spec.get("except", {}):
        path = left if _is_kind(left) else resolve("TEST_SCANS", left)
        if not _is_kind(left) and (path == root or not _under(path, root)):
            refuse("leaves out %s, which is not under it" % left)
        if whole and path != LOCAL_CONFIG and not _is_kind(left) and tree.is_file(path):
            refuse("leaves out %s, one file, though nothing holds that the test does not read it: leave out its folder "
                   "or its kind" % left)
        if _is_kind(left) or not whole or present("TEST_SCANS", left, path):
            excluded[path] = 0 if _is_kind(left) else tree.flags(path)
    files = scan_files(tree, root, kinds, excluded)
    if whole and not tree.cut:
        of_kinds = _scan_takes(root, kinds, ())
        for left, path in ((e, e if _is_kind(e) else resolve("TEST_SCANS", e)) for e in spec.get("except", {})):
            named = scan_files(tree, root, (left,), ()) if _is_kind(left) else tree.files_under(path) or [path]
            if not named:
                refuse("leaves out %s, which names no file under it" % left)
            if not any(map(of_kinds, named)):
                refuse("leaves out %s, of which its kinds take no file" % left)
    if whole and not files and not (tree.cut and tree.cut_removes(root)):
        raise GenError("%s: TEST_SCANS names %s, whose scan takes no file" % (test, entry))
    for f in files if whole else ():
        drop = dropped(tree, f)
        if drop:
            raise GenError("%s: TEST_SCANS names %s, whose scan takes %s, which no export gives: the export of %s "
                           "drops it %s" % (test, entry, f, drop[0] or "the root", drop[1]))
    return root, Scan(_exports_under(tree, root), kinds, excluded, tree.flags(root)), files


def _exports_under(tree, top):
    """The paths targets of the exports that give the files under top."""
    if top == "":
        return [EXPORTS_ALL]
    if _under(top, "projects"):
        return [EXPORTS_PROJECTS]
    return sorted({owner(tree, top)} | {_known_packages(tree)[p] for p in _packages_under(tree, top)})


def _root_path(path):
    """A folder of a row, `.` the root, from the root."""
    return "" if path in (".", "") else path


def _shown(path):
    return path or "."


def _q(s):
    """s as a string of a build file. oft lint reads LOCAL_CONFIG in one piece as the name of a private host."""
    return json.dumps(s).replace(LOCAL_CONFIG, '.buckconfig" + ".local')


class Tree:
    """A tree that the generator reads: the files under root, or, with paths, the lists of a check action that stand
    for the files of the tree that the action does not hold, beside the content of those that it does."""

    def __init__(self, root, rows=None, paths=None, cut=False):
        self.root = os.path.abspath(root)
        self.rows = rows or ROWS
        self.cut = cut
        self._paths = list(paths or ())
        self._by_lines = False
        # Whether the tree may hold only part of the files, those that the check of named packages takes, so that a test
        # file that it lacks is another check's: --packages and --check-layout, whose lists hold every one, find it.
        self.partial = bool(self._paths)
        self._cache = {}

    def path(self, rel):
        return os.path.join(self.root, *rel.split("/")) if rel else self.root

    def _memo(self, key, make):
        if key not in self._cache:
            self._cache[key] = make()
        return self._cache[key]

    # The rows.

    def folders(self):
        return tuple(self.rows.folders)

    def extra_tests(self):
        return tuple(self.rows.extra_tests)

    def kept(self):
        return self.rows.kept_records

    def own_exports(self):
        return tuple(p for p in self.rows.own_exports if not (self.cut and self.cut_removes(p)))

    # The tree's files.

    def _listing(self):
        def make():
            kinds = {}
            if self._paths:
                for name in self._paths:
                    with open(name, "rb") as f:
                        data = f.read().decode("utf-8", "surrogateescape")
                    if "\0" in data:
                        kinds.update(dict.fromkeys(p for p in data.split("\0") if p))
                        continue
                    self._by_lines = True
                    for line in data.splitlines():
                        if not line.strip():
                            continue
                        path, _, kind = line.partition("\t")
                        kinds[path] = kind or None
            elif os.path.exists(self.path(".git")):
                r = subprocess.run(["git", "-C", self.root, "ls-files", "-z", "--cached", "--others",
                                    "--exclude-standard"], capture_output=True)
                if r.returncode != 0:
                    raise GenError("git could not list the files of %s" % self.root)
                kinds = dict.fromkeys(p for p in r.stdout.decode("utf-8", "surrogateescape").split("\0") if p)
            else:
                kinds = dict.fromkeys(self._walk())
            files = sorted(p for p, k in kinds.items() if k != "dir")
            dirs = {p for p, k in kinds.items() if k == "dir"}
            for f in files:
                parts = f.split("/")
                for i in range(1, len(parts)):
                    dirs.add("/".join(parts[:i]))
            return files, set(files), dirs, kinds
        return self._memo("listing", make)

    def _walk(self):
        ignored = self._ignore_regex()
        out = []
        for d, dirs, files in os.walk(self.root):
            rel = os.path.relpath(d, self.root).replace(os.sep, "/")
            prefix = "" if rel == "." else rel + "/"
            dirs[:] = sorted(x for x in dirs if x not in (".git", ".jj", "buck-out")
                             and not ignored.fullmatch(prefix + x + "/"))
            for name in sorted(files):
                if not ignored.fullmatch(prefix + name):
                    out.append(prefix + name)
        return out

    def _ignore_regex(self):
        """One regular expression of the paths that the root .gitignore and paths.py's lists keep out of a checkout,
        a folder written with its trailing /."""
        alternatives = []
        for base, line in [("", l) for l in _gitignore_lines(self.text(GITIGNORE) or "")] + self._paths_ignores():
            dir_only = line.endswith("/")
            pat = line.rstrip("/")
            anchored = pat.startswith("/") or "/" in pat
            body = "".join("[^/]*" if c == "*" else "[^/]" if c == "?" else re.escape(c) for c in pat.lstrip("/"))
            lead = re.escape(base + "/") if base else ""
            alternatives.append((lead if anchored else lead + "(?:.*/)?") + body + ("/.*" if dir_only else "(?:/.*)?"))
        return re.compile("|".join("(?:%s)" % a for a in alternatives) or "(?!)")

    def _paths_ignores(self):
        dirs, patterns, _ = self.paths_lists()
        out = [("", d + "/") for d in dirs]
        out += [("", "/" + p[:-len("/**")] + "/") for p in patterns if p.endswith("/**")]
        return out

    def files(self):
        return self._listing()[0]

    def listed_whole(self):
        """Whether the listing holds every file of the tree, as git's, a walk's and a NUL-ended list's do. A check
        action's list, by lines, holds what the targets of its package lay, so none of what a scan leaves out."""
        self._listing()
        return not self._by_lines

    def files_under(self, folder):
        files = self.files()
        if not folder:
            return list(files)
        lo = bisect.bisect_left(files, folder + "/")
        hi = bisect.bisect_left(files, folder + "/\U0010ffff")
        return files[lo:hi]

    def is_file(self, rel):
        return rel in self._listing()[1]

    def isdir(self, rel):
        return rel == "" or rel in self._listing()[2]

    def exists(self, rel):
        return self.is_file(rel) or self.isdir(rel)

    def linked(self, rel):
        """The symbolic link at rel, or at the folder above it in the tree nearest the root; None where there is none."""
        links = self._cache.setdefault("links", {})
        parts = rel.split("/")
        for i in range(1, len(parts) + 1):
            here = "/".join(parts[:i])
            if here not in links:
                links[here] = os.path.islink(self.path(here))
            if links[here]:
                return here
        return None

    def _file(self, rel):
        """The path of the file rel of the tree, None where the tree holds no file there. A symbolic link at rel, or at
        a folder above it in the tree, could give gen.py a file from outside the tree, so rel is refused, naming the
        link, and nothing is read through it: gen.py reads the tree's data as the tree's own files."""
        link = self.linked(rel)
        if link is not None:
            raise GenError("%s: %s, which gen.py reads no data through" % (
                rel, "a symbolic link" if link == rel else "under %s, a symbolic link" % link))
        p = self.path(rel)
        return p if os.path.isfile(p) else None

    def has_content(self, rel):
        return self._file(rel) is not None

    def first_line(self, rel):
        """The first line of the file rel, at most 4 KiB of it, read before the rest; b"" where the tree holds no
        content of it."""
        p = self._file(rel)
        if p is None:
            return b""
        try:
            with open(p, "rb") as f:
                return f.readline(4096)
        except OSError:
            return b""

    def text(self, rel):
        """The text of the file rel, None where the tree holds no content of it. A build file or a .bzl file with a
        carriage return is refused: Starlark ends a line at a line feed alone, so what follows a comment's CR is
        comment to Buck2 and code to Python, whose own reading of newlines would hide the CR."""
        p = self._file(rel)
        if p is None:
            return None
        with open(p, encoding="utf-8", errors="surrogateescape", newline="") as f:
            text = f.read()
        if "\r" in text and _starlark_file(rel):
            raise GenError("%s: line %d holds a carriage return, which ends no line for Buck2"
                           % (rel, text[:text.index("\r")].count("\n") + 1))
        return text

    def read(self, rel):
        text = self.text(rel)
        if text is None:
            raise GenError("%s: the tree holds no content of it" % rel)
        return text

    # The lists that the tree's own files hold, read as data.

    def _module(self, rel, fallback=True):
        """The syntax tree of the file rel of the tree, or of this generator's own tree where fallback and the tree
        lacks it; None where neither holds it."""
        def make():
            text = self.text(rel)
            if text is None and fallback:
                p = os.path.join(REPO, *rel.split("/"))
                text = _read_file(p) if os.path.isfile(p) else None
            return None if text is None else _parse(text, rel)
        return self._memo(("module", rel, fallback), make)

    def _value(self, rel, name, default=None, fallback=True):
        module = self._module(rel, fallback)
        if module is None:
            return default
        node = _assignments(module).get(name)
        return default if node is None else _literal(_summed(node), rel, name)

    def release_lists(self):
        def make():
            internal = self._value(RELEASE_TREE, "INTERNAL", ())
            patterns = (tuple(self._value(RELEASE_TREE, "INTERNAL_PATTERNS", ()))
                        + tuple(self._value(RELEASE_TREE, "WRITTEN_AGAIN_PATTERNS", ())))
            facts = self._value(RELEASE_TREE, "FACT_FOLDERS", ())
            marker = self._value(RELEASE_TREE, "GITIGNORE_MARKER", None)
            exact = {e.rstrip("/") for e in internal}
            regex = re.compile("|".join("(?:%s)" % "[^/]*".join(map(re.escape, p.split("*"))) for p in patterns)
                               or "(?!)")
            return exact, regex, tuple(facts), marker
        return self._memo("release", make)

    def paths_lists(self):
        def make():
            shared = self._value(PATHS_PY, "SHARED", ())
            return (tuple(self._value(PATHS_PY, "IGNORED_DIRS", ())),
                    tuple(self._value(PATHS_PY, "IGNORED_PATTERNS", ())),
                    tuple("/" + p.replace("{project}", "*") for p in shared))
        return self._memo("paths", make)

    def cut_removes(self, rel):
        """Whether the release cut removes rel: at or under an entry of release_tree.py's INTERNAL, or a match of its
        INTERNAL_PATTERNS or WRITTEN_AGAIN_PATTERNS."""
        exact, regex, _, _ = self.release_lists()
        return bool(rel) and (_parts_under(rel, exact) or regex.fullmatch(rel) is not None)

    def under_facts(self, rel):
        """Whether rel lies under a folder of the facts by a part below it that is a name (release_tree.py's
        _under_facts), which a kept build file names only inside a marked block."""
        facts = self.release_lists()[2]
        parts = rel.split("/", 2)
        return (len(parts) > 1 and parts[0] in facts
                and re.match(r"[A-Za-z0-9._+-]*", parts[1]).group() not in ("", "..."))

    def flags(self, rel, reached_cut=False):
        bits = self._cache.setdefault("flags", {})
        if rel not in bits:
            bits[rel] = (CUT if self.cut_removes(rel) else 0) | (PROJECT if self.under_facts(rel) else 0)
        return bits[rel] | (CUT if reached_cut else 0)

    def declarations(self):
        def make():
            rows = self._value(DECLARATIONS_BZL, "DECLARATIONS", {}, fallback=False)
            if not isinstance(rows, dict):
                raise GenError("%s: DECLARATIONS is no dict" % DECLARATIONS_BZL)
            return rows
        return self._memo("declarations", make)

    def script_sha256(self):
        return self._value(DECLARATIONS_BZL, "SCRIPT_SHA256", {}, fallback=False)

    def bound(self):
        value = self._value(BOUNDS_BZL, "BOUND_S", None)
        if not isinstance(value, (int, float)) or value <= 0:
            raise GenError("%s: no BOUND_S of seconds" % BOUNDS_BZL)
        return value

    def ceiling(self):
        value = self._value(BOUNDS_BZL, "CEILING_S", None)
        if not isinstance(value, (int, float)) or value < self.bound():
            raise GenError("%s: no CEILING_S of seconds at least BOUND_S" % BOUNDS_BZL)
        return value

    def groups(self):
        return set(self._value(GROUPS_BZL, "GROUPS", {}))

    def outside_names(self):
        return set(self._value(OUTSIDE_BZL, "OUTSIDE", {}, fallback=False))

    def client_rows(self):
        """The names of the client rows of OUTSIDE_BZL, ("client", size) each."""
        table = self._value(OUTSIDE_BZL, "OUTSIDE", {}, fallback=False)
        return {name for name, row in table.items() if isinstance(row, tuple) and row[:1] == ("client",)}

    def client_pins(self):
        """{tool: SHA-256} of each file of the FILES of gen.py's own CLIENT_PINS_PY; none where the tree holds no
        content of that file."""
        if not self.has_content(CLIENT_PINS_PY):
            return {}
        return {pin.tool: pin.sha256 for pin in _own_module(CLIENT_PINS_PY).FILES}

    def archive_sets(self):
        return dict(self._value(COMMIT_INPUTS_BZL, "ARCHIVE_SETS", {}, fallback=False))

    def container_reasons(self):
        """The reasons of container_cases.py, its module-level strings whose name ends in _REASON, or None where the
        tree has no such file."""
        def make():
            module = self._module(CONTAINER_CASES, fallback=False)
            if module is None:
                return None
            return {_literal(v, CONTAINER_CASES, k) for k, v in _assignments(module).items() if k.endswith("_REASON")}
        return self._memo("container", make)

    def whole_tree(self):
        """Whether the tree's own LOCAL_CONFIG sets [ossv_tests] whole_tree, the sign of an internal tree, as Buck2 and
        WHOLE_TREE read it: the last line of the key stands, and only the value true sets it."""
        section, found = None, False
        for line in (self.text(LOCAL_CONFIG) or "").splitlines():
            line = line.strip()
            if line.startswith("[") and line.endswith("]"):
                section = line[1:-1].strip()
            elif section == "ossv_tests" and "=" in line:
                key, _, value = line.partition("=")
                if key.strip() == "whole_tree":
                    found = value.strip() == "true"
        return found

    def checker_globs(self):
        def make():
            module = self._module(CHECKER_FILES_BZL)
            if module is None:
                return (), ()
            values = _assignments(module)
            return _strings(values.get("CHECKER_GLOBS")), _strings(values.get("NOT_CHECKER_GLOBS"))
        return self._memo("checker", make)


def _gitignore_lines(text):
    return [l.strip() for l in text.splitlines() if l.strip() and not l.strip().startswith(("#", "!"))]


# The rows.

def row_of(tree, path):
    """The row whose folder holds path, the deepest where two do, or None."""
    d, best = posixpath.dirname(path), None
    for row in tree.folders():
        if d == row.path or (row.subfolders and d.startswith(row.path + "/")):
            if best is None or len(row.path) > len(best.path):
                best = row
    return best


def kept_record(path, kept=None):
    """The place of the kept record at path, or None: (c) by its path, the others by KEPT_RECORDS."""
    if PLACE_C.match(path):
        return "(c)"
    return (KEPT_RECORDS if kept is None else kept).get(path)


def _keyed(tree):
    def make():
        checker, not_checker = tree.checker_globs()
        keyed = [_glob_regex(g) for g in KEYED_GLOBS]
        checker = [_glob_regex(g) for g in checker if not g.startswith(".buck")]
        not_checker = [_glob_regex(g) for g in not_checker]
        return keyed, checker, not_checker
    return tree._memo("keyed", make)


def _keyed_file(tree, path):
    keyed, checker, not_checker = _keyed(tree)
    if any(r.fullmatch(path) for r in keyed):
        return True
    return any(r.fullmatch(path) for r in checker) and not any(r.fullmatch(path) for r in not_checker)


def _admitted(tree, rel):
    """Whether lint admits a file at rel: a row of the TABLE of gen.py's own paths.py, or an entry of lint.py's lists
    of what lint alone judges."""
    def make():
        module = tree._module(LINT_PY)
        values = _assignments(module) if module is not None else {}
        return [p for name in ("LINT_ONLY_HAND", "LINT_ONLY_INTERNAL") for p in _strings(values.get(name))]
    if _own_module(PATHS_PY).classify(rel):
        return True
    for p in tree._memo("admitted", make):
        if p.endswith("/") and rel.startswith(p) or rel == p or _glob_regex(p).fullmatch(rel):
            return True
    return False


def check_rows(tree):
    """Refuse, naming it, each row that no build file may serve, and each file that would stand in for gen.py's code
    (_shadows)."""
    problems = []
    folders = tree.folders()
    groups = tree.groups()
    kept_folders = {posixpath.dirname(p) for p in tree.kept()}
    for row in folders:
        name = "row %s" % row.path
        if row.group not in groups:
            problems.append("%s: its group %s is no group of %s" % (name, row.group, GROUPS_BZL))
        if any(part in DATA_FOLDERS for part in row.path.split("/")):
            problems.append("%s: a row inside a fixtures/ or data folder" % name)
        if any(_under(row.path, k) for k in kept_folders) or PLACE_C.match(row.path + "/"):
            problems.append("%s: a row in a kept record" % name)
        for other in folders:
            if other is not row and other.subfolders and row.path.startswith(other.path + "/"):
                problems.append("%s: a row under %s, whose row covers its subfolders" % (name, other.path))
        package = row.package
        if not package or package == "." or package.startswith("projects/") or package == "projects":
            problems.append("%s: its package %s is no folder a build file may serve" % (name, _shown(package)))
            continue
        keyed = next((f for f in tree.files_under(package) if _keyed_file(tree, f)), None)
        if keyed is None and any(_under(k, package) for k in ("theories", "toolchain", "notes")):
            keyed = package
        if keyed is not None:
            problems.append("%s: its package %s sits at or above %s, which a unit's key or a root glob of stage 1 "
                            "reads" % (name, package, keyed))
        if not _admitted(tree, package + "/BUCK"):
            problems.append("%s: lint admits no build file at %s/BUCK" % (name, package))
    problems += ["%s: named as %s, a module of gen.py's code, which an import of it by name can take in its place"
                 % shadow for shadow in _shadows(tree)]
    if problems:
        raise GenError("\n".join(sorted(set(problems))))


def _shadows(tree):
    """(path, module name) of each module file and folder of tree in a folder of gen.py's code, named as a module of
    that code, that is no file of it. gen.py loads its code by path, but a check action runs gen.py from the
    tree that it checks, and run.py imports client_pins.py with its folder first on sys.path, where Python's path finder
    takes a package folder before a module file of the same name."""
    own = (posixpath.join(PY, "gen.py"),) + CODE + SHARED_CODE
    modules = {posixpath.basename(f)[:-len(".py")] for f in own}
    suffixes = importlib.machinery.all_suffixes()
    out = set()
    for folder in sorted({posixpath.dirname(f) for f in own}):
        for rel in tree.files_under(folder):
            name, sep, _ = rel[len(folder) + 1:].partition("/")
            if sep and name in modules:
                out.add((posixpath.join(folder, name) + "/", name))
            elif not sep and rel not in own:
                out.update((rel, name[:-len(s)]) for s in suffixes if name.endswith(s) and name[:-len(s)] in modules)
    return sorted(out)


# The test files.

def _unlaid_pytest_files(tree, tests):
    """What to say of each file of PYTEST_FILES or PYTEST_TABLE_FILES on the path of a test file of tests whose row's
    `always` does not name it: pytest reads it in a checkout, and no action would lay it."""
    rows = {}
    for test in tests:
        folder = test
        while folder:
            folder = posixpath.dirname(folder)
            rows.setdefault(folder, set()).add(row_of(tree, test))
    said = []
    for path in tree.files():
        folder, name = posixpath.split(path)
        if folder not in rows or name not in PYTEST_FILES + PYTEST_TABLE_FILES:
            continue
        if path in NO_PYTEST_TABLE and not (tree.has_content(path) and _PYTEST_TABLE.search(tree.text(path))):
            continue
        lacking = sorted(r.path for r in rows[folder] if path not in r.always)
        if lacking:
            said.append("%s: pytest reads it for the tests of %s, and no action lays it: name it in `always` of that "
                        "row of gen.py's FOLDERS%s"
                        % (path, ", ".join(lacking), ", or in its NO_PYTEST_TABLE where it holds no setting of pytest"
                           if name in PYTEST_TABLE_FILES and path not in NO_PYTEST_TABLE else ""))
    return said


def _hiding_modules(tree, tests):
    """What to say of each module with the name of one of Python's own, or of START_MODULES, in a folder above a test
    file of tests or on its import path. A test's program can look there first, so in a checkout such a file
    takes the place of Python's module for each program that asks for it, also for one that no file of the tree imports
    by that name, and then no action lays it."""
    folders = set()
    for test in tests:
        folders.update("" if p == "." else p for p in runner(tree, test).pythonpath)
        folder = test
        while folder:
            folder = posixpath.dirname(folder)
            folders.add(folder)
    # The longest first, since .so ends an extension module's longer suffixes too
    suffixes = sorted(importlib.machinery.all_suffixes(), key=len, reverse=True)
    said = []
    for path in tree.files():
        folder, name = posixpath.split(path)
        suffix = next((s for s in suffixes if name.endswith(s)), None)
        if suffix is None:
            continue
        name = name[:-len(suffix)]
        if name == "__init__":
            folder, name = posixpath.split(folder)
        if folder not in folders:
            continue
        if name in START_MODULES:
            said.append("%s: Python runs it at the start of each program of the tests, and no action lays it: rename it"
                        % path)
        elif name in sys.stdlib_module_names:
            said.append("%s: it can hide Python's own module %s from the tests, and no action lays it: rename it"
                        % (path, name))
    return said


def discover(tree):
    """The test files of the tree: each test_*.py under a row of FOLDERS but the planted fixtures (PLANTED_TESTS) and
    the kept records, and each file of EXTRA_TESTS, where lists stand for the tree each that they hold; a test file
    under no row is refused, naming it, and so is a *_test.py under a row, which pytest collects by its name and
    which no target would run, and a row of declarations.bzl that names no test file, as one that was renamed leaves
    it: what the row asks for, a script_case among it, would run nowhere. Refused too is each file that a checkout
    would load for a test and no action lays (_unlaid_pytest_files, _hiding_modules)."""
    def make():
        stray, found = [], []
        kept = tree.kept()
        for path in tree.files():
            name = path.rsplit("/", 1)[-1]
            if name.endswith("_test.py") and not TEST_NAME.fullmatch(name) and row_of(tree, path) is not None:
                raise GenError("%s: a file that pytest collects by its name, which gen.py's targets do not run: name "
                               "it test_*.py" % path)
            if not TEST_NAME.fullmatch(name):
                continue
            if _under(path, PLANTED_TESTS) or kept_record(path, kept) is not None:
                continue
            (found if row_of(tree, path) is not None else stray).append(path)
        for path in tree.extra_tests():
            if not tree.is_file(path):
                if tree.partial or (tree.cut and tree.cut_removes(path)):
                    continue
                stray.append("%s (of EXTRA_TESTS, which the tree lacks)" % path)
            elif row_of(tree, path) is None:
                stray.append(path)
            else:
                found.append(path)
        if stray:
            raise GenError("test files under no row of gen.py's FOLDERS: %s" % ", ".join(sorted(set(stray))))
        lost = sorted(set(tree.declarations()) - set(found))
        lost = [p for p in lost if not (tree.partial or (tree.cut and tree.cut_removes(p)))]
        if lost:
            raise GenError("\n".join("%s: a row of %s names it, and it is no test file of the tree"
                                     % (p, DECLARATIONS_BZL) for p in lost))
        unheld = sorted(p for p in tree.script_sha256() if "script" not in tree.declarations().get(p, {}))
        if unheld:
            raise GenError("\n".join("%s: SCRIPT_SHA256 of %s names it, and its row holds no script"
                                     % (p, DECLARATIONS_BZL) for p in unheld))
        unlaid = _unlaid_pytest_files(tree, found) + _hiding_modules(tree, found)
        if unlaid:
            raise GenError("\n".join(unlaid))
        return sorted(set(found))
    return tree._memo("discover", make)


def _row_marked(tree, path, row):
    """Whether row, the row of declarations.bzl of the file at path, names what a build file holds only in a marked
    block, so that it sits in one itself and the release cut takes it out."""
    fields = {f: tuple(row[f]) if isinstance(row[f], list) else row[f] for f in FIELDS if f in row}
    entries = _path_entries(Declaration(**fields))
    return any(_marked_entry(tree, posixpath.dirname(path), e) for _, e in entries)


def _ids_of(module):
    """The cases that module writes: each class, each `Class::method` of it whose name starts with test, and each
    top-level function whose name starts with test. A case that it makes at import is none of them: its TEST_MADE_CASES
    names that case (_case_ids)."""
    out = set()
    for node in module.body:
        if isinstance(node, ast.ClassDef):
            out.add(node.name)
            for item in node.body:
                if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)) and item.name.startswith("test"):
                    out.add("%s::%s" % (node.name, item.name))
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test"):
            out.add(node.name)
    return out


def declaration(path, text):
    """The declarations of the test file at path, from its module-level literals; it imports nothing."""
    module = _parse(text, path)
    values = _assignments(module)
    found = {}
    for name, (field, kind) in LITERALS.items():
        if name not in values:
            continue
        value = _literal(values[name], path, name)
        if kind is bool:
            if value is not True:
                raise GenError("%s: %s is not True" % (path, name))
        elif not isinstance(value, kind):
            raise GenError("%s: %s is no %s" % (path, name, kind.__name__))
        found[field] = value
    d = Declaration(**found)
    _check_declaration(path, d, module, values)
    return d


def _check_declaration(path, d, module, values):
    for field in ("data", "folders", "patterns", "exists", "skip_reasons", "cut_skip_reasons", "no_action_skip_reasons",
                  "named", "container_cases", "inner", "made_cases"):
        for e in getattr(d, field):
            if not isinstance(e, str) or not e:
                raise GenError("%s: %s holds %r, which is no path or name" % (path, FIELDS[field][0], e))
    for field in ("paths", "outside", "lists"):
        for k, v in getattr(d, field).items():
            if not isinstance(k, str) or not isinstance(v, str):
                raise GenError("%s: %s holds %r: %r, which is no pair of strings" % (path, FIELDS[field][0], k, v))
    for sources, cases in d.tool_copies.items():
        for held, what in ((sources, "sources"), (cases, "cases")):
            if not isinstance(held, tuple) or not held or not all(isinstance(e, str) and e for e in held):
                raise GenError("%s: TEST_TOOL_COPIES holds %r, which is no tuple of %s" % (path, held, what))
        for source in sources:
            word, _, folder = source.partition(" ")
            if word not in TOOL_SOURCES or folder[:1] not in ("", "/") or folder == "/":
                raise GenError("%s: TEST_TOOL_COPIES holds %r, which is none of %s, alone or with a folder from the "
                               "root" % (path, source, ", ".join(TOOL_SOURCES)))
    for folder, reason in d.lists.items():
        if not folder or not reason.strip():
            raise GenError("%s: TEST_LISTS holds %r: %r, which is no folder with its reason" % (path, folder, reason))
    for root, spec in d.scans.items():
        problem = _scan_problem(root, spec)
        if problem:
            raise GenError("%s: TEST_SCANS of %s %s" % (path, root, problem))
    for image, entry in d.image_cases.items():
        if image not in CASE_PLATFORMS:
            raise GenError("%s: IMAGE_CASES names the platform %s, none of %s" % (
                path, image, ", ".join(sorted(CASE_PLATFORMS))))
        if isinstance(entry, dict):
            if "cases" not in entry:
                raise GenError("%s: IMAGE_CASES of %s holds no cases" % (path, image))
            inputs = entry.get("inputs", {})
            other = sorted(set(entry) - {"cases", "inputs"}) or (sorted(set(inputs) - set(PART_INPUTS))
                                                                 if isinstance(inputs, dict) else ["inputs"])
            if other:
                raise GenError("%s: IMAGE_CASES of %s holds %s, none of cases and inputs of %s" % (
                    path, image, ", ".join(map(str, other)), ", ".join(PART_INPUTS)))
            for field, value in inputs.items():
                if field == "scans":
                    problems = [(r, _scan_problem(r, s)) for r, s in value.items()] if isinstance(value, dict) else [
                        ("scans", "is no dict of scans")]
                    for r, problem in problems:
                        if problem:
                            raise GenError("%s: IMAGE_CASES of %s: the scan of %s %s" % (path, image, r, problem))
                    continue
                pairs = value.items() if field == "paths" and isinstance(value, dict) else None
                if field == "paths" and (pairs is None or not all(isinstance(k, str) and isinstance(v, str)
                                                                  for k, v in pairs)):
                    raise GenError("%s: IMAGE_CASES of %s holds paths that are no pairs of strings" % (path, image))
                if field != "paths" and (not isinstance(value, (tuple, list))
                                         or not all(isinstance(e, str) and e for e in value)):
                    raise GenError("%s: IMAGE_CASES of %s holds %s that are no paths" % (path, image, field))
        ids = _image_ids(entry)
        if not isinstance(ids, (tuple, list)) or not all(isinstance(i, str) for i in ids):
            raise GenError("%s: IMAGE_CASES of %s holds no tuple of test identifiers" % (path, image))
    written = _ids_of(module)
    classes = {node.name for node in module.body if isinstance(node, ast.ClassDef)}
    for case in d.made_cases:
        owner, sep, name = case.rpartition("::")
        if case in written:
            raise GenError("%s: TEST_MADE_CASES holds %s, a case that the file writes" % (path, case))
        if not name.startswith("test") or (sep and owner not in classes):
            raise GenError("%s: TEST_MADE_CASES holds %s, which is no test function or test method of a class that the "
                           "file writes" % (path, case))
    twice = sorted(c for c in set(d.made_cases) if d.made_cases.count(c) > 1)
    if twice:
        raise GenError("%s: TEST_MADE_CASES holds %s twice" % (path, twice[0]))
    defined = written | set(d.made_cases)
    for case in (*(c for cases in d.tool_copies.values() for c in cases if c not in classes), *d.container_cases,
                 *(i for entry in d.image_cases.values() for i in _image_ids(entry))):
        base, param = (case[:case.index("[")], case[case.index("[") + 1:-1]) if case.endswith("]") and "[" in case \
            else (case, None)
        known = None if param is None or base not in defined else _param_ids(module, base)
        if base not in defined or (known is not None and param not in known):
            raise GenError("%s: %s names %s, a case that the file does not define" % (
                path, "TEST_CONTAINER_CASES" if case in d.container_cases else "TEST_TOOL_COPIES"
                if any(case in cases for cases in d.tool_copies.values()) else "IMAGE_CASES", case))
    for name, spec in d.fixed_commits.items():
        node = values.get(name)
        value = None if node is None else _literal(node, path, name)
        commits = value if isinstance(value, tuple) else (value,)
        if not commits or not all(isinstance(c, str) and COMMIT.fullmatch(c) for c in commits):
            raise GenError("%s: TEST_FIXED_COMMITS names %s, whose value is no full 40-character commit or tuple of "
                           "them" % (path, name))
        if (not isinstance(spec, dict) or spec.get("walk") not in WALKS
                or not isinstance(spec.get("paths"), tuple) or set(spec) - {"paths", "walk"}):
            raise GenError("%s: TEST_FIXED_COMMITS' entry %s holds no paths and walk (%s)" % (path, name,
                                                                                            ", ".join(WALKS)))
    both = set(d.data) & set(d.named)
    if both:
        raise GenError("%s: %s is in both TEST_DATA and TEST_NAMED" % (path, sorted(both)[0]))


def _param_ids(module, case):
    """The parameter ids of case, a function or `Class::method` of module, as _params_of gives them."""
    parts = case.split("::")
    body = module.body
    for part in parts[:-1]:
        body = next((n.body for n in body if isinstance(n, ast.ClassDef) and n.name == part), [])
    return _params_of(next((n for n in body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
                            and n.name == parts[-1]), None))


def _params_of(node):
    """The parameter ids of the function node in the order that pytest collects them, where each of its
    pytest.mark.parametrize decorators gives them as an `ids=` literal (joined with `-`, the decorator nearest the
    function first, as pytest joins them); None where one does not, so that its ids are not read."""
    lists = []
    for deco in reversed(getattr(node, "decorator_list", [])):
        if not (isinstance(deco, ast.Call) and ast.unparse(deco.func).endswith("mark.parametrize")):
            continue
        ids = next((k.value for k in deco.keywords if k.arg == "ids"), None)
        try:
            ids = ast.literal_eval(ids) if ids is not None else None
        except (ValueError, TypeError, SyntaxError):
            ids = None
        if not isinstance(ids, (list, tuple)) or not all(isinstance(i, str) for i in ids):
            return None
        lists.append(ids)
    if not lists:
        return None
    joined = [""]
    for ids in lists:
        joined = [(j + "-" + i) if j else i for j in joined for i in ids]
    return joined


# The fields that a row of declarations.bzl may give beside a file's own literals.
JOINABLE = ("data", "folders", "patterns", "exists", "paths", "outside", "named", "inner", "image_cases", "scans",
            "lists")


def _path_entries(d, known=()):
    """(its literal's name, entry) of each path or pattern that the declaration d names: each entry of a list, each
    folder and list of TEST_PATHS, each path of TEST_OUTSIDE, each path of TEST_SCANS but the roots of known, each
    folder of TEST_LISTS and of a source of TEST_TOOL_COPIES, and each path of the inputs of an IMAGE_CASES entry."""
    for field in ("data", "folders", "patterns", "exists", "named", "inner"):
        for e in getattr(d, field):
            yield FIELDS[field][0], e
    for folder, entry in d.paths.items():
        yield "TEST_PATHS", folder
        yield "TEST_PATHS", entry
    for entry in d.outside.values():
        yield "TEST_OUTSIDE", entry
    for entry in _scan_entries(d.scans, known):
        yield "TEST_SCANS", entry
    for folder in d.lists:
        yield "TEST_LISTS", folder
    for folder in dict.fromkeys(s.partition(" ")[2] for sources in d.tool_copies for s in sources):
        if folder:
            yield "TEST_TOOL_COPIES", folder
    for case in d.image_cases.values():
        for field, value in (case.get("inputs", {}) if isinstance(case, dict) else {}).items():
            for e in (_scan_entries(value, known) if field == "scans" else
                      list(value) + list(value.values()) if isinstance(value, dict) else value):
                yield "IMAGE_CASES", e


def _marked_entry(tree, base, entry):
    """Whether entry, a path or a pattern of a declaration of a file in the folder base, names what a build file holds
    only in a marked block: what the release cut removes, or what names a project (CUT, PROJECT)."""
    path = _norm(base, entry) if isinstance(entry, str) else None
    if path is None:
        return False
    parts = path.split("/")
    return bool(tree.flags("/".join(parts[:next((i for i, p in enumerate(parts) if "*" in p), len(parts))])))


def _joined(tree, path, d, row, fields):
    """d, the literals of the file at path, with the entries of its row of declarations.bzl joined: a row beside
    literals gives only JOINABLE fields, each entry one that a build file holds only in a marked block, as each set of
    archives of TEST_OUTSIDE, and of IMAGE_CASES only more inputs of an entry that the literals hold."""
    other = sorted(set(fields) - set(JOINABLE))
    if other:
        raise GenError("%s: a file with declarations of its own and a row of %s that holds %s" % (
            path, DECLARATIONS_BZL, ", ".join(other)))
    extra = Declaration(**{f: tuple(row[f]) if isinstance(row[f], list) else row[f] for f in fields})
    base = posixpath.dirname(path)
    no_sets = extra._replace(outside={n: e for n, e in extra.outside.items() if not n.startswith("set:")})
    known = set(d.scans).union(*(case.get("inputs", {}).get("scans", ()) for case in d.image_cases.values()
                                 if isinstance(case, dict)))
    plain = [e for _, e in _path_entries(no_sets, known) if not _marked_entry(tree, base, e)]
    if plain:
        raise GenError("%s: its row of %s beside its own declarations names %s, which the cut keeps and which names "
                       "no project: the file declares it itself" % (path, DECLARATIONS_BZL, ", ".join(map(str, plain))))
    joined = {}
    for f in fields:
        mine, theirs = getattr(d, f), getattr(extra, f)
        if f == "image_cases":
            out = dict(mine)
            for key, entry in theirs.items():
                if key not in mine or not isinstance(entry, dict) or set(entry) != {"inputs"}:
                    raise GenError("%s: its row of %s gives IMAGE_CASES %s, which is no inputs of an entry that the "
                                   "file declares" % (path, DECLARATIONS_BZL, key))
                own = mine[key] if isinstance(mine[key], dict) else {"cases": mine[key]}
                inputs = dict(own.get("inputs", {}))
                for field, value in entry["inputs"].items():
                    inputs[field] = dict(inputs.get(field, {}), **value) if field == "paths" else _row_scans(
                        path, inputs.get(field, {}), value) if field == "scans" else (
                        tuple(inputs.get(field, ())) + tuple(value))
                out[key] = dict(own, inputs=inputs)
            joined[f] = out
            continue
        if f == "scans":
            joined[f] = _row_scans(path, mine, theirs)
            continue
        both = sorted(set(mine) & set(theirs))
        if both:
            raise GenError("%s: %s names %s in the file and in its row of %s" % (path, FIELDS[f][0], both[0],
                                                                                 DECLARATIONS_BZL))
        joined[f] = dict(mine, **theirs) if isinstance(mine, dict) else tuple(mine) + tuple(theirs)
    return d._replace(**joined)


def declared(tree, path):
    """(the declarations of the test file at path, its row of declarations.bzl or None). A shipped file's literals name
    nothing that a build file holds only in a marked block, since the release ships its text: its row, in a marked
    block, names those entries, joined to the literals (_joined). A row of the runner's fields alone sits beside them."""
    def make():
        text = tree.read(path)
        d = declaration(path, text)
        if not tree.cut_removes(path):
            base = posixpath.dirname(path)
            named = ["%s: %s names %s, which the cut removes or which names a project: a shipped test file names it "
                     "only in its row of %s, in a marked block" % (path, name, e, DECLARATIONS_BZL)
                     for name, e in _path_entries(d) if _marked_entry(tree, base, e)]
            if named:
                raise GenError("\n".join(named))
        row = tree.declarations().get(path)
        if row is None:
            return d, None
        if not isinstance(row, dict) or not isinstance(row.get("reason"), str):
            raise GenError("%s: its row of %s is no dict with a reason" % (path, DECLARATIONS_BZL))
        fields = set(row) - set(RUNNER_FIELDS) - {"reason", "skip_reasons"} - set(ROW_ONLY) - set(NOT_WITH_SCRIPT)
        unknown = fields - set(FIELDS)
        if unknown:
            raise GenError("%s: its row of %s holds %s, no field of a declaration" % (path, DECLARATIONS_BZL,
                                                                                   ", ".join(sorted(unknown))))
        if fields:
            if any(getattr(d, f) != Declaration._field_defaults[f] for f in FIELDS):
                d = _joined(tree, path, d, row, fields)
            else:
                d = Declaration(**{f: tuple(row[f]) if isinstance(row[f], list) else row[f] for f in fields})
            _check_declaration(path, d, _parse(text, path), _assignments(_parse(text, path)))
        if "script_case" in row:
            value = row["script_case"]
            if not isinstance(value, (tuple, list)) or not value or not all(isinstance(e, str) and e for e in value):
                raise GenError("%s: its row of %s holds script_case %r, which is no tuple of strings" % (
                    path, DECLARATIONS_BZL, value))
        if "script" in row:
            if any(k in row for k in NOT_WITH_SCRIPT):
                raise GenError("%s: a script row of %s with %s" % (path, DECLARATIONS_BZL, ", ".join(
                    k for k in NOT_WITH_SCRIPT if k in row)))
            if not text.strip():
                raise GenError("%s: an empty script, whose exit status 0 would pass its action" % path)
            holds = hashlib.sha256(text.encode("utf-8", "surrogateescape")).hexdigest()
            if tree.script_sha256().get(path) != holds:
                raise GenError("%s: its exit status is its action's whole verdict, which an emptied script would pass, "
                               "so SCRIPT_SHA256 of %s holds the file's SHA-256: once its change is read, write %s there"
                               % (path, DECLARATIONS_BZL, holds))
        return d, row
    return tree._memo(("declared", path), make)


def runner(tree, test):
    """The row of test with the runner's fields of its row of declarations.bzl in place of its folder's."""
    row = row_of(tree, test)
    if row is None:
        raise GenError("%s: a test file under no row of gen.py's FOLDERS" % test)
    drow = tree.declarations().get(test)
    if drow is not None and not isinstance(drow, dict):
        raise GenError("%s: its row of %s is no dict" % (test, DECLARATIONS_BZL))
    if drow:
        fields = {k: tuple(drow[k]) if isinstance(drow[k], list) else drow[k] for k in RUNNER_FIELDS if k in drow}
        row = row._replace(**fields)
    return row


def declaring(tree):
    """The test files whose declarations hold TEST_FIXED_COMMITS, which --list --declares prints and the list of
    COMMIT_INPUTS_TEST takes. A partial tree, a check action's, holds the content of each program of the lists that it
    checks, these files among them, and the paths alone of other files: a test file there of no content is left out."""
    def may(t):
        # most files hold neither, and to read the declarations of each would parse every test file of the tree
        row = tree.declarations().get(t)
        return "TEST_FIXED_COMMITS" in tree.read(t) or isinstance(row, dict) and "fixed_commits" in row
    return tree._memo("declaring", lambda: [
        t for t in discover(tree)
        if not (tree.partial and not tree.has_content(t)) and may(t) and declared(tree, t)[0].fixed_commits])


# The imports.

def _first_line(tree, rel):
    text = tree.text(rel)
    return "" if text is None else text.split("\n", 1)[0]


def _python(tree, rel):
    line = _first_line(tree, rel)
    return rel.endswith(".py") or (line.startswith("#!") and "python" in line)


def _script(tree, rel):
    return rel.endswith(".py") or _first_line(tree, rel).startswith("#!")


def _syntax(text):
    """The syntax tree of text, None where it is None or does not parse."""
    if text is None:
        return None
    try:
        return _tree_of(text)
    except (SyntaxError, ValueError):
        return None


def _parsed(tree, rel):
    """The syntax tree of the module rel, None where the tree holds no content of it or it does not parse."""
    return _syntax(tree.text(rel))


def _case_ids(tree, rel):
    """The cases of the test file rel: those that it writes and those that its declarations say it makes at import."""
    def make():
        written = _written(tree, rel)[0]
        return set() if written is None else written | set(declared(tree, rel)[0].made_cases)
    return tree._memo(("cases", rel), make)


# What _path_form gives for __file__, the file itself, which is no folder.
_THE_FILE = object()
# The calls that give the path of their one argument as it is: as a string, a pathlib.Path, absolute or normal.
_SAME_PATH = ("str", "os.fspath", "Path", "pathlib.Path", "os.path.realpath", "os.path.abspath", "os.path.normpath")


def _up(value, levels):
    """The folder levels above value, a folder or _THE_FILE (whose first level up is its own folder), or None."""
    if value is None:
        return None
    if value is _THE_FILE:
        value, levels = ".", levels - 1
    return posixpath.join(value, *[".."] * levels) if levels else value


def _path_form(node, here):
    """What node names in a form of a path that counts (of sys.path.insert's, sys.path.append's, `sys.path[:0] = ...`'s
    or THE PROLOGUE's), from the folder of the file: _THE_FILE, a folder, or None for any other value; here holds the
    names bound to such forms. The forms: a string literal, __file__, os.pardir, the calls of _SAME_PATH,
    os.path.dirname and os.path.join, Path.resolve() and .absolute(), .parent, .parents[N] and `/` with a string
    literal."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.Name):
        return _THE_FILE if node.id == "__file__" else here.get(node.id)
    if isinstance(node, ast.Attribute):
        if node.attr == "pardir" and isinstance(node.value, ast.Name) and node.value.id == "os":
            return ".."
        return _up(_path_form(node.value, here), 1) if node.attr == "parent" else None
    if (isinstance(node, ast.Subscript) and isinstance(node.value, ast.Attribute) and node.value.attr == "parents"
            and isinstance(node.slice, ast.Constant) and type(node.slice.value) is int and node.slice.value >= 0):
        return _up(_path_form(node.value.value, here), node.slice.value + 1)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        left, right = _path_form(node.left, here), node.right
        if isinstance(left, str) and isinstance(right, ast.Constant) and isinstance(right.value, str):
            return posixpath.join(left, right.value)
        return None
    if not isinstance(node, ast.Call) or node.keywords:
        return None
    name, args = _dotted(node.func), node.args
    if isinstance(node.func, ast.Attribute) and node.func.attr in ("resolve", "absolute") and not args:
        return _path_form(node.func.value, here)
    if name in _SAME_PATH and len(args) == 1:
        return _path_form(args[0], here)
    if name == "os.path.dirname" and len(args) == 1:
        return _up(_path_form(args[0], here), 1)
    if name == "os.path.join" and args:
        parts = [_path_form(a, here) for a in args]
        if all(isinstance(p, str) for p in parts):
            return posixpath.join(*parts)
    return None


def program_roots(tree, rel):
    """(the import roots that the file rel, a program, a test, a conftest or a package's __init__.py, puts before the
    runner's path: its own folder and each folder that its sys.path.insert(0, ...) or sys.path[:0] = [...] names, in
    order; those that it puts after every other: each folder that its sys.path.append(...) names), each in a form that
    counts, read from the folder of the file."""
    _, before, after, _ = _facts(tree, rel)
    return list(before), list(after)


def _imports(tree, rel):
    """[(level, dotted name, [names imported from it])] of each import of the module rel, with each
    importlib.import_module and __import__ of a literal name."""
    return _facts(tree, rel)[0]


# THE BODY's last line (dev/stream/bin/ossv_tools_bootstrap.py, _BODY_CALL): a line in this form from its first column
# names, between its two parts, the file beside the program that holds the program's code, which the bootstrap compiles.
_BODY_CALL = ('exec(_ossv_boot.body(__file__, "', '"), globals())')
# THE PROLOGUE of a shell program (ossv_tools_bootstrap.py): the line that runs the bootstrap, at the path that it names
# from the program's own real folder.
_SHELL_PROLOGUE = re.compile(r'^\s*exec python3 -I -B "\$\{_ossv_self%/\*\}/([^"$]+)" shell ', re.M)


def _body_names(rel, text):
    """The files beside the program rel that THE BODY's line of its text names, read as the bootstrap reads them
    (ossv_tools_bootstrap.py's _body_names)."""
    if text is None or _BODY_CALL[0] not in text:
        return ()
    head, tail = _BODY_CALL
    named = [_norm(posixpath.dirname(rel), line[len(head):-len(tail)]) for line in text.splitlines()
             if line.startswith(head) and line.endswith(tail)]
    return tuple(n for n in named if n)


def _bodies(tree, rel, text=None):
    """_body_names of the file rel, its text read at most once a render: text where the caller has read it."""
    return tree._memo(("bodies", rel), lambda: _body_names(rel, tree.text(rel) if text is None else text))


def _may_be_thin(tree, rel):
    """Whether rel can be a thin entry (THE BODY), from what is known before its content is read: a Python program,
    by a .py name or a python shebang on its first line, and no file of a folder of the facts, which holds a project's
    facts, proofs and records and no program of the tools."""
    if tree.under_facts(rel):
        return False
    if rel.endswith(".py"):
        return True

    def shebang():
        line = tree.first_line(rel)
        return line.startswith(b"#!") and b"python" in line
    return tree._memo(("shebang", rel), shebang)


def _isolated(node):
    """Whether node is a list or tuple that begins with sys.executable and "-I"."""
    return (isinstance(node, (ast.List, ast.Tuple)) and len(node.elts) > 1 and _dotted(node.elts[0]) == "sys.executable"
            and isinstance(node.elts[1], ast.Constant) and node.elts[1].value == "-I")


def _isolated_programs(nodes, here):
    """Each program that the code of a module runs in an isolated Python, in a form of _path_form: what follows the
    options of an _isolated list or tuple, or each value that the function around it gives the name there. nodes are
    the module's _nodes and here its own names. A string literal alone is left out: it is read from the process's
    working folder, not from the file's."""
    out, module = [], nodes[0]
    lines = [node.lineno for node in nodes if _isolated(node)]
    for scope in nodes:
        if scope is not module and not (isinstance(scope, (ast.FunctionDef, ast.AsyncFunctionDef))
                                        and any(scope.lineno <= n <= scope.end_lineno for n in lines)):
            continue
        names, given, commands = dict(here), collections.defaultdict(list), []
        for node in nodes if scope is module else _nodes(scope):
            if (scope is not module and isinstance(node, ast.Assign) and len(node.targets) == 1
                    and isinstance(node.targets[0], ast.Name) and not isinstance(node.value, ast.Constant)):
                value = _path_form(node.value, names)
                if value is not None:
                    names[node.targets[0].id] = value
                    given[node.targets[0].id].append(value)
            elif _isolated(node):
                commands.append(node.elts[2:])
        for words in commands:
            program = next((e for e in words if not (isinstance(e, ast.Constant) and str(e.value).startswith("-"))),
                           None)
            if isinstance(program, ast.Name) and program.id in given:
                out += given[program.id]
            elif program is not None and not isinstance(program, ast.Constant):
                out.append(_path_form(program, names))
    return out


def _facts(tree, rel, read=None):
    """(the imports of the module rel, as _imports gives them; its roots before and after, as program_roots gives them;
    the files that it runs by path: each body that THE BODY's line names and the bootstrap that THE PROLOGUE names, in
    a Python program `_boot["__file__"] = ...`, in a shell program, a file that does not parse as Python, its `exec
    python3 -I -B` line, dev/stream/bin/ossv_tools_bootstrap.py's forms, and each of _isolated_programs), from one read
    of its text: read where the caller has read it."""
    def make():
        folder = posixpath.dirname(rel)
        text = tree.text(rel) if read is None else read
        loads = list(_bodies(tree, rel, text))
        module = _syntax(text)
        if module is None:
            shell = [_norm(folder, p) for p in _SHELL_PROLOGUE.findall(text or "")]
            return (), (folder,), (), tuple(loads + [p for p in shell if p])
        imports, before, after, here = [], [folder], [], {}
        for node in module.body:
            if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
                value = _path_form(node.value, here)
                if value is not None and not isinstance(node.value, ast.Constant):
                    here[node.targets[0].id] = value

        def put(roots, arg):
            add(roots, _path_form(arg, here))

        def add(roots, value):
            if not isinstance(value, str) or value.startswith("/"):
                return
            joined = _norm(folder, value)
            if joined is not None and joined not in roots:
                roots.append(joined)

        nodes = _nodes(module)
        for node in nodes:
            if isinstance(node, ast.Import):
                imports += [(0, a.name, []) for a in node.names]
            elif isinstance(node, ast.ImportFrom):
                imports.append((node.level, node.module or "", [a.name for a in node.names]))
            elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Subscript):
                target = ast.unparse(node.targets[0])
                if target in ("sys.path[:0]", "sys.path[0:0]") and isinstance(node.value, (ast.List, ast.Tuple)):
                    for e in node.value.elts:
                        if not isinstance(e, ast.Starred):
                            put(before, e)
                elif target == "_boot['__file__']":
                    put(loads, node.value)
            elif isinstance(node, ast.Call):
                call = _dotted(node.func)
                if call in ("importlib.import_module", "__import__") and node.args and isinstance(
                        node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                    imports.append((0, node.args[0].value, []))
                elif (call == "sys.path.insert" and len(node.args) == 2 and isinstance(node.args[0], ast.Constant)
                      and node.args[0].value == 0):
                    put(before, node.args[1])
                elif call == "sys.path.append" and len(node.args) == 1:
                    put(after, node.args[0])
        if "sys.executable" in text:
            for program in _isolated_programs(nodes, here):
                add(loads, program)
        return tuple(imports), tuple(before), tuple(r for r in after if r not in before), tuple(loads)
    return tree._memo(("facts", rel), make)


def _resolve(tree, root, dotted):
    """The files that importing dotted runs from root: each package's __init__.py on the way and the module, or []."""
    parts = [p for p in dotted.split(".") if p]
    out, here = [], root
    for i, part in enumerate(parts):
        here = posixpath.join(here, part) if here else part
        last = i == len(parts) - 1
        if tree.is_file(here + ".py") and last:
            return out + [here + ".py"]
        if tree.isdir(here):
            if tree.is_file(here + "/__init__.py"):
                out.append(here + "/__init__.py")
            if last:
                return out or [here + "/"]
            continue
        return []
    return out


def _found(tree, roots, dotted):
    """The files that importing dotted runs, as Python's path finder takes its top part: from the first of roots that
    holds it as a module or a package with an __init__.py, else from the first that holds a folder of its name, a
    namespace package."""
    top = dotted.split(".")[0]
    namespace = None
    for root in roots:
        first = posixpath.join(root, top) if root else top
        if tree.is_file(first + ".py") or (tree.isdir(first) and tree.is_file(first + "/__init__.py")):
            return [f for f in _resolve(tree, root, dotted) if not f.endswith("/")]
        if namespace is None and tree.isdir(first):
            namespace = root
    if namespace is None:
        return []
    return [f for f in _resolve(tree, namespace, dotted) if not f.endswith("/")]


def _package_chain(tree, rel):
    """The __init__.py of each package that holds the module rel, as pytest imports a test or a conftest."""
    out, d = [], posixpath.dirname(rel)
    while d and tree.is_file(d + "/__init__.py"):
        out.append(d + "/__init__.py")
        d = posixpath.dirname(d)
    return out


class _Lookups:
    """tree's is_file and isdir, noting the folder of each path that they look up: the folders whose entries the
    resolution of an import reads."""

    def __init__(self, tree):
        self.tree, self.folders = tree, set()

    def is_file(self, rel):
        self.folders.add(posixpath.dirname(rel))
        return self.tree.is_file(rel)

    def isdir(self, rel):
        self.folders.add(posixpath.dirname(rel))
        return self.tree.isdir(rel)


def _module_imports(tree, rel, roots):
    """(the files that the imports of the module rel run, resolved in roots, and the files that it runs by path; the
    folders whose entries that resolution reads)."""
    def make():
        lookups = _Lookups(tree)
        found = _resolved_imports(tree, lookups, rel, roots)
        found += [f for f in _facts(tree, rel)[3] if lookups.is_file(f)]
        return tuple(found), frozenset(lookups.folders)
    return tree._memo(("resolved", rel, roots), make)


def _resolved_imports(tree, lookups, rel, roots, imports=None):
    """The files that the imports of the module rel run, or those of imports alone, in the form of _imports."""
    imports, found = _imports(tree, rel) if imports is None else imports, []
    folder = posixpath.dirname(rel)
    # Python runs a module with a relative import only inside its package, after the package's own __init__.py.
    if any(level for level, _, _ in imports):
        found += _package_chain(lookups, rel)
    for level, name, names in imports:
        if level:
            base = folder
            for _ in range(level - 1):
                base = posixpath.dirname(base)
            target = posixpath.join(base, *name.split(".")) if name else base
            if name:
                found += _relative(lookups, base, name)
            for n in names:
                if n != "*":
                    found += _relative(lookups, target, n, submodule=True)
        else:
            files = _found(lookups, roots, name)
            found += files
            # a folder with no __init__.py is a namespace package, whose modules the import still runs
            if names and (files or any(tree.isdir(posixpath.join(root, *name.split("."))) for root in roots)):
                for n in names:
                    found += _found(lookups, roots, name + "." + n) if n != "*" else []
    return found


def _relative(tree, base, name, submodule=False):
    """The files of the module name under the folder base of a relative import."""
    path = posixpath.join(base, *name.split(".")) if base else posixpath.join(*name.split("."))
    out = []
    parts = name.split(".")
    d = base
    for part in parts[:-1]:
        d = posixpath.join(d, part) if d else part
        if tree.is_file(d + "/__init__.py"):
            out.append(d + "/__init__.py")
    if tree.is_file(path + ".py"):
        return out + [path + ".py"]
    if tree.is_file(path + "/__init__.py"):
        return out + [path + "/__init__.py"]
    return [] if submodule else out


def _closure(tree, seeds, held=()):
    """({module: whether only an internal file reaches it} of the import closure of seeds, [(file, roots)], the seeds
    themselves left out, with the files that each runs by path; {folder: the same} of the folders whose entries the
    resolution of its imports reads; {root: the same} of the folders that a module of it puts on sys.path, which its
    own imports and theirs resolve in, before or after the roots it was reached with, as the process's one path
    holds them). Each seed of held, which only a marked row declares, reaches what it imports as an internal file
    does."""
    result, folders, added = {}, {}, {}

    def note(table, key, shipped_only):
        if shipped_only:
            if key not in table or table[key]:
                table[key] = tree.cut_removes(key)
        else:
            table.setdefault(key, True)

    def walk(shipped_only):
        seen, todo = set(), [s for s in seeds if not (shipped_only and s in held)]
        while todo:
            rel, roots = todo.pop()
            if (rel, roots) in seen:
                continue
            seen.add((rel, roots))
            if shipped_only and tree.cut_removes(rel):
                continue
            _, before, after, _ = _facts(tree, rel)
            first = [r for r in before[1:] if r not in roots]
            last = [r for r in after if r not in roots]
            for r in first + last:
                note(added, r, shipped_only)
            roots = tuple(first) + roots + tuple(last)
            files, looked = _module_imports(tree, rel, roots)
            for f in looked:
                note(folders, f, shipped_only)
            for m in files:
                note(result, m, shipped_only)
                todo.append((m, roots))

    walk(True)
    walk(False)
    return result, folders, added


# The questions of test modules at import.

_ASKS = ("os.path.exists", "os.path.isdir", "os.path.isfile", "os.path.lexists")


def _questions(tree, rel, nodes):
    """(node, path) of each call among nodes, of the module rel, that asks os.path or a pathlib.Path whether something
    is there; path is None where its form (_path_form) is none that counts."""
    for node in nodes:
        if isinstance(node, ast.Call):
            path = (node.args[0] if _dotted(node.func) in _ASKS else node.func.value if not node.args and isinstance(
                node.func, ast.Attribute) and node.func.attr in ("exists", "is_dir", "is_file") else None)
            if path is not None:
                form = _path_form(path, _path_names(tree, rel))
                yield node, _norm(posixpath.dirname(rel), form) if isinstance(form, str) else None


def _at_import(nodes):
    """Each of nodes, and of what is under them, that Python can run as it imports their module: nothing of a function's
    or a lambda's body."""
    for node in nodes:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            yield from _at_import(node.decorator_list)
        elif not isinstance(node, ast.Lambda):
            yield node
            yield from _at_import(ast.iter_child_nodes(node))


def _own_roots(tree, rel):
    """The folders in which the module rel finds its imports, as the tests of its folder do."""
    row, (before, after) = row_of(tree, rel), program_roots(tree, rel)
    return tuple(before + [_root_path(p) for p in (row.pythonpath if row else ())] + after)


def _path_names(tree, rel):
    """{name: the form (_path_form) of the path, from rel's folder, that the top level of the module rel binds it to,
    by an assignment or by an import from another module}."""
    key, folder = ("path names", rel), posixpath.dirname(rel)
    if key in tree._cache:
        return tree._cache[key]
    here = tree._cache[key] = {}
    for node in getattr(_parsed(tree, rel), "body", ()):
        if isinstance(node, ast.ImportFrom) and not node.level:
            for source in _found(tree, _own_roots(tree, rel), node.module)[-1:]:
                theirs = _path_names(tree, source)
                for a in node.names:
                    if isinstance(theirs.get(a.name), str):
                        path = posixpath.join("/", posixpath.dirname(source), theirs[a.name])
                        here[a.asname or a.name] = posixpath.relpath(path, "/" + folder)
        elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            here[node.targets[0].id] = _path_form(node.value, here)
    return here


def asked_at_import(tree, test):
    """{path: the test modules} of each path for which the test modules that the test file test imports, itself or
    through another module, ask os.path as Python imports them, such as where one decides whether a class of its own is
    skipped. The import of test asks for each too. This walks the imports itself and takes no Analysis.modules, whose
    modules that only a function imports would bring paths that no test asks for."""
    asked, seen, todo = {}, set(), [test]
    while todo:
        rel = todo.pop()
        if rel in seen:
            continue
        seen.add(rel)
        nodes = tree._memo(("at import", rel), lambda: list(_at_import(getattr(_parsed(tree, rel), "body", ()))))
        imports = [(0, a.name, []) for n in nodes if isinstance(n, ast.Import) for a in n.names] + [
            (n.level, n.module or "", [a.name for a in n.names]) for n in nodes if isinstance(n, ast.ImportFrom)]
        todo += tree._memo(("imports at import", rel),
                           lambda: _resolved_imports(tree, tree, rel, _own_roots(tree, rel), imports))
        if rel == test or posixpath.basename(posixpath.dirname(rel)) != "tests":
            continue
        for node, path in _questions(tree, rel, nodes):
            if path is None:
                raise GenError("%s, line %d: %s runs as a test file imports this one, and gen.py cannot work out its "
                               "path: join __file__ or a name of this module with strings; import such a name "
                               "itself, as REPO and not helpers.REPO" % (
                                   rel, node.lineno, ast.unparse(node)))
            asked.setdefault(path, set()).add(rel)
    return asked


def unlaid_questions(tree, test):
    """[(line, path)] of each question of the test file test, anywhere in its code, for a path of the tree that no
    target of it holds: in its action the answer is no, and the test goes on."""
    targets = [analyse(tree, test, part=part) for part in (None, *declared(tree, test)[0].image_cases)]
    return sorted((node.lineno, path) for node, path in _questions(tree, test, ast.walk(_parsed(tree, test)))
                  if path and tree.exists(path) and not any(a.has(path) for a in targets))


# The input list of one test.

class Analysis:
    """What one test file's target holds, each entry with its bits (CUT, PROJECT)."""

    def __init__(self, test, row, decl, drow):
        self.test, self.row, self.decl, self.drow = test, row, decl, drow
        self.files, self.modules, self.programs, self.folders = {}, {}, {}, {}
        self.patterns, self.exists, self.outside, self.path_lists = {}, {}, {}, {}
        self.clients = {}
        self.facts = None
        self.roots = {}
        self.walked = {}
        self.matches = {}
        # {root: its Scan} and {root: the files that it lays}
        self.scans, self.scanned = {}, {}
        self.lists = {}
        self.script_case = None

    def add(self, attr, key, flags):
        table = getattr(self, attr)
        table[key] = table[key] & flags if key in table else flags

    def has(self, path, gone=lambda rel, flags=0: False):
        """Whether the action holds something at path, apart from the entries and the files for which gone is true."""
        outside = [p for p, f in self.outside.values() if not gone(p, f)]
        folders = [p for p, f in self.folders.items() if not gone(p, f)]
        laid = {p for p, f in self.files.items() if not gone(p, f)}.union(
            (p for p, (_, f) in self.exists.items() if not gone(p, f)),
            (p for k, found in self.matches.items() if not gone(k, self.patterns[k][1]) for p in found if not gone(p)),
            (p for k, found in self.scanned.items() if not gone(k, self.scans[k].flags) for p in found if not gone(p)))
        return any(_under(path, p) for p in outside) or any(
            _under(path, f) and laid_by_entry(path) for f in folders) or any(
            _under(f, path) for f in laid.union(ACTION_INPUTS, folders, outside))


def _known_packages(tree):
    def make():
        out = {"": "//buck2/python:paths-root", PY: PY_PATHS}
        for package in STAGE1_EXPORTS:
            out[package] = "//buck2/python:paths-" + package.replace("/", ".")
        for package in [r.package for r in tree.folders()] + list(tree.own_exports()):
            out[package] = "//%s:py.paths" % package
        return out
    return tree._memo("packages", make)


def _glob_regex(glob):
    """A glob of Buck2's: `**` any number of whole parts of a path, `*` and `?` within one part, `[...]` a class."""
    out, parts = "", glob.split("/")
    for i, part in enumerate(parts):
        last = i == len(parts) - 1
        if part == "**":
            out += ".*" if last else "(?:[^/]*/)*"
            continue
        for tok in re.findall(r"\[[^]]*\]|.", part):
            if tok == "*":
                out += "[^/]*"
            elif tok == "?":
                out += "[^/]"
            elif len(tok) > 1:
                out += "[%s]" % ("^" + tok[2:-1] if tok[1] == "!" else tok[1:-1])
            else:
                out += re.escape(tok)
        out += "" if last else "/"
    return re.compile(out)


def dropped(tree, rel):
    """(package, what drops it) where the glob of the export that gives rel does not take it, or None: a file that git
    tracks against a .gitignore line or under a folder that paths.py ignores, by an exclude (_excludes); and one with
    more parts that begin with a dot than the glob spells, one in EXPORT_GLOBS and none in those of STAGE1_EXPORTS."""
    if rel == LOCAL_CONFIG:
        return "", "by its exclude " + rel
    dots, project = rel.count("/.") + rel.startswith("."), _under(rel, "projects")
    if project and dots < 2:
        return None
    known = _known_packages(tree)
    parts = rel.split("/")
    package = "/".join(parts[:2]) if project else next(
        (p for p in ("/".join(parts[:i]) for i in range(len(parts), 0, -1)) if p in known), "")
    if dots > (0 if package in STAGE1_EXPORTS else 1):
        return package, "since its globs take no path with %s that begin%s with a dot" % (
            ("a part", "s") if package in STAGE1_EXPORTS else ("two parts", ""))
    if package in STAGE1_EXPORTS:
        return None

    def make():
        out = []
        for text, _ in _excludes(tree, package):
            try:
                glob = json.loads(text)
            except ValueError:
                continue
            out.append((glob, _glob_regex(glob)))
        return out
    inner = rel[len(package) + 1:] if package else rel
    return next(((package, "by its exclude " + g) for g, regex in tree._memo(("excludes", package), make)
                 if regex.fullmatch(inner)), None)


def owner(tree, rel):
    """The paths target of the export that holds rel, from the rows: a project's file through exports-projects."""
    owners = tree._cache.setdefault("owners", {})
    if rel in owners:
        return owners[rel]
    if rel == "projects" or rel.startswith("projects/"):
        label = EXPORTS_PROJECTS
    else:
        known = _known_packages(tree)
        parts = rel.split("/")
        label = next((known[p] for p in ("/".join(parts[:i]) for i in range(len(parts), 0, -1)) if p in known),
                     known[""])
    owners[rel] = label
    return label


def _packages_under(tree, folder):
    return [p for p in _known_packages(tree) if p and p != folder and _under(p, folder)]


def _label_flags(tree, label):
    package = label.split("//", 1)[1].split(":", 1)[0]
    if label.startswith("toolchains//"):
        package = "buck2/toolchains/" + package
    return tree.flags(package) | (PROJECT if label == FACTS_PROJECTS else 0)


def laid_by_entry(rel, pattern=""):
    """Whether the declared folder, or the declared pattern, that holds rel lays it: each file but a timing table
    (TIMES), a build file, which a pattern lays and a folder does not, and a test file (TEST_NAME), which only a
    pattern whose last part begins with `test_` lays, as `dev/stream/**/test_*.py` does. One laid by any other entry
    would move the key of each action whose folder or pattern holds it at every rewrite of the table or the build file
    or edit of the test file. No action reads a table, and a test that reads a build file or another test file imports
    it, names it (TEST_DATA, TEST_INNER) or names the test files that it scans by such a pattern, so that its own list
    holds the file. Nor LOCAL_CONFIG: CI writes it anew in each run, so that no export
    gives it and the path lists alone name it (`names`). defs.bzl's laid_by_entry draws the same line for the rule,
    whose exports lack LOCAL_CONFIG."""
    name = posixpath.basename(rel)
    return (name != TIMES and rel != LOCAL_CONFIG and (pattern != "" or name != "BUCK")
            and (not TEST_NAME.fullmatch(name) or posixpath.basename(pattern).startswith("test_")))


def laid_under(tree, folder, pattern=""):
    """The files under folder that a declared folder, or the declared pattern, lays (laid_by_entry)."""
    return tree._memo(("laid", folder, pattern != "", posixpath.basename(pattern).startswith("test_")), lambda: [
        f for f in tree.files_under(folder) if laid_by_entry(f, pattern)])


def _laid_files(tree, a):
    """The files that the lists of a, an Analysis, lay but for its sets and packs."""
    files = set(a.files)
    for folder in a.folders:
        files.update(laid_under(tree, folder))
    for matches in list(a.matches.values()) + list(a.scanned.values()):
        files.update(matches)
    return files


def _pattern_files(tree, pattern):
    """(the folder above the first part of pattern with a `*`, or above its last part where none holds one, the files
    under it that the declared pattern lays)."""
    parts = pattern.split("/")
    folder = "/".join(parts[:next((i for i, p in enumerate(parts) if "*" in p), len(parts) - 1)])
    regex = _pattern_regex(pattern)
    return folder, [f for f in laid_under(tree, folder, pattern) if regex.fullmatch(f)]


def analyse(tree, test, _stack=(), part=None):
    """The Analysis of the test file test; part, a key of its IMAGE_CASES, takes that entry's inputs too."""
    key = ("analysis", test, part, bool(_stack))
    if key in tree._cache:
        return tree._cache[key]
    if test in _stack:
        raise GenError("%s: TEST_INNER reaches itself" % test)
    row = runner(tree, test)
    decl, drow = declared(tree, test)
    part_exists = ()
    if part is not None:
        own = decl.image_cases[part]
        part_exists = tuple((own.get("inputs", {}) if isinstance(own, dict) else {}).get("exists", ()))
        decl = _with_part_inputs(decl, own)
    a = Analysis(test, row, decl, drow)
    base = posixpath.dirname(test)
    pythonpath = [_root_path(p) for p in row.pythonpath]

    def where(name, entry):
        return "%s: %s names %s" % (test, name, entry)

    def resolve(name, entry):
        path = _norm(base, entry)
        if path is None:
            raise GenError("%s, which leaves the tree" % where(name, entry))
        return path

    def present(name, entry, path):
        if tree.exists(path):
            return True
        if tree.cut and tree.cut_removes(path):
            return False
        raise GenError("%s, which the tree lacks" % where(name, entry))

    a.add("files", test, tree.flags(test))
    a.add("modules", test, tree.flags(test))
    seeds = []

    def seed(rel):
        before, after = program_roots(tree, rel)
        # pytest imports the __init__.py of each package that holds rel before rel, the outermost first, and what each
        # puts on sys.path is there for the imports of rel.
        for init in _package_chain(tree, rel):
            inserted, appended = program_roots(tree, init)
            before, after = before + inserted[1:], appended + after
        for r in before[1:] + after:
            a.add("roots", r, tree.flags(r))
        seeds.append((rel, tuple(before + pythonpath + after)))

    def given(name, entry, files):
        """Refuse, naming it, the first of files, what entry of the literal name lays, that no export gives."""
        for f in files:
            drop = dropped(tree, f)
            if drop:
                raise GenError("%s, whose file %s no export gives: the export of %s drops it %s" % (
                    where(name, entry), f, drop[0] or "the root", drop[1]))

    def program(rel):
        before, after = program_roots(tree, rel)
        for r in before + after:
            a.add("roots", r, tree.flags(r, tree.cut_removes(rel)))
        seeds.append((rel, tuple(before + pythonpath + after)))

    def thin(rel):
        """rel, a file that a declared folder or pattern lays, as a program where it is a thin entry (THE BODY of
        ossv_tools_bootstrap.py): the imports of it and of its body, which it cannot run without, as a data
        program's."""
        if rel in a.programs or not _may_be_thin(tree, rel):
            return
        text = None if ("bodies", rel) in tree._cache else tree.text(rel)
        if _bodies(tree, rel, text):
            _facts(tree, rel, text)
            a.add("programs", rel, tree.flags(rel))
            program(rel)

    for init in _package_chain(tree, test):
        a.add("files", init, tree.flags(init))
        a.add("modules", init, tree.flags(init))
        seed(init)
    seed(test)
    # a script's file runs as the one case of script_case.py, on whose path none of them lies, and each file with
    # TEST_INNER runs those tests under unittest, which reads no conftest.py or configuration
    for rel in () if _stack or drow and "script" in drow else row.always:
        if not tree.is_file(rel):
            continue
        a.add("files", rel, tree.flags(rel))
        if rel.rsplit("/", 1)[-1] == "conftest.py":
            a.add("programs", rel, tree.flags(rel))
            for init in _package_chain(tree, rel):
                a.add("files", init, tree.flags(init))
                a.add("modules", init, tree.flags(init))
                seed(init)
            seed(rel)
    derived = tuple("/" + t for t in declaring(tree)) if test == COMMIT_INPUTS_TEST else ()
    for entry in dict.fromkeys(decl.data + derived):
        path = resolve("TEST_DATA", entry)
        if not present("TEST_DATA", entry, path):
            a.add("files", path, tree.flags(path))
            continue
        if tree.isdir(path) and not tree.is_file(path):
            raise GenError("%s, a folder, which TEST_FOLDERS declares" % where("TEST_DATA", entry))
        drop = dropped(tree, path)
        if drop:
            raise GenError("%s, which no export gives: the export of %s drops it %s" % (
                where("TEST_DATA", entry), drop[0] or "the root", drop[1]))
        a.add("files", path, tree.flags(path))
        if tree.has_content(path) and _script(tree, path):
            a.add("programs", path, tree.flags(path))
            # A shell program is walked only for what its prologue runs: the bootstrap and that file's imports.
            if _python(tree, path) or _facts(tree, path)[3]:
                program(path)
        elif not tree.has_content(path) and path.endswith(".py"):
            a.add("programs", path, tree.flags(path))
    held = set()
    if drow and "script_case" in drow:
        script, args = drow["script_case"][0], list(drow["script_case"][1:])
        path = resolve("script_case", script)
        present("script_case", script, path)
        if not _python(tree, path):
            raise GenError("%s, which is no Python script" % where("script_case", script))
        bits = CUT | PROJECT if _row_marked(tree, test, drow) else tree.flags(path)
        a.add("files", path, bits)
        a.add("programs", path, bits)
        before, after = program_roots(tree, path)
        for r in before + after:
            a.add("roots", r, tree.flags(r) | bits)
        seeds.append((path, tuple(before + pythonpath + after)))
        if bits:
            held.add(seeds[-1])
        a.script_case = ([path] + args, bits)
    known_folders = []
    for entry in decl.folders:
        path = resolve("TEST_FOLDERS", entry)
        if path in ("", "projects") or _packages_under(tree, path):
            raise GenError("%s, a folder that spans packages" % where("TEST_FOLDERS", entry))
        if present("TEST_FOLDERS", entry, path) and not tree.isdir(path):
            raise GenError("%s, which is no folder" % where("TEST_FOLDERS", entry))
        laid = laid_under(tree, path)
        given("TEST_FOLDERS", entry, laid)
        if not laid and tree.isdir(path):
            raise GenError("%s, which lays no file: each file under it is a test file, a build file or a timing "
                           "table, which a test that reads one names in TEST_DATA, or a test file by a pattern whose "
                           "last part begins with test_" % where("TEST_FOLDERS", entry))
        a.add("folders", path, tree.flags(path))
        known_folders.append(path)
        for f in laid:
            thin(f)
    for entry in decl.patterns:
        pattern = resolve("TEST_PATTERNS", entry)
        if _stars_misplaced(pattern):
            raise GenError("%s, whose ** is neither its last part nor right before a last part that begins with test_"
                           % where("TEST_PATTERNS", entry))
        prefix, matches = _pattern_files(tree, pattern)
        given("TEST_PATTERNS", entry, matches)
        projects = bool(prefix) and _under(prefix, "projects")
        if not matches:
            if not tree.cut:
                raise GenError("%s, which matches no file of the tree" % where("TEST_PATTERNS", entry))
            if not projects or tree.cut_removes(pattern):
                continue
        if projects:
            label = EXPORTS_PROJECTS
        else:
            owners = {owner(tree, m) for m in matches} or {owner(tree, prefix)}
            # a `*` in a folder's part, or `**`, reaches each package of the rows, which both trees share, under its
            # folder: the cut can leave the files of one of them alone, whose export would then be the label there and
            # not here
            parts = pattern.split("/")
            deep = (parts[-1] == "**" or any("*" in p for p in parts[:-1])) and _packages_under(tree, prefix)
            label = owners.pop() if len(owners) == 1 and not deep else EXPORTS_ALL
        # A release leaves projects out by their own facts, not by INTERNAL, and may keep no file that a pattern under
        # projects/ matches. So both trees read from the pattern's text alone whether the cut removes all that it names.
        a.patterns[pattern] = (label, tree.flags(prefix) | _label_flags(tree, label)
                               | _all_inside([tree.flags(p) & CUT for p in ([pattern] if projects else matches)], bool))
        a.matches[pattern] = matches
        for f in matches:
            thin(f)
    for entry, spec in decl.scans.items():
        root, held_scan, files = _scan(tree, test, entry, spec, resolve, present)
        if root in a.scans:
            raise GenError("%s: TEST_SCANS names %s twice, the second time as %s" % (test, _shown(root), entry))
        a.scans[root], a.scanned[root] = held_scan, files
    modules, looked, added = _closure(tree, seeds, held)
    for m, reached_cut in modules.items():
        flags = tree.flags(m, reached_cut)
        a.add("files", m, flags)
        a.add("modules", m, flags)
    for f, reached_cut in looked.items():
        a.add("walked", f, tree.flags(f, reached_cut))
    for r, reached_cut in added.items():
        a.add("roots", r, tree.flags(r, reached_cut))
    outside_paths = []
    for name, entry in sorted(decl.outside.items()):
        path = resolve("TEST_OUTSIDE", entry)
        is_set = name.startswith("set:")
        is_client = not is_set and name in tree.client_rows()
        if is_client and not tree.cut_removes(test):
            raise GenError("%s: a shipped test file declares the client row %s, which only an internal file may" % (
                test, name))
        if is_set and not tree.cut_removes(test) and name not in (drow or {}).get("outside", {}):
            raise GenError("%s: a shipped test file declares the set %s, which only an internal file or its row of "
                           "%s, in a marked block, may" % (test, name, DECLARATIONS_BZL))
        known = name[len("set:"):] in tree.archive_sets() if is_set else name in tree.outside_names()
        if not known:
            raise GenError("%s: TEST_OUTSIDE names the row %s, which neither %s's OUTSIDE nor %s's ARCHIVE_SETS holds"
                           % (test, name, OUTSIDE_BZL, COMMIT_INPUTS_BZL))
        a.outside[name] = (path, tree.flags(path) | (PROJECT if is_set else 0))
        if is_client:
            pins = tree.client_pins()
            if name not in pins:
                raise GenError("%s: TEST_OUTSIDE names the client row %s, whose tool %s's FILES does not name" % (
                    test, name, CLIENT_PINS_PY))
            a.clients[name] = (pins[name], a.outside[name][1])
        outside_paths.append(path)
    for folder, entry in sorted(decl.paths.items()):
        top = resolve("TEST_PATHS", folder)
        path = resolve("TEST_PATHS", entry)
        # a check action's list names no path for such a list's sake; there empty_path_lists of defs.bzl refuses it
        if tree.listed_whole() and present("TEST_PATHS", folder, top) and not tree.isdir(top):
            raise GenError("%s, which is no folder" % where("TEST_PATHS", folder))
        a.path_lists[path] = (_exports_under(tree, top), tree.flags(path), top)
    if decl.facts:
        a.facts = PROJECT
    for name in decl.named:
        resolve("TEST_NAMED", name)
    for entry in decl.lists:
        path = resolve("TEST_LISTS", entry)
        # a folder that the tree lacks stands: a case can look for one that a change may add
        if tree.is_file(path):
            raise GenError("%s, which is no folder" % where("TEST_LISTS", entry))
        a.add("lists", path, tree.flags(path))
    for entry in decl.inner:
        path = resolve("TEST_INNER", entry)
        tests = discover(tree)
        inner = [t for t in tests if t == path or _under(t, path)] if path else []
        inner = [t for t in inner if t != test]
        if not inner and not (tree.cut and tree.cut_removes(path)):
            raise GenError("%s, which names no test file or folder of test files" % where("TEST_INNER", entry))
        for t in inner:
            b = analyse(tree, t, _stack + (test,))
            extra = CUT if tree.cut_removes(t) else 0
            for attr in ("files", "modules", "programs", "folders"):
                for k, v in getattr(b, attr).items():
                    a.add(attr, k, v | extra)
            for k, (label, flags) in b.patterns.items():
                a.patterns.setdefault(k, (label, flags | extra))
                a.matches.setdefault(k, b.matches[k])
            for k, (kind, flags) in b.exists.items():
                a.exists.setdefault(k, (kind, flags | extra))
            for k, (p, flags) in b.outside.items():
                a.outside.setdefault(k, (p, flags | extra))
            for k, (sha256, flags) in b.clients.items():
                a.clients.setdefault(k, (sha256, flags | extra))
            for k, (labels, flags, top) in b.path_lists.items():
                a.path_lists.setdefault(k, (labels, flags | extra, top))
            for root, scan in b.scans.items():
                if root not in a.scans:
                    a.scans[root], a.scanned[root] = scan._replace(flags=scan.flags | extra), b.scanned[root]
                elif a.scans[root][:3] != scan[:3]:
                    raise GenError("%s, whose scan of %s differs from the file's own" % (where("TEST_INNER", t),
                                                                                        _shown(root)))
            for k, v in b.lists.items():
                a.add("lists", k, v | extra)
            for k, v in b.roots.items():
                a.add("roots", k, v | extra)
            for k, v in b.walked.items():
                a.add("walked", k, v | extra)
            if b.facts is not None:
                a.facts = PROJECT
    scanned = set().union(*a.scanned.values())
    for entry in decl.exists:
        path = resolve("TEST_EXISTS", entry)
        if any(_under(path, f) for f in known_folders) or any(_under(path, o) for o in outside_paths) or (
                path in scanned):
            # The file's other cases stand in for a path that the part's own folder or outside row lays; the
            # analysis of the file without its part refuses such an overlap among the file's own entries.
            if part is not None and entry not in part_exists:
                continue
            raise GenError("%s, under a declared folder, a scan or an outside row, which lays it" % where(
                "TEST_EXISTS", entry))
        if present("TEST_EXISTS", entry, path):
            kind = "dir" if tree.isdir(path) and not tree.is_file(path) else "file"
        else:
            kind = "file"
        a.exists[path] = (kind, tree.flags(path))
    asked = asked_at_import(tree, test)
    for path in sorted(asked, reverse=True):     # a path before the folder that it brings
        flags = tree.flags(path, all(a.modules[m] & CUT for m in asked[path]))
        # A path that a release keeps stands in its build file too, where the cut takes each entry that brings it here.
        cut = (lambda p, f=0: f & CUT or tree.cut_removes(p)) if not flags & CUT else (lambda p, f=0: False)
        if tree.exists(path) and not a.has(path, cut):
            if path in scanned or any(_under(path, p) for p in (
                    *a.files, *a.folders, *a.path_lists, *(p for p, _ in a.outside.values()))):
                raise GenError("%s: %s asks for %s as Python imports it, and only entries that the release cut removes "
                               "lay it: declare it in the test file" % (test, min(asked[path]), path))
            a.exists[path] = ("dir" if tree.isdir(path) and not tree.is_file(path) else "file", flags)
    for r in pythonpath + [base]:
        a.add("roots", r, tree.flags(r))
    tree._cache[key] = a
    return a


def inputs(tree, test):
    """The input list of test: the files of its target (the test, its import closure, its row's always files, its
    declared files and their closures), its modules, its programs, its declared folders and patterns, and each
    existence-only path with its type."""
    a = analyse(tree, test)
    return Inputs(sorted(a.files), sorted(a.modules), sorted(a.programs), sorted(a.folders),
                  {k: label for k, (label, _) in sorted(a.patterns.items())},
                  {k: kind for k, (kind, _) in sorted(a.exists.items())})


def _exports(tree, a):
    """{paths target: [bits of each entry that needs it]} of the exports that give a's files and folders."""
    out = collections.defaultdict(list)
    for rel, flags in list(a.files.items()) + list(a.folders.items()):
        out[owner(tree, rel)].append(flags)
    return out


# The split.

# How pytest-xdist runs one action of a test file: dist, its row's --dist, None where the row runs no worker; workers,
# its -n, 1 with none; marks, {"" for the module, a class, `Class::method` or a function: the names of the xdist_group
# marks on it}; order, {each class and function at the top of the file: its place there, and each case of a function
# or method whose parameter ids _params_of reads, by case_key: its place among them}, as pytest collects them.
Xdist = collections.namedtuple("Xdist", "dist workers marks order")

DISTS = ("loadscope", "loadgroup")


def _unit(i):
    parts = i.split("::")
    return "::".join(parts[:2]) if len(parts) > 2 else i


def _option(options, flag):
    options = list(options)
    return options[options.index(flag) + 1] if flag in options[:-1] else None


def _group_names(node, names, seen=()):
    """The names of the xdist_group marks that the decorator or pytestmark value node gives: a call of `….xdist_group`
    (its first argument, else its name=, else "default", as xdist/remote.py reads it), the mark with no call, a name
    that the module binds to one of them, or a list or tuple of them."""
    if isinstance(node, (ast.List, ast.Tuple)):
        return set().union(*(_group_names(e, names, seen) for e in node.elts))
    if isinstance(node, ast.Name) and node.id in names and node.id not in seen:
        return _group_names(names[node.id], names, seen + (node.id,))
    call = node if isinstance(node, ast.Call) else None
    mark = node if call is None else call.func
    if not (isinstance(mark, ast.Attribute) and mark.attr == "xdist_group"):
        return set()
    arg = None
    if call is not None:
        arg = call.args[0] if call.args else next((k.value for k in call.keywords if k.arg == "name"), None)
    if arg is None:
        return {"default"}
    return {str(arg.value) if isinstance(arg, ast.Constant) else ast.unparse(arg)}


def _body_marks(body, prefix, names, marks):
    """Fill marks with the xdist_group names on each class, method and function of body, keyed by prefix and its name;
    give those of body's own `pytestmark`."""
    found = set()
    for node in body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "pytestmark" for t in node.targets):
            found |= _group_names(node.value, names)
        elif isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            own = set().union(*(_group_names(d, names) for d in node.decorator_list))
            if isinstance(node, ast.ClassDef):
                own |= _body_marks(node.body, prefix + node.name + "::", names, marks)
            if own:
                marks[prefix + node.name] = own
    return found


def _written(tree, rel):
    """(the cases that the module rel writes, as _ids_of gives them, its marks and its order, as Xdist holds them),
    from one parse of it; (None, {}, {}) where the tree holds no text of it or it does not parse."""
    def make():
        module = _parsed(tree, rel)
        marks, order = {}, {}
        if module is None:
            return None, marks, order
        own = _body_marks(module.body, "", _assignments(module), marks)
        if own:
            marks[""] = own
        for node in module.body:
            if not isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            order.setdefault(node.name, len(order))
            functions = [(node.name, node)] if not isinstance(node, ast.ClassDef) else [
                ("%s::%s" % (node.name, n.name), n) for n in node.body
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
            for case, function in functions:
                for k, param in enumerate(_params_of(function) or ()):
                    order.setdefault(case_key("::%s[%s]" % (case, param))[2:], k)
        return _ids_of(module), marks, order
    return tree._memo(("written", rel), make)


def xdist_of(tree, test):
    """The Xdist of the test file test: the -n and --dist of its row, and the xdist_group marks and order of its
    module. A row with -n and another --dist is refused, since the split models loadscope and loadgroup alone."""
    options = runner(tree, test).options
    _, marks, order = _written(tree, test)
    workers, dist = _option(options, "-n"), _option(options, "--dist")
    if workers is None:
        return Xdist(None, 1, marks, order)
    if not (workers.isdigit() and int(workers) > 0 and dist in DISTS):
        raise GenError("%s: its row's options (%s) give no -n of workers with --dist %s, the dists that gen.py's split "
                       "models" % (test, " ".join(options), " or ".join(DISTS)))
    return Xdist(dist, int(workers), marks, order)


def _names(i):
    return i.partition("::")[2].split("[")[0].split("::")


def _collected(xdist, i):
    """The key of case i in pytest's order of collection: the place of its class or function in the file, then its
    methods by name, as unittest's loader sorts them, then its parameters in their place where Xdist knows it."""
    names = _names(i)
    return xdist.order.get(names[0], len(xdist.order)), names, xdist.order.get(i.partition("::")[2], 0), i


def _group(xdist, i):
    """The xdist_group of case i, as xdist 3.8.0 writes it into the id: each name on it, its classes and its module,
    sorted and joined by `_`; None for none."""
    names = _names(i)
    found = set(xdist.marks.get("", ()))
    for k in range(1, len(names) + 1):
        found |= xdist.marks.get("::".join(names[:k]), set())
    return "_".join(sorted(found)) or None


def _scope(xdist, i):
    """The work unit of case i that the scheduler gives one worker whole: under loadscope its class, or its module for
    a function; under loadgroup its xdist_group, or the case alone; one for every case where no worker runs."""
    if xdist.dist == "loadscope":
        return i.rsplit("::", 1)[0]
    if xdist.dist == "loadgroup":
        group = _group(xdist, i)
        return i if group is None else "@" + group
    return ""


# A case as makespan deals it: key, its place in pytest's collection; scope, its work unit; cls, its class, None for a
# function; seconds, its row; setup, its class's `<Class>::setup` row; timed, whether it has a row.
_Case = collections.namedtuple("_Case", "key scope cls seconds setup timed")


def _case(xdist, table, i):
    cls = _unit(i) if i.count("::") > 1 else None
    return _Case(_collected(xdist, i), _scope(xdist, i), cls, float(table.get(i, 0.0)),
                 float(table.get(cls + "::setup", 0.0)) if cls else 0.0, i in table)


def makespan(ids, table, xdist):
    """The latest end of the cases ids, each taking at most its seconds in table, over every schedule that pytest-xdist
    3.8.0 can give them over xdist.workers workers with its units in the order of _units, whatever the order in which
    the workers report (_worst). With no worker, the sum of their seconds in the order of collection."""
    return _makespan([_case(xdist, table, i) for i in ids], xdist)


def _makespan(cases, xdist):
    if xdist.dist is None:
        return _alone(sorted(cases))
    return _worst(_units(cases), xdist.workers)


def _alone(unit):
    """The seconds of unit, _Case each, that one worker runs in turn from the start: each case's row, and its class's
    `<Class>::setup` row wherever the class changes, from none, as pytest makes a class's fixtures again."""
    out, last = 0.0, None
    for c in unit:
        out += c.seconds + (c.setup if c.cls is not None and c.cls != last else 0.0)
        last = c.cls
    return out


def _units(cases):
    """The work units of cases, _Case each, in the order that the action deals them: each unit's cases in the order of
    collection, and the units by their seconds alone, the most first, those of equal seconds in the order of
    collection, and a unit with no row last. order_of writes that order into the target and run_test.py's plugin sorts
    the collected cases by it; with --no-loadscope-reorder (xdist/plugin.py:144), schedule() queues the units in the
    order of their first case rather than by their number of cases (xdist/scheduler/loadscope.py:374)."""
    units = {}
    for c in sorted(cases):
        units.setdefault(c.scope, []).append(c)
    return sorted(units.values(), key=lambda u: (0, -_alone(u), u[0].key) if _timed(u) else (1, 0.0, u[0].key))


def _timed(unit):
    return any(c.timed for c in unit)


def order_of(ids, table, xdist):
    """The order attribute of a target that runs the cases ids: the key of each of their work units with a row, its
    scope (_scope), in the order of _units; none where no worker runs them or one such unit alone has a row. A unit with
    no row is left out, so that a new case changes no build file: run_test.py's plugin puts it last."""
    if xdist.dist is None:
        return []
    units = [u[0].scope for u in _units([_case(xdist, table, i) for i in ids]) if _timed(u)]
    return units if len(units) > 1 else []


class _Capped:
    """The most of min(t, s) + w over the pairs (s, w) added, for each t of a series that never falls."""

    def __init__(self):
        self.open, self.heavy, self.closed, self.below, self.t = [], [], set(), float("-inf"), float("-inf")

    def add(self, s, w):
        if s < self.t:
            self.below = max(self.below, s + w)
        else:
            n = len(self.closed) + len(self.open)
            heapq.heappush(self.open, (s, n, w))
            heapq.heappush(self.heavy, (-w, n))

    def most(self, t):
        self.t = t
        while self.open and self.open[0][0] < t:
            s, n, w = heapq.heappop(self.open)
            self.closed.add(n)
            self.below = max(self.below, s + w)
        while self.heavy and self.heavy[0][1] in self.closed:
            heapq.heappop(self.heavy)
        return max(self.below, t - self.heavy[0][0]) if self.heavy else self.below


_OTHER = object()


def _worst(units, workers):
    """The latest end of units, lists of _Case in the order that the scheduler deals them, over every schedule that
    pytest-xdist 3.8.0's loadscope and loadgroup can give them, where each case takes any seconds up to its own:
    whichever worker reports first, in whatever order the workers report.

    The protocol, read from xdist/scheduler/loadscope.py and remote.py of 3.8.0. schedule() (loadscope.py:338) deals,
    once every worker has collected, one unit to each worker in turn and then one more to each that holds at most two
    pending cases (_reschedule, loadscope.py:313, whose `> 2` check returns), from the front of the queue
    (_assign_work_unit, loadscope.py:263); a worker beyond the number of units is shut down (loadscope.py:385). Each
    report of a case done (mark_test_complete, loadscope.py:238, from dsession.py:332) gives the reporter the next
    unit if it then holds at most two pending cases, and nothing moves a unit once dealt: no worker steals. A worker
    runs its cases in the order dealt, and runs one only once it holds the next or its shutdown (remote.py:211), so
    while the queue holds a unit, every worker holds at least two pending cases and runs one: it is never idle. Which
    unit a worker gets is the race: the order of reports, which a case's seconds below its row can change.

    The bound. The first deal is fixed, so each worker's first units end by their sum. Any later unit x is dealt at a
    report of a worker w at a time R, and starts once w's pending cases, at most two, are done, so it ends by R, plus
    the seconds of those cases, plus its own. R is the start of w's first pending case, so no later than that case's
    own latest start, and no later than the latest deal of x, bounded three ways: (1) each worker's dealing reports,
    its first by its first units' cases and then each within its pending cases and the cases of the unit that it got
    before that unit's last two; (2) the m-th largest of each worker's first dealing report and each earlier deal's
    time plus the most its receiver can take to its next, m the workers, since each worker's next is bounded by one
    of them; (3) every worker busy since the start on cases of the units before x, so m * R is at most their seconds.
    The pending cases at a deal are a unit's last case, its last two, or a unit's last case and a one-case unit dealt
    after it, a pair that a worker holds only once some unit before has two cases or more. A case of a unit dealt
    after the first deal takes its first class's setup row unless every unit before it ends in that class. Each value
    is a latest start or end over every schedule, so the most of the ends is the latest end of any; where every unit
    is in the first deal it is that deal's own end."""
    n = len(units)
    if not n:
        return 0.0
    m = min(workers, n)
    fifo, j = [[k] for k in range(m)], m
    for k in range(m):
        if j < n and len(units[k]) <= 2:
            fifo[k].append(j)
            j += 1
    cost = [None] * n
    for f in fifo:
        last = None
        for u in f:
            cost[u] = []
            for c in units[u]:
                cost[u].append(c.seconds + (c.setup if c.cls is not None and c.cls != last else 0.0))
                last = c.cls
    ends = {units[u][-1].cls for u in range(j)}
    for u in range(j, n):
        last = units[u][0].cls if ends == {units[u][0].cls} else _OTHER
        cost[u] = []
        for c in units[u]:
            cost[u].append(c.seconds + (c.setup if c.cls is not None and c.cls != last else 0.0))
            last = c.cls
        ends.add(units[u][-1].cls)
    seconds = [sum(c) for c in cost]
    start, loads, firsts, pending, tails = {}, [], [], [], []
    for f in fifo:
        t, run = 0.0, []
        for u in f:
            for i, c in enumerate(cost[u]):
                start[u, i] = t
                run.append((t, c))
                t += c
        loads.append(t)
        first = max(1, len(run) - 2)
        firsts.append(run[first][0] if first < len(run) else t)
        pending.append([c for _, c in run[first:]])
        if len(run) >= 3:
            tails.append((run[-2][0], run[-2][1] + run[-1][1]))
    worst = max(loads)
    if j == n:
        return worst
    later = range(j, n)
    multi = [len(u) >= 2 for u in units]
    head = [sum(c[:len(c) - 2]) for c in cost]
    pend = max([c for u in later for c in cost[u][-2:]] + [c for p in pending for c in p])
    rest = pend + (pend if any(multi) else 0.0) + max(head[u] for u in later)
    reports = []
    for k in range(m):
        p = pending[k]
        nxt = max(sum((p + cost[u])[:max(1, len(p) + len(cost[u]) - 2)]) for u in later)
        reports.append((firsts[k], k, nxt))
    heapq.heapify(reports)
    cadence = []
    for _ in later:
        t, k, d = heapq.heappop(reports)
        cadence.append(t)
        heapq.heappush(reports, (t + d, k, rest))
    top, deals, work, many = list(firsts), [], sum(seconds[:j]), any(multi[:j])
    heapq.heapify(top)
    for u in later:
        t = min(top[0], cadence[u - j], work / m)
        deals.append(t)
        work += seconds[u]
        many = many or multi[u]
        heapq.heappushpop(top, t + pend + (pend if multi[u] and many else 0.0) + head[u])
    alone, twos, pairs = _Capped(), _Capped(), _Capped()
    for s, w in tails:
        twos.add(s, w)
    where = {u: f for f in fifo for u in f}
    waiting, paired, latest, many = [], float("-inf"), float("-inf"), False

    def note(u, before):
        c = cost[u]
        alone.add(start[u, len(c) - 1], c[-1])
        if len(c) >= 2:
            twos.add(start[u, len(c) - 2], c[-2] + c[-1])
        # the case before u's last where the two can be a refill's pending cases, so that a later one-case unit can
        # be pending behind u's last
        if len(c) >= 2:
            waiting.append((u, c[-2]))
        elif u >= j:
            if before:
                waiting.append((u, pend))
        elif where[u][-1] == u and sum(len(units[v]) for v in where[u]) >= 3:
            waiting.append((u, cost[where[u][-2]][-1]))

    for u in range(j):
        note(u, many)
        many = many or multi[u]
    for u in later:
        t = deals[u - j]
        s = max(alone.most(t), twos.most(t), 0.0)
        if many:
            s = max(s, min(pairs.most(t), paired + latest))
        for i, c in enumerate(cost[u]):
            start[u, i] = s
            s += c
        worst = max(worst, s)
        if len(cost[u]) == 1:
            for y, p in waiting:
                pairs.add(start[y, len(cost[y]) - 1], cost[y][-1] + seconds[u])
                paired = max(paired, cost[y][-1] + p)
            waiting.clear()
            latest = max(latest, t + seconds[u])
        note(u, many)
        many = many or multi[u]
    return worst


def _runs(ids, key):
    out = []
    for i in ids:
        if out and key(out[-1][-1]) == key(i):
            out[-1].append(i)
        else:
            out.append([i])
    return out


def _grouped(xdist, runs):
    """runs, the runs of a list of cases in order, joined so that under loadgroup no xdist_group's cases from its first
    to its last are cut apart, since its worker makes the group's shared fixtures once."""
    if xdist.dist != "loadgroup":
        return runs
    span, k = {}, 0
    for run in runs:
        for i in run:
            group = _group(xdist, i)
            if group is not None:
                span[group] = (span.get(group, (k, k))[0], k)
            k += 1
    held = set()
    for first, last in span.values():
        held.update(range(first + 1, last + 1))
    out, k = [], 0
    for run in runs:
        if out and k in held:
            out[-1] += run
        else:
            out.append(list(run))
        k += len(run)
    return out


def split(ids, table, bound, xdist):
    """The parts of a test file of the test ids, by the seconds of table: [Part(lo, hi, ids, seconds)], the ids sorted
    and the bounds named by case_key, as select_cases.py keeps a part's cases, `-` an open end, one part where the whole
    file's time is at most bound. A part's time is the latest end of its cases over the order of reports (makespan)
    with the file's `<file>::overhead` row. Runs of cases of one work unit of loadscope, or of one class or function
    otherwise, are kept together where they fit, and cut between their cases where they do not, but that the cases of
    one xdist_group under loadgroup are never cut apart: such a run over bound alone is a part over bound. A run of ids
    of no row of table joins the part before it, and a part ends only once it holds an id of a row: such an id can be
    the bare name of a parametrized function, the key of no case that pytest collects, so that a part of them alone
    could keep none."""
    ids = sorted(ids, key=case_key)
    if not ids:
        return []
    overhead = float(table.get(ids[0].split("::")[0] + "::overhead", 0.0))
    cases = {i: _case(xdist, table, i) for i in ids}

    def seconds(part):
        return _makespan([cases[i] for i in part], xdist) + overhead

    whole = seconds(ids)
    if whole <= bound:
        return [Part("-", "-", ids, whole)]
    key = (lambda i: cases[i].scope) if xdist.dist == "loadscope" else _unit
    pieces = []
    for run in _grouped(xdist, _runs(ids, key)):
        pieces += [run] if seconds(run) <= bound else _grouped(xdist, [[i] for i in run])
    parts, current, rowed = [], [], False
    for piece in pieces:
        held = any(i in table for i in piece)
        if rowed and held and seconds(current + piece) > bound:
            parts.append(current)
            current, rowed = [], False
        current += piece
        rowed = rowed or held
    parts.append(current)
    out = []
    for k, part in enumerate(parts):
        lo = "-" if k == 0 else case_key(part[0])
        hi = "-" if k == len(parts) - 1 else case_key(parts[k + 1][0])
        out.append(Part(lo, hi, part, seconds(part)))
    return out


def _table(tree, package):
    def make():
        table = {}
        text = tree.text(posixpath.join(package, TIMES)) or ""
        for line in text.splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            fields = line.split("\t")
            try:
                table[fields[0]] = float(fields[1])
            except (IndexError, ValueError):
                raise GenError("%s/%s: %r is no row `<id><TAB><seconds>`" % (package, TIMES, line)) from None
        return table
    return tree._memo(("table", package), make)


# The bases of a test class that bring no case of their own.
_PLAIN_BASES = ("object", "TestCase", "unittest.TestCase", "IsolatedAsyncioTestCase",
                "unittest.IsolatedAsyncioTestCase")
# The decorators of a class that can only skip its cases, unittest's and pytest's, by their last names.
_SKIPS = ("skip", "skipIf", "skipUnless", "skipif")


def _skips(node):
    """Whether the expression node is a call of one of _SKIPS."""
    return isinstance(node, ast.Call) and (_dotted(node.func) or "").rpartition(".")[2] in _SKIPS


def _defines(tree, test):
    """Whether the test file test can define the class or function `<name>` or the method `<class>::<name>`, by its
    text: a name that it binds nowhere, and a method of a class all of whose bases are _PLAIN_BASES or such classes of
    the file, that none of them writes, are no cases of it. Every other name can be one."""
    def make():
        module, cases = _parsed(tree, test), _case_ids(tree, test)
        if module is None:
            return lambda case: True
        skips = {t.id for n in module.body if isinstance(n, ast.Assign) and _skips(n.value)
                 for t in n.targets if isinstance(t, ast.Name)}
        # {class: its bases}, None where a keyword or a decorator can give it cases. The bases are text, since the memo
        # would else hold the syntax trees of all test files at one time
        bases = {n.name: None if n.keywords or not all(_skips(d) or _dotted(d) in skips for d in n.decorator_list)
                 else [ast.unparse(b) for b in n.bases] for n in module.body if isinstance(n, ast.ClassDef)}
        bound, star = {c.partition("::")[0] for c in cases}, False
        for node in ast.walk(module):
            if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                bound.add(node.name)
            elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
                bound.add(node.id)
            elif isinstance(node, (ast.Import, ast.ImportFrom)):
                star = star or any(n.name == "*" for n in node.names)
                bound.update((n.asname or n.name).partition(".")[0] for n in node.names)

        def line(name, seen=()):
            """The class name and each class of the file above it, or None where one of another file is among them."""
            if bases.get(name) is None or name in seen:
                return None
            out = [name]
            for base in bases[name]:
                if base not in _PLAIN_BASES:
                    above = line(base, seen + (name,))
                    if above is None:
                        return None
                    out += above
            return out

        def defines(case):
            name, _, method = case.partition("[")[0].partition("::")
            if name not in bound:
                return star
            above = line(name) if method and "::" not in method else None
            return above is None or any("%s::%s" % (c, method) in cases for c in above)
        return defines
    return tree._memo(("defines", test), make)


def _test_ids(tree, test, cwd, table):
    """(test's path from cwd, the ids that its split parts): each row of table of test but one of a case that the file
    no longer defines (_defines), and each case of _case_ids but a class with methods and a function or method whose
    parametrized cases (`<name>[...]`) rows hold, since pytest collects no case by such a name alone. A row of a gone
    case that _defines cannot tell is parted too, and its part then can keep no case and fails (select_cases.py)."""
    rel = posixpath.relpath(test, cwd) if cwd else test
    defines = _defines(tree, test)
    out = {k for k in table if k.startswith(rel + "::") and not k.endswith(("::overhead", "::setup"))
           and defines(k[len(rel) + 2:])}
    parametrized = {k[:k.index("[")] for k in out if k.endswith("]") and "[" in k}
    cases = _case_ids(tree, test)
    for case in cases:
        if "::" in case or (case.startswith("test") and not any(c.startswith(case + "::") for c in cases)):
            i = "%s::%s" % (rel, case)
            if i not in parametrized:
                out.add(i)
    return rel, sorted(out)


def _apart(ids, names):
    """(the ids that select_cases.py's --ossv-only of names keeps, the others, which its --ossv-without of names
    keeps): an id is kept by name where it is one of names or under one, compared by case_key, the form of the table's
    rows, since names give a parametrized case by the text of its parameter."""
    keys = [case_key(x) for x in names]
    named, rest = [], []
    for i in ids:
        k = case_key(i)
        (named if any(k == x or k.startswith(x + "::") for x in keys) else rest).append(i)
    return named, rest


def own_row(package, name):
    """The id of the overhead row of the target name of package, one that split never cuts, which make_times.py writes
    from the target's own executions: its label. No case's id starts with `//`, since it is a path from the target's
    working folder; an id `<file>::overhead@<name>` would not do, since case_key reads `@<name>` as an xdist group."""
    return "//%s:%s" % (package, name)


def _planned(rel, ids, table, xdist, own=None):
    """The seconds of a target of the file rel that runs the cases ids: their makespan over xdist's workers with the
    target's own row own, the id of own_row, where table holds one, or else with the file's `<file>::overhead` row, as
    split plans a part."""
    overhead = table[own] if own in table else table.get(rel + "::overhead", 0.0)
    return (makespan(ids, table, xdist) if ids else 0.0) + float(overhead)


def _largest_unit(xdist, table, ids):
    """The name of the unit of ids that takes the most seconds alone, a unit that split never cuts: a case, or under
    loadgroup an xdist_group."""
    units = collections.defaultdict(list)
    for i in ids:
        group = _group(xdist, i) if xdist.dist == "loadgroup" else None
        units[i if group is None else "@" + group].append(i)
    if not units:
        return "none, its overhead row alone"
    unit, held = max(sorted(units.items()), key=lambda u: makespan(u[1], table, xdist))
    return "the xdist_group %s, %d cases" % (unit[1:], len(held)) if unit.startswith("@") else unit


# inputs: the rows of the run inputs' table whose inputs the target takes; left_out: the ids of the cases with targets
# of their own, which it leaves out; case: the case of the table that it alone runs, None for a target of the file;
# order: its work units in the order that its action deals them (order_of).
Target = collections.namedtuple("Target", "name test part cases analysis inputs left_out case order platform",
                                defaults=((), (), None, (), "tests"))


def run_input_actions(tree):
    """{test file: {case, "" for the whole file: [row]}} of both run-input tables, read by run_input_table.py; none
    where the tree holds neither table. A row whose test file gen.py does not find, or whose file
    does not define its case, is refused, naming the row; a partial tree's check leaves out the files it lacks, and
    each leaves the case of a file that it lists with no content to the check of that file's package."""
    def make():
        texts = [(name, text) for name in (RUN_INPUTS_TABLE, CHECK_RUN_INPUTS_TABLE)
                 if (text := tree.text(name)) is not None]
        if not texts:
            return {}
        reader = _own_module(RUN_INPUT_TABLE_PY)
        try:
            rows = reader._consistent([row for name, text in texts for row in reader.read_rows(text, name)])
        except reader.Failed as e:
            raise GenError(str(e)) from None
        tests, out, problems = set(discover(tree)), {}, []
        for row in rows:
            if row.action.startswith("//"):
                continue
            test, _, case = row.action.partition("::")
            if test not in tests:
                if not (tree.partial and not tree.is_file(test)):
                    problems.append("%s: %s is no test file that gen.py finds" % (row, test))
            elif case and tree.has_content(test) and case not in _case_ids(tree, test):
                problems.append("%s: %s defines no case %s" % (row, test, case))
            else:
                out.setdefault(test, {}).setdefault(case, []).append(row)
        if problems:
            raise GenError("\n".join(problems))
        return out
    return tree._memo("run_inputs", make)


def _anchor(rows):
    """(the archive's <sha256>:<size>, the record, history_inputs.py) of the history row of rows in the anchor form;
    None where rows hold none."""
    for r in rows:
        if r.kind == "history":
            parsed = _own_module(RUN_INPUT_TABLE_PY).parse(r.kind, list(r.what))
            if parsed.form == "anchor":
                return "%s:%d" % parsed.archive, parsed.record, HISTORY_INPUTS_PY
    return None


def _with_anchor(tree, a, rows):
    """a, or where rows hold an anchor, a copy whose files take its record and the modules that run_test.py's --anchor
    loads, less each existence-only path that one of them lies under, as analyse drops it."""
    anchor = _anchor(rows)
    if anchor is None:
        return a
    copy = Analysis(a.test, a.row, a.decl, a.drow)
    copy.__dict__.update(a.__dict__)
    copy.files = dict(a.files)
    for p in (anchor[1], HISTORY_INPUTS_PY, COMMIT_ARCHIVE_PY, RUN_INPUT_TABLE_PY, CI_BESIDE_PY, HTTPS_DOWNLOAD_PY):
        copy.add("files", p, tree.flags(p))
    return copy


def _tool_source(tree, test, source):
    """(files, folders) that source, a word of TOOL_SOURCES with or without its folder, names, read from the text of the
    tools' own files."""
    def make():
        extra = tree._value(TOOLS_BOOTSTRAP, "EXTRA", None, fallback=False)
        if not isinstance(extra, dict) or not all(isinstance(k, str) for k in extra):
            raise GenError("%s: EXTRA is no dict of paths" % TOOLS_BOOTSTRAP)
        return {"list": ([p for p in map(str.strip, tree.text(TOOLS_LIST).splitlines()) if p], []),
                "extra": ([k for k in extra if not k.endswith("/")], [k[:-1] for k in extra if k.endswith("/")])}
    word, _, folder = source.partition(" ")
    files, folders = ([p for p in held if _under(p, folder[1:])] for held in tree._memo("tool-sources", make)[word])
    if not files and not folders:
        raise GenError("%s: TEST_TOOL_COPIES names %s, under which the tools' %s holds nothing" % (test, source, word))
    return files, folders


def _runs_one(tree, test, rel, ids, cases):
    """Whether one of ids, cases of the file test, is one of cases, with any parameters where it names none, or in a
    class of them, or is one that its class takes from a base of the file."""
    above = {}
    for node in getattr(_parsed(tree, test), "body", ()):
        if isinstance(node, ast.ClassDef):
            above[node.name] = {node.name}.union(*(above.get(_dotted(b), ()) for b in node.bases))
    named = {case_key("%s::%s" % (rel, c))[len(rel + "::"):] for c in cases}
    for i in ids:
        case, bracket, params = case_key(i)[len(rel + "::"):].partition("[")
        owner, _, name = case.rpartition("::")
        for o in above.get(owner, {owner}):
            of = "%s::%s" % (o, name) if o else name
            if not named.isdisjoint({o, of, of + bracket + params}):
                return True
    return False


def _possible(tree, a, rel, every):
    """The ids by which a target is asked whether it can run a case of a's TEST_TOOL_COPIES, none where a has none:
    every, the ids that the split parts, each case that a class takes from a base of the file (_inherited), and each
    case that TEST_TOOL_COPIES names. Parameters without a row and the cases of an imported base do not show here, so
    `<id>[` stands for those of each id, and `<Class>::` for those of a class with such a base whose cases it keeps."""
    named = {c for cases in a.decl.tool_copies.values() for c in cases}
    if not named:
        return []
    found = {*every, *_inherited(tree, a.test, rel), *("%s::%s" % (rel, c) for c in named if "[" in c)}
    found |= {i + "[" for i in found if "[" not in i}
    dropped, classes = _dropped(tree, a.test), set()
    imports = set()   # the classes that keep a case of an imported base
    for n in getattr(_parsed(tree, a.test), "body", ()):
        if isinstance(n, ast.ClassDef):
            bases = {_dotted(b) for b in n.bases} - {*_PLAIN_BASES, *dropped.get(n.name, ())}
            if bases & imports or bases - classes:
                imports.add(n.name)
            classes.add(n.name)
    return sorted(found | {"%s::%s::" % (rel, name) for name in imports})


def _kept(ids, cases, part=None):
    """Those of ids that a target of these cases and this part keeps, by the rule of select_cases.py."""
    if cases:
        ids = _apart(ids, cases[1])[cases[0] != "only"]
    lo, hi = part or ("-", "-")
    return [i for i in ids if (lo == "-" or case_key(i) >= lo) and (hi == "-" or case_key(i) < hi)]


def _refuse_untaken_copies(tree, a, rel, ids):
    """Refuses each case of a's TEST_TOOL_COPIES that is none of ids, those that the targets of its file keep."""
    for case in dict.fromkeys(c for cases in a.decl.tool_copies.values() for c in cases):
        if not _runs_one(tree, a.test, rel, ids, (case,)):
            raise GenError("%s: TEST_TOOL_COPIES names %s, of which no target of the file runs a case" % (a.test, case))


def _with_tool_copies(tree, a, rel, ids):
    """a, or where ids, those of _possible that a target keeps, hold a case of its TEST_TOOL_COPIES, a copy that also
    holds the files of that case's sources. They are bytes that a tool copies, so none brings what it imports. Both
    files that name them are programs, whose text this package's check then reads. A cut tree, which lacks both, takes
    a as it is, so each stands in a marked block."""
    sources = [s for sources, cases in a.decl.tool_copies.items() if _runs_one(tree, a.test, rel, ids, cases)
               for s in sources]
    if not sources or tree.cut:
        return a
    for p in (TOOLS_LIST, TOOLS_BOOTSTRAP):
        if not tree.has_content(p):
            raise GenError("%s: TEST_TOOL_COPIES names files by %s, which this tree does not hold" % (a.test, p))
    copy = Analysis(a.test, a.row, a.decl, a.drow)
    copy.__dict__.update(a.__dict__)
    copy.files, copy.folders, copy.programs = dict(a.files), dict(a.folders), dict(a.programs)
    for p in (TOOLS_LIST, TOOLS_BOOTSTRAP):
        copy.add("files", p, tree.flags(p) | CUT)
        copy.add("programs", p, tree.flags(p) | CUT)
    for source in dict.fromkeys(sources):
        files, folders = _tool_source(tree, a.test, source)
        gone = [p for p in files if not tree.is_file(p)] + [p for p in folders if not tree.isdir(p)]
        if gone and tree.listed_whole():
            raise GenError("%s: TEST_TOOL_COPIES names %s, whose %s the tree does not hold" % (a.test, source, gone[0]))
        for p in files:
            copy.add("files", p, tree.flags(p) | CUT)
        for p in folders:
            copy.add("folders", p, tree.flags(p) | CUT)
    copy.exists = {k: v for k, v in a.exists.items()
                   if k not in copy.files and not any(_under(k, f) for f in copy.folders)}
    return copy


def _run_input_target(tree, name, test, rel, case, rows, a, possible):
    """The target of case alone with the inputs of rows."""
    a = _with_tool_copies(tree, a, rel, _kept(possible, ("only", ["%s::%s" % (rel, case)])))
    return Target("%s.%s" % (name, case.replace("::", ".")), test, None, ("only", ["%s::%s" % (rel, case)]),
                  _with_anchor(tree, a, rows), rows, (), case)


def _target_name(package, test):
    stem = test[:-len(".py")] if test.endswith(".py") else test
    if _under(test, package) and package:
        stem = stem[len(package) + 1:]
    return stem.replace("/", ".")


def _all_cases_of(node):
    """The class whose every case the expression node lists, `unittest.defaultTestLoader.getTestCaseNames(Class)` or
    `[n for n in vars(Class) if n.startswith("test_")]`, or None for any other expression."""
    if isinstance(node, ast.Call) and len(node.args) == 1 and not node.keywords:
        return _dotted(node.args[0]) if _dotted(node.func) == "unittest.defaultTestLoader.getTestCaseNames" else None
    text = ast.unparse(node)
    if isinstance(node, ast.ListComp) and isinstance(node.generators[0].iter, ast.Call) and node.generators[0].iter.args:
        name, of = ast.unparse(node.elt), node.generators[0].iter.args[0]
        if text == "[%s for %s in vars(%s) if %s.startswith('test_')]" % (name, name, ast.unparse(of), name):
            return _dotted(of)
    return None


def _dropped(tree, test):
    """{class: the bases of which it keeps no case}, for each class of the file test that a loop at the top of the file
    rids of all cases of a base: `for n in <_all_cases_of>: setattr(Class, n, None)`, over one base or a list of
    `*<_all_cases_of>`. A loop of another form counts for nothing, so that its class seems to keep what it takes."""
    found = collections.defaultdict(set)
    for node in getattr(_parsed(tree, test), "body", ()):
        if not isinstance(node, ast.For) or not isinstance(node.target, ast.Name):
            continue
        listed = node.iter.elts if isinstance(node.iter, ast.List) else [node.iter]
        bases = {_all_cases_of(e.value if isinstance(e, ast.Starred) else e) for e in listed}
        for step in node.body:
            text = ast.unparse(step)
            owner = text[len("setattr("):].partition(",")[0]
            if None not in bases and text == "setattr(%s, %s, None)" % (owner, node.target.id):
                found[owner] |= bases
    return found


def _inherited(tree, test, rel):
    """The ids of the cases that a class of the file test, whose path from its working folder is rel, takes from a base
    that the file writes above it, which _test_ids leaves out, but those that it drops (_dropped). A case of a base from
    an import stays unseen here too."""
    written, dropped = _case_ids(tree, test), _dropped(tree, test)
    found = set(written)
    for node in getattr(_parsed(tree, test), "body", ()):
        for base in getattr(node, "bases", ()):
            above = "%s::" % _dotted(base)
            if above[:-2] not in dropped.get(node.name, ()):
                found |= {"%s::%s" % (node.name, c[len(above):]) for c in found if c.startswith(above)}
    return ["%s::%s" % (rel, c) for c in sorted(found - written)]


def _timed_below(tree, test, rel, table):
    """The ids of the cases that a class of the file test, whose path from its working folder is rel, passes on to a
    class below it in the file that table times, where the class itself is no TestCase: pytest does not collect it, so a
    run names such a case by the class below alone. An imported base is a TestCase where its name says so."""
    timed, found, collected = {case_key(i).partition("[")[0] for i in table}, set(), set()
    classes = [(n.name, [_dotted(b) for b in n.bases]) for n in getattr(_parsed(tree, test), "body", ())
               if isinstance(n, ast.ClassDef)]
    for name, bases in classes:
        if any(b.endswith("TestCase") or b in collected for b in bases):
            collected.add(name)
    for name, bases in reversed(classes):
        below = "%s::%s::" % (rel, name)
        for base in set(bases) - collected:
            found |= {"%s::%s::%s" % (rel, base, i[len(below):]) for i in timed | found if i.startswith(below)}
    return found


def targets_of(tree, package, test):
    """The targets of test in package: the cases of its IMAGE_CASES on each of CASE_PLATFORMS, with that entry's inputs,
    which is the whole file where every case is one, those that its classes inherit in it too; one target of its other
    cases, where it has any, or one for each part of their split; and one target of each case that a row of the run
    inputs' table names, with the inputs of its rows and of the whole file's, which the file's other targets leave out
    and take the whole file's inputs. The split parts only the cases that its parts run, none that another target runs.
    That of a shipped file holds the cases of the run inputs' rows too, since a release,
    which has no such table, runs them there. A shipped file's part whose every case such rows name is refused, since it
    would run none here, and so is each file whose every case they name: gen.py does not see each case that a class
    inherits, which the file's own target alone would run. A row for the whole of a shipped file is refused. Each target
    is planned as _planned plans it: a target of the image cases or of a run inputs' row with its own overhead row where
    the table holds one. One planned over CEILING_S is refused, naming its largest unit."""
    a = analyse(tree, test)
    name = _target_name(package, test)
    actions = run_input_actions(tree).get(test, {})
    if a.drow and "script" in a.drow:
        if actions:
            raise GenError("%s: %s is a script's file, which runs no case" % (next(iter(actions.values()))[0], test))
        return [Target(name, test, None, None, a)]
    if not tree.has_content(posixpath.join(package, TIMES)):
        raise GenError("%s: %s/%s is missing, by whose times each target of the package is bounded; an empty file says "
                       "that no case has a time yet" % (test, package, TIMES))
    table = _table(tree, package)
    rel, every = _test_ids(tree, test, _root_path(a.row.cwd), table)
    below = _timed_below(tree, test, rel, table)
    lacking = sum(i not in table and i not in below for i in every)
    if lacking:
        # at least: a parametrized function with no row counts once, and an imported base's cases do not show here
        print("gen.py: %s: %s/%s holds no time of at least %d of its cases, which the split counts as 0 s: add a row "
              "`<case><TAB><seconds>` for each, an estimate is enough" % (test, package, TIMES, lacking), file=sys.stderr)
    whole, internal = tuple(actions.get("", ())), tree.cut_removes(test)
    if whole and not internal:
        raise GenError("%s: the release keeps the file, where check would name the target //%s:%s%s, which only run "
                       "inputs give: a row of such a file names a case of it" % (whole[0], package, name, LISTS))
    possible = _possible(tree, a, rel, every)
    named = [_run_input_target(tree, name, test, rel, case, whole + tuple(rows), a, possible)
             for case, rows in sorted(actions.items()) if case]
    left_out = tuple(t.cases[1][0] for t in named)
    out, left, cases = [], set(), None
    images = a.decl.image_cases
    for platform in sorted(images):
        own = sorted("%s::%s" % (rel, i) for i in _image_ids(images[platform]))
        out.append(Target(name + CASE_PLATFORMS[platform], test, None, ("only", own), _with_tool_copies(
            tree, _with_anchor(tree, analyse(tree, test, part=platform), whole), rel,
            _kept(possible, ("only", own))), whole, platform=platform))
        left.update(own)
    ids = _apart(every, left)[1]
    others = not left or bool(ids) or bool(_apart(_inherited(tree, test, rel), left)[1])
    if not others and a.drow and "script_case" in a.drow:
        raise GenError("%s: IMAGE_CASES names every case that gen.py sees in the file, so the script_case of its row "
                       "of %s would run nowhere: move one of them to a file of its own" % (test, DECLARATIONS_BZL))
    if not others:
        # gen.py sees no case beside them, so the last target runs the rest of the file, a case that gen.py does not
        # see too
        elsewhere = [i for t in out[:-1] for i in t.cases[1]]
        out[-1] = out[-1]._replace(cases=("without", elsewhere) if elsewhere else None, left_out=left_out)
    rest = _apart(ids, left_out)[1]
    none = "would run no case: rows of %s name each case of it, which targets of their own run" % RUN_INPUTS_TABLE
    if others and left_out and not rest:
        raise GenError("%s: //%s:%s %s%s" % (test, package, name, none, "; a row that names the file alone gives its "
                                             "targets the inputs" if internal else ""))
    ids = rest if internal else ids
    cases = ("without", sorted(left)) if left else None
    bound, ceiling, xdist = tree.bound(), tree.ceiling(), xdist_of(tree, test)
    parts = split(ids, table, bound, xdist) if others and ids else []
    idle = ["%s: the part %s to %s, //%s:%s-%d, %s" % (test, p.lo, p.hi, package, name, k, none)
            for k, p in enumerate(parts, 1) if not _apart(p.ids, left_out)[1]]
    if idle:
        raise GenError("\n".join(idle))
    held = [(t.name, _kept(every, t.cases)) for t in out + named]
    ordered = [t._replace(order=order_of(i, table, xdist)) for t, (_, i) in zip(out + named, held)]
    out, named = ordered[:len(out)], ordered[len(out):]
    planned = [(n, i, _planned(rel, i, table, xdist, own_row(package, n))) for n, i in held]
    if others:
        planned += [(name if len(parts) <= 1 else "%s-%d" % (name, k), p.ids, p.seconds)
                    for k, p in enumerate(parts, 1)] or [(name, [], _planned(rel, [], table, xdist))]
    over = ["%s: //%s:%s is planned at %.1f s, over CEILING_S, %s s, by its largest unit, which gen.py cannot cut: %s; "
            "a row of a case that is gone counts there too, and python3 -I buck2/python/make_times.py --drop-gone %s "
            "drops it" % (test, package, n, seconds, ceiling, _largest_unit(xdist, table, i), test)
            for n, i, seconds in planned if seconds > ceiling]
    if over:
        raise GenError("\n".join(over))
    imaged = _kept(possible, ("only", sorted(left)))
    taken = [i for t in named for i in _kept(possible, t.cases)]
    possible = _kept(possible, ("without", sorted(left | set(left_out if internal else ()))))
    if not tree.cut:
        _refuse_untaken_copies(tree, a, rel, imaged + taken + (possible if others else []))
    if not others:
        return out + named
    a = _with_anchor(tree, a, whole)
    for p in parts:
        if p.seconds > bound:
            print("gen.py: %s part %s to %s takes %.1f s, over BOUND_S, alone" % (test, p.lo, p.hi, p.seconds),
                  file=sys.stderr)
    if len(parts) <= 1:
        a = _with_tool_copies(tree, a, rel, possible)
        return out + [Target(name, test, None, cases, a, whole, left_out,
                             order=order_of(parts[0].ids if parts else [], table, xdist))] + named
    return out + [Target("%s-%d" % (name, k), test, (p.lo, p.hi), cases,
                         _with_tool_copies(tree, a, rel, _kept(possible, None, (p.lo, p.hi))), whole, left_out,
                         order=order_of(p.ids, table, xdist)) for k, p in enumerate(parts, 1)] + named


# The text of a build file.

def _entry_lines(items, inside, blocks, indent):
    """The lines of items, [(text, bits)], one a line with its comma, those that inside(bits) takes in one marked
    block after the others where blocks."""
    out = [indent + t + "," for t, f in sorted(items) if not (blocks and inside(f))]
    held = [indent + t + "," for t, f in sorted(items) if blocks and inside(f)]
    if held:
        out += [indent + "# " + BEGIN] + held + [indent + "# " + END]
    return out


def _attr(name, items, inside, blocks, brackets="[]"):
    lines = _entry_lines(items, inside, blocks, " " * 8)
    if not lines:
        return ["    %s = %s," % (name, brackets)]
    return ["    %s = %s" % (name, brackets[0])] + lines + ["    %s," % brackets[1]]


def _optional(name, items, inside, blocks, brackets="[]"):
    """_attr for an attribute that a target holds only where it has an entry: one block holds it whole where the cut
    takes each of its entries, since the cut would else leave it empty and a cut tree's render writes none."""
    if blocks and all(inside(bits) for _, bits in items):
        return ["    # " + BEGIN] + _attr(name, items, inside, False, brackets) + ["    # " + END]
    return _attr(name, items, inside, blocks, brackets)


def _path_list(tree, path, labels, top, inside, blocks):
    """The entry of path_lists for path, the list of the files under top, each of labels on a line of its own, so that
    the cut takes out those of the packages that it removes."""
    lines = _entry_lines([(_q(label), _label_flags(tree, label)) for label in labels], inside, blocks, " " * 12)
    return "\n".join(["%s: (%s, [" % (_q(path), _q(top))] + lines + ["        ])"])


def _scan_entry(tree, root, scan, inside, blocks):
    """The entry of scans for root: the labels of its exports, its kinds and what it leaves out, each path that the cut
    removes in a marked block."""
    def lines(items):
        held = _entry_lines(items, inside, blocks, " " * 12)
        return ["["] + held + ["        ]"] if held else ["[]"]

    parts = [lines([(_q(label), _label_flags(tree, label)) for label in scan.labels]),
             ["[%s]" % ", ".join(_q(k) for k in scan.kinds)],
             lines([(_q(e), f) for e, f in scan.excluded.items()])]
    return "%s: (%s)" % (_q(root), ", ".join("\n".join(part) for part in parts))


def _call(rule, attrs):
    """A call of rule over attrs, [lines of its attributes]."""
    return ["%s(" % rule] + [l for lines in attrs for l in lines] + [")"]


def _value(name, text, flags, inside, blocks):
    line = "    %s = %s," % (name, text)
    if blocks and inside(flags):
        return ["    # " + BEGIN, line, "    # " + END]
    return [line]


def _run_input_attrs(rows):
    """The attributes of the inputs of rows, each at RUN_INPUTS_DIR/<name>, with the anchor of their history row where
    it has one. The cut takes each target that has them, so none stands in a block of its own."""
    named = {r.name: r.kind for r in rows}
    lines = (_attr("run_inputs", [("%s: %s" % (_q(n), _q(RUN_INPUTS_DIR + "/" + n)), 0) for n in named], bool, False,
                   "{}")
             + _attr("run_input_kinds", [("%s: %s" % (_q(n), _q(k)), 0) for n, k in named.items()], bool, False, "{}"))
    anchor = _anchor(rows)
    if anchor is not None:
        lines.append("    run_input_anchor = (%s)," % ", ".join(map(_q, anchor)))
    return lines


def _gitignores(tree):
    """The nested .gitignore files of the tree."""
    return tree._memo("gitignores", lambda: [f for f in tree.files()
                                             if f.rsplit("/", 1)[-1] == GITIGNORE and "/" in f])


def _excludes(tree, package):
    """[(exclude, bits)] of the glob of package's export: the patterns of the root .gitignore, of each nested .gitignore
    of the package and of paths.py's ignored folders and patterns that can match inside it, relative to it."""
    known = [p for p in _known_packages(tree) if p and p != package and _under(p, package)]
    sources = [("", l) for l in _gitignore_lines(tree.text(GITIGNORE) or "")]
    for rel in _gitignores(tree):
        base = posixpath.dirname(rel)
        if (_under(package, base) or _under(base, package)) and not any(_under(base, k) for k in known):
            sources += [(base, l) for l in _gitignore_lines(tree.text(rel) or "")]
    shared = set(tree.paths_lists()[2])
    sources += tree._paths_ignores()
    out = {}
    pparts = package.split("/") if package else []
    for base, line in sources:
        dir_only = line.endswith("/")
        pat = line.rstrip("/")
        anchored = pat.startswith("/") or "/" in pat
        bits = PROJECT if (base == "" and line in shared) else 0
        if anchored:
            full = (base.split("/") if base else []) + pat.lstrip("/").split("/")
            if len(full) <= len(pparts) or not all(fnmatch.fnmatchcase(p, f) for p, f in zip(pparts, full)):
                continue
            rest = "/".join(full[len(pparts):])
            prefix = "/".join(p for p in full[:next((i for i, p in enumerate(full) if any(c in p for c in "*?[")),
                                                    len(full))])
            bits |= tree.flags(prefix) & CUT
            globs = [rest + "/**" if dir_only else rest]
        else:
            if not (_under(package, base) or _under(base, package)):
                continue
            inner = base[len(package) + 1:] if package else base
            lead = inner + "/" if base and _under(base, package) and base != package else ""
            bits |= tree.flags(base) & CUT if base else 0
            globs = [lead + "**/" + pat + ("/**" if dir_only else "")]
        for g in globs:
            out[_q(g)] = out.get(_q(g), bits) & bits
    if not package:
        out[_q("buck-out/**")] = out.get(_q("buck-out/**"), 0)
        out[_q(LOCAL_CONFIG)] = CUT
    return sorted(out.items())


# Buck2's glob `**` matches no file or folder whose name starts with `.`, which only a pattern that spells the `.`
# matches.
EXPORT_GLOBS = ["**", "**/.*", "**/.*/**"]


def _export(tree, package, name):
    inside = (lambda f: f) if not tree.cut_removes(package) else (lambda f: f & PROJECT)
    return _call("filegroup", [
        ['    name = %s,' % _q(name)],
        ["    srcs = glob(", "        %s," % json.dumps(EXPORT_GLOBS), "        exclude = ["]
        + _entry_lines(_excludes(tree, package), inside, True, " " * 12) + ["        ],", "    ),"],
        ['    visibility = ["PUBLIC"],'],
    ])


def _package_files(tree, package):
    """(the tests of package, its rows)."""
    rows = [r for r in tree.folders() if r.package == package]
    tests = [t for t in discover(tree) if row_of(tree, t) in rows]
    return tests, rows


def rendered_packages(tree):
    """The packages that the rows render: each whose rows' folder the tree holds, and each at a shipped path whose
    rows are all internal, of which a cut tree holds the exports alone. A check action's list names no file of a package
    with no test left, whose build file it lays all the same."""
    out = []
    for package in sorted({r.package for r in tree.folders()}):
        rows = [r for r in tree.folders() if r.package == package]
        if (any(tree.isdir(r.path) for r in rows)
                or (not tree.cut_removes(package) and all(tree.cut_removes(r.path) for r in rows))
                or (not tree.listed_whole() and tree.has_content(package + "/BUCK"))):
            out.append(package)
    return out


def written_packages(tree):
    """The packages whose build file render_all writes, "" the root."""
    check_rows(tree)
    root = [""] if _merged(tree, "BUCK", "") is not None else []
    return rendered_packages(tree) + root + list(tree.own_exports()) + [PY]


def pack_label(entry):
    """The label of the pack of a folder or a pattern: its path with `.` for each `/` and `any` for each `*`."""
    return "//%s:pack-%s" % (PY, entry.replace("*", "any").replace("/", "."))


def packs(tree, a):
    """{label: (kind, entry, bits)} of each set of a's action that it takes as one archive, its facts, each folder of
    PACK_FOLDERS and each pattern of PACK_PATTERNS that it declares or that a scan of it takes whole, each with the
    bits of its entry and CUT; of a scan, the largest first, and none whose files the others hold. None in a cut
    tree, which lacks the archiver, run_inputs.py. A check action does not hold that file, but
    run_input_table.py beside it, one of the generator's files."""
    if not tree.has_content(RUN_INPUT_TABLE_PY):
        return {}
    out = {}
    if a.facts is not None:
        out[PACK_FACTS] = ("facts", FACTS_PROJECTS, a.facts | CUT)
    for folder, flags in a.folders.items():
        if folder in PACK_FOLDERS:
            out[pack_label(folder)] = ("folder", folder, flags | CUT)
    for pattern, (_, flags) in a.patterns.items():
        if pattern in PACK_PATTERNS:
            out[pack_label(pattern)] = ("pattern", pattern, flags | CUT)
    for root, scan in a.scans.items():
        found = [(kind, entry, _pack_files(tree, kind, entry)) for kind, entry in _packs_of_scan(root, *scan[1:3])]
        held = set()
        for kind, entry, files in sorted(found, key=lambda p: (-len(p[2]), p[1])):
            if files - held:
                held |= files
                out.setdefault(pack_label(entry), (kind, entry, tree.flags(entry.split("/*", 1)[0]) | CUT))
    return out


def _pack_files(tree, kind, entry):
    """The files of the pack of entry, a folder of PACK_FOLDERS or a pattern of PACK_PATTERNS."""
    def make():
        return frozenset(_pattern_files(tree, entry)[1] if kind == "pattern" else laid_under(tree, entry))
    return tree._memo(("pack", entry), make)


def _test_attrs(tree, t, inside, blocks):
    a = t.analysis
    attrs = [['    name = %s,' % _q(t.name)], ['    test = %s,' % _q(t.test)]]
    attrs.append(_attr("files", [(_q(k), v) for k, v in a.files.items()], inside, blocks))
    attrs.append(_attr("modules", [(_q(k), v) for k, v in a.modules.items()], inside, blocks))
    if a.programs:
        attrs.append(_optional("programs", [(_q(k), v) for k, v in a.programs.items()], inside, blocks))
    attrs.append(_attr("folders", [(_q(k), v) for k, v in a.folders.items()], inside, blocks))
    if a.patterns:
        attrs.append(_optional("patterns", [("%s: %s" % (_q(k), _q(label)), f) for k, (label, f) in a.patterns.items()],
                           inside, blocks, "{}"))
    if a.scans:
        attrs.append(_optional("scans", [(_scan_entry(tree, root, s, inside, blocks and not inside(s.flags)), s.flags)
                                     for root, s in a.scans.items()], inside, blocks, "{}"))
    if a.lists:
        attrs.append(_optional("lists", [(_q(k), f) for k, f in a.lists.items()], inside, blocks))
    if a.exists:
        attrs.append(_optional("exists", [("%s: %s" % (_q(k), _q(kind)), f) for k, (kind, f) in a.exists.items()],
                           inside, blocks, "{}"))
    exports = _exports(tree, a)
    attrs.append(_attr("exports", [(_q(label), _label_flags(tree, label) | _all_inside(fs, inside))
                                   for label, fs in exports.items()], inside, blocks))
    if a.path_lists:
        attrs.append(_optional("path_lists", [(_path_list(tree, k, labels, top, inside, blocks and not inside(f)), f)
                                          for k, (labels, f, top) in a.path_lists.items()], inside, blocks, "{}"))
    if a.facts is not None:
        attrs.append(_value("facts", _q(FACTS_PROJECTS), a.facts, inside, blocks))
    packed = packs(tree, a)
    if packed:
        attrs.append(_optional("packs", [(_q(label), bits) for label, (_, _, bits) in packed.items()], inside, blocks))
    row = a.row
    attrs.append(['    group = %s,' % _q(row.group)])
    if t.platform != "tests":
        attrs.append(['    platform = %s,' % _q(t.platform)])
    attrs.append(['    cwd = %s,' % _q(row.cwd)])
    attrs.append(['    pythonpath = [%s],' % ", ".join(_q(p) for p in row.pythonpath)])
    if row.options:
        attrs.append(['    options = [%s],' % ", ".join(_q(o) for o in row.options)])
    if t.part:
        attrs.append(['    part = (%s, %s),' % (_q(t.part[0]), _q(t.part[1]))])
    if t.cases:
        attrs.append(['    cases = (%s, [%s]),' % (_q(t.cases[0]), ", ".join(_q(i) for i in t.cases[1]))])
    if t.order:
        attrs.append(["    order = ["] + ["        %s," % _q(u) for u in t.order] + ["    ],"])
    if t.left_out:
        attrs.append(_value("run_input_cases", "[%s]" % ", ".join(_q(i) for i in t.left_out), CUT, inside, blocks))
    if t.inputs:
        attrs.append(_run_input_attrs(t.inputs))
    for field in ("skip_reasons", "cut_skip_reasons"):
        if a.drow and a.drow.get(field):
            attrs.append(['    %s = [%s],' % (field, ", ".join(_q(r) for r in a.drow[field]))])
    if a.outside:
        attrs.append(_optional("outside", [("%s: %s" % (_q(k), _q(p)), f) for k, (p, f) in a.outside.items()],
                           inside, blocks, "{}"))
    if a.clients:
        attrs.append(_optional("clients", [("%s: %s" % (_q(k), _q(s)), f) for k, (s, f) in a.clients.items()],
                           inside, blocks, "{}"))
    if a.drow and "script" in a.drow:
        attrs.append(['    script = [%s],' % ", ".join(_q(s) for s in a.drow["script"])])
    if a.script_case and not (t.cases and t.cases[0] == "only"):
        attrs.append(_value("script_case", "[%s]" % ", ".join(_q(s) for s in a.script_case[0]), a.script_case[1],
                            inside, blocks))
    if _container(tree, a):
        attrs.append(_value("container", "True", PROJECT | CUT, inside, blocks))
    return attrs


def _container(tree, a):
    reasons = tree.container_reasons() or set()
    declared_reasons = set(a.decl.skip_reasons) | set((a.drow or {}).get("skip_reasons", ()))
    return bool(a.decl.container_cases) or bool(reasons & declared_reasons)


# Each folder of public main's own tests that a release runs over its cut, by the package that holds their targets:
# those that tools/oft/tests/parallel.py runs in the tree that the cut leaves, which test_gen.py holds equal to these.
# The one comparison of their lists with the cut stands in CUT_TESTS_CHECK.
CUT_TESTS = {"buck2/python/checker_tests": "buck2/rules/rocq/tests", "tools/oft/tests": "tools/oft/tests"}
CUT_TESTS_CHECK = "tools/oft/tests"
CUT_TARGET = "//buck2/rules/release:cut"
# The kept files that the cut writes again though they hold no marked block, and those outside the build whose marked
# blocks it takes out (tools/oft/release_tree.py). cut_tests refuses a target of cut_lists that reads one left out here.
CUT_WRITES = frozenset((
    ".gitignore", "analyses/failure-handlers/failure_handlers.tsv", "dune-project", "release.yaml",
    "tools/oft/lint-exceptions.yaml", "tools/oft/proof-times.tsv", "tools/oft/templates/cluster-times.tsv",
    "tools/oft/templates/sweep-times.tsv"))
CUT_STRIPS = ("AGENTS.md",)
# The names of the files whose text _cut_changes reads, a name or a kind of them as a scan's. The check of a package of
# CUT_TESTS lays each such file of its tests, whose paths alone do not say which tests the cut can change.
CUT_TEXTS = ("*.bzl", "BUCK") + tuple(map(posixpath.basename, CUT_STRIPS))


def _cut_changes(tree, rel):
    """Whether the cut changes the kept file rel: it writes the file again, or takes a marked block out of it. A file
    whose path the tree holds without its text is refused, since it would pass for one that the cut leaves as it is."""
    def make():
        if rel in CUT_WRITES or not (_starlark_file(rel) or rel in CUT_STRIPS):
            return rel in CUT_WRITES
        text = tree.text(rel)
        if text is None:
            raise GenError("%s: a shipped test lays it, and this tree, as a sparse checkout, holds its path and not its "
                           "text, which says whether the release cut changes it" % rel)
        return strip_blocks(text) != text
    return tree._memo(("cut changes", rel), make)


def _cut_test(tree, t):
    """The lines of the ossv_py_cut_test of t, a target of a shipped test: the attributes that the cut leaves t, with no
    export of the tree, each file of a project that t names, which a release can hold, and the facts. None where the
    cut changes nothing that t reads: t has no entry in a marked block, no facts, which the cut writes, no list of
    paths and no file that the cut changes."""
    a = t.analysis
    attrs = _test_attrs(tree, t, bool, True)
    if not (a.facts is not None or a.path_lists or any(BEGIN in line for lines in attrs for line in lines)
            or any(_cut_changes(tree, rel) for rel in _laid_files(tree, a))):
        return None

    def kept(name, items, brackets="[]"):
        return _attr(name, [(text, 0) for text, bits in items if not bits], bool, False, brackets) if any(
            not bits for _, bits in items) else []

    own = {"name", "test", "exports", "packs", "patterns", "scans", "path_lists", "facts"}
    left = [strip_blocks("\n".join(lines) + "\n").splitlines() for lines in attrs]
    out = [["    name = %s," % _q(t.name + "-cut")], ["    cut = %s," % _q(CUT_TARGET)],
           ["    test = %s," % _q(t.test)]]
    out += [lines for lines in left if lines and lines[0].split("=")[0].strip() not in own]
    out.append(kept("patterns", [(_q(k), f) for k, (_, f) in a.patterns.items()]))
    out.append(kept("gone_patterns", [(_q(k), not f & CUT or tree.cut_removes(_pattern_files(tree, k)[0]))
                                      for k, (_, f) in a.patterns.items()]))
    out.append(kept("scans", [("%s: ([%s], [%s])" % (_q(root), ", ".join(map(_q, s.kinds)), ", ".join(
        _q(e) for e, f in s.excluded.items() if not f)), s.flags) for root, s in a.scans.items()], "{}"))
    out.append(kept("path_lists", [("%s: %s" % (_q(k), _q(top)), f) for k, (_, f, top) in a.path_lists.items()], "{}"))
    out.append(kept("project_files", [(_q(k), tree.cut_removes(k)) for k, f in a.files.items() if f & PROJECT]))
    if a.facts is not None:
        out.append(["    facts = %s," % _q(FACTS_PROJECTS)])
    return _call("ossv_py_cut_test", out)


def _cut_tests(tree, package, targets):
    """The marked block of the tests over the cut in the build file of a package of CUT_TESTS: the target over the cut
    of each target of a shipped test file of its folder whose files the cut can change, and cut_lists, the files of
    those tests with each other target, whose run over the tree stands for the cut too. In CUT_TESTS_CHECK also
    cut_tests, which holds the lists of every such package against the cut's own list. Nothing in a cut tree, which has
    no cut: as packs, this reads it off run_input_table.py."""
    folder = CUT_TESTS.get(package)
    if folder is None or not tree.has_content(RUN_INPUT_TABLE_PY):
        return []
    body, over, same = [], {}, []
    for t in sorted(targets, key=lambda t: t.name):
        if (t.case is not None or tree.cut_removes(t.test) or posixpath.dirname(t.test) != folder
                or not TEST_NAME.fullmatch(posixpath.basename(t.test))):
            continue
        lines = _cut_test(tree, t)
        if lines is None:
            same.append((_q(":" + t.name), 0))
        else:
            over[t.test] = 0
            body += lines + [""]
    body += _call("ossv_cut_lists", [
        ['    name = "cut_lists",'], ["    folder = %s," % _q(folder)],
        _attr("over", [(_q(test), f) for test, f in over.items()], bool, False), _attr("same", same, bool, False),
        ['    visibility = ["PUBLIC"],']])   # cut_tests stands in one package and takes the lists of each
    rules = ["ossv_cut_lists"]
    if package == CUT_TESTS_CHECK:
        rules.append("ossv_cut_tests")
        body += [""] + _call("ossv_cut_tests", [
            ['    name = "cut_tests",'], ["    cut = %s," % _q(CUT_TARGET)],
            _attr("lists", [(_q("//%s:cut_lists" % p), 0) for p in sorted(CUT_TESTS)], bool, False)])
    loads = ["load(%s, %s)" % (_q("//%s:defs.bzl" % PY), _q("ossv_py_cut_test")),
             "load(%s, %s)" % (_q("//buck2/rules/release:cut.bzl"), ", ".join(map(_q, rules))), ""]
    return ["# " + BEGIN, ""] + loads + body + ["# " + END]


def _render_package(tree, package):
    tests, rows = _package_files(tree, package)
    internal_file = tree.cut_removes(package)
    # The cut leaves the build file of a package at a shipped path whose rows it all takes, and lists of other packages
    # reach the file by a folder above it: the exports that give it stand before the one block of the rest.
    whole = not internal_file and rows and all(tree.cut_removes(r.path) for r in rows)
    blocks = not whole
    inside = (lambda f: f & PROJECT) if internal_file else (lambda f: f)
    errors, targets = [], []
    for test in tests:
        try:
            targets += targets_of(tree, package, test)
        except GenError as e:
            errors.append(str(e))
    clashes = sorted(n for n, k in collections.Counter(t.name for t in targets).items() if k > 1)
    errors += ["%s: two targets named %s" % (package, n) for n in clashes]
    if errors:
        raise GenError("\n".join(errors))
    loads = ["ossv_py_check", "ossv_py_paths", "ossv_py_test"] + (["ossv_rule_checks_test"] if package == PY_TESTS
                                                                  else [])
    head = ["load(%s, %s)" % (_q("//" + PY + ":defs.bzl"), ", ".join(_q(n) for n in loads)), ""]
    head += _export(tree, package, "py") + [""]
    head += _call("ossv_py_paths", [['    name = "py.paths",'], ['    exports = [":py"],'],
                                    ['    visibility = ["PUBLIC"],']])
    if whole and not tests:
        return "%s\n\n%s\n" % (HEADER, "\n".join(head))
    body = [""]
    if package == PY_TESTS:
        body += ['ossv_rule_checks_test(name = "rule_checks")', ""]
    labels, roots, walked, paths = [], {}, {}, collections.defaultdict(list)
    for t in sorted(targets, key=lambda t: t.name):
        held = blocks and not internal_file and (t.case is not None or tree.cut_removes(t.test))
        text = _call("ossv_py_test", _test_attrs(tree, t, inside, blocks and not held))
        body += _section(text, held)
        labels.append((_q(":" + t.name + (LISTS if t.inputs else "")), CUT if held else 0))
        a, gone = t.analysis, CUT if held else 0
        for r, f in a.roots.items():
            roots[r] = roots.get(r, CUT | PROJECT) & (f | gone)
        for w, f in a.walked.items():
            walked[w] = walked.get(w, CUT | PROJECT) & (f | gone)
        for label, fs in _exports(tree, a).items():
            paths[label] += [f | gone for f in fs]
        # pytest reads its settings in each folder above a test file (_unlaid_pytest_files), and only these names show a
        # new one to the check. The root's are left to the comparison over the whole checkout: they cost each check the
        # paths of every project.
        folder = posixpath.dirname(t.test)
        while folder and tree.isdir(folder):
            walked[folder] = walked.get(folder, CUT | PROJECT) & (tree.flags(folder) | gone)
            folder = posixpath.dirname(folder)
    # The root of the whole tree, and each folder that the imports look in outside the other roots, is listed by its own
    # entries alone, so that a file added anywhere else leaves the check's listing, and so its action, as it is.
    whole = {r: f for r, f in roots.items() if r != ""}

    def listed(r, f, tops):
        """Whether one of tops above r lists its files, in the cut too where the cut keeps r."""
        return any(_under(r, top) and (inside(f) or not inside(bits)) for top, bits in tops.items())

    minimal = {r: f for r, f in whole.items() if not listed(r, f, {o: b for o, b in whole.items() if o != r})}
    if "" in roots:
        walked[""] = walked[""] & roots[""] if "" in walked else roots[""]
    walked = {w: f for w, f in sorted(walked.items()) if not listed(w, f, minimal)}
    for r, f in minimal.items():
        paths[owner(tree, r)].append(f)
        for p in _packages_under(tree, r):
            label = _known_packages(tree)[p]
            paths[label].append(tree.flags(p))
    for w, f in walked.items():
        paths[owner(tree, w)].append(f)
        for p in _packages_under(tree, w):
            paths[_known_packages(tree)[p]].append(tree.flags(p))
        if w == "":
            paths[EXPORTS_PROJECTS].append(0)
    path_items = [(_q(label), _label_flags(tree, label) | _all_inside(fs, inside)) for label, fs in paths.items()]
    check = [
        ['    name = "check",'],
        _attr("tests", labels, inside, blocks),
        _attr("paths", path_items, inside, blocks),
        _attr("roots", [(_q(_shown(r)), f) for r, f in minimal.items()], inside, blocks),
    ]
    if walked:
        check.append(_optional("walked", [(_q(_shown(w)), f) for w, f in walked.items()], inside, blocks))
    over_cut = _cut_tests(tree, package, targets)
    if over_cut:
        check.append(_value("texts", "[%s]" % ", ".join(map(_q, CUT_TEXTS)), CUT, inside, blocks))
    body += _call("ossv_py_check", check)
    body += over_cut
    if blocks:
        head += body
    else:
        head += ["# " + BEGIN] + body + ["# " + END]
    text = "%s\n\n%s\n" % (HEADER, "\n".join(head))
    return _capped(package + "/BUCK", text)


def _all_inside(flags, inside):
    """The bits that put an entry that flags' entries need inside a block: each of them inside one."""
    return CUT | PROJECT if flags and all(inside(f) for f in flags) else 0


def _capped(rel, text):
    if len(text.encode("utf-8")) > LINT_FILE_CAP:
        raise GenError("%s: %d bytes, over lint's cap of %d for one file" % (rel, len(text.encode("utf-8")),
                                                                            LINT_FILE_CAP))
    return text


def render_root(tree):
    """The part of the root BUCK that this writes: the export py_root, every file of the root package."""
    return "\n".join([BEGIN_GEN] + _export(tree, "", "py_root") + [END_GEN]) + "\n"


def render_own(tree, package):
    """The build file of package, one of OWN_EXPORTS, with its part that this writes: the export py of its own files
    and py.paths, in a rendered package's form."""
    rel = package + "/BUCK"
    if tree.text(rel) is None:
        raise GenError("%s: missing, the build file of a package of gen.py's OWN_EXPORTS" % rel)
    body = _export(tree, package, "py") + [""] + _call("ossv_py_paths", [
        ['    name = "py.paths",'], ['    exports = [":py"],'], ['    visibility = ["PUBLIC"],']])
    return _merged(tree, rel, "%s\n%s\n" % (HEADER, "\n".join(body)))


NO_PAIR = "%%s: a build file that a person writes, with no one pair of lines %r and %r" % (BEGIN_GEN, END_GEN)


def _own_part(text):
    """The places among the lines of text of its one BEGIN_GEN and of the one END_GEN after it; None where it has no one
    such pair."""
    lines = [l.rstrip("\n") for l in text.splitlines(True)]
    begins, ends = ([i for i, l in enumerate(lines) if l == mark] for mark in (BEGIN_GEN, END_GEN))
    return (begins[0], ends[0]) if len(begins) == len(ends) == 1 and begins[0] < ends[0] else None


def _merged(tree, rel, part):
    """The file rel as this writes it: part whole where the file holds HEADER or the tree lacks it, else, in a build
    file that a person writes, the root BUCK or one of OWN_EXPORTS, the file with part between its BEGIN_GEN and END_GEN
    lines. Any other file with other text is refused: this is what holds each such file to its render, so targets around
    those lines would reach a build with no check."""
    text = tree.text(rel)
    if text is None or text.startswith(HEADER + "\n") or text == HEADER:
        return part if rel != "BUCK" else None
    if rel != "BUCK" and posixpath.dirname(rel) not in tree.own_exports():
        raise GenError("%s: holds text that gen.py does not write, and gen.py writes this file whole" % rel)
    pair = _own_part(text)
    if pair is None:
        if rel == "BUCK":
            return None
        raise GenError(NO_PAIR % rel)
    lines = text.splitlines(True)
    inner = part if rel == "BUCK" else BEGIN_GEN + "\n" + part[len(HEADER) + 1:].lstrip("\n") + END_GEN + "\n"
    return "".join(lines[:pair[0]]) + inner + "".join(lines[pair[1] + 1:])


def render(tree, package):
    """The text of package's build file."""
    if package in ("", "."):
        merged = _merged(tree, "BUCK", render_root(tree))
        return merged if merged is not None else render_root(tree)
    if package == PY:
        texts = {}
        packages = rendered_packages(tree)
        if tree.partial:
            packages = sorted({r.package for r in tree.folders() if tree.text(r.package + "/BUCK") is not None})
        for p in packages:
            text = tree.text(p + "/BUCK")
            texts[p + "/BUCK"] = text if text is not None else _merged(tree, p + "/BUCK", _render_package(tree, p))
        return render_python(tree, texts)
    if package in tree.own_exports():
        return render_own(tree, package)
    check_rows(tree)
    return _merged(tree, package + "/BUCK", _render_package(tree, package))


def render_all(tree):
    """{path: text} of every build file that this writes, buck2/python/BUCK last, from the texts of the others."""
    check_rows(tree)
    out, errors = {}, []
    for package in rendered_packages(tree):
        try:
            out[package + "/BUCK"] = _merged(tree, package + "/BUCK", _render_package(tree, package))
        except GenError as e:
            errors.append(str(e))
    if errors:
        raise GenError("\n".join(errors))
    root = _merged(tree, "BUCK", render_root(tree))
    texts = dict(out)
    if root is not None:
        out["BUCK"] = root
    for package in tree.own_exports():
        out[package + "/BUCK"] = render_own(tree, package)
    out[PYTHON_BUCK] = render_python(tree, texts)
    return out


# buck2/python/BUCK.

def _blocks(text):
    """The numbers (1-based) of the lines of text inside marked blocks."""
    out, inside = set(), False
    for n, line in enumerate(text.splitlines(), 1):
        if BEGIN in line:
            inside = True
        elif END in line:
            inside = False
        elif inside:
            out.add(n)
    return out


def build_targets(text, where):
    """{name: (rule, {attribute: value}, inside)} of each call of text with a name: literals as Python reads them,
    any other value as its source; inside where its first line is inside a marked block."""
    module = _parse(text, where)
    held = _blocks(text)
    out = {}
    for node in ast.walk(module):
        if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)):
            continue
        attrs = {}
        for k in node.keywords:
            if k.arg is None:
                continue
            try:
                attrs[k.arg] = ast.literal_eval(_summed(k.value))
            except (ValueError, TypeError, SyntaxError):
                attrs[k.arg] = ast.unparse(k.value)
        if isinstance(attrs.get("name"), str):
            out[attrs["name"]] = (node.func.id, attrs, node.lineno in held)
    return out


def _outside_labels(text, pattern):
    """(each match of pattern in text, those outside its marked blocks)."""
    return set(re.findall(pattern, text)), set(re.findall(pattern, strip_blocks(text)))


def _python_inputs(tree, texts):
    """What buck2/python/BUCK takes from the other generated build files: their packages with whether the cut keeps
    their check, the paths targets, groups and outside rows that they name with whether only blocks name them, the
    files of their targets with `container = True` and with a set of fixed commits, and {label: (kind, entry, source,
    held)} of each pack that a test target names, its entry the one of the target's folders, patterns and facts that
    pack_label names so, its source the export or aggregate that gives its files, held where only blocks name it."""
    packages, paths, groups, container, declares, rows = {}, {}, {}, set(), set(), {}
    packed, entries = {}, {}
    for rel, text in sorted(texts.items()):
        package = posixpath.dirname(rel)
        found = build_targets(text, rel)
        if "check" in found:
            packages[package] = found["check"][2] or tree.cut_removes(package)
        both, outside = _outside_labels(text, r'"//buck2/python:(paths-[^"]+)"')
        for name in both:
            paths[name] = paths.get(name, True) and (name not in outside or tree.cut_removes(package))
        stripped = build_targets(strip_blocks(text), rel)
        for name, (rule, attrs, inside) in found.items():
            if rule != "ossv_py_test":
                continue
            group = (attrs.get("group"), attrs.get("platform", "tests"))
            kept = name in stripped and not tree.cut_removes(package)
            groups[group] = groups.get(group, True) and not kept
            if attrs.get("container") is True:
                container.add(attrs["test"])
            kept_rows = (stripped[name][1].get("outside") or {}) if kept else {}
            for row in attrs.get("outside", {}) or {}:
                rows[row] = rows.get(row, True) and row not in kept_rows
                if row.startswith("set:commits:"):
                    declares.add(row[len("set:commits:"):])
            named = attrs.get("packs") or []
            if not named:
                continue
            kept_packs = set(stripped[name][1].get("packs") or []) if kept else set()
            given = {pack_label(f): ("folder", f, owner(tree, f)) for f in attrs.get("folders") or []}
            given.update({pack_label(p): ("pattern", p, label) for p, label in (attrs.get("patterns") or {}).items()})
            given.update({pack_label(e): (kind, e, owner(tree, e.split("/*", 1)[0]))
                          for root, (_, kinds, excluded) in (attrs.get("scans") or {}).items()
                          for kind, e in _packs_of_scan(root, kinds, excluded)})
            if attrs.get("facts") == FACTS_PROJECTS:
                given[PACK_FACTS] = ("facts", FACTS_PROJECTS, FACTS_PROJECTS)
            for label in named:
                if label not in given:
                    raise GenError("%s: %s names the pack %s, which none of its entries gives" % (rel, name, label))
                if entries.setdefault(label, given[label]) != given[label]:
                    raise GenError("%s: the pack %s is of the %s %s and of the %s %s" % (
                        PYTHON_BUCK, label, entries[label][0], entries[label][1], given[label][0], given[label][1]))
                packed[label] = packed.get(label, True) and label not in kept_packs
    return (packages, paths, groups, container, declares, rows,
            {label: entries[label] + (held,) for label, held in packed.items()})


def _projects(tree):
    """The projects of exports-projects and facts-projects: stage 1's list, STAGE1_LIST, where the tree holds it,
    else the list of buck2/python/BUCK as the file holds it."""
    for rel in (STAGE1_LIST, PYTHON_BUCK):
        text = tree.text(rel)
        if text is None:
            continue
        node = _assignments(_parse(text, rel)).get("PROJECTS")
        if node is not None:
            return list(_literal(node, rel, "PROJECTS"))
    return []


def _files_attr(tree, files, inside=lambda f: f, internal=()):
    """The attribute files; each file of internal, which only internal code brings, sits in the marked block."""
    return _attr("files", [(_q(f), tree.flags(f, f in internal)) for f in sorted(set(files))], inside, True)


def _exports_attr(tree, files, inside=lambda f: f, internal=()):
    labels = collections.defaultdict(list)
    for f in files:
        labels[owner(tree, f)].append(tree.flags(f, f in internal))
    return _attr("exports", [(_q(label), _label_flags(tree, label) | _all_inside(fs, inside))
                             for label, fs in labels.items()], inside, True)


def _defs_loads(tree):
    """The .bzl files that defs.bzl loads, from the root, each in the folder that defs.bzl's CELLS gives its cell; a
    cell that CELLS lacks, the prelude's, holds no file of the tree."""
    module = tree._module(DEFS, fallback=False)
    node = _assignments(module).get("CELLS") if module is not None else None
    cells = _literal(node, DEFS, "CELLS") if node is not None else {"root": ""}
    out = []
    for node in getattr(module, "body", []):
        if (isinstance(node, ast.Expr) and isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name)
                and node.value.func.id == "load" and node.value.args):
            arg = node.value.args[0]
            if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                cell, sep, label = arg.value.partition("//")
                if not sep:
                    cell, label = "", cell
                pkg, _, name = label.partition(":")
                if not sep:
                    out.append(posixpath.join(PY, name))
                elif (cell.lstrip("@") or "root") in cells:
                    out.append(posixpath.join(cells[cell.lstrip("@") or "root"], pkg, name))
    return out


def _gen_check(name, args, files, exports, extra=(), whole_tree=False):
    arguments = ['    args = [%s],' % ", ".join(_q(a) for a in args)]
    attrs = [['    name = %s,' % _q(name)], arguments, files, exports]
    attrs += list(extra)
    if whole_tree:
        attrs.append(['    whole_tree = %s,' % WHOLE_TREE])
    return _call("ossv_gen_check", attrs)


def _section(lines, held):
    """lines and the blank line after them, both inside one marked block where held, so that the cut leaves one blank
    line between the sections around them."""
    return ["# " + BEGIN] + lines + ["", "# " + END] if held else lines + [""]


def _code_of(tree, *scripts):
    """The scripts and the files of code that they run: the import closure of each from the roots that it puts on
    sys.path, with each file that it or a module of it runs by path (_boot["__file__"]), as a test target's lists follow
    them. A check of buck2/python/BUCK lays these, so that an import or a load that a script gains reaches its action
    with no edit of a list here."""
    out = set(scripts)
    for script in scripts:
        if tree.has_content(script):
            before, after = program_roots(tree, script)
            out.update(_closure(tree, [(script, tuple(before + after))])[0])
    return sorted(out)


def render_python(tree, texts):
    """buck2/python/BUCK from texts, {path: text} of the other generated build files, and the rows."""
    packages, paths, groups, container, declares, unpacks, packed = _python_inputs(tree, texts)
    packer_held = all(held for _, _, _, held in packed.values())
    generator = list(GENERATOR) + [f for f in (OUTSIDE_BZL, COMMIT_INPUTS_BZL, CLIENT_PINS_PY) + NO_PYTEST_TABLE
                                   if tree.exists(f)]
    has_container = tree.exists(CONTAINER_CASES)
    if has_container:
        generator.append(CONTAINER_CASES)
    generator += [f for f in (RUN_INPUTS_TABLE, CHECK_RUN_INPUTS_TABLE, RUN_INPUT_TABLE_PY) if tree.exists(f)]
    pins = tree._value(WHEELS_PY, "PINS", {})
    wheels_code, commit_code, outside_code = (_code_of(tree, f) for f in (WHEELS_PY, COMMIT_INPUTS_PY, OUTSIDE_PY))
    container_code = _code_of(tree, CONTAINER_CASES) if has_container else []
    wheels = wheels_code + ["buck2/python/uv.lock", "buck2/python/pyproject.toml", "buck2/python/wheels.bzl",
                            GROUPS_BZL] + [v[0] for v in pins.values()]
    sets = tree._value(COMMIT_INPUTS_PY, "SETS", {}, fallback=False)
    set_files = [v["file"] for v in (sets.values() if isinstance(sets, dict) else ())
                 if isinstance(v, dict) and isinstance(v.get("file"), str) and tree.is_file(v["file"])]
    commit_files = commit_code + [TOOL_TEST_INPUTS, COMMIT_INPUTS_BZL] + set_files + sorted(declares)
    hash_pins = tree._value(OUTSIDE_PY, "HASH_PINS", {}, fallback=False)
    pin_files = [v[0] for v in (hash_pins.values() if isinstance(hash_pins, dict) else ())
                 if isinstance(v, (tuple, list)) and v and isinstance(v[0], str)]
    outside_files = outside_code + [RUN_PY, OUTSIDE_BZL, DEFS, "buck2/python/gen.py"] + pin_files
    outside_files += [CLIENT_PINS_PY] if tree.exists(CLIENT_PINS_PY) else []
    outside_files += sorted(set(_defs_loads(tree)) | set(LOADS))
    cfiles = container_code + sorted(container)
    # pack.py loads the archiver, run_inputs.py, by the path that its action gives it
    packer = _code_of(tree, PACK_PY, RUN_INPUTS_PY) if packed else []
    nested = [f for f in _gitignores(tree) if owner(tree, f) == _known_packages(tree)[""]]
    own = list(tree.own_exports())
    kept_own, cut_own = ([p for p in own if tree.cut_removes(p) == held] for held in (False, True))
    root_files = ["BUCK", PYTHON_BUCK] + generator + nested + [p + "/BUCK" for p in kept_own]
    own_files = [PYTHON_BUCK] + generator + nested + [p + "/BUCK" for p in cut_own] if cut_own else []
    # each build file that a person writes too, whose labels _lost_labels reads
    hand = ["BUCK"] + [p + "/BUCK" for p in (*STAGE1_EXPORTS, *own)]
    python_files = generator + [PYTHON_BUCK, WHEELS_PY] + sorted(texts) + nested + [f for f in (
        *hand, *wheels_code, DEFS, STAGE1_LIST, REGISTRY, CHECKER_TESTS + "/" + TIMES) if tree.exists(f)]
    # the check of this build file follows the imports of each script that a check of it runs, as this render does; the
    # cut removes each of these scripts but wheels.py, and with them what they alone bring, a shipped file too
    internal = {f for f in (*set_files, *commit_code, *outside_code, *container_code, *packer)
                if tree.exists(f)} - set(python_files)
    for files, held in ((generator, False), (wheels, False), (root_files, False), (python_files, False),
                        (commit_files, True), (outside_files, True), (cfiles, True), (own_files, True),
                        (packer, packer_held)):
        for label in {owner(tree, f) for f in files}:
            if label.startswith("//%s:paths-" % PY):
                name = label.split(":", 1)[1]
                paths[name] = paths.get(name, True) and held
    body = ["load(%s, %s)" % (_q("//" + PY + ":defs.bzl"), ", ".join(_q(n) for n in (
        CHECKS_RULE, "ossv_gen_check", "ossv_layout_check", "ossv_py_env", "ossv_py_facts", "ossv_py_files",
        "ossv_py_pack", "ossv_py_paths", "ossv_py_unpack"))), ""]
    body += _export(tree, PY, "py") + [""]
    body += _call("ossv_py_paths", [['    name = "py.paths",'], ['    exports = [":py"],'],
                                    ['    visibility = ["PUBLIC"],']]) + [""]
    for rel in FIXED_INPUTS:
        name = posixpath.relpath(rel, PY)
        body += _call("export_file", [['    name = %s,' % _q(name)], ['    src = %s,' % _q(name)],
                                      ['    mode = "reference",'], ['    visibility = ["PUBLIC"],']]) + [""]
    sources = {"paths-root": ROOT_EXPORT}
    sources.update({"paths-" + p.replace("/", "."): label for p, label in STAGE1_EXPORTS.items()})
    for name in sorted(paths):
        if name not in sources:
            raise GenError("%s: names //buck2/python:%s, which no export gives" % (PYTHON_BUCK, name))
        text = _call("ossv_py_paths", [['    name = %s,' % _q(name)], ['    exports = [%s],' % _q(sources[name])],
                                       ['    visibility = ["PUBLIC"],']])
        body += _section(text, paths[name])
    body += _call("ossv_py_files", [['    name = "generator",'], _files_attr(tree, generator),
                                    _exports_attr(tree, generator), ['    visibility = ["PUBLIC"],']]) + [""]
    body += ["PROJECTS = ["] + _entry_lines([(_q(p), PROJECT) for p in _projects(tree)], bool, True, "    ") + ["]", ""]
    body += _call("ossv_py_paths", [
        ['    name = "exports-projects",'],
        ['    exports = [%s] + ["//projects/{}:export".format(p) for p in PROJECTS],' % _q(ROOT_EXPORT)],
        ['    visibility = ["PUBLIC"],']]) + [""]
    body += _call("ossv_py_facts", [
        ['    name = "facts-projects",'],
        ['    facts = ["//projects/{}:facts".format(p) for p in PROJECTS] + ["//:facts_root"],'],
        ['    visibility = ["PUBLIC"],']]) + [""]
    members = [(_q(":exports-projects"), 0)] + [(_q(label), 0) for label in sorted(STAGE1_EXPORTS.values())]
    members += [(_q("//%s:py" % PY), 0)] + [(_q("//%s:py" % p), CUT if tree.cut_removes(p) else 0)
                                            for p in map(posixpath.dirname, texts) if p != PY]
    members += [(_q("//%s:py" % p), tree.flags(p)) for p in own]
    body += _call("ossv_py_paths", [['    name = "exports-all",'], _attr("exports", members, bool, True),
                                    _value("names", "[%s]" % _q(LOCAL_CONFIG), CUT, bool, True),
                                    ['    visibility = ["PUBLIC"],']]) + [""]
    for group, platform in sorted(g for g in groups if g[0]):
        on = [] if platform == "tests" else [['    platform = %s,' % _q(platform)]]
        text = _call("ossv_py_env", [['    name = %s,' % _q("-".join(["env", group] + [platform] * bool(on)))],
                                     ['    group = %s,' % _q(group)], *on, ['    visibility = ["PUBLIC"],']])
        body += _section(text, groups[group, platform])
    table = tree._value(OUTSIDE_BZL, "OUTSIDE", {}, fallback=False)
    for row in sorted(r for r in unpacks if isinstance(table, dict) and isinstance(table.get(r), (tuple, list))
                      and len(table[r]) > 4 and table[r][4] is True):
        text = _call("ossv_py_unpack", [['    name = %s,' % _q("unpack-" + row)], ['    row = %s,' % _q(row)],
                                        ['    visibility = ["PUBLIC"],']])
        body += _section(text, unpacks[row])
    if packed:
        inside = (lambda f: 0) if packer_held else (lambda f: f)
        text = _call("ossv_py_files", [['    name = "packer",'], _files_attr(tree, packer, inside),
                                       _exports_attr(tree, packer, inside), ['    visibility = ["PUBLIC"],']])
        body += _section(text, packer_held)
    for label, (kind, entry, source, held) in sorted(packed.items()):
        attrs = [['    name = %s,' % _q(label.split(":", 1)[1])], ['    archiver = %s,' % _q(RUN_INPUTS_PY)]]
        if kind == "facts":
            attrs.append(['    facts = %s,' % _q(source)])
        else:
            attrs += [['    exports = [%s],' % _q(source)], ['    %s = %s,' % (kind, _q(entry))]]
        body += _section(_call("ossv_py_pack", attrs + [['    visibility = ["PUBLIC"],']]), held)
    body += _gen_check("wheels", ["buck2/python/wheels.py", "--check"], _files_attr(tree, wheels),
                       _exports_attr(tree, wheels), whole_tree=True) + [""]
    body += _section(_gen_check("commit_inputs", [COMMIT_INPUTS_PY, "render", "--check"] + [
        x for f in sorted(declares) for x in ("--declares", f)], _files_attr(tree, commit_files, lambda f: 0),
        _exports_attr(tree, commit_files, lambda f: 0)), True)
    checks = sorted("//%s:check" % p for p in packages)
    body += _section(_gen_check("outside_pins", [OUTSIDE_PY, "check-pins"],
                                _files_attr(tree, outside_files, lambda f: 0),
                                _exports_attr(tree, outside_files, lambda f: 0),
                                [_attr("reads_of", [(_q(c), 0) for c in checks], bool, False)]), True)
    if has_container:
        body += _section(_gen_check("container_cases", [CONTAINER_CASES, "--check"] + sorted(container),
                                    _files_attr(tree, cfiles, lambda f: 0),
                                    _exports_attr(tree, cfiles, lambda f: 0)), True)
    check_items = [(_q("//%s:check" % p), CUT if held else 0) for p, held in sorted(packages.items())]
    body += _call("ossv_layout_check", [['    name = "layout",'], ['    exports = ":exports-all",'],
                                        _attr("checks", check_items, bool, True)]) + [""]
    body += _gen_check("root_build", ["buck2/python/gen.py", "--check", "--package", "."] + kept_own,
                       _files_attr(tree, root_files), _exports_attr(tree, root_files), whole_tree=True) + [""]
    if cut_own:
        body += _section(_gen_check("own_build", ["buck2/python/gen.py", "--check", "--package"] + cut_own,
                                    _files_attr(tree, own_files, lambda f: 0),
                                    _exports_attr(tree, own_files, lambda f: 0), whole_tree=True), True)
    checked = python_files + sorted(internal)
    body += _gen_check("python_build", ["buck2/python/gen.py", "--check", "--packages", "--package", PY],
                       _files_attr(tree, checked, internal=internal), _exports_attr(tree, checked, internal=internal),
                       whole_tree=True) + [""]
    items = check_items + [(_q(":" + n), 0) for n in ("layout", "root_build", "wheels", "python_build")]
    items += [(_q(":" + n), CUT) for n in ("commit_inputs", "outside_pins", *(["own_build"] if cut_own else []))]
    items += [(_q(":container_cases"), CUT)] if has_container else []
    body += _call(CHECKS_RULE, [['    name = "checks",'], _attr("srcs", items, bool, True),
                                ['    visibility = ["PUBLIC"],']])
    return _capped(PYTHON_BUCK, "%s\n\n%s\n" % (HEADER, "\n".join(body)))


# The check mode.

def _compare_attrs(rel, name, want, have):
    lines = []
    for attr in sorted(set(want) | set(have)):
        w, h = want.get(attr), have.get(attr)
        if w == h:
            continue
        if isinstance(w, (list, tuple)) and isinstance(h, (list, tuple)) and attr != "part" and attr != "cases":
            for x in w:
                if x not in h:
                    lines.append("%s: %s: %s lacks %s" % (rel, name, attr, x))
            for x in h:
                if x not in w:
                    lines.append("%s: %s: %s holds %s, which the render does not" % (rel, name, attr, x))
        elif isinstance(w, dict) and isinstance(h, dict):
            for k in sorted(set(w) | set(h)):
                if k not in h:
                    lines.append("%s: %s: %s lacks %s: %s" % (rel, name, attr, k, w[k]))
                elif k not in w:
                    lines.append("%s: %s: %s holds %s: %s, which the render does not" % (rel, name, attr, k, h[k]))
                elif w[k] != h[k]:
                    lines.append("%s: %s: %s gives %s %s, not %s" % (rel, name, attr, k, h[k], w[k]))
        else:
            lines.append("%s: %s: %s is %s, not %s" % (rel, name, attr, h, w))
    return lines


def differences(rel, want, have):
    """The lines that name what have, the file rel, lacks or holds beyond want, its render: each target, each entry
    of a list and each value."""
    try:
        w, h = build_targets(want, rel), build_targets(have, rel)
    except GenError:
        return []
    lines = []
    for name in sorted(set(w) | set(h)):
        if name not in h:
            lines.append("%s: lacks the target %s" % (rel, name))
        elif name not in w:
            lines.append("%s: holds the target %s, which the render does not" % (rel, name))
        else:
            lines += _compare_attrs(rel, name, w[name][1], h[name][1])
    return lines


def _header_files(tree):
    out = []
    for rel in tree.files():
        if rel.rsplit("/", 1)[-1] == "BUCK":
            text = tree.text(rel)
            if text is not None and (text.startswith(HEADER + "\n") or text == HEADER):
                out.append(rel)
    return out


def _skip_calls(module):
    """Each literal reason of a skip call of module, or of a SkipTest that it raises."""
    for node in _nodes(module):
        if not isinstance(node, ast.Call):
            continue
        func = node.func
        name = func.attr if isinstance(func, ast.Attribute) else func.id if isinstance(func, ast.Name) else None
        reason = None
        kw = {k.arg: k.value for k in node.keywords if k.arg}
        if name in ("skipTest", "skip", "SkipTest"):
            reason = node.args[0] if node.args else kw.get("reason") or kw.get("msg")
        elif name in ("skipIf", "skipUnless"):
            reason = node.args[1] if len(node.args) > 1 else kw.get("reason")
        elif name in ("importorskip", "skipif"):
            reason = kw.get("reason")
        if isinstance(reason, ast.Constant) and isinstance(reason.value, str):
            yield reason.value


def skip_problems(tree, test):
    """Each literal skip reason of test that no list of SKIP_LISTS nor its row declares, and each reason that a list and
    NO_ACTION_SKIP_REASONS both hold: the plugin fails a skip for it in every action, so the other list says nothing."""
    module = _parsed(tree, test)
    if module is None:
        return []
    d, row = declared(tree, test)
    in_actions = set(d.skip_reasons) | set(d.cut_skip_reasons) | set((row or {}).get("skip_reasons", ()))
    no_action = set(d.no_action_skip_reasons)
    return ["%s: the skip reason %r, which none of %s declares" % (test, r, ", ".join(SKIP_LISTS))
            for r in sorted(set(_skip_calls(module))) if r not in in_actions | no_action] + [
        "%s: the skip reason %r, which NO_ACTION_SKIP_REASONS and another list declare" % (test, r)
        for r in sorted(in_actions & no_action)]


def uncollected(tree, test):
    """Each function test* at the top of test, and each class Test* of no base with a method test*, where test's row
    collects unittest's classes alone: pytest would run none of them, and say nothing."""
    module = _parsed(tree, test)
    if module is None or "python_functions=ossv_never_a_name" not in runner(tree, test).options:
        return []

    def tests(body):
        return [n for n in body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test")]
    names = [n.name for n in tests(module.body)]
    names += [n.name for n in module.body if isinstance(n, ast.ClassDef) and n.name.startswith("Test") and not n.bases
              and tests(n.body)]
    return ["%s: %s is named as a pytest test, and the options of the file's row collect unittest's classes alone, so "
            "it runs nowhere: make it a method of a unittest.TestCase, or give it another name" % (test, name)
            for name in names]


def _declaration_strings(module):
    """The ids of the nodes that a declaration literal holds, and each docstring."""
    held = set()
    for node in module.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id in LITERALS for t in node.targets):
            held.update(id(n) for n in ast.walk(node.value))
    for node in ast.walk(module):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            body = getattr(node, "body", [])
            if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
                held.add(id(body[0].value))
        if isinstance(node, ast.JoinedStr):
            held.update(id(n) for n in ast.walk(node))
    return held


def literal_paths(tree, path):
    """Each string constant of the test file path (not a docstring, a piece of an f-string or a value of its
    declarations) that names, without a leading ./ or /, a file or a folder of the tree's files, read from the root or
    from the test's folder, and that no entry of its declarations, its own literals or its row's, covers: a file under a
    declared folder that the action does not lay (laid_by_entry) is covered by an entry of its own alone."""
    module = _parse(tree.read(path), path)
    held = _declaration_strings(module)
    d = declared(tree, path)[0]
    for entry in d.image_cases.values():
        d = _with_part_inputs(d, entry)
    base = posixpath.dirname(path)

    def norm(e):
        return _norm(base, e)

    covered = {norm(e) for e in tuple(d.data) + tuple(d.exists) + tuple(d.named)} - {None}
    folders = {norm(e) for e in tuple(d.folders) + tuple(d.paths)} - {None}
    patterns = [(p, _pattern_regex(p)) for p in (norm(e) for e in d.patterns) if p is not None]

    def lays(entry, r):
        return not tree.is_file(r) or laid_by_entry(r, entry)
    scans = [(norm(root), spec.get("kinds", ()), [e if _is_kind(e) else norm(e) for e in spec.get("except", ())])
             for root, spec in d.scans.items()]
    takes = [_scan_takes(*s) for s in scans]
    # a scan covers a folder by its path alone, whatever kinds of files it takes there
    takes_folder = [_scan_takes(root, (), [e for e in left if not _is_kind(e)]) for root, _, left in scans]
    found = set()
    for node in ast.walk(module):
        if not (isinstance(node, ast.Constant) and isinstance(node.value, str)) or id(node) in held:
            continue
        s = node.value
        if not s or "\n" in s or len(s) > 1024:
            continue
        bare = s[2:] if s.startswith("./") else s[1:] if s.startswith("/") else s
        readings = {r for r in (_norm("", bare), _norm(base, bare)) if r}
        named = [r for r in readings if tree.is_file(r) or tree.isdir(r)]
        if named and not any(r in covered or any(_under(r, f) and lays(f, r) for f in folders)
                             or any(regex.fullmatch(r) and lays(p, r) for p, regex in patterns)
                             or any(t(r) for t in (takes if tree.is_file(r) else takes_folder)) for r in named):
            found.add(s)
    return sorted(found)


REWRITE = "To write each of them again, run: python3 -I buck2/python/gen.py"


def check(tree, packages, literals, out):
    """--check: 0 where each build file is its render, else 1, naming each difference, and last the command that writes
    each build file that is not its render."""
    bad, stale, unrendered = [], [], []
    try:
        if packages is None:
            texts = render_all(tree)
            tests = discover(tree)
        else:
            check_rows(tree)
            texts = {("BUCK" if p in ("", ".") else p + "/BUCK"): render(tree, p) for p in packages}
            tests = [t for t in discover(tree) for p in packages if row_of(tree, t).package == p]
    except GenError as e:
        for line in str(e).splitlines():
            print(line, file=out)
        return 1
    for rel, want in sorted(texts.items()):
        have = tree.text(rel)
        if have is None:
            bad.append("%s: missing" % rel)
            stale.append(posixpath.dirname(rel) or ".")
            continue
        w, h = (strip_blocks(want), strip_blocks(have)) if tree.cut else (want, have)
        if w != h:
            bad.append("%s: differs" % rel)
            bad += differences(rel, w, h)
            stale.append(posixpath.dirname(rel) or ".")
    if packages is None:
        unrendered = [rel for rel in _header_files(tree) if rel not in texts]
        bad += ["%s: not rendered" % rel for rel in unrendered]
        bad += _project_problems(tree) + _registry_problems(tree) + _unread_rows(tree) + _lost_labels(tree)
    for test in tests:
        try:
            bad += skip_problems(tree, test) + uncollected(tree, test)
            # a cut tree holds paths that this one lacks, such as the release's README.md
            if literals and not tree.cut:
                bad += ["%s: the string %r names a path of the tree that its declarations do not cover" % (test, s)
                        for s in literal_paths(tree, test)]
                bad += ["%s, line %d: asks whether %s is there, which its action lacks: declare it in TEST_EXISTS, or "
                        "in TEST_DATA if the test reads it" % (test, line, path)
                        for line, path in unlaid_questions(tree, test)]
        except GenError as e:
            bad.append(str(e))
    if (stale or unrendered) and not tree.cut:   # a released tree lacks what the marked blocks are written from
        bad.append(REWRITE + ("" if unrendered else " --package " + " ".join(stale)))
    for line in bad:
        print(line, file=out)
    return 1 if bad else 0


def check_rest(tree, out):
    """--check --rest: 0 where the tree holds each build file that this renders, each file with HEADER is one that it
    renders, each build file that it writes a part of holds the one pair of lines around it, the aggregates of
    buck2/python/BUCK and stage 1's list hold the tree's projects, a target names each row of OUTSIDE_BZL, no .bzl file
    outside projects/ holds a carriage return and no shipped build file names a target that the cut removes
    (_lost_labels); else 1, naming each. It renders no package, so that the check of each package, --check --package,
    and this make the whole check."""
    try:
        check_rows(tree)
        rendered = {p + "/BUCK" for p in rendered_packages(tree)} | {PYTHON_BUCK}
    except GenError as e:
        for line in str(e).splitlines():
            print(line, file=out)
        return 1
    bad = ["%s: missing" % rel for rel in sorted(rendered) if tree.text(rel) is None]
    bad += ["%s/BUCK: missing, the build file of a package of gen.py's OWN_EXPORTS" % p for p in tree.own_exports()
            if tree.text(p + "/BUCK") is None]
    for rel in ["BUCK"] + [p + "/BUCK" for p in tree.own_exports()]:
        text = tree.text(rel)
        if text is not None and _own_part(text) is None:
            bad.append(NO_PAIR % rel)
    for rel in tree.files():
        if rel.endswith(".bzl") and not _under(rel, "projects"):
            try:
                tree.text(rel)
            except GenError as e:
                bad.append(str(e))
    bad += ["%s: not rendered" % rel for rel in _header_files(tree) if rel not in rendered]
    bad += _project_problems(tree) + _registry_problems(tree) + _unread_rows(tree) + _lost_labels(tree)
    for line in bad:
        print(line, file=out)
    return 1 if bad else 0


# A label in a string of a build file, by its cell, its package and its name, with a sub-target's name in brackets after
# it or none; and the name of a target there.
_LABEL = re.compile(r'"@?(?:(toolchains|root)?//([^":]*))?:([^"/\s\[]+)(?:\[[^"]*\])?"')
_NAME = re.compile(r'\bname ?= ?"([^"]+)"')


def _lost_labels(tree):
    """Each label that a shipped build file holds outside its marked blocks and whose target the cut removes: a block of
    the target's own file holds it, or the cut takes that file. Buck2 refuses each target of a release that names one.
    No check over a cut tree sees it, since each file there is its render. What the cut takes is read from the file's
    path, since python_build's action lacks the projects' files; a path with `{` or `%` is a template that format() or
    `%` fills."""
    if tree.cut:
        return []
    files = {posixpath.dirname(f): f for f in tree.files() if posixpath.basename(f) == "BUCK"}
    texts = {package: tree.text(f) or "" for package, f in files.items() if not tree.cut_removes(f)}
    kept = {package: strip_blocks(text) for package, text in texts.items()}
    held = {package: set(_NAME.findall(text)) - set(_NAME.findall(kept[package])) for package, text in texts.items()}
    out = set()
    for package, text in kept.items():
        for m in _LABEL.finditer(text):
            cell, at, name = m.groups()
            at = package if at is None else "buck2/toolchains/" + at if cell == "toolchains" else at
            taken = not re.search("[{%]", at) and tree.cut_removes(posixpath.join(at, "BUCK"))
            if taken or name.removesuffix(LISTS) in held.get(at, ()):
                out.add("%s: names %s outside a marked block, and the cut removes that target" % (
                    files[package], m.group()[1:-1]))
    return sorted(out)


def _project_problems(tree):
    """Each project folder with a build file that the aggregates of buck2/python/BUCK or stage 1's list leave out, and
    each name of those lists with no such folder. A release writes its projects' build files and stage 1's list again
    after the cut, but not the aggregates, so a cut tree is held to that list as it stands and to no aggregate."""
    if not tree.isdir("projects"):
        return []
    on_disk = {f.split("/")[1] for f in tree.files_under("projects") if f.count("/") == 2 and f.endswith("/BUCK")}
    out = []
    for rel, what in ((PYTHON_BUCK, "%s and %s" % (EXPORTS_PROJECTS, FACTS_PROJECTS)),
                      (STAGE1_LIST, "%s's PROJECTS" % STAGE1_LIST)):
        text = tree.text(rel)
        if text is None or (tree.cut and rel == PYTHON_BUCK):
            continue
        node = _assignments(_parse(text, rel)).get("PROJECTS")
        listed = set(_literal(node, rel, "PROJECTS")) if node is not None else set()
        out += ["projects/%s: a project folder with a build file that %s leave out" % (p, what)
                for p in sorted(on_disk - listed)]
        out += ["projects/%s: named by %s, and the tree holds no projects/%s/BUCK" % (p, what, p)
                for p in sorted(listed - on_disk)]
    return out


def _registered(tree):
    """The writes of gen.py's row in REGISTRY; None where the tree lacks the file or the file has no such row."""
    text = tree.text(REGISTRY)
    if text is None:
        return None
    node = _assignments(_parse(strip_blocks(text) if tree.cut else text, REGISTRY)).get("REGISTERED")
    rows = _literal(node, REGISTRY, "REGISTERED") if node is not None else []
    return next((set(r["writes"]) for r in rows if r["generator"] == posixpath.join(PY, "gen.py")), None)


def _registry_problems(tree):
    """Each build file with HEADER that the writes of gen.py's row in REGISTRY leave out, which CI would then take for a
    checker file, and each of those writes that is no such file; none where REGISTRY has no row of gen.py. The files
    tell it, not the rows of gen.py: python_build's action holds each of the files and not every folder of tests."""
    writes = _registered(tree)
    if writes is None:
        return []
    whole = set(_header_files(tree))
    where = "the writes of gen.py's row in %s" % REGISTRY
    return (["%s: gen.py writes it whole, and %s leave it out" % (rel, where) for rel in sorted(whole - writes)]
            + ["%s: among %s, and no file that gen.py writes whole" % (rel, where) for rel in sorted(writes - whole)])


def _lost_python_build(tree):
    """python_build, the one action that holds buck2/python/BUCK to its render, where that file lacks it or its checks
    leave it out: the check of the root's build file says it, since python_build itself then runs nowhere."""
    found = build_targets(tree.text(PYTHON_BUCK) or "", PYTHON_BUCK)
    if "python_build" in found and ":python_build" in found.get("checks", ("", {}, False))[1].get("srcs", ()):
        return []
    return ["%s: its target checks runs no python_build, the check of that build file" % PYTHON_BUCK]


def _unread_rows(tree):
    """Each row of OUTSIDE_BZL that no target of the tree's build files names, which the store step would fetch and put
    for no reader; none in a cut tree, which keeps the rows of the tests that the cut removes."""
    rows = set() if tree.cut else set(tree._value(OUTSIDE_BZL, "OUTSIDE", {}, fallback=False))
    for rel in _build_files(tree) if rows else ():
        text = tree.text(rel) or ""
        if "\n    outside = " in text:
            rows.difference_update(*(attrs.get("outside") or () for _, attrs, _ in build_targets(text, rel).values()))
    return ["%s: no target names the row %s" % (OUTSIDE_BZL, row) for row in sorted(rows)]


# The check of the layout.

def _build_files(tree):
    return sorted(f for f in tree.files() if f.rsplit("/", 1)[-1] == "BUCK")


def _has_export(text, rel):
    try:
        module = _parse(text, rel)
    except GenError:
        return True
    return any(isinstance(n, ast.Call) and not (isinstance(n.func, ast.Name) and n.func.id == "load")
               for n in ast.walk(module))


def _disk_owner(builds, rel):
    if rel == "projects" or rel.startswith("projects/"):
        return EXPORTS_PROJECTS
    parts = rel.split("/")
    for i in range(len(parts), -1, -1):
        p = "/".join(parts[:i])
        if p in builds:
            return p
    return ""


def check_layout(tree, layout, out):
    """--check-layout: 0 where each test file has a target, each file of EXTRA_TESTS and each test file of a row of the
    run inputs' table is there but where the cut removes it, each declared path is in the export that its list names,
    and, over the tree, each package that holds a test file has an export, each build file with targets outside
    projects/ is of a package that gen.py knows an export of and gen.py takes the declarations of each test file; else 1,
    naming each."""
    bad = []
    if layout is not None:
        with open(layout, encoding="utf-8") as f:
            data = json.load(f)
        exports = data.get("exports", {})
        probe = Tree(tree.root, rows=tree.rows, cut=tree.cut)
        probe._cache["listing"] = (sorted(exports), set(exports), {d for p in exports for d in _prefixes(p)}, {})
        try:
            run_input_actions(probe)
            found = discover(probe)
        except GenError as e:
            bad.append(str(e))
            found = [p for p in exports if TEST_NAME.fullmatch(p.rsplit("/", 1)[-1])
                     and row_of(probe, p) is not None and kept_record(p, tree.kept()) is None
                     and not _under(p, PLANTED_TESTS)]
        named = {t.get("test") for t in data.get("tests", [])}
        for t in data.get("tests", []):
            for d in t.get("declared", []):
                if d.get("kind") in ("file", "folder") and set(d.get("now", [])) != {d.get("package")}:
                    bad.append("%s: %s declares %s, which the export of %s no longer holds alone (now %s)" % (
                        t.get("target"), t.get("test"), d.get("path"), _shown(d.get("package", "")),
                        ", ".join(_shown(p) for p in d.get("now", []))))
    else:
        try:
            found = discover(tree)
        except GenError as e:
            bad.append(str(e))
            found = []
        builds = {posixpath.dirname(f): f for f in _build_files(tree)}
        known = _known_packages(tree)
        named = set()
        for package, rel in sorted(builds.items()):
            text = tree.text(rel)
            if text is None:
                continue
            if package not in known and not _under(package, "projects") and _has_export(text, rel):
                bad.append("%s: a build file with targets whose package's files no export gives, so that no aggregate "
                           "holds them: a row of gen.py's FOLDERS or an entry of its OWN_EXPORTS gives it one" % rel)
            try:
                targets = build_targets(text, rel)
            except GenError as e:
                bad.append(str(e))
                continue
            if not _has_export(text, rel):
                held = [t for t in found if _disk_owner(builds, t) == package]
                if held:
                    bad.append("%s: a build file with no export above the test file %s" % (rel, held[0]))
            for name, (rule, attrs, _) in targets.items():
                if rule != "ossv_py_test":
                    continue
                named.add(attrs.get("test"))
                declared_files = set(attrs.get("files", [])) - set(attrs.get("modules", []))
                for f in sorted(declared_files):
                    want = owner(tree, f)
                    now = _disk_owner(builds, f)
                    if _owner_package(want) != now:
                        bad.append("%s: %s declares %s, which the export of %s no longer holds" % (
                            rel, name, f, _shown(_owner_package(want))))
                for folder in attrs.get("folders", []):
                    claimed = _owner_package(owner(tree, folder))
                    now = {_disk_owner(builds, folder)} | {p for p in builds if p and _under(p, folder)}
                    if now != {claimed}:
                        bad.append("%s: %s declares the folder %s, which the export of %s no longer holds alone "
                                   "(now %s)" % (rel, name, folder, _shown(claimed),
                                                 ", ".join(_shown(p) for p in sorted(now))))
        for test in found:
            try:
                declared(tree, test)
            except GenError as e:
                bad.append(str(e))
    bad += ["%s: a test file that no target names" % test for test in found if test not in named]
    for line in bad:
        print(line, file=out)
    return 1 if bad else 0


def _prefixes(path):
    parts = path.split("/")
    return ["/".join(parts[:i]) for i in range(1, len(parts))]


def _owner_package(label):
    if label == EXPORTS_PROJECTS:
        return EXPORTS_PROJECTS
    if label == "//buck2/python:paths-root":
        return ""
    if label.startswith("//buck2/python:paths-"):
        return label[len("//buck2/python:paths-"):].replace(".", "/")
    return label.split("//", 1)[1].split(":", 1)[0]


# The kept records.

def _sha256(tree, rel):
    with open(tree._file(rel), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _place_a(tree):
    out = set()
    for rel in tree.files_under(FLEET.rstrip("/")):
        if not TEST_NAME.fullmatch(rel.rsplit("/", 1)[-1]):
            continue
        d = posixpath.dirname(rel)
        while d.startswith(FLEET) and d != FLEET.rstrip("/"):
            sums = d + "/SHA256SUMS"
            if tree.is_file(sums):
                name = posixpath.relpath(rel, d)
                digest = _sha256(tree, rel) if tree.has_content(rel) else None
                for line in (tree.text(sums) or "").splitlines():
                    fields = line.split()
                    if len(fields) == 2:
                        listed = fields[1].lstrip("*")
                        listed = listed[2:] if listed.startswith("./") else listed
                        if listed == name and fields[0] == digest:
                            out.add(rel)
                break
            d = posixpath.dirname(d)
    return out


def _place_b(tree):
    scripts, folders = set(), set()
    for rel in tree.files_under(STREAM_TESTS.rstrip("/")):
        if not TEST_NAME.fullmatch(rel.rsplit("/", 1)[-1]) or "fixtures" in rel.split("/"):
            continue
        d = declared(tree, rel)[0]
        base = posixpath.dirname(rel)
        scripts |= {p for p in (_norm(base, e) for e in d.data) if p and p.startswith(PROOFGEN)}
        folders |= {p for p in (_norm(base, e) for e in d.folders) if p and _under(p, PROOFGEN.rstrip("/"))}
    return {s for s in scripts if TEST_NAME.fullmatch(s.rsplit("/", 1)[-1])
            and not any(_under(s, f) for f in folders)}


def check_kept(tree, out):
    """--check-kept: 0 where KEPT_RECORDS names exactly the files that places (a) and (b) take over the tree and each of
    its (d) files is there, else 1, naming each."""
    if not tree.isdir(PROOFGEN.rstrip("/")):
        print("not run: the tree has no %s, which the release cut removes" % PROOFGEN, file=out)
        return 0
    kept = tree.kept()
    taken = _place_a(tree) | _place_b(tree)
    listed = {p for p, place in kept.items() if place != "(d)"}
    bad = ["%s: a kept record by its place that KEPT_RECORDS lacks" % p for p in sorted(taken - listed)]
    bad += ["%s: named by KEPT_RECORDS, and no place takes it" % p for p in sorted(listed - taken)]
    bad += ["%s: a (d) file of KEPT_RECORDS that the tree lacks" % p for p, place in sorted(kept.items())
            if place == "(d)" and not tree.is_file(p)]
    for line in bad:
        print(line, file=out)
    return 1 if bad else 0


# --list and --scan.

def _list_object(tree, package, t):
    """What --list prints of the target t of package: the attributes that its build file gives it, with each folder,
    pattern, set and pack as its files. defs.bzl's rule alone makes a command line of them."""
    a = t.analysis
    files = _laid_files(tree, a)
    archives = {}
    sets = tree.archive_sets()
    for name, (path, _) in a.outside.items():
        if name.startswith("set:"):
            archives[path] = sorted(set(archives.get(path, ())) | set(sets.get(name[len("set:"):], ())))
    path_lists = {}
    for path, (labels, _, top) in a.path_lists.items():
        path_lists[path] = tree.files_under(top)
    facts = None
    if a.facts is not None:
        facts = _facts_inputs(tree)
    laid = {"facts": lambda entry: facts["files"], "folder": lambda entry: laid_under(tree, entry),
            "pattern": lambda entry: a.matches.get(entry) or _pack_files(tree, "pattern", entry)}
    packed = {label: {"files": sorted(laid[kind](entry)),
                      "stand_ins": sorted(set(facts["stand_ins"]) - set(facts["files"])) if kind == "facts" else []}
              for label, (kind, entry, _) in sorted(packs(tree, a).items())}
    row = a.row
    cases = ("without", sorted(list(t.cases[1] if t.cases else []) + list(t.left_out))) if t.left_out else t.cases
    script = list(a.drow["script"]) if a.drow and "script" in a.drow else None
    script_case = a.script_case[0] if a.script_case and not (t.cases and t.cases[0] == "only") else None
    if script is not None or script_case is not None:
        files.add("buck2/python/script_case.py")
    return {"target": "//%s:%s" % (package, t.name), "files": sorted(files),
            "exists": {k: kind for k, (kind, _) in sorted(a.exists.items())},
            "outside": {k: p for k, (p, _) in sorted(a.outside.items())}, "archives": archives, "facts": facts,
            "group": row.group, "platform": t.platform, "path_lists": path_lists, "test": t.test, "cwd": row.cwd,
            "pythonpath": list(row.pythonpath), "options": list(row.options), "part": t.part, "cases": cases,
            "script": script, "script_case": script_case,
            "skip_reasons": list((a.drow or {}).get("skip_reasons", ())),
            "run_inputs": {r.name: [r.kind, RUN_INPUTS_DIR + "/" + r.name] for r in t.inputs},
            "run_input_anchor": _anchor(t.inputs), "packs": packed, "order": list(t.order)}


def pin_reads(reads, files):
    """The paths of reads, files that a test target lays, that can hold a pin of a download, as defs.bzl's pin_reads
    names them for the action of outside_pins: each .lock and .txt file, and each of files."""
    return [p for p in sorted(reads) if p.endswith((".lock", ".txt")) or p in files]


def pins_read(tree):
    """{path: the first target that lays it} of pin_reads over each file that a test target of the tree's build files
    lays, by its files, a folder, a pattern or a scan: the files that the check outside_pins of PYTHON_BUCK takes from
    the packages' checks, beside its own."""
    check = build_targets(tree.read(PYTHON_BUCK), PYTHON_BUCK).get("outside_pins")
    if check is None:
        raise GenError("%s: holds no target outside_pins" % PYTHON_BUCK)
    files, held, out = set(check[1]["files"]), {}, {}

    def pins(entry, lay):
        if entry not in held:
            held[entry] = pin_reads(lay(*entry[1:]), files)
        return held[entry]
    lays = {"folder": lambda folder: laid_under(tree, folder),
            "pattern": lambda pattern: _pattern_files(tree, pattern)[1],
            "scan": lambda root, kinds, excluded: scan_files(tree, root, kinds, excluded)}
    for rel in _header_files(tree):
        for name, (rule, attrs, _) in sorted(build_targets(tree.text(rel), rel).items()):
            if rule != "ossv_py_test":
                continue
            entries = [("folder", f) for f in attrs.get("folders") or ()] + [
                ("pattern", p) for p in attrs.get("patterns") or ()] + [
                ("scan", root, tuple(kinds), tuple(excluded))
                for root, (_, kinds, excluded) in (attrs.get("scans") or {}).items()]
            for p in pin_reads(attrs["files"], files) + [p for e in entries for p in pins(e, lays[e[0]])]:
                out.setdefault(p, "//%s:%s" % (posixpath.dirname(rel), name))
    return out


def _facts_inputs(tree):
    """The facts files and stand-ins of the tree, as stage 1's buck2/gen/facts_inputs.py reads them."""
    sys.path[:0] = [os.path.join(REPO, "tools"), os.path.join(REPO, "buck2", "gen")]
    try:
        import facts_inputs
    except ImportError as e:
        raise GenError("--list of TEST_FACTS needs buck2/gen/facts_inputs.py and tools/oft's packages (%s)" % e)
    return {"files": facts_inputs.tree_inputs(tree.root), "stand_ins": facts_inputs.stand_ins(tree.root)}


def scan(tree, files, out):
    for rel in files:
        for s in literal_paths(tree, rel):
            bare = s[2:] if s.startswith("./") else s[1:] if s.startswith("/") else s
            readings = [r for r in (_norm("", bare), _norm(posixpath.dirname(rel), bare)) if r]
            folder = any(tree.isdir(r) and not tree.is_file(r) for r in readings)
            print("%s: %r: TEST_%s, or TEST_EXISTS where it only checks that it exists, or TEST_NAMED" % (
                rel, s, "FOLDERS (TEST_PATTERNS under a folder that spans packages)" if folder else "DATA"), file=out)
    return 0


# The audit of a check (--check, --packages), which a step runs over a change's tree: gen.py runs no code but its own
# and the interpreter's library, and starts no process.

_PROCESS = ("subprocess.Popen", "os.system", "os.exec", "os.posix_spawn", "os.spawn", "os.fork", "os.forkpty")
# The callers whose compile or exec a check lets through: ast's parse and literal_eval, whose syntax trees run nothing,
# and collections and dataclasses, which exec code that they build from their own text.
_PARSER = ast.parse.__code__.co_filename
_BUILDERS = (collections.namedtuple.__code__.co_filename, dataclasses.dataclass.__code__.co_filename)
_LIBRARY = tuple(sorted({os.path.realpath(sysconfig.get_paths()[k]) for k in ("stdlib", "platstdlib")}))
# The folders of installed packages, which are no part of the library though they lie inside its folder.
_INSTALLED = frozenset({"site-packages", "dist-packages"})
# The checks in hand, the innermost last: (the tree, the events that its audit refuses, the files of gen.py's code);
# and the one hook of the process, since sys.addaudithook takes none away, which audits nothing while no check runs.
_AUDITS = []
_HOOKED = []


class Refused(Exception):
    """An event that the audit of a check refuses."""


def _known(filename, own):
    """Whether the file filename holds code that a check may run: gen.py's own, one of the files own, or the
    interpreter's library, frozen in it or in its folders, but no installed package."""
    if isinstance(filename, (bytes, os.PathLike)):
        filename = os.fsdecode(filename)
    if not isinstance(filename, str):
        return False
    if filename.startswith("<frozen "):
        return True
    if not os.path.isabs(filename):
        return False
    real = os.path.realpath(filename)
    return real in own or (_INSTALLED.isdisjoint(real.split(os.sep))
                           and any(real.startswith(top + os.sep) for top in _LIBRARY))


def _inside(tree, path):
    """path, a path of the process, from the root of tree where it lies there; None elsewhere."""
    if isinstance(path, (bytes, os.PathLike)):
        path = os.fsdecode(path)
    if not isinstance(path, str):
        return None
    path = os.path.abspath(path)
    if path == tree.root:
        return ""
    return path[len(tree.root) + 1:].replace(os.sep, "/") if path.startswith(tree.root + os.sep) else None


def _audit(event, args):
    """The audit hook: in a check, refuse code that is neither gen.py's nor the interpreter's library (an import, exec
    or compile of a file of the tree among it), an import with a folder of the tree on the path, a read of the tree
    through a symbolic link, unpickling and a process start."""
    if not _AUDITS:
        return
    tree, refused, own = _AUDITS[-1]
    what = None
    if event in ("compile", "exec"):
        caller = sys._getframe(1).f_code.co_filename
        name = args[1] if event == "compile" else getattr(args[0], "co_filename", None)
        if not (caller in _BUILDERS or (event == "compile" and caller == _PARSER) or _known(name, own)):
            what = "%s of %s" % ("a compile" if event == "compile" else "an exec",
                                 name if isinstance(name, str) else "code that %s builds" % caller)
    elif event == "import":
        held = [p for p in args[2] or () if _inside(tree, p) is not None]
        if held:
            what = "an import of %s with %s on the path" % (args[0], held[0])
    elif event == "open":
        rel = _inside(tree, args[0])
        link = tree.linked(rel) if rel else None
        if link is not None:
            what = "a read of %s through the symbolic link %s" % (rel, link)
    elif event == "pickle.find_class":
        what = "unpickling %s.%s" % (args[0], args[1])
    elif event in _PROCESS:
        what = "a process start (%s)" % event
    if what is not None:
        refused.append(what)
        raise Refused(what)


@contextlib.contextmanager
def audited(tree):
    """The audit of a check of tree through the block: the events that it refuses, a list."""
    if not _HOOKED:
        sys.addaudithook(_audit)
        _HOOKED.append(_audit)
    refused = []
    own = frozenset(os.path.realpath(os.path.join(REPO, *rel.split("/")))
                    for rel in (posixpath.join(PY, "gen.py"),) + CODE + SHARED_CODE)
    _AUDITS.append((tree, refused, own))
    try:
        yield refused
    finally:
        _AUDITS.pop()


def _not_written(tree, packages):
    """The lines that refuse each of packages whose build file is none of gen.py's, naming the one that holds its tests
    where one does: a build file written there would take the folder's files from their package."""
    known = written_packages(tree) if packages else ()
    held = {row.path: row.package for row in tree.rows.folders}
    return ["gen.py: --package %s: no package whose build file gen.py writes%s" % (
        _shown(p), "; its tests are in that of " + held[p] if p in held else "") for p in packages if p not in known]


def _checked(tree, args, packages, out):
    """--packages, or --check, of tree under its audit, once the tree is listed: without --paths, git lists it, a
    process that the audit refuses. 1, naming each refused event on out, where the audit refuses one."""
    tree.files()
    with audited(tree) as refused:
        try:
            code = _check_command(tree, args, packages, out)
        except Refused:
            code = 1
        except GenError as e:
            for line in str(e).splitlines():
                print(line, file=out)
            code = 1
    for what in refused:
        print("gen.py: the audit of the check refuses %s" % what, file=out)
    return 1 if refused else code


def _check_command(tree, args, packages, out):
    if args.packages:
        if not args.check:
            tree.partial = False
            discover(tree)
            run_input_actions(tree)
        for package in sorted(_shown(p) for p in written_packages(tree)):
            print(package, file=out)
        if not args.check:
            return 0
    if args.rest:
        return check_rest(tree, out)
    unknown = _not_written(tree, packages or ())
    if unknown:
        print("\n".join(unknown), file=sys.stderr)
        return 2
    listed = _registry_problems(tree) + _unread_rows(tree) + _lost_labels(tree) if args.packages else []
    if args.packages and not tree.cut and tree.text(REGISTRY) is None:
        # the action of python_build holds its listed files alone: without this one it would compare nothing, and pass
        listed.append("%s: missing, stage 1's registry, which names what gen.py writes whole" % REGISTRY)
    elif args.packages and not tree.cut and _registered(tree) is None:
        listed.append("%s: no row of gen.py, so CI renders none of its files a second time" % REGISTRY)
    listed += _lost_python_build(tree) if "" in (packages or ()) else []
    for line in listed:
        print(line, file=out)
    tree.partial = tree.partial or packages is not None
    return check(tree, packages, args.literals, out) or bool(listed)


# The command.

def _tables_of_cases(tree, packages):
    """{the table of times of each of packages that holds a row of no case: its text without it}. A row goes whose test
    file the tree has no more, or whose class or case that file no longer defines (_defines)."""
    cwds = {}
    for test in discover(tree):
        row = runner(tree, test)
        cwds.setdefault(row.package, set()).add(_root_path(row.cwd))

    def held(package, i):
        rel, _, case = i.partition("::")
        # the case of a script (script_case.py) is named from the root, whatever folder its table is in
        tests = [t for t in (posixpath.join(c, rel) for c in {"", *cwds.get(package, ())}) if tree.is_file(t)]
        case = case.removesuffix("::setup")
        return i.startswith("//") or any(case == "overhead" or _defines(tree, t)(case) for t in tests)
    out = {}
    for package in packages:
        path = posixpath.join(package, TIMES)
        lines = (tree.text(path) or "").splitlines(True)
        kept = [x for x in lines if not x.strip() or x.startswith("#") or held(package, x.split("\t")[0])]
        if kept != lines:
            out[path] = "".join(kept)
    return out


def _write(root, texts):
    """Writes each {path: text} of texts under root, none of them where a symbolic link stands at one or above it."""
    target = Tree(root)
    for rel in sorted(texts):
        if target.linked(rel) is not None:
            raise GenError("%s: %s is a symbolic link, which gen.py writes no file through" % (rel, target.linked(rel)))
    for rel, text in sorted(texts.items()):
        path = target.path(rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)


def main(argv=None, out=None, rows=None):
    out = out or sys.stdout
    a = argparse.ArgumentParser(prog="buck2/python/gen.py", description=__doc__.split("\n\n")[0])
    a.add_argument("--root", default=REPO)
    a.add_argument("--out", help="write into this folder in place of the tree")
    a.add_argument("--check", action="store_true")
    a.add_argument("--cut", action="store_true")
    a.add_argument("--rest", action="store_true")
    a.add_argument("--literals", action="store_true")
    a.add_argument("--check-layout", action="store_true")
    a.add_argument("--layout")
    a.add_argument("--check-kept", action="store_true")
    a.add_argument("--package", nargs="+")
    a.add_argument("--paths", nargs="+")
    a.add_argument("--scan", nargs="+")
    a.add_argument("--list", nargs="?", const="", metavar="TEST")
    a.add_argument("--declares", action="store_true")
    a.add_argument("--pins", action="store_true")
    a.add_argument("--packages", action="store_true")
    args = a.parse_args(argv)
    try:
        tree = Tree(args.root, rows=rows or ROWS, paths=args.paths, cut=args.cut)
        packages = None if args.package is None else ["" if p in ("", ".") else p.rstrip("/") for p in args.package]
        if args.packages or args.check:
            return _checked(tree, args, packages, out)
        if args.check_layout:
            return check_layout(tree, args.layout, out)
        if args.check_kept:
            return check_kept(tree, out)
        if args.scan:
            return scan(tree, args.scan, out)
        if args.list is not None:
            if args.declares:
                for test in declaring(tree):
                    print(test, file=out)
                return 0
            if args.pins:
                print(json.dumps(pins_read(tree), sort_keys=True), file=out)
                return 0
            test = args.list
            row = row_of(tree, test)
            if row is None or test not in discover(tree):
                raise GenError("%s: no test file of the tree" % test)
            for t in targets_of(tree, row.package, test):
                print(json.dumps(_list_object(tree, row.package, t), sort_keys=True), file=out)
            return 0
        unknown = _not_written(tree, packages or ())
        if unknown:
            print("\n".join(unknown), file=sys.stderr)
            return 2
        missing = [] if rows else [p for p in ["projects"] + _gitignores(tree) if not os.path.exists(tree.path(p))]
        if missing:
            raise GenError("\n".join("%s: missing, and gen.py writes from the whole tree" % p for p in missing))
        texts = render_all(tree) if packages is None else {
            ("BUCK" if p == "" else p + "/BUCK"): render(tree, p) for p in packages}
        if args.out is None:
            texts.update(_tables_of_cases(tree, sorted(map(posixpath.dirname, texts))))
        _write(args.out or tree.root, texts)
        if packages is None and args.out is None:
            for rel in _header_files(tree):
                if rel not in texts:
                    os.remove(tree.path(rel))
        return 0
    except GenError as e:
        for line in str(e).splitlines():
            print(line, file=out)
        return 1


if __name__ == "__main__":
    # no syntax tree holds a cycle, and the collector's passes over them take an eighth of a check and free nothing
    gc.disable()
    sys.exit(main())
