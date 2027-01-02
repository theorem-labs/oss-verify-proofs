# SPDX-License-Identifier: MIT
"""Check shared contracts across the independently built zlib proof libraries.

A library that a script made in checksum_fuzzer's form has neither file of REQUIRED in
Contracts/. Its script keeps its copies, so it is left out, and nothing compares its copies.
One line on stderr names each library that is left out.

Run python3 tests/zlib/shared.py at the repository root. To propagate a change,
save stdout as a patch, review it and use git apply on the intended hunks.
"""

import difflib
import re
import sys
from pathlib import Path

REQUIRED = ("Framework/Spatial.v", "Checksum/Spec.v")
SOURCES = {
    **dict.fromkeys(REQUIRED, "sysfail_fuzzer"),
    "Framework/ClientFrame.v": "gzio_fuzzer",
    "Framework/Client.v": "api-driver",
    "Framework/Regions.v": "zlib_uncompress_fuzzer",
    "Stream/Decode.v": "zlib_uncompress_fuzzer",
    "Framework/Permission.v": "compress_fuzzer",
    "Stream/Codec.v": "compress_fuzzer",
    "Framework/Retained.v": "minigzip_fuzzer",
    "Stream/Private.v": "example_small_fuzzer",
    "Stream/Buffers.v": "example_small_fuzzer",
    "Stream/Segment.v": "example_flush_fuzzer",
    "Stream/Progress.v": "example_large_fuzzer",
    "Stream/FastEvent.v": "example_small_fuzzer",
    "Stream/ReturnFrame.v": "example_small_fuzzer",
    "Framework/Resource.v": "sysfail_fuzzer",
    "Framework/Reader.v": "sysfail_fuzzer",
    "Framework/Protected.v": "sysfail_fuzzer",
    "Framework/WordFrame.v": "sysfail_fuzzer",
    "Framework/Length.v": "sysfail_fuzzer",
    "Framework/Size.v": "example_flush_fuzzer",
    "Checksum/Access.v": "sysfail_fuzzer",
    "Framework/Mutable.v": "sysfail_fuzzer",
    "Framework/Scalar.v": "sysfail_fuzzer",
    "Checksum/Null.v": "sysfail_fuzzer",
    "Memory/Fill.v": "zlib_uncompress_fuzzer",
    "Checksum/Event.v": "gzio_fuzzer",
}


# The C model handles null Adler calls separately. The fold specification
# branches on the pointer before invoking the deflate model.
C_MODEL = {
    "sysfail_fuzzer": "Model.cks",
    "api-driver": "asan_agrees.cks",
    "example_flush_fuzzer": "example_flush_fuzzer_ubsan.cks",
    **dict.fromkeys(
        ("zlib_uncompress_fuzzer", "zlib_uncompress2_fuzzer", "zlib_uncompress3_fuzzer"),
        "asan_agrees_alloc_forced_only.cks",
    ),
}
ISOLATED = {"gzio_fuzzer", "compress_roundtrip_full_fuzzer"}
FOLD = {
    "gzio_fuzzer": "asan_agrees_alloc_forced_only.Z",
    "compress_roundtrip_full_fuzzer": "asan_agrees.Z",
    "compress_fuzzer": "asan_halts_any_exit.Z",
    "example_dict_fuzzer": "asan_agrees_alloc_forced_only.Z",
    "example_large_fuzzer": "asan_agrees_alloc_forced_only.Z",
    "example_small_fuzzer": "plain_halts_any_exit.Z",
    "minigzip_fuzzer": "ubsan_halts_any_exit.Z",
}
MEMORY = {
    "zlib_uncompress_fuzzer": "plain_halts_any_exit",
    "zlib_uncompress2_fuzzer": "plain_halts_any_exit",
    "zlib_uncompress3_fuzzer": "ubsan_agrees_alloc_forced_only",
}


def binding(unit, module):
    if module == "Checksum/Fold.v":
        return "gzio_fuzzer", FOLD
    if module == "Memory/Spec.v":
        return "zlib_uncompress_fuzzer", MEMORY
    if module in ("Adler/Spec.v", "Crc/Spec.v"):
        if unit in C_MODEL:
            return "sysfail_fuzzer", C_MODEL
        return "gzio_fuzzer", FOLD
    return SOURCES[module], {}


def namespace(lib):
    (name,) = re.findall(
        rb"(?m)^\s*\(name (\w+\.Proofs\.zlib\.\w+\.lib)\)$", (lib / "dune").read_bytes()
    )
    return name


def render(data, source, target, model=None, *, isolated=False):
    if b"KReplay" in data:
        raise ValueError("a replay must stay in its original library")
    imports = {source + b".Contracts": target + b".Contracts"}
    if model:
        old, new = model
        # Importing a different build's DeflateLz also loads its ZIface,
        # which can change the meaning of qualified names in callers.
        fold = b"From " + source + b".Contracts.Checksum Require Fold."
        if not isolated and source != target and fold in data.splitlines():
            data = re.sub(
                rb"(?m)^" + re.escape(fold) + rb"$",
                b"From " + target + b"." + new.encode() + b" Require DeflateLz.",
                data,
            )
            data, count = re.subn(
                rb'(?m)^([^"\n]*\belse +)Fold\.(?=(?:adler32|crc32)_upd\b)',
                rb"\1DeflateLz.", data,
            )
            if count != 1:
                raise ValueError("expected one non-null checksum update")
        imports[source + b"." + old.encode()] = target + b"." + new.encode()
    for prefix, replacement in imports.items():
        data = re.sub(
            rb"(?m)^From " + re.escape(prefix) + rb"(?=\.| Require )",
            b"From " + replacement, data,
        )
    return data


def check(root, out):
    found = {p.parents[1].name: p for p in root.glob("*/proofs/lib")}
    libs = {
        unit: p
        for unit, p in found.items()
        if any((p / "Contracts" / name).is_file() for name in REQUIRED)
    }
    if not libs:
        raise ValueError(f"no zlib contracts in {root}")
    left_out = sorted(found.keys() - libs.keys())
    if left_out:
        print(f"left out, with no Contracts/ file of {', '.join(REQUIRED)}: {', '.join(left_out)}",
              file=sys.stderr)
    spaces = {unit: namespace(lib) for unit, lib in libs.items()}
    checked = 0
    stale = 0
    for module in (*SOURCES, "Checksum/Fold.v", "Adler/Spec.v", "Crc/Spec.v", "Memory/Spec.v"):
        for unit, lib in sorted(libs.items()):
            path = lib / "Contracts" / module
            if module not in REQUIRED and not path.exists():
                continue
            owner, groups = binding(unit, module)
            if groups and unit not in groups:
                raise ValueError(f"no model binding for {unit} in {module}")
            if owner not in libs:
                raise ValueError(f"missing source library {owner} for {module}")
            data = (libs[owner] / "Contracts" / module).read_bytes()
            model = (groups[owner], groups[unit]) if groups else None
            expected = render(data, spaces[owner], spaces[unit], model, isolated=unit in ISOLATED)
            actual = path.read_bytes()
            if actual != expected:
                if b"KReplay" in actual:
                    raise ValueError(f"{path}: refusing to replace a replay")
                stale += 1
                out.writelines(difflib.diff_bytes(
                    difflib.unified_diff, actual.splitlines(True), expected.splitlines(True),
                    f"a/{path}".encode(), f"b/{path}".encode(),
                ))
            checked += 1
    return checked, stale


if __name__ == "__main__":
    try:
        count, stale = check(Path("projects/zlib"), sys.stdout.buffer)
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
    print(f"{count} shared modules checked, {stale} stale", file=sys.stderr)
    raise SystemExit(int(stale != 0))
