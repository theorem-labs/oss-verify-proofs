# SPDX-License-Identifier: MIT
"""Check zlib contract layers after building the library with Dune.

Run python3 tests/zlib/check_contracts.py from the repository root for sysfail.
Use --all to include the public specs of every other built zlib proof library.
Rocq records both imports and references through aliases in the .glob files.
"""

import argparse
import hashlib
import re
from pathlib import Path

from shared import FOLD, ISOLATED, SOURCES, binding, namespace

SOURCE = Path("projects/zlib/sysfail_fuzzer/proofs/lib/Contracts")
LIB = "OSSVerify.Proofs.zlib.sysfail_fuzzer.lib."
BUILDS = ("Plain", "Ubsan", "Asan", "Combined")
# These two ABI modules use statement declarations from the plain driver.
ABI = {
    "GzipBuffer.ABI": "Driver.P.GzBufferStmtP",
    "GzipOffset.ABI": "Driver.P.TrampSysStmt",
}


def build(name):
    return next((suffix for suffix in BUILDS if name.endswith(suffix)), None)


def allowed(module, ref, symbol, kind):
    if module.startswith("Driver."):
        if ref.startswith("Model."):
            return True
        if module.startswith("Driver.Spec."):
            return ref.startswith("Driver.Spec.") and kind != "thm"
        root = module.split(".Spec.", 1)[0] + "."
        if not ref.startswith((root, "Driver.Spec.", "Driver.P.")):
            return False
        return ".Pf." not in ref and ".Top." not in ref and kind != "thm"
    name = module.removeprefix("Contracts.")
    if ref == "Contracts." + name or ref.startswith(("Model.", "Contracts.Framework.")):
        return True
    if name.startswith("Framework."):
        return False
    if ref.startswith("Driver.Spec."):
        return True
    family, part = name.split(".")
    variant = build(part)
    if ref.startswith("Contracts."):
        target = ref.removeprefix("Contracts.")
        if part == "Spec":
            return target.endswith(".Spec") or target in {"Hook.Schedule", "GzipClear.Model"}
        return build(target) in (None, variant)
    if not variant:
        return ref == ABI.get(name)
    if not ref.startswith("Driver."):
        return False
    if ref.startswith(("Driver.A.Spec.", "Driver.AU.Spec.")):
        root = {"Asan": "Driver.A.Spec.", "Combined": "Driver.AU.Spec."}.get(variant)
        return root is not None and ref.startswith(root) and kind != "thm"
    if (part in BUILDS or part.startswith("Entry")) and (".Pf." in ref or ".Top." in ref):
        return False
    if part.startswith("Entry") and kind == "thm":
        return False
    # The leaves link their native proofs directly. Other adapters take
    # statements as parameters and leave the proof to a separate link module.
    if part in BUILDS and kind == "thm":
        return family in {"Adler", "Crc", "Query"} or (
            family in {"Compress", "Uncompress"} and symbol == "rclient_range_addr"
        )
    return True


# The non-sysfail libraries keep the model definitions in their original
# proof groups. Limit references to those definitions even through aliases.
MODELS = {
    ("Adler.Spec", "Z.DeflateLz"): {("def", "adler32_upd")},
    ("Crc.Spec", "Z.DeflateLz"): {("def", "crc32_upd")},
    ("Adler.Spec", "cks.CkModel"): {("def", "adler32_z_model")},
    ("Crc.Spec", "cks.CkModel"): {("def", "crc32_z_model")},
    ("Memory.Spec", "PropExec"): {("def", "rdn"), ("thm", "rdn_ext")},
    ("Framework.Steps", "CatSim"): {("ind", "msteps")},
}


FRAMES = {
    *SOURCES, "Stream/Input.v", "Stream/Window.v", "Stream/Result.v",
    "Stream/Dictionary.v", "Stream/Output.v", "Stream/Progress.v", "Framework/DeflateLength.v",
}

RUNTIMES = {
    "Contracts.Checksum.RuntimeAsan": "asan_agrees",
    "Contracts.Checksum.RuntimeCombined": "asan_ubsan_agrees",
}

DIRECT = {
    "Contracts.Checksum.DirectAsan": "asan_agrees",
    "Contracts.Checksum.DirectUbsan": "ubsan_agrees",
    "Contracts.Checksum.DirectCombined": "asan_ubsan_agrees",
}
OPERATIONS = {
    "PropExec": {("def", "getr"), ("def", "rdn"), ("def", "seg_rom")},
    "Hoare": {("def", "ret_ok")},
    "FuzzMem": {
        ("def", "bytes_at"), ("thm", "bytes_at_length"), ("thm", "bytes_at_range"),
        ("def", "byte_at"), ("thm", "bytes_at_S"), ("thm", "byte_at_rdn"),
    },
    "Frame": {("def", "frame_mod")},
    "RefMemcpyLib": {("def", "keeps_cs")},
}


BRIDGES = {"Contracts.Checksum.DirectBytes", "Contracts.Checksum.ShadowBytes"}


def portable(unit, name, ref, symbol, kind):
    if name in BRIDGES:
        return ref in {name, "Contracts.Framework.Spatial", "Contracts.Framework.Resource"}
    if name in DIRECT:
        if ref == "Contracts.Checksum.DirectBytes":
            return kind == "lib" or (kind == "thm" and symbol in {"pack", "unpack"})
        if ref in (name, "Contracts.Checksum.Direct"):
            return True
        group, _, module = ref.partition(".")
        return group == DIRECT[name] and module in OPERATIONS and (
            kind == "lib" or (kind, symbol) in OPERATIONS[module]
        )
    if ref == "Contracts.Checksum.Access":
        return name in {
            ref, "Contracts.Checksum.Direct", "Contracts.Checksum.Shadow",
            "Contracts.Checksum.Event", "Contracts.Crc.FunctionalCall",
        }
    if name == "Contracts.Crc.FunctionalCall":
        if ref == "Contracts.Framework.Resource":
            return kind == "lib" or (kind, symbol) == ("thm", "bytes")
        if ref == "asan_agrees.cks.CkMathCrc":
            return kind == "lib" or (kind == "def" and symbol == "bytes")
        return ref in {
            name, "Contracts.Checksum.Direct", "Contracts.Checksum.Shadow", "Contracts.Checksum.Spec",
            "Contracts.Crc.Spec", "Contracts.Crc.Functional",
        }
    if name in RUNTIMES:
        if ref == "Contracts.Checksum.ShadowBytes":
            return kind == "lib" or (kind, symbol) in {("thm", "below_stack"), ("def", "monitor")}
        group = RUNTIMES[name]
        return ref in (name, "Contracts.Checksum.Shadow") or (
            ref.startswith((group + ".Lib.", group + ".LibA."))
            and kind in ("lib", "def", "ind")
        )
    if ref == name or ref.startswith("Contracts.Framework."):
        return True
    if unit == "gzio_fuzzer" and name == "Contracts.Command.Reader":
        return ref in {"Contracts.Command.Spec", "Contracts.Checksum.Event"}
    if unit in ISOLATED:
        if name == "Contracts.Checksum.Fold":
            return ref == FOLD[unit] + ".ZChecksum" and (
                kind == "lib" or (kind == "def" and symbol in {"adler32_model", "crc32_model"})
            )
        if ref == "Contracts.Checksum.Fold":
            functions = {"Contracts.Adler.Spec": "adler32_upd", "Contracts.Crc.Spec": "crc32_upd"}
            return name in functions and (kind == "lib" or (kind == "def" and symbol == functions[name]))
    if ref.startswith("Contracts."):
        if name == "Contracts.Stream.Input":
            return ref == "Contracts.Stream.Window"
        return not name.startswith("Contracts.Framework.") and ref.endswith(".Spec")
    spec = name.removeprefix("Contracts.")
    group, _, model = ref.partition(".")
    if spec == "Framework.Steps":
        if group not in ("asan_agrees_alloc_forced_only", "ubsan_agrees_alloc_forced_only"):
            return False
    elif spec in ("Adler.Spec", "Crc.Spec", "Memory.Spec"):
        if unit in ISOLATED:
            return False
        _, groups = binding(unit, spec.replace(".", "/") + ".v")
        if groups.get(unit) != ref.rsplit(".", 1)[0]:
            return False
    else:
        return False
    symbols = MODELS.get((spec, model))
    return symbols is not None and (kind == "lib" or (kind, symbol) in symbols)


def check_module(source, glob, name, library=LIB, *, unit=None):
    project = library.partition(".")[0]
    digest = hashlib.md5(source.read_bytes(), usedforsecurity=False).hexdigest()
    with glob.open(encoding="utf-8") as stream:
        if stream.readline().rstrip() != "DIGEST " + digest:
            raise ValueError(f"{source}: stale {glob}")
        if stream.readline().rstrip() != "F" + library + name:
            raise ValueError(f"{glob}: expected module {name}")
        found = False
        for number, line in enumerate(stream, 3):
            if not line.startswith("R"):
                continue
            fields = line.split()
            if len(fields) != 5 or not re.fullmatch(r"R\d+:\d+", fields[0]):
                raise ValueError(f"{glob}:{number}: malformed reference")
            found = True
            _, module, _, symbol, kind = fields
            if module.startswith(library):
                ref = module[len(library) :]
                if unit is None:
                    ok = allowed(name, ref, symbol, kind)
                else:
                    ok = portable(unit, name, ref, symbol, kind)
            else:
                ok = not module.startswith((project + ".Proofs.", project + ".zlib."))
            if not ok:
                raise ValueError(f"{glob}:{number}: {name} depends on {module}.{symbol}")
        if not found:
            raise ValueError(f"{glob}: no resolved references")


def check(source=SOURCE, output=Path("_build/default") / SOURCE):
    files = sorted(source.rglob("*.v"))
    if not files:
        raise ValueError(f"no contracts under {source}")
    for path in files:
        rel = path.relative_to(source)
        name = ".".join(rel.with_suffix("").parts)
        check_module(path, output / rel.with_suffix(".glob"), "Contracts." + name)
    driver = source.parent / "Driver"
    signatures = [
        *driver.glob("A/Spec/**/*.v"),
        *driver.glob("AU/Spec/**/*.v"),
        *driver.glob("Spec/ShadowGzipHandle.v"),
        *driver.glob("Spec/GzipShadowRange.v"),
    ]
    for path in sorted(signatures):
        rel = path.relative_to(source.parent)
        name = ".".join(rel.with_suffix("").parts)
        check_module(path, output.parent / rel.with_suffix(".glob"), name)
    return len(files) + len(signatures)


def check_public(source, output):
    library = namespace(source.parent).decode() + "."
    unit = source.parents[2].name
    files = {
        *source.rglob("Spec.v"),
        *(source / "Framework").rglob("*.v"),
        *(source / "Command").rglob("*.v"),
        *(source / name for name in FRAMES if (source / name).is_file()),
    }
    if unit in ISOLATED:
        files.add(source / "Checksum/Fold.v")
    if unit == "api-driver":
        files.add(source / "Checksum/Shadow.v")
        if (source / "Crc/FunctionalCall.v").is_file():
            files.add(source / "Crc/FunctionalCall.v")
        bindings = set(RUNTIMES)
        if (source / "Checksum/Direct.v").is_file():
            files.add(source / "Checksum/Direct.v")
            bindings.update(DIRECT)
        for bridge in BRIDGES:
            path = (source.parent / Path(*bridge.split("."))).with_suffix(".v")
            if path.is_file():
                files.add(path)
        for module in bindings:
            files.add((source.parent / Path(*module.split("."))).with_suffix(".v"))
    if not files:
        raise ValueError(f"no public contracts under {source}")
    for path in sorted(files):
        rel = path.relative_to(source)
        name = "Contracts." + ".".join(rel.with_suffix("").parts)
        check_module(path, output / rel.with_suffix(".glob"), name, library, unit=unit)
    return len(files)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    try:
        print(f"Checked {check()} sysfail contract modules")
        if args.all:
            for source in sorted(Path("projects/zlib").glob("*/proofs/lib/Contracts")):
                if source != SOURCE:
                    count = check_public(source, Path("_build/default") / source)
                    print(f"Checked {count} public modules in {source}")
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
