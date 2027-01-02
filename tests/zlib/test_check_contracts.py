# SPDX-License-Identifier: MIT
import ast
import hashlib
import tempfile
import unittest
from pathlib import Path

from check_contracts import LIB, check, check_public

TEST_DATA = ("/tests/zlib_controls/BUCK",)
TEST_NAMED = (
    ".",
    "/BUCK",
    "BUCK",
    "check_contracts.py",
)
CUT_SKIP_REASONS = ("a cut tree: its tests/zlib_controls/BUCK calls no contracts_check",)

HERE = Path(__file__).resolve().parent
BUILD_FILE = HERE.parent / "zlib_controls" / "BUCK"


def walked(script):
    """The folders and the files of the library that check of script walks, each glob a literal of its text."""
    body, = [node for node in ast.parse(script).body if isinstance(node, ast.FunctionDef) and node.name == "check"]
    folders, files = [], []
    for node in ast.walk(body):
        if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and node.func.attr in ("glob", "rglob", "iterdir", "walk")):
            continue
        base = {"source": "Contracts/", "driver": "Driver/"}[node.func.value.id]
        pattern = {"glob": "", "rglob": "**/"}[node.func.attr] + ast.literal_eval(node.args[0])
        folder, deep, name = pattern.rpartition("**/*.v")
        if deep and not name:
            folders.append((base + folder).rstrip("/"))
        else:
            files.append(base + pattern)
    return sorted(folders), sorted(files)


class Laid(unittest.TestCase):
    def test_the_check_action_lays_what_the_check_walks(self):
        """contracts_check's target names by hand the folders and files that check walks: check passes over a folder
        that is not there, so one that it walks and the target does not name would go unchecked."""
        calls = [node.value for node in ast.parse(BUILD_FILE.read_text()).body if isinstance(node, ast.Expr)
                 and isinstance(node.value, ast.Call) and getattr(node.value.func, "id", None) == "contracts_check"]
        if not calls:
            self.skipTest("a cut tree: its tests/zlib_controls/BUCK calls no contracts_check")
        call, = calls
        named = {k.arg: ast.literal_eval(k.value) for k in call.keywords if k.arg in ("folders", "files")}
        script = (HERE / "check_contracts.py").read_text()
        self.assertEqual(walked(script), (sorted(named["folders"]), sorted(named["files"])))
        wider = script.replace('*driver.glob("AU/Spec/**/*.v")', '*driver.glob("AU/Spec/**/*.v"), *driver.glob("U/Spec/**/*.v")')
        self.assertIn("Driver/U/Spec", walked(wider)[0])


class Contracts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name) / "zlib_uncompress3_fuzzer/proofs/lib/Contracts"
        self.output = Path(tmp.name) / "out" / "Contracts"

    def record(self, name, *references):
        if not name.startswith("Driver."):
            name = "Contracts." + name
        path = Path(*name.split("."))
        source = (self.source.parent / path).with_suffix(".v")
        glob = (self.output.parent / path).with_suffix(".glob")
        source.parent.mkdir(parents=True, exist_ok=True)
        glob.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(b"Require X.")
        digest = hashlib.md5(source.read_bytes(), usedforsecurity=False).hexdigest()
        glob.write_text(
            f"DIGEST {digest}\nF{LIB}{name}\n"
            + "".join(f"R8:8 {LIB}{ref}\n" for ref in references)
        )
        return source, glob

    def test_independent_caller_and_link(self):
        self.record("Compress.Caller", "Contracts.Compress.Spec <> valid def")
        self.record("Compress.LinkPlain", "Driver.P.Native <> native thm")
        self.assertEqual(check(self.source, self.output), 2)

    def test_forbidden_edges(self):
        for name, ref in [
            ("Framework.Mutable", "Driver.Spec.SysState <> <> lib"),
            ("Compress.Spec", "Contracts.Compress.Execution <> <> lib"),
            ("Compress.Model", "Driver.P.Native <> native thm"),
            ("Compress.Caller", "Contracts.Compress.LinkPlain <> call def"),
            ("Compress.Asan", "Contracts.Compress.Combined <> <> lib"),
            ("Compress.Ubsan", "Driver.U.Top.Registry <> <> lib"),
            ("Compress.Plain", "Driver.P.Native <> native thm"),
            ("GzipPrint.Asan", "Driver.A.Pf.GzipRuntimePinA <> pin def"),
            ("GzipOpen.Combined", "Driver.AU.Pf.GzipPrintShadowAU <> <> lib"),
            ("GzipOpen.Asan", "Driver.AU.Spec.GzipPinAU <> prefix_clean def"),
            ("GzipGetc.Asan", "Driver.A.Pf.GzipGetcSiteA <> call_with def"),
            ("GzipUngetc.Combined", "Driver.AU.Pf.DriverAstrUngetcSiteAU <> call def"),
            ("GzipGets.Asan", "Driver.A.Pf.SA_A43_proof <> ret43 def"),
            ("GzipGets.Combined", "Driver.AU.Pf.BufferContractAU <> ret37 def"),
            ("GzipGets.EntryCombined", "Driver.AU.Arms <> complete thm"),
            ("GzipGets.EntryAsan", "Driver.A.Pf.SA_A43_proof <> <> lib"),
            ("GzipPuts.EntryCombined", "Driver.AU.Pf.GzipDriverInputAU <> hull def"),
        ]:
            with self.subTest(name=name):
                source, glob = self.record(name, ref)
                with self.assertRaisesRegex(ValueError, "depends on"):
                    check(self.source, self.output)
                source.unlink()
                glob.unlink()

    def test_shadow_declaration(self):
        self.record("GzipGets.Asan", "Contracts.GzipGets.EntryAsan <> returned_regs def")
        self.assertEqual(check(self.source, self.output), 1)

    def test_native_signatures(self):
        self.record("GzipPrint.Asan", "Driver.A.Spec.GzipPinA <> pin def")
        name = "Driver.A.Spec.GzipPinA"
        self.record(name, "Driver.A.GzCallA <> gz_locale_pinA def")
        self.assertEqual(check(self.source, self.output), 2)
        for ref in [
            "Driver.A.Pf.GzipRuntimePinA <> <> lib",
            "Driver.A.Top.Registry <> linked def",
            "Driver.A.GzCallA <> proof thm",
            "Contracts.GzipPrint.Asan <> image def",
        ]:
            with self.subTest(ref=ref):
                self.record(name, ref)
                with self.assertRaisesRegex(ValueError, "depends on"):
                    check(self.source, self.output)

    def test_shared_handle_uses_no_build_specific_driver(self):
        self.record("GzipFread.EntryAsan", "Driver.Spec.ShadowGzipHandle <> source def")
        self.record("Driver.Spec.ShadowGzipHandle", "Driver.A.ArmStmtSA <> pws def")
        with self.assertRaisesRegex(ValueError, "depends on"):
            check(self.source, self.output)

    def test_roundtrip_checksums_do_not_import_deflate_state(self):
        self.source = self.source.parents[3] / "compress_roundtrip_full_fuzzer/proofs/lib/Contracts"
        self.record("Crc.Spec", "Contracts.Checksum.Fold <> crc32_upd def")
        self.record("Checksum.Fold", "asan_agrees.Z.ZChecksum <> crc32_model def")
        (self.source.parent / "dune").write_text(f"(name {LIB[:-1]})\n")
        self.assertEqual(check_public(self.source, self.output), 2)
        self.record("Crc.Spec", "asan_agrees.Z.DeflateLz <> crc32_upd def")
        with self.assertRaisesRegex(ValueError, "depends on"):
            check_public(self.source, self.output)

    def test_gzip_checksums_do_not_import_deflate_state(self):
        self.source = self.source.parents[3] / "gzio_fuzzer/proofs/lib/Contracts"
        self.record("Checksum.Fold", "Contracts.Checksum.Fold <> adler32_upd def")
        self.record("Adler.Spec", "Contracts.Checksum.Fold <> adler32_upd def")
        self.record("Crc.Spec", "Contracts.Checksum.Fold <> crc32_upd def")
        self.record("Checksum.Fold", "asan_agrees_alloc_forced_only.Z.ZChecksum <> crc32_model def")
        (self.source.parent / "dune").write_text(f"(name {LIB[:-1]})\n")
        self.assertEqual(check_public(self.source, self.output), 3)
        for name, ref in [
            ("Adler.Spec", "Contracts.Checksum.Fold <> crc32_upd def"),
            ("Crc.Spec", "asan_agrees_alloc_forced_only.Z.DeflateLz <> crc32_upd def"),
            ("Checksum.Fold", "asan_agrees_alloc_forced_only.Z.DeflateState <> <> lib"),
            ("Checksum.Fold", "ubsan_halts_any_exit.Z.ZChecksum <> crc32_model def"),
        ]:
            with self.subTest(ref=ref):
                path, glob = self.record(name, ref)
                with self.assertRaisesRegex(ValueError, "depends on"):
                    check_public(self.source, self.output)
                path.unlink()
                glob.unlink()

    def test_public_model_symbols(self):
        self.record("Adler.Spec", "asan_agrees_alloc_forced_only.cks.CkModel <> adler32_z_model def")
        self.record("Framework.Steps", "ubsan_agrees_alloc_forced_only.CatSim <> msteps ind")
        self.record("Memory.Spec", "ubsan_agrees_alloc_forced_only.PropExec <> rdn_ext thm")
        self.record("Adler.Plain", "Native.Proof <> proof thm")
        (self.source.parent / "dune").write_text(f"(name {LIB[:-1]})\n")
        self.assertEqual(check_public(self.source, self.output), 3)
        for ref in [
            "ubsan_agrees_alloc_forced_only.cks.CkModel <> adler32_z_model def",
            "asan_agrees_alloc_forced_only.cks.CkModel <> crc32_z_model def",
            "asan_agrees_alloc_forced_only.cks.CkModel <> adler32_z_model thm",
            "Contracts.Adler.LinkPlain <> call def",
            "Contracts.Adler.EntryCombined <> <> lib",
        ]:
            with self.subTest(ref=ref):
                self.record("Adler.Spec", ref)
                with self.assertRaisesRegex(ValueError, "depends on"):
                    check_public(self.source, self.output)

    def test_alias_resolves_to_implementation(self):
        source, glob = self.record("Adler.Spec", "Contracts.Checksum.Spec <> input rec")
        library = "OSSVerify.Proofs.zlib.api_driver.lib"
        (self.source.parent / "dune").write_text(f"(name {library})\n")
        original = glob.read_text().replace(LIB, library + ".")
        glob.write_text(original)
        self.assertEqual(check_public(self.source, self.output), 1)
        for module in [
            library + ".Contracts.Adler.LinkAsan",
            LIB + "Contracts.Adler.Spec",
            "OSSVerify.zlib.api_driver.Images",
        ]:
            with self.subTest(module=module):
                glob.write_text(original + f"R8:8 {module} Alias call def\n")
                with self.assertRaisesRegex(ValueError, "depends on"):
                    check_public(self.source, self.output)
        glob.write_text(original)
        source.write_bytes(b"Require Z.")
        with self.assertRaisesRegex(ValueError, "stale"):
            check_public(self.source, self.output)

    def test_sysfail_cannot_link_a_foreign_proof_through_an_alias(self):
        _, glob = self.record("Compress.Caller", "Contracts.Compress.Spec <> valid def")
        original = glob.read_text()
        for module in [
            "OSSVerify.Proofs.zlib.api_driver.lib.Native",
            "OSSVerify.zlib.api_driver.Images",
        ]:
            with self.subTest(module=module):
                glob.write_text(original + f"R9:9 {module} Alias run def\n")
                with self.assertRaisesRegex(ValueError, "depends on"):
                    check(self.source, self.output)

    def test_gzip_command_reader_shares_the_byte_model(self):
        self.source = self.source.parents[3] / "gzio_fuzzer/proofs/lib/Contracts"
        self.record("Checksum.Fold", "Contracts.Checksum.Fold <> adler32_upd def")
        _, reader = self.record(
            "Command.Reader",
            "Contracts.Command.Spec <> <> lib",
            "Contracts.Checksum.Event <> observed def",
        )
        _, getc = self.record("Command.Read", "Contracts.Framework.Permission <> writable def")
        _, table = self.record(
            "Command.ErrorTable", "Contracts.Framework.Protected <> contents def"
        )
        (self.source.parent / "dune").write_text(f"(name {LIB[:-1]})\n")
        self.assertEqual(check_public(self.source, self.output), 4)
        for glob in (reader, getc, table):
            with self.subTest(module=glob):
                self.assert_forbidden(
                    glob, "asan_halts_any_exit.GzA.GzReadContractsA <> gzread_stmtA def"
                )
        self.assert_forbidden(getc, "Contracts.Checksum.Event <> observed def")

    def test_stream_and_memory_frames_depend_only_on_the_spec(self):
        modules = {
            "Stream.Input": "Stream.Window",
            "Stream.Window": "Framework.Spatial",
            "Stream.Private": "Framework.Spatial",
            "Stream.Dictionary": "Framework.Spatial",
            "Stream.Output": "Framework.Permission",
            "Stream.Progress": "Framework.Spatial",
            "Framework.DeflateLength": "Framework.Spatial",
            "Stream.Segment": "Framework.Protected",
            "Framework.ClientFrame": "Framework.Spatial",
            "Framework.Retained": "Framework.Protected",
            "Stream.Buffers": "Framework.Spatial",
            "Stream.ReturnFrame": "Framework.Protected",
            "Stream.FastEvent": "Framework.Protected",
            "Checksum.Event": "Checksum.Spec",
            "Checksum.Null": "Adler.Spec",
            "Memory.Fill": "Memory.Spec",
        }
        globs = {}
        for name, ref in modules.items():
            _, globs[name] = self.record(name, f"Contracts.{ref} <> <> lib")
        (self.source.parent / "dune").write_text(f"(name {LIB[:-1]})\n")
        self.assertEqual(check_public(self.source, self.output), len(modules))
        for name, glob in globs.items():
            with self.subTest(name=name):
                self.assert_forbidden(glob, "Contracts.Adler.LinkAsan Alias call def")

    def assert_forbidden(self, path, ref):
        original = path.read_text()
        path.write_text(original + f"R9:9 {LIB}{ref}\n")
        try:
            with self.assertRaisesRegex(ValueError, "depends on"):
                check_public(self.source, self.output)
        finally:
            path.write_text(original)

    def api_runtime_bindings(self):
        self.source = self.source.parents[3] / "api-driver/proofs/lib/Contracts"
        bindings = {
            "Checksum.RuntimeAsan": "asan_agrees",
            "Checksum.RuntimeCombined": "asan_ubsan_agrees",
        }
        globs = {}
        _, globs["Checksum.Shadow"] = self.record("Checksum.Shadow", "Contracts.Checksum.Spec <> <> lib")
        for name, group in bindings.items():
            _, globs[name] = self.record(
                name,
                "Contracts.Checksum.Shadow <> Build_runtime constr",
                f"{group}.Lib.Frame <> stk def",
                f"{group}.LibA.ExecF <> mstepsF ind",
            )
        (self.source.parent / "dune").write_text(f"(name {LIB[:-1]})\n")
        return globs

    def test_api_runtime_bindings(self):
        globs = self.api_runtime_bindings()
        self.assertEqual(check_public(self.source, self.output), 3)
        for name, ref in [
            ("Checksum.Shadow", "asan_agrees.Lib.Cells <> <> lib"),
            ("Checksum.Shadow", "asan_agrees.LibA.ExecF Alias rng def"),
            ("Checksum.RuntimeCombined", "asan_agrees.LibA.ExecF Alias mstepsF ind"),
            ("Checksum.RuntimeAsan", "asan_ubsan_agrees.Lib.Frame <> stk def"),
        ]:
            with self.subTest(name=name, ref=ref):
                self.assert_forbidden(globs[name], ref)

    def test_result_does_not_name_the_native_abi(self):
        self.api_runtime_bindings()
        _, glob = self.record("Stream.Result", "Contracts.Framework.Spatial <> heap def")
        self.assertEqual(check_public(self.source, self.output), 4)
        self.assert_forbidden(glob, "asan_agrees.Lib.MState <> MS def")

    def test_direct_checksum_bindings(self):
        globs = self.api_runtime_bindings()
        _, globs["Checksum.Direct"] = self.record("Checksum.Direct", "Contracts.Checksum.Spec <> <> lib")
        for variant, group in [
            ("Asan", "asan_agrees"),
            ("Ubsan", "ubsan_agrees"),
            ("Combined", "asan_ubsan_agrees"),
        ]:
            name = "Checksum.Direct" + variant
            _, globs[name] = self.record(
                name,
                "Contracts.Checksum.Direct <> Build_runtime constr",
                f"{group}.PropExec <> getr def",
                f"{group}.FuzzMem <> bytes_at_range thm",
                f"{group}.FuzzMem <> byte_at_rdn thm",
                f"{group}.FuzzMem <> bytes_at_S thm",
            )
        _, globs["Crc.FunctionalCall"] = self.record(
            "Crc.FunctionalCall",
            "Contracts.Checksum.Direct <> slice_range proj",
            "asan_agrees.cks.CkMathCrc <> bytes def",
        )
        self.assertEqual(check_public(self.source, self.output), 8)
        for name, ref in [
            ("Checksum.Direct", "asan_agrees.PropExec <> <> lib"),
            ("Checksum.DirectCombined", "asan_agrees.PropExec Alias getr def"),
            ("Checksum.DirectUbsan", "ubsan_agrees.PropExec <> mkst def"),
            ("Checksum.DirectAsan", "asan_agrees.FuzzMem <> bytes_at_ext thm"),
            ("Crc.FunctionalCall", "asan_agrees.FuzzMem <> bytes_at_range thm"),
        ]:
            with self.subTest(name=name, ref=ref):
                self.assert_forbidden(globs[name], ref)

    def test_shared_event_reads_only_the_abstract_input(self):
        self.record("Checksum.Access", "Contracts.Framework.Reader <> call thm")
        _, event = self.record("Checksum.Event", "Contracts.Checksum.Access <> run def")
        (self.source.parent / "dune").write_text(f"(name {LIB[:-1]})\n")
        self.assertEqual(check_public(self.source, self.output), 2)
        self.assert_forbidden(event, "Contracts.Checksum.DirectBytes <> pack thm")

    def test_checksum_resource_bridges(self):
        globs = self.api_runtime_bindings()
        for name, ref in [
            ("Checksum.Access", "Contracts.Framework.Resource <> points_to def"),
            ("Checksum.DirectBytes", "Contracts.Framework.Resource <> data def"),
            ("Checksum.ShadowBytes", "Contracts.Framework.Spatial <> assertion rec"),
            ("Crc.FunctionalCall", "Contracts.Framework.Resource <> bytes thm"),
        ]:
            _, globs[name] = self.record(name, ref)
        with globs["Checksum.RuntimeCombined"].open("a") as f:
            f.write(f"R1:2 {LIB}Contracts.Checksum.ShadowBytes <> below_stack thm\n")
        self.assertEqual(check_public(self.source, self.output), 7)
        for name, ref in [
            ("Checksum.Access", "asan_agrees.FuzzMem <> bytes_at def"),
            ("Checksum.DirectBytes", "asan_agrees.FuzzMem Alias byte_at_rdn thm"),
            ("Checksum.ShadowBytes", "asan_agrees.LibA.Shadow <> unpoisoned_agree thm"),
            ("Checksum.RuntimeCombined", "Contracts.Checksum.DirectBytes <> pack thm"),
            ("Crc.FunctionalCall", "Contracts.Checksum.ShadowBytes <> below_stack thm"),
        ]:
            with self.subTest(name=name, ref=ref):
                self.assert_forbidden(globs[name], ref)

    def test_incomplete_or_stale_output(self):
        with self.assertRaisesRegex(ValueError, "no contracts"):
            check(self.source, self.output)
        source, glob = self.record("Compress.Caller")
        with self.assertRaisesRegex(ValueError, "no resolved references"):
            check(self.source, self.output)
        with glob.open("a") as stream:
            stream.write("R8:8 incomplete\n")
        with self.assertRaisesRegex(ValueError, "malformed reference"):
            check(self.source, self.output)
        source.write_bytes(b"Require Y.")
        with self.assertRaisesRegex(ValueError, "stale"):
            check(self.source, self.output)
        _, glob = self.record("Compress.Caller")
        glob.write_text(glob.read_text().replace("Caller", "Spec"))
        with self.assertRaisesRegex(ValueError, "expected module"):
            check(self.source, self.output)
        glob.unlink()
        with self.assertRaises(FileNotFoundError):
            check(self.source, self.output)


if __name__ == "__main__":
    unittest.main()
