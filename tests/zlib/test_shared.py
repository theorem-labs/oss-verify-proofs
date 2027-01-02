# SPDX-License-Identifier: MIT
import contextlib
import io
import tempfile
import unittest
from pathlib import Path

from shared import binding, check, render


class SharedContracts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = io.BytesIO()
        for name in ("sysfail_fuzzer", "api-driver"):
            self.library(name)

    def library(self, name):
        lib = self.root / name / "proofs/lib"
        self.contracts = lib / "Contracts"
        for folder in ("Framework", "Checksum"):
            (self.contracts / folder).mkdir(parents=True)
        ns = "OSSVerify.Proofs.zlib." + name.replace("-", "_") + ".lib"
        (lib / "dune").write_text(f" (name {ns})\n")
        (self.contracts / "Framework/Spatial.v").write_text("Definition live := True.\n")
        (self.contracts / "Checksum/Spec.v").write_text(
            f"From {ns}.Contracts.Framework Require Spatial.\n"
        )
        return lib, ns

    def test_only_relocates_the_import(self):
        self.assertEqual(check(self.root, self.out), (4, 0))
        self.assertEqual(self.out.getvalue(), b"")
        data = b'From A.B.Contracts.X Require Y.\nDefinition name := "A.B.Contracts.X".\n'
        self.assertEqual(render(data, b"A.B", b"C.D"), data.replace(b"A.B", b"C.D", 1))

    def test_stack_transport_is_one_proof(self):
        path = Path("Framework/Protected.v")
        origin = self.root / "sysfail_fuzzer/proofs/lib/Contracts" / path
        origin.write_text("From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial.\n")
        (self.contracts / path).write_text("Require Old.\n")
        self.assertEqual(check(self.root, self.out), (6, 1))
        self.assertIn(b"+From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework", self.out.getvalue())

    def test_word_loads_share_the_sysfail_proof(self):
        path = Path("Framework/WordFrame.v")
        origin = self.root / "sysfail_fuzzer/proofs/lib/Contracts" / path
        origin.write_text("Definition load := True.\n")
        (self.contracts / path).write_text("Definition load := False.\n")
        self.assertEqual(check(self.root, self.out), (6, 1))
        self.assertIn(b"+Definition load := True.", self.out.getvalue())

    def test_bound_callers_share_the_scalar_contract_and_event_rule(self):
        scalar = Path("Framework/Length.v")
        event = Path("Framework/Size.v")
        owner = self.root / "sysfail_fuzzer/proofs/lib/Contracts"
        (owner / scalar).write_text("Definition valid := True.\n")
        (self.contracts / scalar).write_text("Definition valid := False.\n")
        self.library("example_flush_fuzzer")
        (self.contracts / event).write_text("Definition result := True.\n")
        self.library("example_small_fuzzer")
        (self.contracts / event).write_text("Definition result := False.\n")
        self.assertEqual(check(self.root, self.out), (12, 2))
        self.assertIn(b"+Definition valid := True.", self.out.getvalue())
        self.assertIn(b"+Definition result := True.", self.out.getvalue())

    def test_block_and_fast_return_contracts_share_one_source(self):
        for unit, body in (("example_small_fuzzer", "True"), ("example_flush_fuzzer", "False")):
            self.library(unit)
            folder = self.contracts / "Stream"
            folder.mkdir()
            for name in ("FastEvent.v", "ReturnFrame.v"):
                (folder / name).write_text(f"Definition post := {body}.\n")
        self.assertEqual(check(self.root, self.out), (12, 2))
        self.assertEqual(self.out.getvalue().count(b"+Definition post := True."), 2)

    def test_private_state_segments_and_gzip_client_frames(self):
        pairs = (
            ("example_small_fuzzer", "Stream/Private.v"),
            ("example_small_fuzzer", "Stream/Buffers.v"),
            ("example_flush_fuzzer", "Stream/Segment.v"),
            ("example_large_fuzzer", "Stream/Progress.v"),
            ("gzio_fuzzer", "Framework/ClientFrame.v"),
            ("minigzip_fuzzer", "Framework/Retained.v"),
        )
        for unit in dict.fromkeys(unit for unit, _ in pairs):
            self.library(unit)
        self.library("example_dict_fuzzer")
        for unit, name in pairs:
            owner = self.root / unit / "proofs/lib/Contracts" / name
            target = self.contracts / name
            for f in (owner, target):
                f.parent.mkdir(exist_ok=True)
            owner.write_text("Definition state := True.\n")
            target.write_text("Definition state := False.\n")
        self.assertEqual(check(self.root, self.out), (28, 6))
        self.assertEqual(self.out.getvalue().count(b"+Definition state := True."), 6)

    def test_client_and_codec_contracts(self):
        self.library("compress_fuzzer")
        self.library("zlib_uncompress_fuzzer")
        self.library("zlib_uncompress2_fuzzer")
        for owner, name in (
            ("api-driver", "Framework/Client.v"),
            ("compress_fuzzer", "Framework/Permission.v"),
            ("compress_fuzzer", "Stream/Codec.v"),
            ("zlib_uncompress_fuzzer", "Framework/Regions.v"),
            ("zlib_uncompress_fuzzer", "Stream/Decode.v"),
        ):
            src = self.root / owner / "proofs/lib/Contracts" / name
            dst = self.contracts / name
            for path in (src, dst):
                path.parent.mkdir(exist_ok=True)
            src.write_text("Definition retained := True.\n")
            dst.write_text("Definition retained := False.\n")
        self.assertEqual(check(self.root, self.out), (20, 5))
        self.assertEqual(self.out.getvalue().count(b"+Definition retained := True."), 5)

    def test_patch_preserves_the_target_namespace(self):
        file = self.contracts / "Checksum/Spec.v"
        file.write_bytes(b"Require Old.\n")
        self.assertEqual(check(self.root, self.out), (4, 1))
        self.assertIn(b"-Require Old.\n+From OSSVerify.Proofs.zlib.api_driver.lib.", self.out.getvalue())
        self.assertEqual(file.read_bytes(), b"Require Old.\n")

    def test_checksum_imports_follow_the_library(self):
        for unit, group in (("sysfail_fuzzer", "Model"), ("api-driver", "asan_agrees")):
            folder = self.root / unit / "proofs/lib/Contracts/Adler"
            folder.mkdir()
            lib = "OSSVerify.Proofs.zlib." + unit.replace("-", "_") + ".lib"
            path = folder / "Spec.v"
            path.write_text(
                f"From {lib}.{group}.cks Require CkModel.\n"
                f"From {lib}.Contracts.Checksum Require Import Spec.\n"
                "Definition f := CkModel.adler32_z_model.\n"
            )
        self.assertEqual(check(self.root, self.out), (6, 0))
        path.write_bytes(path.read_bytes().replace(b"asan_agrees", b"ubsan_agrees"))
        self.assertEqual(check(self.root, self.out), (6, 1))
        self.assertIn(b"+From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks", self.out.getvalue())

    def test_roundtrip_keeps_the_isolated_folds(self):
        for unit, model in (
            ("gzio_fuzzer", "asan_agrees_alloc_forced_only"),
            ("compress_roundtrip_full_fuzzer", "asan_agrees"),
        ):
            lib, ns = self.library(unit)
            (lib / "Contracts/Adler").mkdir()
            fold = lib / "Contracts/Checksum/Fold.v"
            fold.write_text(f"From {ns}.{model}.Z Require Import ZChecksum.\n")
            (lib / "Contracts/Adler/Spec.v").write_text(
                f"From {ns}.Contracts.Checksum Require Fold.\n"
                "Definition result := if empty then 1 else Fold.adler32_upd seed contents.\n"
            )
        self.assertEqual(check(self.root, self.out), (12, 0))
        fold.write_bytes(fold.read_bytes().replace(b"asan_agrees", b"ubsan_agrees"))
        self.assertEqual(check(self.root, self.out), (12, 1))

    def test_gzip_folds_link_to_each_library_model(self):
        source, groups = binding("minigzip_fuzzer", "Adler/Spec.v")
        model = groups[source], groups["minigzip_fuzzer"]
        for symbol in (b"adler32_upd", b"crc32_upd"):
            data = (
                b"From A.Contracts.Checksum Require Fold.\n"
                b"From A.Contracts.Checksum Require Export Spec.\n"
                b"  if Z.eqb (pointer q) 0 then 1%Z else Fold." + symbol + b" (seed q) (contents q).\n"
                b'Definition label := "Fold.adler32_upd".\n'
            )
            expected = (
                b"From B.ubsan_halts_any_exit.Z Require DeflateLz.\n"
                b"From B.Contracts.Checksum Require Export Spec.\n"
                b"  if Z.eqb (pointer q) 0 then 1%Z else DeflateLz." + symbol + b" (seed q) (contents q).\n"
                b'Definition label := "Fold.adler32_upd".\n'
            )
            self.assertEqual(
                render(data, b"A", b"B", (model[0], model[0])),
                expected.replace(b"ubsan_halts_any_exit.Z", model[0].encode()),
            )
            self.assertEqual(render(data, b"A", b"B", model), expected)
            self.assertEqual(render(data, b"A", b"A", (model[0], model[0])), data)
            with self.assertRaisesRegex(ValueError, "one non-null"):
                render(data.replace(b"else Fold.", b"else Unknown."), b"A", b"B", model)

    def test_fold_and_memory_bindings(self):
        for module, unit, owner, before, after in [
            ("Crc/Spec.v", "minigzip_fuzzer", "gzio_fuzzer",
             b"asan_agrees_alloc_forced_only.Z", b"ubsan_halts_any_exit.Z"),
            ("Memory/Spec.v", "zlib_uncompress3_fuzzer", "zlib_uncompress_fuzzer",
             b"plain_halts_any_exit", b"ubsan_agrees_alloc_forced_only"),
        ]:
            with self.subTest(module=module):
                source, groups = binding(unit, module)
                self.assertEqual(source, owner)
                data = b"From A." + before + b" Require X.\nFrom A.Other Require Y.\n"
                expected = b"From B." + after + b" Require X.\nFrom A.Other Require Y.\n"
                self.assertEqual(
                    render(data, b"A", b"B", (groups[source], groups[unit])), expected
                )

    def test_missing_core_fails(self):
        for name in ("Checksum/Spec.v", "Framework/Spatial.v"):
            with self.subTest(name=name):
                original = (self.contracts / name).read_bytes()
                (self.contracts / name).unlink()
                with self.assertRaises(FileNotFoundError):
                    check(self.root, self.out)
                (self.contracts / name).write_bytes(original)

    def test_a_library_in_the_form_of_checksum_fuzzer_is_left_out(self):
        self.library("zlib_uncompress2_fuzzer")
        (self.contracts / "Checksum/Spec.v").write_text("Require Old.\n")
        said = io.StringIO()
        with contextlib.redirect_stderr(said):
            self.assertEqual(check(self.root, self.out), (6, 1))
        self.assertEqual(said.getvalue(), "")
        (self.contracts / "Framework/Spatial.v").unlink()
        (self.contracts / "Checksum/Spec.v").unlink()
        (self.root / "checksum_fuzzer/proofs/lib").mkdir(parents=True)
        self.out.truncate(0)
        with contextlib.redirect_stderr(said):
            self.assertEqual(check(self.root, self.out), (4, 0))
        self.assertEqual(said.getvalue(), "left out, with no Contracts/ file of Framework/Spatial.v, "
                                          "Checksum/Spec.v: checksum_fuzzer, zlib_uncompress2_fuzzer\n")

    def test_replay_on_either_side_is_untouched(self):
        for unit in ("api-driver", "sysfail_fuzzer"):
            with self.subTest(unit=unit):
                p = self.root / unit / "proofs/lib/Contracts/Checksum/Spec.v"
                original = p.read_bytes()
                p.write_bytes(b"KReplay.run1 cached.\n")
                with self.assertRaisesRegex(ValueError, "replay"):
                    check(self.root, self.out)
                p.write_bytes(original)
