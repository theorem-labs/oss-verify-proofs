(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         ASSEMBLY r1 (          ;           s2   ,        (a); census                              ): the graded
   combined (both image) round-trip-no-error row, stated as        's preload-u98-rp2 Proof.v states it (l.172-174 and
   l.438-444 copied verbatim), the B twin of        's RtAsanRTRowAsm.  Proof:                          (       , the
   B twin of unit-d's              ), whose one Section premise FUZZ is        's B A5EndA's, filled by        's
                   ZL2W/RtFuzzJBXB5.fuzzJ2B_B5 at addr := RtMSpec.gaddr, as in the combined halting row.
   SpuriousCfgM.cfg is FO/FOCore.alloc_forced_cfg literal for literal, and the two images are W5E/Row1EndA's src_img /
   tgt_img (mkImage of the same three fields of the same modules): each by delta. *)
From Stdlib Require Import NArith List QArith.
Require LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.Row1EndPA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtFuzzJBXB5.

Module SpuriousCfgM <: LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SPURIOUS_CFG.
  Definition cfg := LinuxProcessSemantics.LinuxProcessSem.Run.mkSpuriousCfg false true true true true true.
End SpuriousCfgM.

Theorem strong_universal_error_free_compress_roundtrip_full_fuzzer_both :
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence.strong_universal_error_free_T_scfg_budgets
    SpuriousCfgM.cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SanitizerBudgets.lim_source
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SanitizerBudgets.lim_target
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs)
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs).
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.Row1EndPA.row1_end_p
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
           (fun CE AR LAY =>
             @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtFuzzJBXB5.fuzzJ2B_B5 CE AR
             LAY)).
Qed.
