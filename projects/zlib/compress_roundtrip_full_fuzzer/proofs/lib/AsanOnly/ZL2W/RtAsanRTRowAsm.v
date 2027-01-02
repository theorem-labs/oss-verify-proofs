(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         ASSEMBLY r1 (          ;           s2   ; census note-0087): the graded 1.4   ASan round-trip-no-error
   row, stated as render-98kb-rw states it (                                                                        ,
   md5         ; l.147-148, 155, 156, 171-173 and 203-210 copied verbatim).  Proof: live's W5D/Row1EndPA.row1_end_p
   (unit-d, PASS), whose one Section premise FUZZ is text-identical to A5EndA's and is filled by        's             
   ZL2W/RtFuzzJAXA5.fuzzJ2_A5 at addr := RtMSpec.gaddr, as in        's ASan halting row (RtAsanRowAsm).
   SpuriousCfgM.cfg is FO/FOCore.alloc_forced_cfg literal for literal, and the two images are Row1EndA's src_img /
   tgt_img (mkImage of the same three fields of the same modules): each by delta. *)
From Stdlib Require Import NArith List QArith.
Require LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.Row1EndPA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtFuzzJAXA5.

Module SpuriousCfgM <: LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SPURIOUS_CFG.
  Definition cfg := LinuxProcessSemantics.LinuxProcessSem.Run.mkSpuriousCfg false true true true true true.
End SpuriousCfgM.

Theorem strong_universal_error_free_compress_roundtrip_full_fuzzer_asan :
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence.strong_universal_error_free_T_scfg_budgets
    SpuriousCfgM.cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SanitizerBudgets.lim_source
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SanitizerBudgets.lim_target
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs)
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs).
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.Row1EndPA.row1_end_p
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
           (fun CE AR LAY =>
             @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFuzzJAXA5.fuzzJ2_A5 CE AR LAY)).
Qed.
