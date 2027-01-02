(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         ASSEMBLY r1 (never laid; glue only;             , preparation in DEV): the graded ASan halts row, stated as
   render-98kb-rw states it (                                                                        , md5         ;
   l.147-148, 154, 156, 175-177, 185-189 and 577-582 copied verbatim).  Proof: live's W5D/A5EndA.asan_halts_end, whose one
   Section premise FUZZ is        's              ZL2W/RtFuzzJAXA5.fuzzJ2_A5 (A's final M3 at the A5 instance; DrvFuzzA's
   rfuzz_one_stmtJ is a token copy of RtFuzzJAX's rfuzz_one_stmtJ2, so the slot closes by delta,        's ZzA5FinFit).
   asan_halts_end is generalized over A5EndA's Section Context {RN__ : RunRnd}, which its conclusion does not mention;
   it is taken here at one fixed RunRnd (all-zero draw).  HaltsCfgForcedOnly.cfg is forced_only_cfg, the codes are
   A5EndA.S02's literal list, and the image is AsanHaltsA.asan_img's mkImage of the same three fields: each by delta. *)
From Stdlib Require Import NArith List QArith.
Require LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Require LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.A5EndA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtFuzzJAXA5.

Module HaltsCfgForcedOnly <: LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SPURIOUS_CFG.
  Definition cfg := LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg.
End HaltsCfgForcedOnly.

Module ZlibCompressRoundtripFullFuzzerHaltsAsanExits <: LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.ALLOWED_EXITS.
  Import stdpp.bitvector.bitvector.
  Import ListNotations.
  Definition codes : list (stdpp.bitvector.definitions.bv 64) := [Z_to_bv 64 0; Z_to_bv 64 2].
End ZlibCompressRoundtripFullFuzzerHaltsAsanExits.

(* one RunRnd: A5EndA's row holds at every one, and its conclusion names none *)
Module RndAsanRow.
  Import stdpp.bitvector.bitvector.
  Definition rnd : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.P.Rnd.RunRnd :=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.P.Rnd.mkRunRnd
      (LinuxProcessSemantics.LinuxProcessSem.StackLayout.mkDraw (Z_to_bv 128 0) (Z_to_bv 64 0)
         LinuxProcessSemantics.LinuxProcessSem.Vdso.vdso_draw_keep)
      (Z_to_bv 64 0)
      (LinuxProcessSemantics.LinuxProcessSem.StackLayout.mkLaunchAuxv (Z_to_bv 64 0)
         (LinuxProcessSemantics.LinuxProcessSem.StackLayout.mkCacheWords (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
            (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0))
         (Z_to_bv 64 0) false)
      nil (Z_to_bv 64 0).
End RndAsanRow.

Theorem halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_asan :
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.halts_allowed_T_scfg_budgets
    HaltsCfgForcedOnly.cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    ZlibCompressRoundtripFullFuzzerHaltsAsanExits.codes
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs).
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.A5EndA.asan_halts_end RndAsanRow.rnd
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
           (fun CE AR LAY =>
             @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFuzzJAXA5.fuzzJ2_A5 CE AR LAY)).
Qed.
