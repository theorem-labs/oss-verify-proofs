(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*            ASSEMBLY r1 (DEV, never laid; glue only;           s3): the graded COMBINED (both-image) halts row,
   stated as the render states it (                                                                                                              , md5                                 ; l.147, 148, 154, 158, 175-177, 197-201 and 609-614 copied byte for byte).
   Proof: the B A5EndA's OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.A5EndA.asan_halts_end (
     , step 4), whose one Section premise FUZZ is        's
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtFuzzJBXB5.fuzzJ2B_B5 (B's final M3 at the
     B5 instance, its        interface note). As at A
   (       's RtAsanRowAsm), the theorem is generalized over the Section Context {RN__ : RunRnd}, which its
   conclusion does not mention, and is taken here at one fixed RunRnd (all-zero draw); HaltsCfgForcedOnly.cfg is
   forced_only_cfg, the codes are the B A5EndA's S02 literal list, and the image is the B AsanHaltsA.asan_img's
   mkImage of the same three fields of Tgt_compress_roundtrip_full_fuzzer_both: each by delta. *)
From Stdlib Require Import NArith List QArith.
Require LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Require LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.A5EndA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtFuzzJBXB5.

Module HaltsCfgForcedOnly <: LinuxProcessSemantics.EquivalenceDefinition.Equivalence.SPURIOUS_CFG.
  Definition cfg := LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg.
End HaltsCfgForcedOnly.

Module ZlibCompressRoundtripFullFuzzerHaltsBothExits <: LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.ALLOWED_EXITS.
  Import stdpp.bitvector.bitvector.
  Import ListNotations.
  Definition codes : list (stdpp.bitvector.definitions.bv 64) := [Z_to_bv 64 0; Z_to_bv 64 2].
End ZlibCompressRoundtripFullFuzzerHaltsBothExits.

(* one RunRnd: the B A5EndA's row holds at every one, and its conclusion names none *)
Module RndBothRow.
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
End RndBothRow.

Theorem halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_both :
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.halts_allowed_T_scfg_budgets
    HaltsCfgForcedOnly.cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    ZlibCompressRoundtripFullFuzzerHaltsBothExits.codes
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs).
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.A5EndA.asan_halts_end RndBothRow.rnd
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
           (fun CE AR LAY =>
             @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtFuzzJBXB5.fuzzJ2B_B5 CE AR
             LAY)).
Qed.
