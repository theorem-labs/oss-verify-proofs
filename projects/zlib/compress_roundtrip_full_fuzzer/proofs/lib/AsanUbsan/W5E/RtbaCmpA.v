(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.RtbaCmpA — the bcmp interceptor's runtime cells at the B RTBA (          ,             the B twin of        's W5D.RtbaCmpA, over        's r-cmp at B,          ; exact edits only).  NEW.
    [rtba_icells_cmp]: every RTBA state's memory holds W5B/A/N_cmpw.icells_cmp, the 4 cells the bcmp walk reads, so
    ZL2W/RtBcmpBXJK's Section hypothesis AF_CMP is discharged at RTBA:
    -          /          (common_flags' intercept_memcmp / strict_memcmp) and         /         (REAL(memcmp) /
      REAL(bcmp)): D_defs.cmp_cells, drv_consts' last conjunct (r-cmp), so RtbArA.rtba_drv;
    -         (the common_flags GOT cell): ART_A's consts_rep, mm_gcells (rw_cells, so its ro half);
    - asan_inited (g_asan_inited): RT_icfacts' icells_mc at ART_A (RtbaLiftV.rtba_ic). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.N_cmpw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_memchrw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

Section RtbaCmp.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RTBA CE__ AR__ LAY).

Theorem rtba_icells_cmp : forall (B : rts RTBA) (m : mem), ART RTBA B m -> icells_cmp m.
Proof.
  intros B m H.
  pose proof (rtba_drv B m H) as (_ & _ & _ & _ & _ & (CF & CR)).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaLiftV.rtba_ART_A B m H) as HA.
  destruct HA as (_ & (_ & (_ & G60 & _) & _) & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtbaLiftV.rtba_ic B m H) as (_ & _
    & (_ & _ & _ & AI) & _).
  unfold icells_cmp.
  split; [exact (proj1 G60)|]. split; [exact CF|]. split; [exact CR| exact AI].
Qed.
End RtbaCmp.
