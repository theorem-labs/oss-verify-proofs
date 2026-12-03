(** * W5E.RtbaCmpA — the bcmp interceptor's runtime cells at the B RTBA (          ,             the B twin of        's W5D.RtbaCmpA, over        's r-cmp at B,          ; exact edits only).  NEW.
    [rtba_icells_cmp]: every RTBA state's memory holds W5B/A/N_cmpw.icells_cmp, the 4 cells the bcmp walk reads, so
    ZL2W/RtBcmpBXJK's Section hypothesis AF_CMP is discharged at RTBA:
    -          /          (common_flags' intercept_memcmp / strict_memcmp) and         /         (REAL(memcmp) /
      REAL(bcmp)): D_defs.cmp_cells, drv_consts' last conjunct (r-cmp), so RtbArA.rtba_drv;
    -         (the common_flags GOT cell): ART_A's consts_rep, mm_gcells (rw_cells, so its ro half);
    - asan_inited (g_asan_inited): RT_icfacts' icells_mc at ART_A (RtbaLiftV.rtba_ic). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.N_cmpw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memchrw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Import ListNotations.
Open Scope Z_scope.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

Section RtbaCmp.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RTBA CE__ AR__ LAY).

Theorem rtba_icells_cmp : forall (B : rts RTBA) (m : mem), ART RTBA B m -> icells_cmp m.
Proof.
  intros B m H.
  pose proof (rtba_drv B m H) as (_ & _ & _ & _ & _ & (CF & CR)).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ART_A B m H) as HA.
  destruct HA as (_ & (_ & (_ & G60 & _) & _) & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ic B m H) as (_ & _ & (_ & _ & _ & AI) & _).
  unfold icells_cmp.
  split; [exact (proj1 G60)|]. split; [exact CF|]. split; [exact CR| exact AI].
Qed.
End RtbaCmp.
