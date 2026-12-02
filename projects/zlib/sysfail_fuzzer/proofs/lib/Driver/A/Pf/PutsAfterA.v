(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_pre CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PutsDriverA PutsDriverWalkA PutsSlotA GzErrorStrlenKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmIcptKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Definition slot {rc:runConstT} := PutsSlotA.PS47c LR HP AI (fun _ _ _ _ _ => True).
Section After.
  Context {rc:runConstT}.
  Lemma length_call resv : PutsDriverA.STRLEN47_stmt resv AI slot 0 8.
  Proof.
    intros Q F FB R d0 d s m sv i hn g p a cs r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 FR fc
      (OK & ESP & BK & ALIGN & NS & RS) (N & slack & READY) (DI & SI & PV & H & (c & FP & MC & (lo & mid & DF) & DK & PTR) & _) ROOM FC K.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
    assert (SP:bv_unsigned (Z_to_bv 64 (ac_s1 F))=ac_s1 F).
    { apply unsigned_lit. destruct OK as (_ & LOW & STACK & BR & TOP & _). pose proof (@ATOP_lo rc).
      unfold ARM_STACK_A,SA_DS_FRAME in *. lia. }
    unfold arm_regsSA.
    eapply GzErrorStrlenKitSA.gea_strlen_callA with (slack:=slack);
      [rewrite SP;exact READY|reflexivity|].
    intros q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 mx KP. rewrite SP in KP.
    destruct (ArmIcptKitSA.arm_close_icptSA LR HP AI ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      F FB R _ s m mx c LA LBL err lo mid sv OK ESP BK MO NS DF DK KP) as (MCX & DFX & DKX & PRES).
    apply K. exists fc,mx. split.
    { exists (w44 PutsDriverWalkA.SA47_RET_STRLEN),q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,FR.
      rewrite length_map. assert (E:ret_pc (w44 PutsDriverWalkA.SA47_RET_STRLEN)=w44 PutsDriverWalkA.SA47_RET_STRLEN)
        by (apply bv_eq;vm_compute;reflexivity). now rewrite E. }
    split;[exact FC|]. split;[exact N|]. split;[exact PRES|].
    exact (conj DI (conj SI (conj PV (conj H (conj (ex_intro _ c (conj FP (conj MCX
      (conj (ex_intro _ lo (ex_intro _ mid DFX)) (conj DKX PTR))))) I))))).
  Qed.
End After.
