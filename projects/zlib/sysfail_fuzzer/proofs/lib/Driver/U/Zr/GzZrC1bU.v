(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC1U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzZrC1bU.
  Context {rc : runConstT}.

  Lemma zcpre_mem : forall D T m st d LB LBL ra sp tp fc lo B,
    GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    mem_inv GzCallConcU.gzc_psegsU m /\ stk GzCallConcU.gzc_psegsU m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - D.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _].
    unfold GzCallP.gz_dpre in DP. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold sys_pre in SY. destruct SY as (_ & ST & LO & MI & _). auto.
  Qed.

  Lemma cpost_refl : forall D T m st d LB LBL ra sp tp fc lo B X,
    GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    GzZrC1U.ZCPOSTC sp tp LB LBL X lo m st d m LBL fc B.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B X HC HD.
    destruct (zcpre_mem D T m st d LB LBL ra sp tp fc lo B HC) as (MI & ST & LO).
    eapply (GzDpostSeqP.gz_call_post_frame GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
              GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
              GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
              GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_stkU
              GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
              D T m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m X HC).
    - lia.
    - apply munch_refl.
    - apply wmono_refl.
    - exact MI.
    - exact ST.
  Qed.

  Lemma cpost_stores : forall D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2,
    GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    GzZrC1U.ZCPOSTC sp tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B ->
    (forall x : word, ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL1) (bv_unsigned x)) -> m2 x = m1 x) ->
    Frame.wmono GzCallConcU.gzc_psegsU m1 m2 -> mem_inv GzCallConcU.gzc_psegsU m2 ->
    GzZrC1U.ZCPOSTC sp tp LB LBL X lo m st1 d1 m2 LBL1 fc1 B.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2 HC HD HP HA WM MI.
    pose proof HP as HP0. destruct HP0 as [DP _]. unfold GzCallP.gz_dpost in DP.
    destruct DP as (_ & ST1 & _).
    eapply (GzDpostSeqP.gz_call_post_seq_w GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
              GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
              GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
              GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
              GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
              GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
              D T m st d LB LBL ra sp sp tp fc fc1 lo B m m1 m2 X X st1 d1 LBL1 HC).
    - lia.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact HP.
    - intros x _ HX. exact (HA x HX).
    - exact WM.
    - exact MI.
    - apply (stk_empty GzCallConcU.gzc_psegsU m2 (bv_unsigned sp)).
      pose proof (bv_unsigned_in_range 64 sp) as R. change (bv_modulus 64) with (2 ^ 64) in R. lia.
    - intros a Ha. exact Ha.
  Qed.
End GzZrC1bU.
