(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzDpostSeqP GzZrC0 GzZrC1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzZrC1b.
  Context {rc : runConstT}.

  Lemma zcpre_mem : forall D T m st d LB LBL ra sp tp fc lo B,
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    mem_inv GzCallConcP.gzc_psegs m /\ stk GzCallConcP.gzc_psegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - D.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _].
    unfold GzCallP.gz_dpre in DP. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold sys_pre in SY. destruct SY as (_ & ST & LO & MI & _). auto.
  Qed.

  Lemma cpost_refl : forall D T m st d LB LBL ra sp tp fc lo B X,
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    GzZrC1.ZCPOSTC sp tp LB LBL X lo m st d m LBL fc B.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B X HC HD.
    destruct (zcpre_mem D T m st d LB LBL ra sp tp fc lo B HC) as (MI & ST & LO).
    eapply (GzDpostSeqP.gz_call_post_frame GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
              GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
              GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
              GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rpres_stk
              GzCallConcP.gzc_rauxv_frame GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below
              D T m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m X HC).
    - lia.
    - apply munch_refl.
    - apply wmono_refl.
    - exact MI.
    - exact ST.
  Qed.

  Lemma cpost_stores : forall D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2,
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    GzZrC1.ZCPOSTC sp tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B ->
    (forall x : word, ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL1) (bv_unsigned x)) -> m2 x = m1 x) ->
    Frame.wmono GzCallConcP.gzc_psegs m1 m2 -> mem_inv GzCallConcP.gzc_psegs m2 ->
    GzZrC1.ZCPOSTC sp tp LB LBL X lo m st1 d1 m2 LBL1 fc1 B.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2 HC HD HP HA WM MI.
    pose proof HP as HP0. destruct HP0 as [DP _]. unfold GzCallP.gz_dpost in DP.
    destruct DP as (_ & ST1 & _).
    eapply (GzDpostSeqP.gz_call_post_seq_w GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
              GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
              GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
              GzCallConcP.gzc_rheap_hstore GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rpres_x
              GzCallConcP.gzc_rauxv_hstore GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below
              GzCallConcP.gzc_heap_apart_xsys GzCallConcP.gzc_rpres_trans GzCallConcP.gzc_rpres_weaken
              D T m st d LB LBL ra sp sp tp fc fc1 lo B m m1 m2 X X st1 d1 LBL1 HC).
    - lia.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact HP.
    - intros x _ HX. exact (HA x HX).
    - exact WM.
    - exact MI.
    - apply (stk_empty GzCallConcP.gzc_psegs m2 (bv_unsigned sp)).
      pose proof (bv_unsigned_in_range 64 sp) as R. change (bv_modulus 64) with (2 ^ 64) in R. lia.
    - intros a Ha. exact Ha.
  Qed.
End GzZrC1b.
