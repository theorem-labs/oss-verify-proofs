(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section KitF.
  Context {rc : runConstT}.

   
  Lemma aframe_loA : forall F T X hv sn st h2 fsv m, aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F) (aflo_cells (ac_fr F) T X).
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H. apply rw_cells_app in H. exact (proj1 H).
  Qed.
  Lemma aframe_hiA : forall F T X hv sn st h2 fsv m, aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 568) (C8 hv :: afhi_cells sn st h2 fsv).
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H. apply rw_cells_app in H. destruct H as [_ H].
    rewrite aflo_cells_size in H. exact H.
  Qed.
  Lemma aframe_ofA : forall F T X hv sn st h2 fsv m,
    rw_cells psegs m (ac_s1 F) (aflo_cells (ac_fr F) T X) ->
    rw_cells psegs m (ac_s1 F + 568) (C8 hv :: afhi_cells sn st h2 fsv) ->
    aframeA F T X hv sn st h2 fsv m.
  Proof.
    intros F T X hv sn st h2 fsv m HL HH. unfold aframeA, aframe_cells. apply rw_cells_app. split; [exact HL|].
    rewrite aflo_cells_size. exact HH.
  Qed.

   
  Lemma sprivXA_open : forall F SPE T sv m, sprivXA F SPE T sv m ->
    exists (X : ascrA) (hv sn sw h2 : word) (fsv : list cell),
      cells_size fsv = 104%nat /\ aframeA F T X hv sn sw h2 fsv m /\ sprestA F SPE sv fsv m /\ afkA F m.
  Proof.
    intros F SPE T sv m ((X & hv & sn & sw & h2 & fsv & SZ & AF & SR) & AK).
    exists X, hv, sn, sw, h2, fsv. split; [exact SZ| split; [exact AF| split; [exact SR| exact AK]]].
  Qed.
  Lemma sprivXA_close : forall F SPE T X hv sn sw h2 fsv sv m,
    cells_size fsv = 104%nat -> aframeA F T X hv sn sw h2 fsv m -> sprestA F SPE sv fsv m -> afkA F m ->
    sprivXA F SPE T sv m.
  Proof.
    intros F SPE T X hv sn sw h2 fsv sv m SZ AF SR AK. split; [| exact AK].
    exists X, hv, sn, sw, h2, fsv. split; [exact SZ| split; [exact AF| exact SR]].
  Qed.

   
  Lemma frame_ctxA : forall F K SPE RNG, spctx_okA F K SPE -> fpA F RNG ->
    ATOP + 4096 + ARM_STACK_A <= ac_s1 F + 704 /\ ac_s1 F + 704 <= 2^47
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_s1 F) 672.
  Proof.
    intros F K SPE RNG (AOK & _ & ESP & _) (R1 & _).
    destruct AOK as (_ & A2 & A3 & A4 & A5 & _ & _ & A8 & _).
    unfold A_TRF_SIZE in ESP. pose proof (eq_refl : ARM_STACK_A = 131072) as EA.
    split; [lia|]. split; [lia|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R1| lia| lia].
  Qed.

  

  Lemma spctx_s0_topA : forall F K SPE, spctx_okA F K SPE -> ac_sp F <= bv_unsigned (Z_to_bv 64 SPE).
  Proof.
    intros F K SPE SP.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    destruct AOK as (_ & A2 & A3 & A4 & A5 & _).
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold A_TRF_SIZE in ESP. rewrite <- ES1 in TS.
    rewrite unsigned_lit by lia. lia.
  Qed.
End KitF.
