(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD VmRep.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Implicit Types (d : DS).

Lemma upd_pr_upd : forall d p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.

Lemma upd_pr_pc : forall d p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.

Lemma upd_pr_rng : forall d p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.

Lemma upd_pr_fe : forall d p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.

Lemma upd_pr_prog : forall d p r, d_prog (upd_pr d p r) = d_prog d. Proof. intros; destruct d; reflexivity. Qed.

Lemma sd_pc_upd : forall d p r p', sd_pc (upd_pr d p r) p' = upd_pr d p' r. Proof. intros; destruct d; reflexivity. Qed.

Lemma prstep_trans : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma u16D_prstep : forall d, prstep d (snd (u16D d)).
Proof.
  intros d. unfold u16D. pose proof (u8D_prstep d) as A. destruct (u8D d) as [a d1]. cbn [snd] in A.
  pose proof (u8D_prstep d1) as B. destruct (u8D d1) as [b d2]. cbn [snd] in B |- *. eapply prstep_trans; eauto.
Qed.

Lemma boundedD_prstep : forall cap d, prstep d (snd (boundedD cap d)).
Proof. intros cap d. unfold boundedD. pose proof (u16D_prstep d) as A. destruct (u16D d) as [x d1]. exact A. Qed.

Lemma takeD_prstep : forall cap d, prstep d (snd (takeD cap d)).
Proof.
  intros cap d. unfold takeD. pose proof (boundedD_prstep cap d) as (p1 & r1 & E1 & B1 & R1). destruct (boundedD cap d) as [want d1]. cbn [snd] in *.
  subst d1. rewrite ?upd_pr_pc, ?upd_pr_fe, ?upd_pr_prog, ?sd_pc_upd.
  match goal with |- prstep d (upd_pr _ (p1 + ?ww) _) => set (w := ww) end.
  assert (HW : 0 <= w /\ p1 + w <= Z.max p1 (d_fe d)).
  { subst w. destruct (Z.ltb_spec (d_fe d - p1) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d - p1) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia. }
  exists (p1 + w), r1. split; [reflexivity|]. split; [lia| rewrite ?upd_pr_rng in R1; exact R1].
Qed.

 
Lemma zslice_bytes : forall lo hi l, bytes_ok l -> bytes_ok (zslice lo hi l).
Proof. intros lo hi l H. unfold zslice. apply bytes_ok_firstn. apply bytes_ok_skipn. exact H. Qed.

Lemma takeD_bytes : forall cap d, bytes_ok (d_prog d) -> bytes_ok (fst (takeD cap d)).
Proof.
  intros cap d H. unfold takeD. pose proof (boundedD_prstep cap d) as (p & r & E & _). destruct (boundedD cap d) as [w d1]. cbn [fst snd] in *.
  subst d1. rewrite upd_pr_prog. apply zslice_bytes. exact H.
Qed.
