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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.

 
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t] in H.
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn; vmcbn_in E1; vmcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

Implicit Types (d : DS).


Lemma dkeepA_trans : forall (d1 d2 d3 : DS), dkeepA d1 d2 -> dkeepA d2 d3 -> dkeepA d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeepA in *. intuition congruence. Qed.























































































 
Definition upd_pr d (pc rng : Z) : DS := sd_rng (sd_pc d pc) rng.

Lemma upd_pr_id : forall d, upd_pr d (d_pc d) (d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma upd_pr_upd : forall d p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall d p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall d p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall d p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_prog : forall d p r, d_prog (upd_pr d p r) = d_prog d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_h : forall d p r, d_h (upd_pr d p r) = d_h d. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_pc_upd : forall d p r p', sd_pc (upd_pr d p r) p' = upd_pr d p' r. Proof. intros; destruct d; reflexivity. Qed.










 
Definition prstep d (d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ d_pc d <= pc <= Z.max (d_pc d) (d_fe d) /\ (0 <= d_rng d < 2^64 -> 0 <= rng < 2^64).

Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.
Lemma prstep_trans : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma u8D_prstep : forall d, prstep d (snd (u8DA d)).
Proof.
  intros d. unfold u8DA. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.








Lemma prstep_dinv : forall d d', prstep d d' -> d_pc d <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d'.
Proof.
  intros d d' (p & r & -> & B & R) LE [W L A H00 HB HI]. pose proof (vw_rng _ W) as RR. specialize (R RR).
  destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.
