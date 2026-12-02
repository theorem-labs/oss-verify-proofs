(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslMonad DslPrimD VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A14_m S_A14_m2.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition wi_wbS (v : vmc) (P : list byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

 
Lemma wb14_wi : forall v P,
  wb14 (u8_val v P mod 8) (u8_val (set_pc v (u8_pc v)) P mod 5) = wi_wbS v P.
Proof.
  intros v P. unfold wi_wbS.
  pose proof (Z.mod_pos_bound (u8_val v P) 8 eq_refl) as M1.
  pose proof (Z.mod_pos_bound (u8_val (set_pc v (u8_pc v)) P) 5 eq_refl) as M2.
  apply wb14_iwb; lia.
Qed.

 
 
 
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma choices2_simS : forall (hp : option DslZlibS.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (snd (choiceD 5 (snd (choiceD 8 d)))) (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
  /\ vm_wf (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ dkeep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ prstep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ ZArmsGen.iwb_of (8 + Z.of_N (fst (choiceD 8 d))) (fst (choiceD 5 (snd (choiceD 8 d)))) = wi_wbS c P
  /\ -15 <= wi_wbS c P <= 47.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
    unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
  destruct (STEP 8%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
  destruct (STEP 5%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
  rewrite F1, F2.
  pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (set_pc c (u8_pc c)) P) as B2.
  split; [exact R2|]. split; [exact W2|].
  split; [eapply dkeep_trans; [exact K1| exact K2]|].
  split; [eapply prstep_transW; [exact S1| exact S2]|].
  set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
  pose proof (Z.mod_pos_bound b1 8 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 5 eq_refl) as M2.
  split.
  - unfold wi_wbS. fold b1 b2. f_equal.
    + rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    + rewrite Z2N.inj_mod by lia. reflexivity.
  - unfold wi_wbS, ZArmsGen.iwb_of. fold b1 b2.
    repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; lia.
Qed.
