(* [comment removed for export]




 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsN. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsDef1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsDef2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsDef3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsDef4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope N_scope.

(** the arms whose three fields this directory proves (besides ZArmsModel's own 1 2 26) *)
Definition arms_doneZ : list N := [0; 25; 7; 11; 5; 13; 9; 4; 6; 10; 8; 17; 19; 21; 14; 3; 15; 16; 18; 22; 12; 23; 24; 20].
Definition arm_todo (k : N) : bool :=
  (k <? 28) && negb (k =? 27) && negb (k =? 1) && negb (k =? 2) && negb (k =? 26) && negb (existsb (N.eqb k) arms_doneZ).

Section All.
  Hypothesis ARMS_P : forall k, arm_todo k = true -> armPZ k.
  Hypothesis ARMS_L : forall k, arm_todo k = true -> armLZ k.
  Hypothesis ARMS_R : forall k, arm_todo k = true -> armRZ k.

  #[local] Ltac todo H k :=
    apply H; unfold arm_todo, arms_doneZ; cbn [existsb];
    repeat match goal with
      | N : k <> ?c |- _ => rewrite (proj2 (N.eqb_neq k c) N)
      end;
    rewrite (proj2 (N.ltb_lt k 28)) by assumption; reflexivity.

  Theorem ARMS_P_of : forall k, k < 28 -> k <> 27 -> ((k =? 1) || (k =? 2) || (k =? 26))%bool = false -> armPZ k.
  Proof.
    intros k Hk H27 Hd. apply Bool.orb_false_elim in Hd as [Hd H26]. apply Bool.orb_false_elim in Hd as [H1 H2].
    apply N.eqb_neq in H1. apply N.eqb_neq in H2. apply N.eqb_neq in H26.
    destruct (N.eq_dec k 0) as [->|N0]; [exact arm0_P|]. destruct (N.eq_dec k 25) as [->|N25]; [exact arm25_P|].
    destruct (N.eq_dec k 7) as [->|N7]; [exact arm7_P|]. destruct (N.eq_dec k 11) as [->|N11]; [exact arm11_P|].
    destruct (N.eq_dec k 5) as [->|N5]; [exact arm5_P|]. destruct (N.eq_dec k 13) as [->|N13]; [exact arm13_P|].
    destruct (N.eq_dec k 9) as [->|N9]; [exact arm9_P|]. destruct (N.eq_dec k 4) as [->|N4]; [exact arm4_P|].
    destruct (N.eq_dec k 6) as [->|N6]; [exact arm6_P|]. destruct (N.eq_dec k 10) as [->|N10]; [exact arm10_P|].
    destruct (N.eq_dec k 8) as [->|N8]; [exact arm8_P|]. destruct (N.eq_dec k 17) as [->|N17]; [exact arm17_P|].
    destruct (N.eq_dec k 19) as [->|N19]; [exact arm19_P|]. destruct (N.eq_dec k 21) as [->|N21]; [exact arm21_P|].
    destruct (N.eq_dec k 14) as [->|N14]; [exact arm14_P|]. destruct (N.eq_dec k 3) as [->|N3]; [exact arm3_P|]. destruct (N.eq_dec k 15) as [->|N15]; [exact arm15_P|].
    destruct (N.eq_dec k 16) as [->|N16]; [exact arm16_P|].
    destruct (N.eq_dec k 18) as [->|N18]; [exact arm18_P|]. destruct (N.eq_dec k 22) as [->|N22]; [exact arm22_P|].
    destruct (N.eq_dec k 12) as [->|N12]; [exact arm12_P|].
    destruct (N.eq_dec k 23) as [->|N23]; [exact arm23_P|].
    destruct (N.eq_dec k 24) as [->|N24]; [exact arm24_P|].
    destruct (N.eq_dec k 20) as [->|N20]; [exact arm20_P|].
    todo ARMS_P k.
  Qed.
  Theorem ARMS_L_of : forall k, k < 28 -> k <> 27 -> ((k =? 1) || (k =? 2) || (k =? 26))%bool = false -> armLZ k.
  Proof.
    intros k Hk H27 Hd. apply Bool.orb_false_elim in Hd as [Hd H26]. apply Bool.orb_false_elim in Hd as [H1 H2].
    apply N.eqb_neq in H1. apply N.eqb_neq in H2. apply N.eqb_neq in H26.
    destruct (N.eq_dec k 0) as [->|N0]; [exact arm0_L|]. destruct (N.eq_dec k 25) as [->|N25]; [exact arm25_L|].
    destruct (N.eq_dec k 7) as [->|N7]; [exact arm7_L|]. destruct (N.eq_dec k 11) as [->|N11]; [exact arm11_L|].
    destruct (N.eq_dec k 5) as [->|N5]; [exact arm5_L|]. destruct (N.eq_dec k 13) as [->|N13]; [exact arm13_L|].
    destruct (N.eq_dec k 9) as [->|N9]; [exact arm9_L|]. destruct (N.eq_dec k 4) as [->|N4]; [exact arm4_L|].
    destruct (N.eq_dec k 6) as [->|N6]; [exact arm6_L|]. destruct (N.eq_dec k 10) as [->|N10]; [exact arm10_L|].
    destruct (N.eq_dec k 8) as [->|N8]; [exact arm8_L|]. destruct (N.eq_dec k 17) as [->|N17]; [exact arm17_L|].
    destruct (N.eq_dec k 19) as [->|N19]; [exact arm19_L|]. destruct (N.eq_dec k 21) as [->|N21]; [exact arm21_L|].
    destruct (N.eq_dec k 14) as [->|N14]; [exact arm14_L|]. destruct (N.eq_dec k 3) as [->|N3]; [exact arm3_L|]. destruct (N.eq_dec k 15) as [->|N15]; [exact arm15_L|].
    destruct (N.eq_dec k 16) as [->|N16]; [exact arm16_L|].
    destruct (N.eq_dec k 18) as [->|N18]; [exact arm18_L|]. destruct (N.eq_dec k 22) as [->|N22]; [exact arm22_L|].
    destruct (N.eq_dec k 12) as [->|N12]; [exact arm12_L|].
    destruct (N.eq_dec k 23) as [->|N23]; [exact arm23_L|].
    destruct (N.eq_dec k 24) as [->|N24]; [exact arm24_L|].
    destruct (N.eq_dec k 20) as [->|N20]; [exact arm20_L|].
    todo ARMS_L k.
  Qed.
  Theorem ARMS_R_of : forall k, k < 28 -> k <> 27 -> ((k =? 1) || (k =? 2) || (k =? 26))%bool = false -> armRZ k.
  Proof.
    intros k Hk H27 Hd. apply Bool.orb_false_elim in Hd as [Hd H26]. apply Bool.orb_false_elim in Hd as [H1 H2].
    apply N.eqb_neq in H1. apply N.eqb_neq in H2. apply N.eqb_neq in H26.
    destruct (N.eq_dec k 0) as [->|N0]; [exact arm0_R|]. destruct (N.eq_dec k 25) as [->|N25]; [exact arm25_R|].
    destruct (N.eq_dec k 7) as [->|N7]; [exact arm7_R|]. destruct (N.eq_dec k 11) as [->|N11]; [exact arm11_R|].
    destruct (N.eq_dec k 5) as [->|N5]; [exact arm5_R|]. destruct (N.eq_dec k 13) as [->|N13]; [exact arm13_R|].
    destruct (N.eq_dec k 9) as [->|N9]; [exact arm9_R|]. destruct (N.eq_dec k 4) as [->|N4]; [exact arm4_R|].
    destruct (N.eq_dec k 6) as [->|N6]; [exact arm6_R|]. destruct (N.eq_dec k 10) as [->|N10]; [exact arm10_R|].
    destruct (N.eq_dec k 8) as [->|N8]; [exact arm8_R|]. destruct (N.eq_dec k 17) as [->|N17]; [exact arm17_R|].
    destruct (N.eq_dec k 19) as [->|N19]; [exact arm19_R|]. destruct (N.eq_dec k 21) as [->|N21]; [exact arm21_R|].
    destruct (N.eq_dec k 14) as [->|N14]; [exact arm14_R|]. destruct (N.eq_dec k 3) as [->|N3]; [exact arm3_R|]. destruct (N.eq_dec k 15) as [->|N15]; [exact arm15_R|].
    destruct (N.eq_dec k 16) as [->|N16]; [exact arm16_R|].
    destruct (N.eq_dec k 18) as [->|N18]; [exact arm18_R|]. destruct (N.eq_dec k 22) as [->|N22]; [exact arm22_R|].
    destruct (N.eq_dec k 12) as [->|N12]; [exact arm12_R|].
    destruct (N.eq_dec k 23) as [->|N23]; [exact arm23_R|].
    destruct (N.eq_dec k 24) as [->|N24]; [exact arm24_R|].
    destruct (N.eq_dec k 20) as [->|N20]; [exact arm20_R|].
    todo ARMS_R k.
  Qed.
End All.

(** All 28 arms are now closed at the model level (            ,             the kit's 24, arm 12 by             ,
    arms 20 / 23 / 24 by pc-inflate): no arm is left to do, so the three section hypotheses are vacuous. *)
Lemma arm_todo_none : forall k, arm_todo k = false.
Proof.
  intros k. destruct (N.ltb k 28) eqn:E.
  - apply N.ltb_lt in E. rewrite <- (N2Nat.id k). remember (N.to_nat k) as n eqn:En.
    assert (Hn : (n < 28)%nat) by lia. clear E En k.
    do 28 (destruct n as [|n]; [reflexivity|]). lia.
  - unfold arm_todo. rewrite E. reflexivity.
Qed.

Lemma ARMS_P_none : forall k, arm_todo k = true -> armPZ k.
Proof. intros k H. rewrite arm_todo_none in H. discriminate. Qed.
Lemma ARMS_L_none : forall k, arm_todo k = true -> armLZ k.
Proof. intros k H. rewrite arm_todo_none in H. discriminate. Qed.
Lemma ARMS_R_none : forall k, arm_todo k = true -> armRZ k.
Proof. intros k H. rewrite arm_todo_none in H. discriminate. Qed.
