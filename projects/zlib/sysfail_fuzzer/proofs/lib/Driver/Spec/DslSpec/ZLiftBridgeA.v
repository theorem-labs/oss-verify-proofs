(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts ZLiftFactsA.

Section GenZBA.
Context {A : Type}.
Fixpoint rgenZBA (l : list zev) (ps : list A) (bs : list (N * (A * Z))) : list (N * (A * Z)) :=
  match l with
  | [] => bs
  | ZA b req :: l' => match ps with p :: ps' => rgenZBA l' ps' ((b, (p, req)) :: bs) | [] => bs end
  | ZD _ :: l' => rgenZBA l' ps bs
  | ZF b :: l' => rgenZBA l' ps (blk_remove b bs)
  end.
End GenZBA.

Lemma blk_remove_noneZBA : forall {A : Type} (b : N) (bs : list (N * (A * Z))), blk_lookup b bs = None -> blk_remove b bs = bs.
Proof.
  intros A b bs. induction bs as [|[b' pq] bs IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.

Lemma rapply_rgenZBA : forall (l : list zev) (ps : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr)
    (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr * Z))),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.rapply l ps bs = rgenZBA l ps bs.
Proof.
  induction l as [|[b r|t|b] l IH]; intros ps bs; cbn; [reflexivity| destruct ps; [reflexivity| apply IH]| apply IH|].
  destruct (blk_lookup b bs) eqn:E; [apply IH| rewrite (blk_remove_noneZBA b bs E); apply IH].
Qed.

Lemma rapplyA_rgenZBA : forall (l : list zev) (ps : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)
    (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps bs = rgenZBA l ps bs.
Proof.
  induction l as [|[b r|t|b] l IH]; intros ps bs; cbn; [reflexivity| destruct ps; [reflexivity| apply IH]| apply IH|].
  destruct (blk_lookup b bs) eqn:E; [apply IH| rewrite (blk_remove_noneZBA b bs E); apply IH].
Qed.

Definition rnZBA {A B : Type} (f : A -> B) (x : N * (A * Z)) : N * (B * Z) := (fst x, (f (fst (snd x)), snd (snd x))).

Lemma blk_remove_rnZBA : forall {A B : Type} (f : A -> B) (b : N) (bs : list (N * (A * Z))),
  blk_remove b (map (rnZBA f) bs) = map (rnZBA f) (blk_remove b bs).
Proof.
  intros A B f b bs. induction bs as [|[b' [p n]] bs IH]; cbn; [reflexivity|].
  destruct (b' =? b)%N; [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.

Lemma rgen_rnZBA : forall {A B : Type} (f : A -> B) (l : list zev) (ps : list A) (bs : list (N * (A * Z))),
  rgenZBA l (map f ps) (map (rnZBA f) bs) = map (rnZBA f) (rgenZBA l ps bs).
Proof.
  intros A B f l. induction l as [|[b r|t|b] l IH]; intros ps bs; cbn; [reflexivity| | apply IH|].
  - destruct ps as [|p ps]; [reflexivity|]. cbn. exact (IH ps ((b, (p, r)) :: bs)).
  - rewrite blk_remove_rnZBA. apply IH.
Qed.

Lemma map_rn_injZBA : forall {A B : Type} (f : A -> B), (forall x y, f x = f y -> x = y) ->
  forall l1 l2 : list (N * (A * Z)), map (rnZBA f) l1 = map (rnZBA f) l2 -> l1 = l2.
Proof.
  intros A B f Hf l1. induction l1 as [|[b1 [p1 n1]] l1 IH]; intros [|[b2 [p2 n2]] l2] E; cbn in E; try discriminate; [reflexivity|].
  injection E as Eb Ep En El. rewrite Eb, (Hf _ _ Ep), En, (IH _ El). reflexivity.
Qed.

Definition a2bZBA (n : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr :=
  ((0%N, 0), Z.of_N n).

Lemma a2b_injZBA : forall x y : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr, a2bZBA x = a2bZBA y -> x = y.
Proof. unfold a2bZBA. intros x y E. injection E as E. apply N2Z.inj. exact E. Qed.

Lemma balanced_bridgeA : forall l : list zev,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.balanced l ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.balancedA l.
Proof.
  intros l Hb. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.balancedA. intros ps bs Hl.
  rewrite rapplyA_rgenZBA. apply (map_rn_injZBA a2bZBA a2b_injZBA).
  rewrite <- rgen_rnZBA, <- rapply_rgenZBA. apply Hb. rewrite length_map. exact Hl.
Qed.

Lemma logT_bridgeA : forall (n : Z) (g g' : zghost),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.logT n g g' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.logTA n g g'.
Proof.
  intros n g g' H. destruct H as [Hs Hc Ht Hr Hn Hb].
  constructor; [exact Hs| exact Hc| exact Ht| exact Hr| exact Hn| exact (balanced_bridgeA _ Hb)].
Qed.

Lemma log_lemma_bridgeA : forall (n : Z) {A : Type} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.log_lemma n req garb m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.log_lemmaA n req garb m.
Proof.
  intros n A req garb m H g Hg. destruct (H g Hg) as (a & g' & E & LT).
  exists a, g'. split; [exact E| exact (logT_bridgeA _ _ _ LT)].
Qed.

Lemma log_lemmaR_bridgeA : forall (n : Z) {A : Type} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (R : A -> Prop),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.log_lemmaR n req garb m R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.log_lemmaRA n req garb m R.
Proof.
  intros n A req garb m R H g Hg. destruct (H g Hg) as (a & g' & E & LT & HR).
  exists a, g'. split; [exact E| split; [exact (logT_bridgeA _ _ _ LT)| exact HR]].
Qed.
