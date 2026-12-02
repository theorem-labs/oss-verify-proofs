(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNISA ErrnoNIKitSA.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDPA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).

Definition md_keepsA {A : Type} (K : DSA -> DSA -> Prop) (c : MDPA A) : Prop :=
  forall d s, ErrnoNIKit.tall (ErrnoNIKit.okU (fun x : A * DSA * ModelA.PStateA => K d (snd (fst x)))) (c d s).

Lemma md_keeps_retA : forall {A : Type} (K : DSA -> DSA -> Prop) (a : A), (forall d, K d d) -> md_keepsA K (DslMonad.retD a).
Proof. intros A K a HK d s. unfold DslMonad.retD, Monad.mret. constructor. cbn. apply HK. Qed.

Lemma md_keeps_bindA : forall {A B : Type} (K : DSA -> DSA -> Prop) (m : MDPA A) (f : A -> MDPA B),
  (forall d1 d2 d3, K d1 d2 -> K d2 d3 -> K d1 d3) -> md_keepsA K m -> (forall a, md_keepsA K (f a)) ->
  md_keepsA K (DslMonad.bindD m f).
Proof.
  intros A B K m f HT Hm Hf d s. unfold DslMonad.bindD, Monad.mbind. eapply ErrnoNIKit.tall_ebind; [exact (Hm d s)|].
  intros [[a d1] s1] H1. cbn in H1 |- *. eapply ErrnoNIKit.tall_mono; [exact (Hf a d1 s1)|]. intros [|[[b d2] s2]]; cbn; [auto|].
  intros H2. exact (HT _ _ _ H1 H2).
Qed.

Lemma md_keeps_liftPA : forall {A : Type} (K : DSA -> DSA -> Prop) (m : Monad.M ModelA.PStateA A), (forall d, K d d) -> md_keepsA K (DslMonad.liftP m).
Proof.
  intros A K m HK d s. unfold DslMonad.liftP, Monad.mbind, Monad.mret. eapply ErrnoNIKit.tall_ebind; [apply ErrnoNIKit.tall_true|].
  intros a _. constructor. cbn. apply HK.
Qed.

Lemma md_keeps_modifyA : forall (K : DSA -> DSA -> Prop) (f : DSA -> DSA), (forall d, K d (f d)) -> md_keepsA K (DslMonad.modifyD f).
Proof. intros K f HK d s. unfold DslMonad.modifyD, Monad.mret. constructor. cbn. apply HK. Qed.

Lemma md_keeps_getA : forall {B : Type} (K : DSA -> DSA -> Prop) (k : DSA -> MDPA B),
  (forall d1 d2 d3, K d1 d2 -> K d2 d3 -> K d1 d3) -> (forall d, K d d) -> (forall d, md_keepsA K (k d)) ->
  md_keepsA K (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B K k HT HR Hk. apply md_keeps_bindA; [exact HT| |exact Hk].
  intros d s. unfold DslMonad.getD, Monad.mret. constructor. cbn. apply HR.
Qed.

Lemma md_keeps_unrA : forall {A : Type} (K : DSA -> DSA -> Prop), md_keepsA K (@DslMonad.unrD ModelA.PStateA AsanCtrl.aptr zt zobj A).
Proof. intros A K d s. unfold DslMonad.unrD, Monad.munr. constructor. exact I. Qed.

Definition keep_htA (d d' : DSA) : Prop := d_h d' = d_h d /\ d_t d' = d_t d.

Lemma keep_ht_reflA : forall d, keep_htA d d.
Proof. intros d. split; reflexivity. Qed.

Lemma keep_ht_transA : forall d1 d2 d3, keep_htA d1 d2 -> keep_htA d2 d3 -> keep_htA d1 d3.
Proof. intros d1 d2 d3 [H1 T1] [H2 T2]. split; congruence. Qed.

Section Lifts.
  Variable dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.

  
  Lemma gs_rel_gs0A : forall d e, ErrnoNIKit.gs_rel (ZHooksS.gs0 d) (ZHooksS.gs0 (ErrnoNIKitSA.feA e d)).
  Proof. intros d e. reflexivity. Qed.

  Lemma replayD_keepsA : forall (l : list ZHooksD.zev), md_keepsA keep_htA (ZHooksD.replayD dmalloc dfree l).
  Proof.
    induction l as [|ev l IH]; cbn [ZHooksD.replayD].
    - apply md_keeps_retA. exact keep_ht_reflA.
    - destruct ev as [b req|tk|b].
      + apply md_keeps_bindA; [exact keep_ht_transA| apply md_keeps_liftPA; exact keep_ht_reflA|]. intros [p|].
        * apply md_keeps_bindA; [exact keep_ht_transA| apply md_keeps_modifyA; intros d; split; reflexivity| intros _; exact IH].
        * apply md_keeps_unrA.
      + exact IH.
      + apply md_keeps_getA; [exact keep_ht_transA| exact keep_ht_reflA|]. intros d.
        destruct (ZHooksD.blk_lookup b (d_blocks d)) as [[p q]|]; [| exact IH].
        apply md_keeps_bindA; [exact keep_ht_transA| apply md_keeps_liftPA; exact keep_ht_reflA|]. intros _.
        apply md_keeps_bindA; [exact keep_ht_transA| apply md_keeps_modifyA; intros d0; split; reflexivity| intros _; exact IH].
  Qed.

  
  Lemma zliftS_relA : forall {A : Type} (garb : Z -> Z -> Z) (Pre : Prop) (Post : A -> Prop)
      (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (P : DSA -> Prop),
    ErrnoNIKit.sm_errno_ok garb Pre Post m -> ErrnoNIKitSA.slotpA P -> (forall d, P d -> Pre) ->
    ErrnoNISA.md_rel2A eq P (fun a d => P d /\ Post a) (ZHooksS.zliftS dmalloc dfree garb m) (ZHooksS.zliftS dmalloc dfree garb m).
  Proof.
    intros A garb Pre Post m P Hm HP HPre d1 d2 s Hd He.
    destruct He as [E|E].
    - pose proof (ErrnoNIKitSA.derr_eqe_eqA d1 d2 Hd E) as ->. apply ErrnoNIKit.teqR_refl. intros [|x]; cbn; [exact I|].
      split; [reflexivity|]. split; [reflexivity|]. split; [apply ErrnoNIKitSA.derr_reflA| left; reflexivity].
    - assert (HG : ErrnoNIKit.gs_rel (ZHooksS.gs0 d1) (ZHooksS.gs0 d2)) by (apply ErrnoNIKitSA.derr_invA in Hd; rewrite Hd; apply gs_rel_gs0A).
      pose proof (Hm _ _ HG (or_intror (HPre d1 E))) as HR.
      unfold ZHooksS.zliftS. cbv beta delta [DslMonad.bindD DslMonad.getD DslMonad.modifyD DslMonad.retD Monad.mbind Monad.mret].
      cbn [ITree.ebind ITree.bind fst snd].
      destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a1 g1]| | |];
        destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d2)) as [[a2 g2]| | |]; cbn in HR; try contradiction;
        try (unfold DslMonad.unrD, Monad.munr; constructor; exact I).
      destruct HR as (Ea & Hg & Hge). cbn in Ea, Hg, Hge. subst a2.
      assert (HL : ZHooksS.gs_log g2 = ZHooksS.gs_log g1) by (rewrite Hg; reflexivity).
      rewrite HL.
      pose proof (ErrnoNIKit.teqR_tall _ _ _ _ _ (ErrnoNIKitSA.replayD_relA dmalloc dfree P (rev (ZHooksS.gs_log g1)) HP d1 d2 s Hd (or_intror E))
                    (replayD_keepsA (rev (ZHooksS.gs_log g1)) d1 s) (replayD_keepsA (rev (ZHooksS.gs_log g1)) d2 s)) as HT.
      eapply ErrnoNIKit.teqR_ebind; [exact HT|].
      intros [[u1 e1] s1] [[u2 e2] s2] ((_ & Es & Hd1 & _) & (Hh1 & Ht1) & _). cbn in Es, Hd1, Hh1, Ht1 |- *. subst s2.
      apply ErrnoNIKitSA.derr_invA in Hd1. rewrite Hd1. rewrite Hg. cbn.
      constructor. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      destruct Hge as [G|G]; [left; exact G| right; split; [| exact G]].
      eapply HP; [| exact E]. cbn. exact (eq_sym Hh1).
  Qed.
End Lifts.
