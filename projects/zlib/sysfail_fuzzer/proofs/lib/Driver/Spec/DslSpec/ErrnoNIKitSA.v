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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNISA.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDPA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).

Definition slotpA (P : DSA -> Prop) : Prop := forall d1 d2, d_h d1 = d_h d2 -> P d1 -> P d2.

Lemma nst_slotpA : slotpA ErrnoNISA.nstA.
Proof. intros d1 d2 E H (i & g & Hg & Hm & Ha). apply H. exists i, g. rewrite E. auto. Qed.

Lemma derr_reflA : forall d, ErrnoNISA.derrA d d.
Proof. intros d. destruct d. match goal with t : zt |- _ => destruct t end. reflexivity. Qed.

Lemma derr_eqe_eqA : forall d1 d2, ErrnoNISA.derrA d1 d2 -> ErrnoNISA.eqeA d1 d2 -> d2 = d1.
Proof. intros d1 d2 Hd He. rewrite Hd. unfold ErrnoNISA.eqeA in He. rewrite <- He. symmetry. apply derr_reflA. Qed.

Lemma md_rel2_monoA : forall {A B : Type} (RA RA' : A -> B -> Prop) (P P' : DSA -> Prop) (Q Q' : A -> DSA -> Prop) c1 c2,
  ErrnoNISA.md_rel2A RA P Q c1 c2 -> (forall d, P' d -> P d) -> (forall a b, RA a b -> RA' a b) -> (forall a d, Q a d -> Q' a d) ->
  ErrnoNISA.md_rel2A RA' P' Q' c1 c2.
Proof.
  intros A B RA RA' P P' Q Q' c1 c2 H HP HR HQ d1 d2 s Hd He.
  eapply ErrnoNIKit.teqR_mono; [apply H; [exact Hd| destruct He as [E|E]; [left; exact E| right; apply HP; exact E]]|].
  intros x y Hxy. eapply ErrnoNIKit.excR_mono; [exact Hxy|]. intros a b (H1 & H2 & H3 & H4). unfold ErrnoNISA.mdleafA.
  split; [apply HR; exact H1|]. split; [exact H2|]. split; [exact H3|]. destruct H4 as [E|E]; [left; exact E| right; apply HQ; exact E].
Qed.

Lemma md_rel2_retA : forall {A B : Type} (RA : A -> B -> Prop) (P : DSA -> Prop) (Q : A -> DSA -> Prop) (a : A) (b : B),
  RA a b -> (forall d, P d -> Q a d) -> ErrnoNISA.md_rel2A RA P Q (DslMonad.retD a) (DslMonad.retD b).
Proof.
  intros A B RA P Q a b Hab HPQ d1 d2 s Hd He. unfold DslMonad.retD, Monad.mret. constructor. cbn.
  split; [exact Hab|]. split; [reflexivity|]. split; [exact Hd|]. destruct He as [E|E]; [left; exact E| right; apply HPQ; exact E].
Qed.

Lemma md_rel2_bindA : forall {A1 A2 B1 B2 : Type} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop) (P : DSA -> Prop)
    (Q : A1 -> DSA -> Prop) (R : B1 -> DSA -> Prop) (m1 : MDPA A1) (m2 : MDPA A2) (f1 : A1 -> MDPA B1) (f2 : A2 -> MDPA B2),
  ErrnoNISA.md_rel2A RA P Q m1 m2 -> (forall a b, RA a b -> ErrnoNISA.md_rel2A RB (Q a) R (f1 a) (f2 b)) ->
  ErrnoNISA.md_rel2A RB P R (DslMonad.bindD m1 f1) (DslMonad.bindD m2 f2).
Proof.
  intros A1 A2 B1 B2 RA RB P Q R m1 m2 f1 f2 Hm Hf d1 d2 s Hd He.
  unfold DslMonad.bindD, Monad.mbind. eapply ErrnoNIKit.teqR_ebind; [exact (Hm d1 d2 s Hd He)|].
  intros [[a d1'] s1'] [[b d2'] s2'] (Hab & Es & Hd' & He'). cbn in Hab, Es, Hd', He' |- *. subst s2'.
  apply Hf; assumption.
Qed.

Lemma md_rel2_getA : forall (P : DSA -> Prop), ErrnoNISA.md_rel2A ErrnoNISA.derrA P (fun a d => a = d /\ P d) DslMonad.getD DslMonad.getD.
Proof.
  intros P d1 d2 s Hd He. unfold DslMonad.getD, Monad.mret. constructor. cbn.
  split; [exact Hd|]. split; [reflexivity|]. split; [exact Hd|]. destruct He as [E|E]; [left; exact E| right; split; [reflexivity| exact E]].
Qed.

Lemma md_rel2_putA : forall (P Q : DSA -> Prop) (x1 x2 : DSA),
  ErrnoNISA.derrA x1 x2 -> (ErrnoNISA.eqeA x1 x2 \/ Q x1) -> ErrnoNISA.md_rel2A eq P (fun _ => Q) (DslMonad.putD x1) (DslMonad.putD x2).
Proof.
  intros P Q x1 x2 Hx Hq d1 d2 s Hd He. unfold DslMonad.putD, Monad.mret. constructor. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hx| exact Hq].
Qed.

Lemma md_rel2_modifyA : forall (P Q : DSA -> Prop) (f g : DSA -> DSA),
  (forall d1 d2, ErrnoNISA.derrA d1 d2 -> (ErrnoNISA.eqeA d1 d2 \/ P d1) -> ErrnoNISA.derrA (f d1) (g d2) /\ (ErrnoNISA.eqeA (f d1) (g d2) \/ Q (f d1))) ->
  ErrnoNISA.md_rel2A eq P (fun _ => Q) (DslMonad.modifyD f) (DslMonad.modifyD g).
Proof.
  intros P Q f g H d1 d2 s Hd He. unfold DslMonad.modifyD, Monad.mret. constructor. cbn.
  destruct (H d1 d2 Hd He) as [H1 H2]. split; [reflexivity|]. split; [reflexivity|]. split; [exact H1| exact H2].
Qed.

Lemma md_rel2_pureA : forall {A B : Type} (RA : A -> B -> Prop) (P : DSA -> Prop) (Q : A -> DSA -> Prop) (f : DSA -> A * DSA) (g : DSA -> B * DSA),
  (forall d1 d2, ErrnoNISA.derrA d1 d2 -> (ErrnoNISA.eqeA d1 d2 \/ P d1) ->
     RA (fst (f d1)) (fst (g d2)) /\ ErrnoNISA.derrA (snd (f d1)) (snd (g d2)) /\ (ErrnoNISA.eqeA (snd (f d1)) (snd (g d2)) \/ Q (fst (f d1)) (snd (f d1)))) ->
  ErrnoNISA.md_rel2A RA P Q (DslMonad.pureD f) (DslMonad.pureD g).
Proof.
  intros A B RA P Q f g H d1 d2 s Hd He. unfold DslMonad.pureD, Monad.mret. constructor. cbn.
  destruct (H d1 d2 Hd He) as (H1 & H2 & H3). split; [exact H1|]. split; [reflexivity|]. split; [exact H2| exact H3].
Qed.

Lemma md_rel2_liftPA : forall {A : Type} (P : DSA -> Prop) (m : Monad.M ModelA.PStateA A),
  ErrnoNISA.md_rel2A eq P (fun _ => P) (DslMonad.liftP m) (DslMonad.liftP m).
Proof.
  intros A P m d1 d2 s Hd He. unfold DslMonad.liftP, Monad.mbind, Monad.mret.
  eapply ErrnoNIKit.teqR_ebind with (P := eq); [apply ErrnoNIKit.teqR_refl; intros [|r]; cbn; auto|].
  intros a b <-. constructor. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hd| exact He].
Qed.

Lemma md_rel2_unrA : forall {A B : Type} (RA : A -> B -> Prop) (P : DSA -> Prop) (Q : A -> DSA -> Prop),
  ErrnoNISA.md_rel2A RA P Q (@DslMonad.unrD ModelA.PStateA AsanCtrl.aptr zt zobj A) (@DslMonad.unrD ModelA.PStateA AsanCtrl.aptr zt zobj B).
Proof. intros A B RA P Q d1 d2 s _ _. unfold DslMonad.unrD, Monad.munr. constructor. exact I. Qed.

Lemma md_errno_ok_bindA : forall {A B : Type} (m : MDPA A) (f : A -> MDPA B),
  ErrnoNISA.md_errno_okA m -> (forall a, ErrnoNISA.md_errno_okA (f a)) -> ErrnoNISA.md_errno_okA (DslMonad.bindD m f).
Proof. intros A B m f Hm Hf. eapply md_rel2_bindA; [exact Hm|]. intros a b <-. apply Hf. Qed.

Definition feA (e : Z) (d : DSA) : DSA := sd_t d (zt_set_errno (d_t d) e).

Lemma derr_feA : forall d e, ErrnoNISA.derrA d (feA e d).
Proof. intros d e. reflexivity. Qed.

Lemma derr_invA : forall d1 d2, ErrnoNISA.derrA d1 d2 -> d2 = feA (zt_errno (d_t d2)) d1.
Proof. intros d1 d2 H. exact H. Qed.

Lemma eqe_feA : forall d e, zt_errno (d_t (feA e d)) = e.
Proof. intros d e. reflexivity. Qed.

Definition pure_blindA {A : Type} (f : DSA -> A * DSA) : Prop :=
  (forall d e, f (feA e d) = (fst (f d), feA e (snd (f d))))
  /\ (forall d, d_h (snd (f d)) = d_h d /\ zt_errno (d_t (snd (f d))) = zt_errno (d_t d)).

Lemma md_rel2_pure_blindA : forall {A : Type} (f : DSA -> A * DSA) (P : DSA -> Prop),
  pure_blindA f -> slotpA P -> ErrnoNISA.md_rel2A eq P (fun _ => P) (DslMonad.pureD f) (DslMonad.pureD f).
Proof.
  intros A f P [Hc Hk] HP. apply md_rel2_pureA. intros d1 d2 Hd He. apply derr_invA in Hd. rewrite Hd, Hc. cbn.
  split; [reflexivity|]. split; [apply derr_feA|]. destruct (Hk d1) as [Hh He1]. unfold ErrnoNISA.eqeA in *. rewrite eqe_feA.
  destruct He as [E|E]; [left; rewrite He1; exact E| right; eapply HP; [symmetry; exact Hh| exact E]].
Qed.

Definition modify_blindA (f : DSA -> DSA) : Prop :=
  (forall d e, f (feA e d) = feA e (f d)) /\ (forall d, d_h (f d) = d_h d /\ zt_errno (d_t (f d)) = zt_errno (d_t d)).

Lemma md_rel2_modify_blindA : forall (f : DSA -> DSA) (P : DSA -> Prop),
  modify_blindA f -> slotpA P -> ErrnoNISA.md_rel2A eq P (fun _ => P) (DslMonad.modifyD f) (DslMonad.modifyD f).
Proof.
  intros f P [Hc Hk] HP. apply md_rel2_modifyA. intros d1 d2 Hd He. apply derr_invA in Hd. rewrite Hd, Hc.
  split; [apply derr_feA|]. destruct (Hk d1) as [Hh He1]. unfold ErrnoNISA.eqeA in *. rewrite eqe_feA.
  destruct He as [E|E]; [left; rewrite He1; exact E| right; eapply HP; [symmetry; exact Hh| exact E]].
Qed.

Lemma md_rel2_get_blindA : forall {B : Type} (k : DSA -> MDPA B) (P : DSA -> Prop) (R : B -> DSA -> Prop),
  (forall d e, k (feA e d) = k d) -> (forall d, ErrnoNISA.md_rel2A eq (fun d' => d' = d /\ P d') R (k d) (k d)) ->
  ErrnoNISA.md_rel2A eq P R (DslMonad.bindD DslMonad.getD k) (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B k P R Hk Hr. eapply md_rel2_bindA; [apply md_rel2_getA|]. intros a b Hab. apply derr_invA in Hab. rewrite Hab, Hk. eapply md_rel2_monoA; [exact (Hr a)| | auto| auto]. intros d (E & Hd). split; [symmetry; exact E| exact Hd].
Qed.

Section Lifts.
  Variable dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.

  
  Lemma replayD_relA : forall (P : DSA -> Prop) (l : list ZHooksD.zev), slotpA P ->
    ErrnoNISA.md_rel2A eq P (fun _ => P) (ZHooksD.replayD dmalloc dfree l) (ZHooksD.replayD dmalloc dfree l).
  Proof.
    intros P l HP. induction l as [|ev l IH]; cbn [ZHooksD.replayD].
    - apply md_rel2_retA; auto.
    - destruct ev as [b req|tk|b].
      + eapply md_rel2_bindA; [apply md_rel2_liftPA|]. intros r r' <-. destruct r as [p|].
        * eapply md_rel2_bindA; [apply md_rel2_modify_blindA; [| exact HP]|].
          -- split; [intros d e; reflexivity| intros d; split; reflexivity].
          -- intros [] [] _. exact IH.
        * apply md_rel2_unrA.
      + exact IH.
      + apply md_rel2_get_blindA; [intros d e; reflexivity|]. intros d.
        eapply md_rel2_monoA with (P := P) (RA := eq) (Q := fun _ => P); [| intros d' [_ H]; exact H| auto| auto].
        destruct (ZHooksD.blk_lookup b (d_blocks d)) as [[p q]|]; [| exact IH].
        eapply md_rel2_bindA; [apply md_rel2_liftPA|]. intros [] [] _.
        eapply md_rel2_bindA; [apply md_rel2_modify_blindA; [| exact HP]|].
        -- split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
        -- intros [] [] _. exact IH.
  Qed.

  
  Lemma zliftD_relA : forall {A : Type} (req garb : Z -> Z -> Z) (m : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (P : DSA -> Prop),
    slotpA P -> ErrnoNISA.md_rel2A eq P (fun _ => P) (ZHooksD.zliftD dmalloc dfree req garb m) (ZHooksD.zliftD dmalloc dfree req garb m).
  Proof.
    intros A req garb m P HP. unfold ZHooksD.zliftD. apply md_rel2_get_blindA; [intros d e; reflexivity|]. intros d.
    eapply md_rel2_monoA with (P := P) (RA := eq) (Q := fun _ => P); [| intros d' [_ H]; exact H| auto| auto].
    lazymatch goal with |- ErrnoNISA.md_rel2A _ _ _ (match ?t with _ => _ end) _ => destruct t as [[a g]| | |] end;
      try apply md_rel2_unrA.
    eapply md_rel2_bindA; [apply replayD_relA; exact HP|]. intros [] [] _.
    eapply md_rel2_bindA; [apply md_rel2_modify_blindA; [| exact HP]|].
    - split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
    - intros [] [] _. apply md_rel2_retA; auto.
  Qed.

  
End Lifts.
