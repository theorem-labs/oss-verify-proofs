(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import ListNotations.
Open Scope Z_scope.

 
Definition gz_mode_n (g : GzStateS.gzst) (n : Z) : Prop :=
  (GzStateS.gz_mode g = GzStateS.GZ_READ /\ n = DslZlibS.GZ_R)
  \/ (GzStateS.gz_mode g = GzStateS.GZ_WRITE /\ n = DslZlibS.GZ_W).

 
Definition gz_slot_mode_ok (e : DslState.handle DslZlibS.zobj) : Prop :=
  forall g, DslState.h_p e = Some (DslZlibS.ZO_gz g) -> gz_mode_n g (DslState.h_n e).

 
Lemma gz_slot_mode_ok_empty : gz_slot_mode_ok DslState.h_empty.
Proof. intros g E. discriminate E. Qed.

 
Lemma gz_slot_mode_ok_nongz : forall e, (forall g, DslState.h_p e <> Some (DslZlibS.ZO_gz g)) -> gz_slot_mode_ok e.
Proof. intros e N g E. exfalso. exact (N g E). Qed.

 
Lemma gz_slot_mode_ok_new : forall e g, DslState.h_p e = Some (DslZlibS.ZO_gz g) -> gz_mode_n g (DslState.h_n e) ->
  gz_slot_mode_ok e.
Proof. intros e g E M g' E'. rewrite E in E'. injection E' as E'. subst g'. exact M. Qed.

 
Lemma gz_slot_mode_ok_keep : forall e e' g g', DslState.h_p e = Some (DslZlibS.ZO_gz g) ->
  DslState.h_p e' = Some (DslZlibS.ZO_gz g') -> DslState.h_n e' = DslState.h_n e ->
  GzStateS.gz_mode g' = GzStateS.gz_mode g -> gz_slot_mode_ok e -> gz_slot_mode_ok e'.
Proof.
  intros e e' g g' E E' N M OK g0 E0. rewrite E' in E0. injection E0 as E0. subst g0.
  pose proof (OK g E) as G. unfold gz_mode_n in *. rewrite N, M. exact G.
Qed.

 
Lemma gz_in_set_nth {A} : forall (l : list A) i v x, In x (KitFacts.set_nth i l v) -> x = v \/ In x l.
Proof.
  induction l as [|y l IH]; intros [|i] v x H; cbn in H; [destruct H| destruct H| |].
  - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma gz_in_forget_first : forall kind same (l : list (DslState.handle DslZlibS.zobj)) x,
  In x (DslZlibS.forget_first kind same l) -> x = DslState.h_empty \/ In x l.
Proof.
  intros kind same. induction l as [|y l IH]; intros x H; cbn [DslZlibS.forget_first] in H; [destruct H|].
  match type of H with context [if ?c then _ else _] => destruct c end.
  - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.

Section ZtInvGz.
  Context {bptr : Type}.
  #[local] Notation DSt := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

   
  Lemma GZ_SLOT_MODE_in : forall (d : DSt) e, ZtInvU.GZ_SLOT_MODE d -> In e (DState.d_h d) -> gz_slot_mode_ok e.
  Proof. intros d e G Hin g E. exact (G e g Hin E). Qed.

  Lemma GZ_SLOT_MODE_nth : forall (d : DSt) i, ZtInvU.GZ_SLOT_MODE d -> gz_slot_mode_ok (nth i (DState.d_h d) DslState.h_empty).
  Proof.
    intros d i G. destruct (Nat.lt_ge_cases i (length (DState.d_h d))) as [L|L].
    - exact (GZ_SLOT_MODE_in d _ G (nth_In _ _ L)).
    - rewrite nth_overflow by exact L. exact gz_slot_mode_ok_empty.
  Qed.

  

  Lemma GZ_SLOT_MODE_iff : forall (d : DSt),
    ZtInvU.GZ_SLOT_MODE d <-> (forall e, In e (DState.d_h d) -> gz_slot_mode_ok e).
  Proof.
    intros d. split; [intros G e Hin; exact (GZ_SLOT_MODE_in d e G Hin)| intros H e g Hin E; exact (H e Hin g E)].
  Qed.

   
  Lemma GZ_SLOT_MODE_incl : forall (d d' : DSt),
    (forall e, In e (DState.d_h d') -> In e (DState.d_h d) \/ gz_slot_mode_ok e) ->
    ZtInvU.GZ_SLOT_MODE d -> ZtInvU.GZ_SLOT_MODE d'.
  Proof. intros d d' I G e g Hin E. destruct (I e Hin) as [H|H]; [exact (G e g H E)| exact (H g E)]. Qed.

   
  Lemma GZ_SLOT_MODE_h : forall (d d' : DSt), DState.d_h d' = DState.d_h d -> ZtInvU.GZ_SLOT_MODE d -> ZtInvU.GZ_SLOT_MODE d'.
  Proof. intros d d' Eh G e g Hin E. rewrite Eh in Hin. exact (G e g Hin E). Qed.

   
  Lemma GZ_SLOT_MODE_set : forall (d : DSt) i e, ZtInvU.GZ_SLOT_MODE d -> gz_slot_mode_ok e ->
    ZtInvU.GZ_SLOT_MODE (DState.sd_h d (KitFacts.set_nth i (DState.d_h d) e)).
  Proof.
    intros d i e G OK. apply (GZ_SLOT_MODE_incl d); [| exact G].
    intros x Hx. cbn [DState.sd_h DState.d_h] in Hx.
    destruct (gz_in_set_nth _ _ _ _ Hx) as [->|H]; [right; exact OK| left; exact H].
  Qed.
   
  Lemma GZ_SLOT_MODE_setN : forall (d : DSt) n e, ZtInvU.GZ_SLOT_MODE d -> gz_slot_mode_ok e ->
    ZtInvU.GZ_SLOT_MODE (DState.sd_h d (DslBytes.set_nthN n (DState.d_h d) e)).
  Proof. intros d n e G OK. rewrite KitFacts.set_nthN_set_nth. exact (GZ_SLOT_MODE_set d _ e G OK). Qed.

   
  Lemma GZ_SLOT_MODE_clear : forall (d : DSt) i, ZtInvU.GZ_SLOT_MODE d ->
    ZtInvU.GZ_SLOT_MODE (DState.sd_h d (KitFacts.set_nth i (DState.d_h d) DslState.h_empty)).
  Proof. intros d i G. exact (GZ_SLOT_MODE_set d i _ G gz_slot_mode_ok_empty). Qed.
   
  Lemma GZ_SLOT_MODE_forget : forall (d d' : DSt) kind same,
    DState.d_h d' = DslZlibS.forget_first kind same (DState.d_h d) -> ZtInvU.GZ_SLOT_MODE d -> ZtInvU.GZ_SLOT_MODE d'.
  Proof.
    intros d d' kind same Eh G. apply (GZ_SLOT_MODE_incl d); [| exact G].
    intros x Hx. rewrite Eh in Hx.
    destruct (gz_in_forget_first _ _ _ _ Hx) as [->|H]; [right; exact gz_slot_mode_ok_empty| left; exact H].
  Qed.

   
  Lemma GZ_SLOT_MODE_begun : forall (d : DSt), Forall (fun e => e = DslState.h_empty) (DState.d_h d) -> ZtInvU.GZ_SLOT_MODE d.
  Proof.
    intros d HE e g Hin E. rewrite Forall_forall in HE. rewrite (HE e Hin) in E. cbn [DslState.h_p DslState.h_empty] in E.
    discriminate E.
  Qed.
End ZtInvGz.
