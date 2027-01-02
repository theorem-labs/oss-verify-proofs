(* [comment removed for export]





 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP LB_StmtA LB_Raw LB_Logic.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslMonad.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section DslLogic.
  Context {St ptr T H : Type}.
  #[local] Abbreviation DS := (dstate ptr T H).
  #[local] Abbreviation MD := (DslMonad.MD St ptr T H).
  Definition dassn : Type := DS -> assn St.

  (* ===================================================================== *)
  (** ** The pruned strong logic *)
  (* ===================================================================== *)
  Definition dspecP {A} (P : dassn) (m : MD A) (Q : A -> dassn) : Prop :=
    forall d, mspecP (P d) (m d) (fun r => Q (fst r) (snd r)).

  Lemma dspecP_ret {A} (a : A) (P : dassn) (Q : A -> dassn) :
    (forall d s mo, P d s mo -> Q a d s mo) -> dspecP P (retD a) Q.
  Proof. intros HQ d. unfold retD. apply mspecP_ret. intros s mo HP. cbn. apply HQ. exact HP. Qed.

  Lemma dspecP_bind {A B} (m : MD A) (f : A -> MD B) (P : dassn) (Q1 : A -> dassn) (Q : B -> dassn) :
    dspecP P m Q1 -> (forall a, dspecP (Q1 a) (f a) Q) -> dspecP P (bindD m f) Q.
  Proof.
    intros Hm Hf d. unfold bindD. eapply mspecP_bind; [exact (Hm d)|]. intros [a d']. cbn. exact (Hf a d').
  Qed.

  Lemma dspecP_seq {A B} (m : MD A) (f : A -> MD B) (P : dassn) (R : A -> dassn) (Q : B -> dassn) :
    dspecP P m R -> (forall a, dspecP (R a) (f a) Q) -> dspecP P (bindD m f) Q.
  Proof. apply dspecP_bind. Qed.

  Lemma dspecP_conseq {A} (m : MD A) (P P' : dassn) (Q Q' : A -> dassn) :
    dspecP P m Q -> (forall d s mo, P' d s mo -> P d s mo) -> (forall a d s mo, Q a d s mo -> Q' a d s mo) -> dspecP P' m Q'.
  Proof.
    intros Hm HP HQ d. eapply mspecP_conseq; [exact (Hm d)| intros s mo Hx; apply HP; exact Hx| intros [a d'] s mo Hx; cbn in *; apply HQ; exact Hx].
  Qed.
  Lemma dspecP_pre {A} (m : MD A) (P P' : dassn) (Q : A -> dassn) :
    dspecP P m Q -> (forall d s mo, P' d s mo -> P d s mo) -> dspecP P' m Q.
  Proof. intros Hm HP. eapply dspecP_conseq; eauto. Qed.
  Lemma dspecP_post {A} (m : MD A) (P : dassn) (Q Q' : A -> dassn) :
    dspecP P m Q -> (forall a d s mo, Q a d s mo -> Q' a d s mo) -> dspecP P m Q'.
  Proof. intros Hm HQ. eapply dspecP_conseq; eauto. Qed.

  Lemma dspecP_get (P : dassn) : dspecP P getD (fun d' d s mo => d' = d /\ P d s mo).
  Proof. intros d. unfold getD. apply mspecP_ret. intros s mo HP. cbn. auto. Qed.

  Lemma dspecP_put (P : dassn) (Q : unit -> dassn) (d1 : DS) :
    (forall d s mo, P d s mo -> Q tt d1 s mo) -> dspecP P (putD d1) Q.
  Proof. intros H0 d. unfold putD. apply mspecP_ret. intros s mo HP. cbn. apply (H0 d). exact HP. Qed.

  Lemma dspecP_modify (P : dassn) (Q : unit -> dassn) (f : DS -> DS) :
    (forall d s mo, P d s mo -> Q tt (f d) s mo) -> dspecP P (modifyD f) Q.
  Proof. intros H0 d. unfold modifyD. apply mspecP_ret. intros s mo HP. cbn. apply H0. exact HP. Qed.

  Lemma dspecP_pure {A} (P : dassn) (Q : A -> dassn) (f : DS -> A * DS) :
    (forall d s mo, P d s mo -> Q (fst (f d)) (snd (f d)) s mo) -> dspecP P (pureD f) Q.
  Proof. intros H0 d. unfold pureD. apply mspecP_ret. intros s mo HP. apply H0. exact HP. Qed.

  (** an action of the underlying monad that keeps the D-state: its [mspecP] triple, for assertions split as [P d s mo = P0 d /\ P1 s mo] *)
  Lemma dspecP_liftP {A} (ma : Monad.M St A) (P : dassn) (P1 : DS -> assn St) (Q1 : DS -> A -> assn St) (Q : A -> dassn) :
    (forall d, mspecP (P1 d) ma (Q1 d)) ->
    (forall d s mo, P d s mo -> P1 d s mo) ->
    (forall d a s mo, Q1 d a s mo -> Q a d s mo) ->
    dspecP P (liftP ma) Q.
  Proof.
    intros Hm HP HQ d. unfold liftP. eapply mspecP_bind.
    - eapply mspecP_pre; [exact (Hm d)| intros s mo Hx; apply HP; exact Hx].
    - intros a. apply mspecP_ret. intros s mo Hx. cbn. apply HQ. exact Hx.
  Qed.


  (** pointwise form: the D-state an [liftP] returns is the one it was given *)
  Lemma dspecP_liftP_pt {A} (ma : Monad.M St A) (d0 : DS) (P1 : assn St) (Q1 : A -> assn St) :
    mspecP P1 ma Q1 -> dspecP (fun d s mo => d = d0 /\ P1 s mo) (liftP ma) (fun a d s mo => d = d0 /\ Q1 a s mo).
  Proof.
    intros Hm d s mo [-> HP]. unfold liftP, mbind. apply etwfP_ebind.
    eapply etwfP_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn. split; [reflexivity| exact H1].
  Qed.

  (** the unreachable leaf: allowed only where the precondition is contradictory *)
  Lemma dspecP_unr {A} (Q : A -> dassn) : dspecP (fun _ _ _ => False) (unrD (A:=A)) Q.
  Proof. intros d s mo []. Qed.

  Lemma dspecP_if {A} (b : bool) (m1 m2 : MD A) (P : dassn) (Q : A -> dassn) :
    (b = true -> dspecP P m1 Q) -> (b = false -> dspecP P m2 Q) -> dspecP P (if b then m1 else m2) Q.
  Proof. intros H1 H2. destruct b; auto. Qed.

  (** case analysis on the D-state / a pure proposition in the precondition *)
  Lemma dspecP_pointwise {A} (P : dassn) (m : MD A) (Q : A -> dassn) :
    (forall d0 s0 mo0, P d0 s0 mo0 -> dspecP (fun d s mo => d = d0 /\ s = s0 /\ mo = mo0) m Q) -> dspecP P m Q.
  Proof.
    intros H0 d s mo HP. apply (H0 d s mo HP d s mo). auto.
  Qed.

  Lemma dspecP_false {A} (m : MD A) (Q : A -> dassn) : dspecP (fun _ _ _ => False) m Q.
  Proof. intros d s mo []. Qed.

  (* ===================================================================== *)
  (** ** The live-byte logic *)
  (* ===================================================================== *)
  Definition dspecL {A} (P : dassn) (m : MD A) (Q : A -> dassn) : Prop :=
    forall d, mspecL LBUDGET (P d) (m d) (fun r => Q (fst r) (snd r)).

  Lemma dspecL_ret {A} (a : A) (P : dassn) (Q : A -> dassn) :
    (forall d s mo, P d s mo -> Q a d s mo) -> dspecL P (retD a) Q.
  Proof. intros HQ d. unfold retD. apply mspecL_ret. intros s mo HP. cbn. apply HQ. exact HP. Qed.

  Lemma dspecL_bind {A B} (m : MD A) (f : A -> MD B) (P : dassn) (Q1 : A -> dassn) (Q : B -> dassn) :
    dspecL P m Q1 -> (forall a, dspecL (Q1 a) (f a) Q) -> dspecL P (bindD m f) Q.
  Proof.
    intros Hm Hf d. unfold bindD. eapply mspecL_bind; [exact (Hm d)|]. intros [a d']. cbn. exact (Hf a d').
  Qed.

  Lemma dspecL_conseq {A} (m : MD A) (P P' : dassn) (Q Q' : A -> dassn) :
    dspecL P m Q -> (forall d s mo, P' d s mo -> P d s mo) -> (forall a d s mo, Q a d s mo -> Q' a d s mo) -> dspecL P' m Q'.
  Proof.
    intros Hm HP HQ d. eapply mspecL_conseq; [exact (Hm d)| intros s mo H0; apply HP; exact H0| intros [a d'] s mo H0; cbn in *; apply HQ; exact H0].
  Qed.
  Lemma dspecL_pre {A} (m : MD A) (P P' : dassn) (Q : A -> dassn) :
    dspecL P m Q -> (forall d s mo, P' d s mo -> P d s mo) -> dspecL P' m Q.
  Proof. intros Hm HP. eapply dspecL_conseq; eauto. Qed.
  Lemma dspecL_post {A} (m : MD A) (P : dassn) (Q Q' : A -> dassn) :
    dspecL P m Q -> (forall a d s mo, Q a d s mo -> Q' a d s mo) -> dspecL P m Q'.
  Proof. intros Hm HQ. eapply dspecL_conseq; eauto. Qed.

  Lemma dspecL_get (P : dassn) : dspecL P getD (fun d' d s mo => d' = d /\ P d s mo).
  Proof. intros d. unfold getD. apply mspecL_ret. intros s mo HP. cbn. auto. Qed.

  Lemma dspecL_put (P : dassn) (Q : unit -> dassn) (d1 : DS) :
    (forall d s mo, P d s mo -> Q tt d1 s mo) -> dspecL P (putD d1) Q.
  Proof. intros H0 d. unfold putD. apply mspecL_ret. intros s mo HP. cbn. apply (H0 d). exact HP. Qed.

  Lemma dspecL_modify (P : dassn) (Q : unit -> dassn) (f : DS -> DS) :
    (forall d s mo, P d s mo -> Q tt (f d) s mo) -> dspecL P (modifyD f) Q.
  Proof. intros H0 d. unfold modifyD. apply mspecL_ret. intros s mo HP. cbn. apply H0. exact HP. Qed.

  Lemma dspecL_pure {A} (P : dassn) (Q : A -> dassn) (f : DS -> A * DS) :
    (forall d s mo, P d s mo -> Q (fst (f d)) (snd (f d)) s mo) -> dspecL P (pureD f) Q.
  Proof. intros H0 d. unfold pureD. apply mspecL_ret. intros s mo HP. apply H0. exact HP. Qed.

  Lemma dspecL_liftP {A} (ma : Monad.M St A) (P : dassn) (P1 : DS -> assn St) (Q1 : DS -> A -> assn St) (Q : A -> dassn) :
    (forall d, mspecL LBUDGET (P1 d) ma (Q1 d)) ->
    (forall d s mo, P d s mo -> P1 d s mo) ->
    (forall d a s mo, Q1 d a s mo -> Q a d s mo) ->
    dspecL P (liftP ma) Q.
  Proof.
    intros Hm HP HQ d. unfold liftP. eapply mspecL_bind.
    - eapply mspecL_pre; [exact (Hm d)| intros s mo H0; apply HP; exact H0].
    - intros a. apply mspecL_ret. intros s mo H0. cbn. apply HQ. exact H0.
  Qed.


  (** pointwise form: the D-state an [liftP] returns is the one it was given *)
  Lemma dspecL_liftP_pt {A} (ma : Monad.M St A) (d0 : DS) (P1 : assn St) (Q1 : A -> assn St) :
    mspecL LBUDGET P1 ma Q1 -> dspecL (fun d s mo => d = d0 /\ P1 s mo) (liftP ma) (fun a d s mo => d = d0 /\ Q1 a s mo).
  Proof.
    intros Hm d s mo [-> HP]. unfold liftP, mbind. apply etwl_ebind.
    eapply etwl_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn. split; [reflexivity| exact H1].
  Qed.

  (** the unreachable leaf costs nothing in the live-byte logic *)
  Lemma dspecL_unr {A} (P : dassn) (Q : A -> dassn) : dspecL P (unrD (A:=A)) Q.
  Proof. intros d. unfold unrD. apply mspecL_munr. Qed.

  Lemma dspecL_if {A} (b : bool) (m1 m2 : MD A) (P : dassn) (Q : A -> dassn) :
    (b = true -> dspecL P m1 Q) -> (b = false -> dspecL P m2 Q) -> dspecL P (if b then m1 else m2) Q.
  Proof. intros H1 H2. destruct b; auto. Qed.

  Lemma dspecL_pointwise {A} (P : dassn) (m : MD A) (Q : A -> dassn) :
    (forall d0 s0 mo0, P d0 s0 mo0 -> dspecL (fun d s mo => d = d0 /\ s = s0 /\ mo = mo0) m Q) -> dspecL P m Q.
  Proof. intros H0 d s mo HP. apply (H0 d s mo HP d s mo). auto. Qed.
End DslLogic.

Arguments dassn St ptr T H : clear implicits.
