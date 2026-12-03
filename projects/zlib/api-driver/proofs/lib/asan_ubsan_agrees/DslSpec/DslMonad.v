(* [comment removed for export]





















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
(* [comment removed for export]

 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad STree Malloc Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition MD (St ptr T H A : Type) : Type := dstate ptr T H -> Monad.M St (A * dstate ptr T H).

Section MD.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (MD St ptr T H).

  Definition retD {A} (a : A) : MD A := fun d => mret (a, d).
  Definition bindD {A B} (m : MD A) (f : A -> MD B) : MD B :=
    fun d => mbind (m d) (fun p => f (fst p) (snd p)).
  Definition getD : MD (dstate ptr T H) := fun d => mret (d, d).
  Definition putD (d' : dstate ptr T H) : MD unit := fun _ => mret (tt, d').
  Definition modifyD (f : dstate ptr T H -> dstate ptr T H) : MD unit := fun d => mret (tt, f d).
  (** an action of the underlying program monad (raw_malloc, raw_free, the stdio model, a syscall node) *)
  Definition liftP {A} (m : Monad.M St A) : MD A := fun d => mbind m (fun a => mret (a, d)).
  (** the unreachable leaf (Spec/Monad [munr]): a refused allocation, an exhausted fuel bound that provably suffices *)
  Definition unrD {A} : MD A := fun _ => munr.
  (** a pure state-monad step given as a function (the shape every kit primitive has) *)
  Definition pureD {A} (f : dstate ptr T H -> A * dstate ptr T H) : MD A := fun d => mret (f d).

  (** ** Computation rules (definitional) *)
  Lemma bindD_unfold {A B} (m : MD A) (f : A -> MD B) d :
    bindD m f d = mbind (m d) (fun p => f (fst p) (snd p)).
  Proof. reflexivity. Qed.
  Lemma bindD_retD {A B} (a : A) (f : A -> MD B) d : bindD (retD a) f d = f a d.
  Proof. reflexivity. Qed.
  Lemma liftP_ret {A} (a : A) d : liftP (mret a) d = mret (a, d).
  Proof. reflexivity. Qed.

  (** ** Machine-level composition, restated for [MD] (thin wrappers over Spec/Monad) *)
  Section Machine.
    Variable segs : list Segment.

    Lemma implMD_ret : forall {A} (a : A) d s (Q : A * dstate ptr T H -> St -> machine_state -> Prop) ms,
      evt segs (Q (a, d) s) ms -> implM segs (retD a d) s Q ms.
    Proof. intros. unfold retD. apply implM_ret. exact H0. Qed.

    Lemma implMD_bind : forall {A B} (m : MD A) (f : A -> MD B) d s
        (Q1 : A * dstate ptr T H -> St -> machine_state -> Prop) Q ms,
      implM segs (m d) s Q1 ms ->
      (forall a d' s' ms', Q1 (a, d') s' ms' -> implM segs (f a d') s' Q ms') ->
      implM segs (bindD m f d) s Q ms.
    Proof.
      intros A B m f d s Q1 Q ms Hm Hf. unfold bindD. eapply implM_bind; [exact Hm|].
      intros [a d'] s' ms' H1. cbn. apply Hf. exact H1.
    Qed.

    Lemma implMD_liftP : forall {A} (m : Monad.M St A) d s (Q1 : A -> St -> machine_state -> Prop) Q ms,
      implM segs m s Q1 ms ->
      (forall a s' ms', Q1 a s' ms' -> evt segs (Q (a, d) s') ms') ->
      implM segs (liftP m d) s Q ms.
    Proof.
      intros A m d s Q1 Q ms Hm HQ. unfold liftP. eapply implM_bind; [exact Hm|].
      intros a s' ms' H1. apply implM_ret. apply HQ. exact H1.
    Qed.

    Lemma implMD_modify : forall f d s (Q : unit * dstate ptr T H -> St -> machine_state -> Prop) ms,
      evt segs (Q (tt, f d) s) ms -> implM segs (modifyD f d) s Q ms.
    Proof. intros. unfold modifyD. apply implM_ret. exact H0. Qed.

    Lemma implMD_get : forall d s (Q : dstate ptr T H * dstate ptr T H -> St -> machine_state -> Prop) ms,
      evt segs (Q (d, d) s) ms -> implM segs (getD d) s Q ms.
    Proof. intros. unfold getD. apply implM_ret. exact H0. Qed.

    Lemma implMD_pure : forall {A} (f : dstate ptr T H -> A * dstate ptr T H) d s (Q : A * dstate ptr T H -> St -> machine_state -> Prop) ms,
      evt segs (Q (f d) s) ms -> implM segs (pureD f d) s Q ms.
    Proof. intros. unfold pureD. apply implM_ret. destruct (f d). exact H0. Qed.

    Lemma implMD_unr : forall {A} d s (Q : A * dstate ptr T H -> St -> machine_state -> Prop) ms,
      implM segs (unrD d) s Q ms.
    Proof. intros. unfold unrD. apply implM_unr. Qed.

    Lemma implMD_mono : forall {A} (m : MD A) d s (Q Q' : A * dstate ptr T H -> St -> machine_state -> Prop) ms,
      implM segs (m d) s Q ms -> (forall p s' ms', Q p s' ms' -> Q' p s' ms') -> implM segs (m d) s Q' ms.
    Proof. intros A m d s Q Q' ms H1 H2. eapply implM_mono; eauto. Qed.
  End Machine.
End MD.

Arguments MD St ptr T H A : clear implicits.

Declare Scope dmd_scope.
Notation "x <- m ;; k" := (bindD m (fun x => k)) (at level 100, m at next level, right associativity) : dmd_scope.
Notation "m ;;; k" := (bindD m (fun _ => k)) (at level 100, right associativity) : dmd_scope.
Notation "' p <- m ;; k" := (bindD m (fun x => let 'p := x in k)) (at level 100, p pattern, m at next level, right associativity) : dmd_scope.
