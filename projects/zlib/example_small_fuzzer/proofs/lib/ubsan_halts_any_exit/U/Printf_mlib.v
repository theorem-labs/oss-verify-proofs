(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: files of asan_halts_any_exit are loaded in place of their namesakes in
   ubsan_halts_any_exit; 5 lemmas that no proof uses are taken out; some files that nothing here uses are no longer
   loaded. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require MState Mem Exec ITree Nodes.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Mem OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Exec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Nodes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Section ImplLaws.
  Variable segs : list Segment.
  Context {node : Type}.
  Variable atn : node -> machine_state -> Prop.

  Local Notation impl := (ITree.impl segs atn).
  Local Notation bind := (ITree.bind node).

  Lemma impl_bind_ext : forall {A B} (t : itree node A) (f g : A -> itree node B) Q ms,
    (forall r ms', impl (f r) Q ms' -> impl (g r) Q ms') ->
    impl (bind t f) Q ms -> impl (bind t g) Q ms.
  Proof.
    induction t as [r|n k IH]; intros f g Q ms Hfg H; cbn [bind] in *.
    - apply Hfg. exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. eapply IH; [exact Hfg | apply Hk].
  Qed.

  Lemma impl_bind_assoc : forall {A B C} (t : itree node A) (f : A -> itree node B) (g : B -> itree node C) Q ms,
    impl (bind t (fun x => bind (f x) g)) Q ms -> impl (bind (bind t f) g) Q ms.
  Proof.
    induction t as [r|n k IH]; intros f g Q ms H; cbn [bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
  Qed.

  Lemma impl_bind_assoc_rev : forall {A B C} (t : itree node A) (f : A -> itree node B) (g : B -> itree node C) Q ms,
    impl (bind (bind t f) g) Q ms -> impl (bind t (fun x => bind (f x) g)) Q ms.
  Proof.
    induction t as [r|n k IH]; intros f g Q ms H; cbn [bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
  Qed.

  Inductive teq {A} : itree node A -> itree node A -> Prop :=
  | teq_ret : forall r, teq (Ret r) (Ret r)
  | teq_vis : forall n k k', (forall x, teq (k x) (k' x)) -> teq (Vis n k) (Vis n k').

End ImplLaws.

Section MonadLaws.
  Variable segs : list Segment.
  Context {St : Type}.
  Local Notation implM := (Monad.implM segs).
  Local Open Scope mspec_scope.

  Lemma implM_assoc : forall {A B C} (a : M St A) (b : A -> M St B) (k : B -> M St C) s Q ms,
    implM (mbind a (fun x => mbind (b x) k)) s Q ms -> implM (mbind (mbind a b) k) s Q ms.
  Proof.
    intros A B C a b k s Q ms H. unfold Monad.implM, mbind, ebind in *.
    apply impl_bind_assoc.
    eapply impl_bind_ext; [|exact H]. cbn. intros [|[x s1]] ms' Hx; cbn in *.
    - exact Hx.
    - exact Hx.
  Qed.

  Lemma implM_assoc_rev : forall {A B C} (a : M St A) (b : A -> M St B) (k : B -> M St C) s Q ms,
    implM (mbind (mbind a b) k) s Q ms -> implM (mbind a (fun x => mbind (b x) k)) s Q ms.
  Proof.
    intros A B C a b k s Q ms H. unfold Monad.implM, mbind, ebind in *.
    apply impl_bind_assoc_rev in H.
    eapply impl_bind_ext; [|exact H]. cbn. intros [|[x s1]] ms' Hx; cbn in *.
    - exact Hx.
    - exact Hx.
  Qed.

  Lemma implM_ret_l : forall {A B} (v : A) (k : A -> M St B) s Q ms,
    implM (k v) s Q ms -> implM (mbind (mret v) k) s Q ms.
  Proof. intros. exact H. Qed.

  Lemma implM_ret_l_rev : forall {A B} (v : A) (k : A -> M St B) s Q ms,
    implM (mbind (mret v) k) s Q ms -> implM (k v) s Q ms.
  Proof. intros. exact H. Qed.

  Lemma implM_unr_l : forall {A B} (k : A -> M St B) s Q ms, implM (mbind munr k) s Q ms.
  Proof. intros. apply implM_unr. Qed.

  Lemma implM_bind_ext : forall {A B} (a : M St A) (f g : A -> M St B) s Q ms,
    (forall x s' ms', implM (f x) s' Q ms' -> implM (g x) s' Q ms') ->
    implM (mbind a f) s Q ms -> implM (mbind a g) s Q ms.
  Proof.
    intros A B a f g s Q ms Hfg H. unfold Monad.implM, mbind, ebind in *.
    eapply impl_bind_ext; [|exact H]. intros [|[x s1]] ms' Hx; cbn in *; [exact Hx|].
    apply Hfg. exact Hx.
  Qed.

End MonadLaws.

Ltac massoc :=
  repeat lazymatch goal with
  | |- Monad.implM _ (mbind (mbind _ _) _) _ _ _ => apply implM_assoc
  | |- Monad.implM _ (mbind (mret _) _) _ _ _ => apply implM_ret_l
  end.
