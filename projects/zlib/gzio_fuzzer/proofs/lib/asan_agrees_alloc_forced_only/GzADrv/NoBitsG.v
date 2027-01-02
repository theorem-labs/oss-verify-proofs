(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NoBitsG — a model action with no refusable node follows every word without reading a bit


    GzA/WPathA's [wpathA] reads a word's bit only at a node lps may refuse ([GzH/GzioNodesMF.fs_refusable]: an open,
    an open with flags, an unlinkat).  An itree none of whose nodes is ever refusable ([nouT]) follows any word and
    leaves it whole ([nouT_wpathA]); on the monad, [nouM] holds of [mret], [munr], [mget], [mput], [mupd], [mpick],
    of [msys n] at a node that is never refusable, and is kept by [mbind]. *)

From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import WPathA.
Import ListNotations.
Import ITree.Exc.

(** No node of the tree is ever refusable. *)
Fixpoint nouT {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => (forall mo, fs_refusable n mo = false) /\ forall x, nouT (k x)
  | Pick k => forall bs, nouT (k bs)
  end.

Lemma nouT_wpathA : forall gnstep {R} (t : itree node R), nouT t ->
  forall mo tr r mo', tpath gnstep t mo tr r mo' -> forall w, wpathA gnstep t mo w tr r mo' w.
Proof.
  intros gnstep R t. induction t as [r0 | n k IH | k IH]; intros Hn mo tr r mo' H w; cbn in Hn, H |- *.
  - destruct H as (E1 & E2 & E3). repeat split; assumption.
  - destruct Hn as [Hr Hk]. destruct H as (rsp & mo1 & evs & tr' & Hs & Hp & ->).
    exists rsp, mo1, evs, tr'. split; [exact Hs|]. split; [reflexivity|].
    rewrite (Hr mo). exact (IH rsp (Hk rsp) mo1 tr' r mo' Hp w).
  - destruct H as [bs H]. exists bs. exact (IH bs (Hn bs) mo tr r mo' H w).
Qed.

Lemma nouT_bind : forall {A B} (t : itree node A) (f : A -> itree node B),
  nouT t -> (forall a, nouT (f a)) -> nouT (@bind _ _ _ t f).
Proof.
  intros A B t f. induction t as [r0 | n k IH | k IH]; intros Ht Hf; cbn in Ht |- *.
  - exact (Hf r0).
  - destruct Ht as [Hr Hk]. split; [exact Hr| intros x; exact (IH x (Hk x) Hf)].
  - intros bs. exact (IH bs (Ht bs) Hf).
Qed.

Section NouM.
Context {St : Type}.

Definition nouM {A} (m : Monad.M St A) : Prop := forall s, nouT (m s).

Lemma nouM_ret : forall {A} (a : A), nouM (mret a).
Proof. intros A a s. exact I. Qed.

Lemma nouM_unr : forall {A}, nouM (A := A) munr.
Proof. intros A s. exact I. Qed.

Lemma nouM_get : nouM mget.
Proof. intros s. exact I. Qed.

Lemma nouM_put : forall s', nouM (mput s').
Proof. intros s' s. exact I. Qed.

Lemma nouM_upd : forall f, nouM (mupd f).
Proof. intros f s. exact I. Qed.

Lemma nouM_pick : forall n, nouM (mpick n).
Proof. intros n s bs. exact I. Qed.

Lemma nouM_bind : forall {A B} (m : Monad.M St A) (f : A -> Monad.M St B),
  nouM m -> (forall a, nouM (f a)) -> nouM (mbind m f).
Proof.
  intros A B m f Hm Hf s. unfold mbind, ebind. apply nouT_bind; [exact (Hm s)|].
  intros [|[a s']]; cbn; [exact I| exact (Hf a s')].
Qed.

Lemma nouM_sys : forall {A} n (dec : resp -> option A), (forall mo, fs_refusable n mo = false) -> nouM (msys n dec).
Proof.
  intros A n dec Hn s. unfold msys, enode. cbn. split; [exact Hn|].
  intros x. destruct (dec x); exact I.
Qed.

End NouM.
