(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NoOUG — a model action that issues no open and no unlinkat runs the same at lps's may-fail relation as
    at the forced-only one

    Only the open / open-with-flags / unlinkat nodes have injected errnos ([GzH/GzioNodesFO.fs_node_errnos]); at every
    other node [nstep_fo] is [nstep] ([nstep_fo_plain]).  So a path of a tree with none of those nodes ([noOUT]) at
    any relation within [nstep] is a path at [nstep_fo] ([noOUT_fo]), and (A1)'s forced-only rows apply to it.  On the
    monad, [noOUM] holds of [mret], [munr], [mget], [mput], [mupd], [mpick], of [msys n] at such a node, and is kept by
    [mbind]. *)

From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodesMF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

(** a node at which [nstep_fo] is [nstep].  That is every node with no injected
    errno ([nstep_fo_plain]) and the two write nodes: they inject ENOMEM on ([fs_node_errnos]) but each
    has exactly one answer ([GzioNodesMF.mf_writef_det], [mf_writer_det]), so none of their answers is a
    spurious refusal. *)
Definition nou_node (n : node) : Prop :=
  forall mo rsp mo' evs, nstep_fo n mo rsp mo' evs <-> nstep n mo rsp mo' evs.

Lemma nou_node_plain : forall n, fs_node_errnos n = None -> nou_node n.
Proof. intros n Hn mo rsp mo' evs. exact (nstep_fo_plain n mo rsp mo' evs Hn). Qed.

Lemma nou_node_writef : forall fd bs, nou_node (NWriteF fd bs).
Proof.
  intros fd bs mo rsp mo' evs. unfold nstep_fo, fs_spurious. cbn [fs_node_errnos].
  split; [intros [H _]; exact H|].
  intros H. split; [exact H|]. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2).
  rewrite (mf_writef_det _ _ _ _ _ _ _ _ _ H H2) in Hr. congruence.
Qed.

Lemma nou_node_writer : forall fd k, nou_node (NWriteR fd k).
Proof.
  intros fd k mo rsp mo' evs. unfold nstep_fo, fs_spurious. cbn [fs_node_errnos].
  split; [intros [H _]; exact H|].
  intros H. split; [exact H|]. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2).
  rewrite (mf_writer_det _ _ _ _ _ _ _ _ _ H H2) in Hr. congruence.
Qed.

(** No node of the tree is an open or an unlinkat. *)
Fixpoint noOUT {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => nou_node n /\ forall x, noOUT (k x)
  | Pick k => forall bs, noOUT (k bs)
  end.


Lemma noOUT_bind : forall {A B} (t : itree node A) (f : A -> itree node B),
  noOUT t -> (forall a, noOUT (f a)) -> noOUT (@bind _ _ _ t f).
Proof.
  intros A B t f. induction t as [r0 | n k IH | k IH]; intros Ht Hf; cbn in Ht |- *.
  - exact (Hf r0).
  - destruct Ht as [Hr Hk]. split; [exact Hr| intros x; exact (IH x (Hk x) Hf)].
  - intros bs. exact (IH bs (Ht bs) Hf).
Qed.

Section NouM.
Context {St : Type}.

Definition noOUM {A} (m : Monad.M St A) : Prop := forall s, noOUT (m s).

Lemma noOUM_ret : forall {A} (a : A), noOUM (mret a).
Proof. intros A a s. exact I. Qed.

Lemma noOUM_unr : forall {A}, noOUM (A := A) munr.
Proof. intros A s. exact I. Qed.

Lemma noOUM_get : noOUM mget.
Proof. intros s. exact I. Qed.

Lemma noOUM_put : forall s', noOUM (mput s').
Proof. intros s' s. exact I. Qed.

Lemma noOUM_upd : forall f, noOUM (mupd f).
Proof. intros f s. exact I. Qed.

Lemma noOUM_pick : forall n, noOUM (mpick n).
Proof. intros n s bs. exact I. Qed.

Lemma noOUM_bind : forall {A B} (m : Monad.M St A) (f : A -> Monad.M St B),
  noOUM m -> (forall a, noOUM (f a)) -> noOUM (mbind m f).
Proof.
  intros A B m f Hm Hf s. unfold mbind, ebind. apply noOUT_bind; [exact (Hm s)|].
  intros [|[a s']]; cbn; [exact I| exact (Hf a s')].
Qed.

Lemma noOUM_sys : forall {A} n (dec : resp -> option A), nou_node n -> noOUM (msys n dec).
Proof.
  intros A n dec Hn s. unfold msys, enode. cbn. split; [exact Hn|].
  intros x. destruct (dec x); exact I.
Qed.

End NouM.
