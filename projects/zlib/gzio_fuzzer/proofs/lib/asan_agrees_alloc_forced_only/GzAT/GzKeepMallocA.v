(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzKeepMallocA — gzopen_okA / gzopen_okAW's KEEP_MALLOC at both instances

    The model's malloc (GzInst/GzSt's [g_malloc]: Spec/Prog's [raw_malloc] through [lift], then [pick_z]) issues only
    the allocator's memory nodes (brk, mmap, munmap, mprotect: Spec/Prog's [ev_step]), none of them an fd / fs node
    (GzA/NodeObs' [fdfs_node] is false on each).  Both instance relations step only fd / fs nodes (GzAInst/GzObsA's
    [gnstepA] and GzObsAW's [gnstepAW] carry [fdfs_node n = true]), so a path of malloc's tree at either relation
    reaches no node: the model is the same at its end, and in particular [obsF] holds.
    - [memonly t]: every node of [t] reachable before a node is a non-fd/fs node ([tpath_memonly]: such a tree's path
      at a relation of fd / fs nodes keeps the model);
    - [memonlyM_g_malloc]: malloc's tree is [memonly] from every state;
    - [keep_malloc_A] / [keep_malloc_AW]: KEEP_MALLOC at gnstepA / gnstepAW for any gz_ops whose [gmalloc] is
      [g_malloc] by conversion (GzSt's [gzops]). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad STree Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require NodeObs GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzObsA GzObsAW.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(** A tree whose first reachable node, on every pick, is a non-fd/fs node (or which returns before any). *)
Fixpoint memonly {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n _ => NodeObs.fdfs_node n = false
  | Pick k => forall bs, memonly (k bs)
  end.

Lemma memonly_bind : forall {A B} (t : itree node A) (f : A -> itree node B),
  memonly t -> (forall a, memonly (f a)) -> memonly (bind node t f).
Proof.
  intros A B t; induction t as [r|n k IH|k IH]; cbn; intros f Ht Hf; [exact (Hf r)| exact Ht|].
  intros bs. exact (IH bs f (Ht bs) Hf).
Qed.

(** At a relation that steps only fd / fs nodes, a [memonly] tree's path keeps the model. *)
Lemma tpath_memonly : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop),
  (forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> NodeObs.fdfs_node n = true) ->
  forall {R} (t : itree node R) mo tr r mo', memonly t -> tpath nstep t mo tr r mo' -> mo' = mo.
Proof.
  intros nstep HF R t; induction t as [r0|n k IH|k IH]; cbn; intros mo tr r mo' M P.
  - destruct P as (_ & -> & _). reflexivity.
  - destruct P as (rsp & mo1 & evs & tr' & S & _ & _). rewrite (HF _ _ _ _ _ S) in M. discriminate M.
  - destruct P as (bs & P). exact (IH bs mo tr r mo' (M bs) P).
Qed.

Section MemM.
Context {St : Type}.

Definition memonlyM {A} (m : M St A) : Prop := forall s, memonly (m s).

Lemma memonlyM_ret : forall {A} (a : A), memonlyM (mret a).
Proof. intros A a s. exact I. Qed.

Lemma memonlyM_unr : forall {A}, memonlyM (A := A) munr.
Proof. intros A s. exact I. Qed.

Lemma memonlyM_get : memonlyM mget.
Proof. intros s. exact I. Qed.

Lemma memonlyM_upd : forall f, memonlyM (mupd f).
Proof. intros f s. exact I. Qed.

Lemma memonlyM_put : forall s', memonlyM (mput s').
Proof. intros s' s. exact I. Qed.

Lemma memonlyM_pick : forall n, memonlyM (mpick n).
Proof. intros n s. cbn. intros bs. exact I. Qed.

Lemma memonlyM_sys : forall {A} n (dec : resp -> option A), NodeObs.fdfs_node n = false -> memonlyM (msys n dec).
Proof. intros A n dec H s. exact H. Qed.

Lemma memonlyM_bind : forall {A B} (m : M St A) (f : A -> M St B),
  memonlyM m -> (forall a, memonlyM (f a)) -> memonlyM (mbind m f).
Proof.
  intros A B m f Hm Hf s. unfold mbind, ebind. apply memonly_bind; [apply Hm|].
  intros r. destruct r as [|p]; cbn; [exact I| apply Hf].
Qed.

End MemM.

Local Ltac mo_step :=
  repeat first [ progress cbn beta iota
               | apply memonlyM_ret | apply memonlyM_unr | apply memonlyM_get | apply memonlyM_upd
               | apply memonlyM_put | apply memonlyM_pick
               | (apply memonlyM_sys; reflexivity)
               | (apply memonlyM_bind; [| intros ?])
               | match goal with |- memonlyM (match ?x with _ => _ end) => destruct x end
               | match goal with |- memonlyM (if ?b then _ else _) => destruct b end ].

Section WithCE.
Context {CE__ : Ceiling}.

Lemma memonlyM_ev_step : forall e, memonlyM (ev_step e).
Proof. intros e. destruct e; cbn [ev_step]; mo_step. Qed.

Lemma memonlyM_membed : forall {R} (t : stree _ _ R), memonlyM (membed t).
Proof.
  intros R t. induction t as [r|e k IH]; cbn [membed]; [apply memonlyM_ret|].
  apply memonlyM_bind; [apply memonlyM_ev_step| intros z; apply IH].
Qed.

Lemma memonlyM_raw_malloc : forall n, memonlyM (raw_malloc n).
Proof.
  intros n. unfold raw_malloc.
  repeat first [ progress cbn beta iota
               | apply memonlyM_membed | apply memonlyM_ret | apply memonlyM_get | apply memonlyM_upd
               | (apply memonlyM_bind; [| intros ?])
               | match goal with |- memonlyM (match ?x with _ => _ end) => destruct x end ].
Qed.

Lemma memonlyM_lift : forall {A} (c : M PState A), memonlyM c -> memonlyM (lift c).
Proof.
  intros A c Hc s. unfold lift, ebind. apply memonly_bind; [apply Hc|].
  intros r. destruct r; cbn; exact I.
Qed.

Lemma memonlyM_g_malloc : forall n, memonlyM (g_malloc n).
Proof.
  intros n. unfold g_malloc. apply memonlyM_bind; [apply memonlyM_lift, memonlyM_raw_malloc|].
  intros r. destruct r; cbn beta iota; [| apply memonlyM_ret]. unfold pick_z. mo_step.
Qed.

(** KEEP_MALLOC at a relation of fd / fs nodes. *)
Lemma keep_malloc_gen : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop),
  (forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> NodeObs.fdfs_node n = true) ->
  forall n s mo tr r mo', tpath nstep (g_malloc n s) mo tr r mo' -> GzContractsA.obsF mo mo'.
Proof.
  intros nstep HF n s mo tr r mo' P.
  rewrite (tpath_memonly nstep HF (g_malloc n s) mo tr r mo' (memonlyM_g_malloc n s) P).
  split; reflexivity.
Qed.

Lemma keep_malloc_A : forall n s mo tr r mo', tpath GzObsA.gnstepA (g_malloc n s) mo tr r mo' ->
  GzContractsA.obsF mo mo'.
Proof. apply keep_malloc_gen. intros n mo rsp mo' evs H. exact (proj1 H). Qed.

Lemma keep_malloc_AW : forall n s mo tr r mo', tpath GzAInst.GzObsAW.gnstepAW (g_malloc n s) mo tr r mo' ->
  GzA.GzContractsA.obsF mo mo'.
Proof. apply keep_malloc_gen. intros n mo rsp mo' evs H. exact (proj1 H). Qed.


End WithCE.
