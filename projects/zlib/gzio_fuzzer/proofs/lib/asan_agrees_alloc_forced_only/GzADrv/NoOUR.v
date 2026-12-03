(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NoOUR — two node relations that agree off the open / unlinkat nodes give a tree with none of those
    nodes the same paths, the same progress and the same Unr-freedom

    [gnstepA] (GzAInst/GzObsA: fdfs node, forced-only step, nsafe) and [gnstepAW] (GzAInst/GzObsAW:
    the same with lps's may-fail [nstep]) agree at every node that is not an open / unlinkat ([nstep_fo_plain]).  So on
    MODEL_W's segments (GzADrv/NoOUI) (A1)'s gnstepA facts move to gnstepAW: [noOUT_tpath_agree],
    [noOUT_prog_free_agree], [noOUT_unr_free_agree]. *)

From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzA.NodeObs GzA.ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsA GzAInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.NoOUG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Definition rel_agree (R1 R2 : node -> Model -> resp -> Model -> list event -> Prop) : Prop :=
  forall n, nou_node n -> forall mo rsp mo' evs, R1 n mo rsp mo' evs <-> R2 n mo rsp mo' evs.

Lemma rel_agree_sym : forall R1 R2, rel_agree R1 R2 -> rel_agree R2 R1.
Proof. intros R1 R2 H n Hn mo rsp mo' evs. symmetry. exact (H n Hn mo rsp mo' evs). Qed.

Lemma noOUT_tpath_agree : forall R1 R2, rel_agree R1 R2 -> forall {X} (t : itree node X), noOUT t ->
  forall mo tr r mo', tpath R1 t mo tr r mo' -> tpath R2 t mo tr r mo'.
Proof.
  intros R1 R2 HA X t. induction t as [r0 | n k IH | k IH]; intros Hn mo tr r mo' H; cbn in Hn, H |- *.
  - exact H.
  - destruct Hn as [He Hk]. destruct H as (rsp & mo1 & evs & tr' & Hs & Hp & ->).
    exists rsp, mo1, evs, tr'. split; [exact (proj1 (HA n He mo rsp mo1 evs) Hs)|].
    split; [exact (IH rsp (Hk rsp) mo1 tr' r mo' Hp)| reflexivity].
  - destruct H as [bs H]. exists bs. exact (IH bs (Hn bs) mo tr r mo' H).
Qed.

Lemma noOUT_prog_free_agree : forall R1 R2, rel_agree R1 R2 -> forall {X} (t : itree node X), noOUT t ->
  forall mo, prog_free node R1 t mo -> prog_free node R2 t mo.
Proof.
  intros R1 R2 HA X t. induction t as [r0 | n k IH | k IH]; intros Hn mo H; cbn in Hn, H |- *.
  - exact I.
  - destruct Hn as [He Hk]. destruct H as [(rsp & mo1 & evs & Hs) Hall]. split.
    + exists rsp, mo1, evs. exact (proj1 (HA n He mo rsp mo1 evs) Hs).
    + intros rsp' mo' evs' Hs'. exact (IH rsp' (Hk rsp') mo' (Hall rsp' mo' evs' (proj2 (HA n He mo rsp' mo' evs') Hs'))).
  - intros bs. exact (IH bs (Hn bs) mo (H bs)).
Qed.

Lemma noOUT_unr_free_agree : forall R1 R2, rel_agree R1 R2 -> forall {X} (t : itree node (exc X)), noOUT t ->
  forall mo, unr_free node R1 t mo -> unr_free node R2 t mo.
Proof.
  intros R1 R2 HA X t Hn mo H tr mo' Hp.
  exact (H tr mo' (noOUT_tpath_agree R2 R1 (rel_agree_sym R1 R2 HA) t Hn mo tr Unr mo' Hp)).
Qed.

(** GzObsAW's [gnstepAW] agrees with [gnstepA] off the open / unlinkat nodes. *)
Lemma gnstepA_AW_agree : rel_agree gnstepA gnstepAW.
Proof.
  intros n He mo rsp mo' evs. unfold gnstepA, gnstepAW. rewrite (He mo rsp mo' evs). tauto.
Qed.
