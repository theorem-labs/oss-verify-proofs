(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.NoOUG GzADrv.NoOUI.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst.GzModelsL.
Module PDI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.

(** Unfold the head constant of the [noOUM] argument once. *)
Local Ltac red_arg := match goal with |- noOUM ?t => let t' := eval red in t in change (noOUM t') end.

Local Ltac noOU_step :=
  match goal with
  | |- noOUM (mbind _ _) => apply noOUM_bind; [| intro]
  | |- noOUM (mret _) => apply noOUM_ret
  | |- noOUM munr => apply noOUM_unr
  | |- noOUM (mpick _) => apply noOUM_pick
  | |- noOUM (if ?b then _ else _) => destruct b
  | |- noOUM (match ?x with _ => _ end) => destruct x
  | |- noOUM (let _ := _ in _) => cbv zeta
  | |- noOUM (PDI.ofree _ _) => unfold PDI.ofree
  | |- noOUM (PDI.ofresh _ _ _) => unfold PDI.ofresh
  | |- _ => solve [eauto with nou]
  end.
Local Ltac nou := repeat noOU_step.

Section Models.
Context {CE__ : Ceiling}.

Lemma noOUM_gm_d_init2 : forall lv sg, noOUM (GM.gm_d_init2 lv sg).
Proof. intros lv sg. unfold GM.gm_d_init2, PDI.gd_init2_of. nou. Qed.

Lemma noOUM_gm_d_end : forall d, noOUM (GM.gm_d_end d).
Proof. intros d. unfold GM.gm_d_end, PDI.gd_end_of. nou. Qed.

Lemma noOUM_gm_i_init2 : noOUM GM.gm_i_init2.
Proof. unfold GM.gm_i_init2. red_arg. nou. Qed.

Lemma noOUM_gm_i_end : forall i, noOUM (GM.gm_i_end i).
Proof. intros i. unfold GM.gm_i_end. red_arg. nou. Qed.

Lemma noOUM_gm_i_inflate : forall i inb ao, noOUM (GM.gm_i_inflate i inb ao).
Proof. intros i inb ao. unfold GM.gm_i_inflate. nou. Qed.

End Models.
