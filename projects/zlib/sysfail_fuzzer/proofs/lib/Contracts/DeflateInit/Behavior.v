(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Request Total Allocate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZWant.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Definition bad i :=
  Deflate.di_bad (compression i) Z_DEFLATED (window i) (memory_level i) (strategy i).
Definition error code := ((None : option deflate_state),
  zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) code).

Lemma invalid i e : bad i = true ->
  evaluates (model i) e (error Z_STREAM_ERROR) (Schedule.initial e).
Proof.
  unfold bad, evaluates, model, Deflate.deflateInit2_m. intro H. rewrite H. reflexivity.
Qed.

Lemma denial i e : bad i = false -> denied e = true ->
  evaluates (model i) e (error Z_MEM_ERROR) (consumed e (ZD (tick e))).
Proof.
  unfold bad, denied. intros Good Denied. unfold evaluates, model, Deflate.deflateInit2_m.
  rewrite Good. unfold Deflate.dinit_body, sbind, Schedule.initial.
  cbn [hooksD zalloc zg_tick zg_sched32 zg_cfg]. rewrite Denied. reflexivity.
Qed.

Lemma deflate_init i : completes (DeflateInit.Spec.model i).
Proof. unfold DeflateInit.Spec.model. eapply allocating. apply ZWant.deflateInit2_runN. Qed.

Definition implementation := Total.implementation DeflateInit.Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Total.linked providers i (deflate_init i).
