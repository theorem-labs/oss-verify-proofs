(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_DResetBr14.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require DeflateReset14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWB Require Import WA_RKeep.
Open Scope Z_scope.

Lemma set_gzhead_id : forall Y, ds_gzhead Y = 0 -> set_gzhead Y 0 = Y.
Proof. intros Y H. destruct Y. cbn in H. subst. reflexivity. Qed.

Lemma gzhead_LM_reset : forall s, ds_gzhead (LM (tr_init (RK0 (rk_wrap s)))) = ds_gzhead s.
Proof.
  intros s. unfold rk_wrap. destruct (ds_wrap s <? 0); cbv beta iota zeta delta -[arr_fill arr_set]; reflexivity.
Qed.

Lemma dreset14_as_131 : forall s, deflateStateCheck s = false -> ds_gzhead s = 0 ->
  set_matches (LM (rk14 (rk_wrap s))) 0 = LM (tr_init (RK0 (rk_wrap s))).
Proof.
  intros s C G.
  pose proof (DeflateReset14.deflateReset14_eq_any s C) as E1.
  rewrite DeflateReset14.deflateReset14_eq, (DReset.deflateReset_eq_any s C) in E1.
  (* f_equal fst, not injection: injection unfolds both 65-field records *)
  apply (f_equal fst) in E1.
  cbv beta iota zeta delta [fst] in E1. rewrite Z.eqb_refl in E1. cbv beta iota delta [fst] in E1.
  change (DeflateReset14.rk_wrap14 s) with (rk_wrap s) in E1.
  change (DReset.rk_wrap s) with (rk_wrap s) in E1.
  rewrite <- E1. apply set_gzhead_id. rewrite gzhead_LM_reset. exact G.
Qed.
