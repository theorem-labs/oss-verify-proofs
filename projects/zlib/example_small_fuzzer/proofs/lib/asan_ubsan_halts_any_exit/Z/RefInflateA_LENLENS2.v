
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateArmLib3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Lemma u16_order : tab_u16 order_a 19 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order_lt19 : forall i, 0 <= i < 19 -> 0 <= arr_get order_a i < 19.
Proof.
  intros i Hi.
  assert (H : forallb (fun j => (0 <=? arr_get order_a (Z.of_nat j)) && (arr_get order_a (Z.of_nat j) <? 19)) (seq 0 19) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia.
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma ll_s_facts : forall s h,
  is_have (ll_s s h) = wrap32 (is_have s + 1) /\ is_ncode (ll_s s h) = is_ncode s /\ is_mode (ll_s s h) = is_mode s
  /\ is_window (ll_s s h) = is_window s /\ is_window_blk (ll_s s h) = is_window_blk s /\ is_wsize (ll_s s h) = is_wsize s
  /\ is_self_blk (ll_s s h) = is_self_blk s /\ is_wbits (ll_s s h) = is_wbits s
  /\ ll_s s h = iset_have (iset_lens s (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv h 3)))) (wrap32 (is_have s + 1)).
Proof. intros. repeat split; reflexivity. Qed.
Lemma ll_r_facts : forall r,
  ir_next (ll_r r) = ir_next r /\ ir_have (ll_r r) = ir_have r /\ ir_put (ll_r r) = ir_put r /\ ir_left (ll_r r) = ir_left r
  /\ ir_hold (ll_r r) = Z.shiftr (ir_hold r) 3 /\ ir_bits (ll_r r) = wrap32 (ir_bits r - 3)
  /\ ir_in (ll_r r) = ir_in r /\ ir_out (ll_r r) = ir_out r /\ ir_ret (ll_r r) = ir_ret r.
Proof. intros. repeat split; reflexivity. Qed.

Lemma iwf_set_lens : forall st a, arr_len a = 320 -> (forall i, 0 <= i < 320 -> 0 <= arr_get a i < 2 ^ 16) -> iwf st -> iwf (iset_lens st a).
Proof.
  intros st a Hl Hb H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len] in *.
  decompose [and] H. repeat apply conj; first [assumption | lia].
Qed.
Lemma iwf_set_have : forall st v, 0 <= v < 2 ^ 32 -> iwf st -> iwf (iset_have st v).
Proof. intros st v Hv H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len] in *. decompose [and] H. repeat apply conj; first [assumption | lia]. Qed.

Lemma wrap16_bits3 : forall h, 0 <= h -> wrap16 (BITSv h 3) = h mod 2 ^ 3.
Proof.
  intros h Hh. rewrite BITSv_land by lia. unfold wrap16. rewrite Z.land_ones by lia.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small.
  pose proof (Z.mod_pos_bound h (2 ^ 3) ltac:(lia)). lia.
Qed.

Lemma ll_s_iwf : forall s h, 0 <= h -> 0 <= is_have s < 19 -> iwf s -> iwf (ll_s s h).
Proof.
  intros s h Hh Hhv Hwf. unfold ll_s.
  pose proof (iwf_x s Hwf) as X. unfold iwfx in X.
  destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Xll & _ & _ & Xlb & _).
  apply iwf_set_have; [rewrite wrap32_id by lia; lia|].
  apply iwf_set_lens; [rewrite arr_len_set; exact Xll | | exact Hwf].
  intros i Hi. rewrite arr_get_set. destruct ((arr_get order_a (is_have s) =? i) && _); [| apply Xlb; exact Hi].
  rewrite wrap16_bits3 by lia. pose proof (Z.mod_pos_bound h (2 ^ 3) ltac:(lia)). lia.
Qed.

Lemma lenlens_while1_stop : forall k s c r, is_ncode s <= is_have s -> lenlens_while1 k (mkW s c r) = ARun tt (mkW s c r).
Proof.
  intros k s c r H. destruct k; [reflexivity|]. rewrite lenlens_while1_S. rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

Section LL1.
End LL1.
