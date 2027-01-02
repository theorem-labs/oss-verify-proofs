(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_EXTRA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_LEN1.
Module RefInflateA_LEN1 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LEN1.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Ltac lreg_in := cbn; repeat (first [ left; reflexivity | right ]).

(* [comment removed for export] *)
Definition i2f (last h : Z) : Z := code_val last + h mod 2 ^ (code_op last + code_bits last) / 2 ^ code_bits last.

Lemma i2f_eq : forall last h, 0 <= h -> code_op last + code_bits last <= 32 -> dec_idx2 last h = i2f last h.
Proof.
  intros last h Hh Hk. unfold dec_idx2, i2f. pose proof (code_bits_range last). pose proof (code_op_range last).
  rewrite BITSv_mod by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite (Z.add_comm (code_bits last) (code_op last)). reflexivity.
Qed.

Lemma i2f_range : forall last h, code_op last <= 15 -> 0 <= i2f last h - code_val last < 2 ^ 15 /\ 0 <= i2f last h < 2 ^ 17.
Proof.
  intros last h Hlo. unfold i2f. pose proof (code_bits_range last) as Hb. pose proof (code_op_range last) as Ho. pose proof (code_val_range last) as Hv.
  set (k := code_op last + code_bits last). set (lb := code_bits last) in *.
  pose proof (Z.mod_pos_bound h (2 ^ k) ltac:(apply Z.pow_pos_nonneg; lia)) as Hm.
  assert (Hq : 0 <= h mod 2 ^ k / 2 ^ lb < 2 ^ (k - lb)).
  { pose proof (Z.pow_pos_nonneg 2 lb ltac:(lia) ltac:(lia)). split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (lb + (k - lb)) with k by lia. lia. }
  assert (2 ^ (k - lb) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in *. change (2 ^ 17) with 131072. lia.
Qed.

Lemma n2_eq : forall last h2, dec_need2 last h2 = code_bits h2 + code_bits last.
Proof.
  intros last h2. unfold dec_need2. pose proof (code_bits_range last). pose proof (code_bits_range h2).
  rewrite wrap32_id by lia. lia.
Qed.

Lemma szwrap32_of_mod : forall x, szwrap 32 (x mod 2 ^ 32) = szwrap 32 x.
Proof. intros x. unfold szwrap. rewrite Zplus_mod_idemp_l. reflexivity. Qed.

Lemma iwf_set_extra : forall st v, 0 <= v < 2 ^ 32 -> iwf st -> iwf (iset_extra st v).
Proof.
  intros st v Hv H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len HEAD SYNC] in *.
  decompose [and] H. repeat apply conj; first [assumption | lia].
Qed.

Lemma ddrop_facts : forall r n,
  ir_next (ddrop r n) = ir_next r /\ ir_have (ddrop r n) = ir_have r /\ ir_put (ddrop r n) = ir_put r /\ ir_left (ddrop r n) = ir_left r
  /\ ir_hold (ddrop r n) = Z.shiftr (ir_hold r) n /\ ir_bits (ddrop r n) = wrap32 (ir_bits r - n)
  /\ ir_in (ddrop r n) = ir_in r /\ ir_out (ddrop r n) = ir_out r /\ ir_ret (ddrop r n) = ir_ret r.
Proof. intros r n. unfold ddrop. destruct r; cbn; repeat split; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dt_s_facts : forall s B val ext,
  is_mode (dt_s s B val ext) = DISTEXT /\ is_extra (dt_s s B val ext) = ext /\ is_flags (dt_s s B val ext) = is_flags s
  /\ is_wrap (dt_s s B val ext) = is_wrap s /\ is_check (dt_s s B val ext) = is_check s
  /\ is_lens (dt_s s B val ext) = is_lens s /\ is_work (dt_s s B val ext) = is_work s /\ is_codes (dt_s s B val ext) = is_codes s
  /\ is_window (dt_s s B val ext) = is_window s /\ is_window_blk (dt_s s B val ext) = is_window_blk s
  /\ is_wsize (dt_s s B val ext) = is_wsize s /\ is_self_blk (dt_s s B val ext) = is_self_blk s /\ is_wbits (dt_s s B val ext) = is_wbits s.
Proof. intros. unfold dt_s. repeat split; reflexivity. Qed.

Lemma dt_s_iwf : forall s B val ext, - 2 ^ 31 <= B < 2 ^ 31 -> 0 <= val < 2 ^ 32 -> 0 <= ext < 2 ^ 32 -> iwf s -> iwf (dt_s s B val ext).
Proof.
  intros s B val ext HB Hv He H. unfold dt_s. apply iwf_set_mode; [cbv; split; discriminate|].
  apply iwf_set_extra; [exact He|]. apply iwf_set_offset; [exact Hv|]. apply iwf_set_back; [exact HB | exact H].
Qed.

Lemma land15_mod : forall a, Z.land a 15 = a mod 2 ^ 4.
Proof. intros a. change 15 with (Z.ones 4). apply Z.land_ones. lia. Qed.

Section ArmDIST2.
  Variable arm_ok : Z -> iw -> bool.
End ArmDIST2.
