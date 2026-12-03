(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_COPY.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_MATCH2.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import FunctionalExtensionality.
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
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_COPY.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateOkb.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_MATCH1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_MATCH2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition msv (s : inflate_state) (c : icall) (r : iregs) (from : fromptr) : Z -> Z :=
  mc_src (is_window s) (ic_outbuf c) (ir_put r) from.
Definition mdd (r : iregs) (from : fromptr) (n : Z) : Z :=
  match from with FWin _ => n + 8 | FOut i => ir_put r - i end.

Lemma g_out : forall win ob put i m, i < put -> 0 <= m ->
  g put (mc_src win ob put (FOut i)) ob (i + m) = mc_src win ob put (FOut i) m.
Proof.
  intros win ob put i m Hi Hm. unfold g, mc_src. set (d := put - i).
  destruct (Z.ltb_spec (i + m) put).
  - rewrite Z.mod_small by lia. reflexivity.
  - f_equal. replace (i + m - put) with (m - d) by lia. rewrite <- (Z.mod_add (m - d) 1 d) by lia. f_equal. f_equal. lia.
Qed.

(* [comment removed for export] *)
Definition mt_r (r : iregs) (n : Z) : iregs := irset_put (irset_left r (wrap32 (ir_left r - n))) (ir_put r + n).
Definition mt_c (s : inflate_state) (c : icall) (r : iregs) (from : fromptr) (n : Z) : icall :=
  icset_outbuf c (mc_obn (is_window s) (ic_outbuf c) (ir_put r) from (Z.to_nat n)).

Lemma mt_r_facts : forall r n, 0 <= n <= ir_left r -> ir_left r < 2 ^ 32 ->
  ir_next (mt_r r n) = ir_next r /\ ir_have (mt_r r n) = ir_have r /\ ir_put (mt_r r n) = ir_put r + n /\ ir_left (mt_r r n) = ir_left r - n
  /\ ir_hold (mt_r r n) = ir_hold r /\ ir_bits (mt_r r n) = ir_bits r /\ ir_in (mt_r r n) = ir_in r /\ ir_out (mt_r r n) = ir_out r /\ ir_ret (mt_r r n) = ir_ret r.
Proof. intros r n Hn Hl. unfold mt_r. destruct r; cbn in *. rewrite wrap32_id by lia. repeat split; reflexivity. Qed.

Lemma mt_c_facts : forall s c r from n,
  ic_next_in (mt_c s c r from n) = ic_next_in c /\ ic_avail_in (mt_c s c r from n) = ic_avail_in c
  /\ ic_next_out (mt_c s c r from n) = ic_next_out c /\ ic_avail_out (mt_c s c r from n) = ic_avail_out c
  /\ ic_input (mt_c s c r from n) = ic_input c /\ ic_total_in (mt_c s c r from n) = ic_total_in c /\ ic_total_out (mt_c s c r from n) = ic_total_out c
  /\ ic_adler (mt_c s c r from n) = ic_adler c /\ ic_data_type (mt_c s c r from n) = ic_data_type c
  /\ zstrm_of_icall (mt_c s c r from n) = zstrm_of_icall c /\ ic_msg (mt_c s c r from n) = ic_msg c.
Proof. intros. unfold mt_c. destruct c; repeat split; reflexivity. Qed.
(* [comment removed for export] *)
Local Ltac sxu :=
  match goal with
  | |- szwrap 32 ?a mod 2 ^ 64 < szwrap 32 ?b mod 2 ^ 64 => apply (proj2 (sxu_lt a b ltac:(lia) ltac:(lia))); lia
  | |- szwrap 32 ?a mod 2 ^ 64 <= szwrap 32 ?b mod 2 ^ 64 => apply (proj2 (sxu_le a b ltac:(lia) ltac:(lia))); lia
  | |- ~ (szwrap 32 ?a mod 2 ^ 64 < szwrap 32 ?b mod 2 ^ 64) => intros X; apply (proj1 (sxu_lt a b ltac:(lia) ltac:(lia))) in X; lia
  | |- ~ (szwrap 32 ?a mod 2 ^ 64 <= szwrap 32 ?b mod 2 ^ 64) => intros X; apply (proj1 (sxu_le a b ltac:(lia) ltac:(lia))) in X; lia
  | |- szwrap 32 ?a mod 2 ^ 64 <> szwrap 32 ?b mod 2 ^ 64 => intros X; apply (proj1 (sxu_eq a b ltac:(lia) ltac:(lia))) in X; lia
  | |- szwrap 32 ?a mod 2 ^ 64 = szwrap 32 ?b mod 2 ^ 64 => apply (proj2 (sxu_eq a b ltac:(lia) ltac:(lia))); lia
  | |- szwrap 32 ?a mod 2 ^ 64 <> 0 => intros X; apply (proj1 (szwrap32_mod64_zero a ltac:(lia))) in X; lia
  | |- szwrap 32 ?a mod 2 ^ 64 = 0 => apply (proj2 (szwrap32_mod64_zero a ltac:(lia))); lia
  end.

Section ArmMATCH.
  Variable arm_ok : Z -> iw -> bool.
  Hypothesis OK_MATCH : forall flush w, is_mode (w_s w) = MATCH -> arm_ok flush w = true ->
    leave_okb (w_s w) = true /\ match_okb (w_s w) = true.
  (* [comment removed for export] *)
  Definition wcopy (s : inflate_state) (copyw : Z) : Z :=
    if is_wnext s <? copyw then copyw - is_wnext s else copyw.
  Definition wfrom (s : inflate_state) (copyw : Z) : fromptr :=
    if is_wnext s <? copyw then FWin (is_wsize s - (copyw - is_wnext s)) else FWin (is_wnext s - copyw).
  Definition lmin (s : inflate_state) (x : Z) : Z := if is_length s <? x then is_length s else x.
  Local Ltac kin := cbn; repeat (first [ left; reflexivity | right ]).
End ArmMATCH.
