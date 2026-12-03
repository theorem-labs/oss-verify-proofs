(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_HCRC.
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HCRC.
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
Fixpoint scan_k (input : arr) (next have : Z) (k : nat) (copy : Z) : Z * Z :=
  match k with
  | O => (copy, 0)
  | S k' => let len := arr_get input (next + copy) in
            let copy' := copy + 1 in
            if negb (len =? 0) && (copy' <? have) then scan_k input next have k' copy' else (copy', len)
  end.

Lemma scan_k_loopZ : forall input next have k copy lp,
  0 <= copy -> have < 2 ^ 32 -> copy + Z.of_nat k = have -> (0 < k)%nat ->
  loopZ (Z.of_nat k)
    (fun cl : Z * Z => let '(copy, _) := cl in
       let len := arr_get input (next + copy) in
       let copy := wrap32 (copy + 1) in
       (negb (len =? 0) && (copy <? have), (copy, len)))
    (copy, lp)
  = scan_k input next have k copy.
Proof.
  intros input next have k. induction k as [|k IH]; intros copy lp Hc Hh Hk Hk0; [lia|].
  rewrite loopZ_step by lia. cbn [scan_k].
  rewrite (wrap32_id (copy + 1)) by lia.
  destruct (negb (arr_get input (next + copy) =? 0) && (copy + 1 <? have)) eqn:E.
  - replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. apply IH; lia.
  - reflexivity.
Qed.

Lemma scan_zero_k : forall input next have, 0 < have < 2 ^ 32 ->
  scan_zero input next have = scan_k input next have (Z.to_nat have) 0.
Proof.
  intros input next have Hh. unfold scan_zero.
  rewrite <- (Z2Nat.id have) at 1 by lia. apply scan_k_loopZ; lia.
Qed.

(* [comment removed for export] *)
Lemma scan_k_facts : forall input next have k copy,
  0 <= copy < have -> copy + Z.of_nat k >= have ->
  let '(copy', len) := scan_k input next have k copy in
  copy < copy' <= have /\ len = arr_get input (next + copy' - 1) /\ 0 <= copy' /\ (len <> 0 -> copy' < have -> False).
Proof.
  intros input next have k. induction k as [|k IH]; intros copy Hc Hk; [cbn; lia|].
  cbn [scan_k].
  destruct (negb (arr_get input (next + copy) =? 0) && (copy + 1 <? have)) eqn:E.
  - apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E.
    specialize (IH (copy + 1) ltac:(lia) ltac:(lia)). destruct (scan_k input next have k (copy + 1)) as [c' l']. lia.
  - replace (next + (copy + 1) - 1) with (next + copy) by lia. split; [lia|]. split; [reflexivity|]. split; [lia|].
    intros H1 H2. rewrite (proj2 (Z.eqb_neq _ _) H1) in E. cbn [negb andb] in E. apply Z.ltb_ge in E. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition nl_s1 (s : inflate_state) (c : icall) (r : iregs) (copy : Z) : inflate_state :=
  if hcrc_on s then iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)) else s.
Definition nl_r2 (r : iregs) (copy : Z) : iregs :=
  irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy).

Lemma name_like_eq : forall flag s c r,
  name_like flag (mkW s c r) =
    if negb (Z.land (is_flags s) flag =? 0) then
      if ir_have r =? 0 then ARun false (mkW s c r)
      else let '(copy, len) := scan_zero (ic_input c) (ir_next r) (ir_have r) in
           ARun (len =? 0) (mkW (nl_s1 s c r copy) c (nl_r2 r copy))
    else ARun true (mkW s c r).
Proof.
  intros flag s c r. unfold name_like. mstep1 (@gs_eq inflate_state).
  destruct (negb (Z.land (is_flags s) flag =? 0)); [| rewrite aret_eq; reflexivity].
  mstep1 (@gr_eq iregs). destruct (ir_have r =? 0); [rewrite aret_eq; reflexivity|].
  rewrite abind_run. unfold aget at 1. cbn [w_c].
  destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len].
  rewrite abind_run. unfold nl_s1.
  assert (E1 : (if hcrc_on s then crc_input copy else aret tt) (mkW s c r)
               = ARun tt (mkW (if hcrc_on s then iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)) else s) c r)).
  { destruct (hcrc_on s); [reflexivity | rewrite aret_eq; reflexivity]. }
  rewrite E1. mstep1 ur_eq. unfold nl_r2. cbn [w_s w_c w_r wset_r].
  destruct (len =? 0); cbn [negb]; rewrite aret_eq; reflexivity.
Qed.

Lemma arm_COMMENT_off : forall s c r, Z.land (is_flags s) 4096 = 0 ->
  arm_COMMENT (mkW s c r) = arm_HCRC (mkW (iset_mode s HCRC) c r).
Proof.
  intros s c r H. unfold arm_COMMENT. rewrite abind_run, name_like_eq, H. cbn [Z.eqb negb].
  mstep1 set_mode_eq. reflexivity.
Qed.
Lemma arm_COMMENT_dry : forall s c r, Z.land (is_flags s) 4096 <> 0 -> ir_have r = 0 ->
  arm_COMMENT (mkW s c r) = ALeave (mkW s c r).
Proof.
  intros s c r H Hh. unfold arm_COMMENT. rewrite abind_run, name_like_eq, (proj2 (Z.eqb_neq _ _) H), Hh. cbn [Z.eqb negb].
  rewrite aleave_eq. reflexivity.
Qed.
Lemma arm_COMMENT_scan : forall s c r copy len, Z.land (is_flags s) 4096 <> 0 -> ir_have r <> 0 ->
  scan_zero (ic_input c) (ir_next r) (ir_have r) = (copy, len) ->
  arm_COMMENT (mkW s c r) =
    if len =? 0 then arm_HCRC (mkW (iset_mode (nl_s1 s c r copy) HCRC) c (nl_r2 r copy))
    else ALeave (mkW (nl_s1 s c r copy) c (nl_r2 r copy)).
Proof.
  intros s c r copy len H Hh HS. unfold arm_COMMENT. rewrite abind_run, name_like_eq, (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.eqb_neq _ _) Hh), HS. cbn [negb].
  destruct (len =? 0); [mstep1 set_mode_eq; reflexivity | rewrite aleave_eq; reflexivity].
Qed.

Lemma arm_NAME_off : forall s c r, Z.land (is_flags s) 2048 = 0 ->
  arm_NAME (mkW s c r) = arm_COMMENT (mkW (iset_mode (iset_length s 0) COMMENT) c r).
Proof.
  intros s c r H. unfold arm_NAME. rewrite abind_run, name_like_eq, H. cbn [Z.eqb negb].
  mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
Qed.
Lemma arm_NAME_dry : forall s c r, Z.land (is_flags s) 2048 <> 0 -> ir_have r = 0 ->
  arm_NAME (mkW s c r) = ALeave (mkW s c r).
Proof.
  intros s c r H Hh. unfold arm_NAME. rewrite abind_run, name_like_eq, (proj2 (Z.eqb_neq _ _) H), Hh. cbn [Z.eqb negb].
  rewrite aleave_eq. reflexivity.
Qed.
Lemma arm_NAME_scan : forall s c r copy len, Z.land (is_flags s) 2048 <> 0 -> ir_have r <> 0 ->
  scan_zero (ic_input c) (ir_next r) (ir_have r) = (copy, len) ->
  arm_NAME (mkW s c r) =
    if len =? 0 then arm_COMMENT (mkW (iset_mode (iset_length (nl_s1 s c r copy) 0) COMMENT) c (nl_r2 r copy))
    else ALeave (mkW (nl_s1 s c r copy) c (nl_r2 r copy)).
Proof.
  intros s c r copy len H Hh HS. unfold arm_NAME. rewrite abind_run, name_like_eq, (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.eqb_neq _ _) Hh), HS. cbn [negb].
  destruct (len =? 0); [mstep1 us_eq; mstep1 set_mode_eq; reflexivity | rewrite aleave_eq; reflexivity].
Qed.

(* [comment removed for export] *)
Lemma nl_s1_facts : forall s c r copy,
  is_mode (nl_s1 s c r copy) = is_mode s /\ is_flags (nl_s1 s c r copy) = is_flags s /\ is_wrap (nl_s1 s c r copy) = is_wrap s
  /\ is_head (nl_s1 s c r copy) = is_head s
  /\ is_lens (nl_s1 s c r copy) = is_lens s /\ is_work (nl_s1 s c r copy) = is_work s /\ is_codes (nl_s1 s c r copy) = is_codes s
  /\ is_window (nl_s1 s c r copy) = is_window s /\ is_window_blk (nl_s1 s c r copy) = is_window_blk s
  /\ is_wsize (nl_s1 s c r copy) = is_wsize s /\ is_self_blk (nl_s1 s c r copy) = is_self_blk s /\ is_wbits (nl_s1 s c r copy) = is_wbits s.
Proof. intros s c r copy. unfold nl_s1. destruct (hcrc_on s); repeat split; reflexivity. Qed.

Lemma nl_r2_facts : forall r copy, 0 <= copy <= ir_have r -> ir_have r < 2 ^ 32 ->
  ir_next (nl_r2 r copy) = ir_next r + copy /\ ir_have (nl_r2 r copy) = ir_have r - copy
  /\ ir_put (nl_r2 r copy) = ir_put r /\ ir_left (nl_r2 r copy) = ir_left r
  /\ ir_hold (nl_r2 r copy) = ir_hold r /\ ir_bits (nl_r2 r copy) = ir_bits r
  /\ ir_in (nl_r2 r copy) = ir_in r /\ ir_out (nl_r2 r copy) = ir_out r /\ ir_ret (nl_r2 r copy) = ir_ret r.
Proof.
  intros r copy Hc Hh. unfold nl_r2. cbn. rewrite wrap32_id by lia. repeat split; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma land_bit_div : forall a n, 0 <= a -> 0 <= n -> Z.land a (2 ^ n) = (a / 2 ^ n) mod 2 * 2 ^ n.
Proof.
  intros a n Ha Hn.
  assert (Hb : (a / 2 ^ n) mod 2 = Z.b2z (Z.testbit a n)) by (rewrite Z.testbit_spec'; [reflexivity | exact Hn]).
  rewrite Hb. apply Z.bits_inj'. intros m Hm.
  rewrite Z.land_spec, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec n m) as [<-|Hne].
  - rewrite Bool.andb_true_r. destruct (Z.testbit a n); cbn [Z.b2z]; [rewrite Z.mul_1_l, Z.pow2_bits_true; [reflexivity | lia] | rewrite Z.mul_0_l, Z.bits_0; reflexivity].
  - rewrite Bool.andb_false_r. destruct (Z.testbit a n); cbn [Z.b2z]; [rewrite Z.mul_1_l, Z.pow2_bits_false; [reflexivity | lia] | rewrite Z.mul_0_l, Z.bits_0; reflexivity].
Qed.

(* [comment removed for export] *)
Lemma slli51_ltz : forall x, szwrap 64 (x mod 2 ^ 64 * 2 ^ 51) < 0 <-> Z.land x 4096 <> 0.
Proof.
  intros x. rewrite <- (land_mod64_low x 4096) by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 64) ltac:(lia)) as Hy. set (y := x mod 2 ^ 64) in *. clearbody y.
  change 4096 with (2 ^ 12). rewrite (land_bit_div y 12) by lia.
  unfold szwrap. change (2 ^ (64 - 1)) with (2 ^ 63).
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma slli52_ltz : forall x, szwrap 64 (x mod 2 ^ 64 * 2 ^ 52) < 0 <-> Z.land x 2048 <> 0.
Proof.
  intros x. rewrite <- (land_mod64_low x 2048) by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 64) ltac:(lia)) as Hy. set (y := x mod 2 ^ 64) in *. clearbody y.
  change 2048 with (2 ^ 11). rewrite (land_bit_div y 11) by lia.
  unfold szwrap. change (2 ^ (64 - 1)) with (2 ^ 63).
  Z.to_euclidean_division_equations. lia.
Qed.

(* [comment removed for export] *)
Lemma sxu_le : forall x y, 0 <= x < 2 ^ 32 -> 0 <= y < 2 ^ 32 ->
  (szwrap 32 x mod 2 ^ 64 <= szwrap 32 y mod 2 ^ 64 <-> x <= y).
Proof. intros x y Hx Hy. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. Z.to_euclidean_division_equations; lia. Qed.
Lemma sxu_lt : forall x y, 0 <= x < 2 ^ 32 -> 0 <= y < 2 ^ 32 ->
  (szwrap 32 x mod 2 ^ 64 < szwrap 32 y mod 2 ^ 64 <-> x < y).
Proof. intros x y Hx Hy. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. Z.to_euclidean_division_equations; lia. Qed.

Lemma scan_k_S : forall input next have k copy,
  scan_k input next have (S k) copy =
    (if negb (arr_get input (next + copy) =? 0) && (copy + 1 <? have)
     then scan_k input next have k (copy + 1) else (copy + 1, arr_get input (next + copy))).
Proof. reflexivity. Qed.

Local Ltac inl_tac := cbn; repeat (first [left; reflexivity | right]).
Local Ltac byte_side :=
  match goal with
  | Rinb : (forall i, _ -> 0 <= arr_get (ic_input ?c) i < 256) |- 0 <= arr_get (ic_input ?c) ?i => exact (proj1 (Rinb i ltac:(lia)))
  | Rinb : (forall i, _ -> 0 <= arr_get (ic_input ?c) i < 256) |- arr_get (ic_input ?c) ?i < 256 => exact (proj2 (Rinb i ltac:(lia)))
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac lreg_in := cbn; repeat (first [ left; reflexivity | right ]).

Section ArmNAME.
  Variable arm_ok : Z -> iw -> bool.
  Hypothesis OK_COMMENT : forall flush w, is_mode (w_s w) = COMMENT -> arm_ok flush w = true -> leave_okb (w_s w) = true.
  Hypothesis OK_NAME : forall flush w, is_mode (w_s w) = NAME -> arm_ok flush w = true -> leave_okb (w_s w) = true.
  (* [comment removed for export] *)
  Hypothesis OK_COMMENT_HCRC : forall flush s c r r', is_mode s = COMMENT -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode s HCRC) c r') = true.
  Hypothesis OK_COMMENT_HCRCc : forall flush s c r ck r', is_mode s = COMMENT -> hcrc_on s = true -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_check s ck) HCRC) c r') = true.
  Hypothesis OK_NAME_COMMENT : forall flush s c r r', is_mode s = NAME -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length s 0) COMMENT) c r') = true.
  Hypothesis OK_NAME_COMMENTc : forall flush s c r ck r', is_mode s = NAME -> hcrc_on s = true -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length (iset_check s ck) 0) COMMENT) c r') = true.

  (* [comment removed for export] *)
  Lemma flags_sx : forall s, iwf s -> szwrap 32 (is_flags s mod 2 ^ 32) = is_flags s.
  Proof.
    intros s Rwf. pose proof (iwf_x s Rwf) as (_ & _ & Qflags & _).
    rewrite szwrap_mod by (clear; lia). clear - Qflags. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. Z.to_euclidean_division_equations; lia.
  Qed.

  Lemma nl_s1_off : forall s c r copy, hcrc_on s = false -> nl_s1 s c r copy = s.
  Proof. intros s c r copy H. unfold nl_s1. rewrite H. reflexivity. Qed.
  Lemma nl_s1_on : forall s c r copy, hcrc_on s = true ->
    nl_s1 s c r copy = iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)).
  Proof. intros s c r copy H. unfold nl_s1. rewrite H. reflexivity. Qed.
  Lemma hcrc_on_eq : forall s, hcrc_on s = negb (Z.land (is_flags s) 512 =? 0) && negb (Z.land (is_wrap s) 4 =? 0).
  Proof. reflexivity. Qed.

  (* [comment removed for export] *)
  Definition nm_s3 (s1 : inflate_state) : inflate_state := iset_mode (iset_length s1 0) COMMENT.
End ArmNAME.
