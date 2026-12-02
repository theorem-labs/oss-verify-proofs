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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib2.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_HCRC.
Module RefInflateA_HCRC := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HCRC.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HCRC.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_NAME.
Module RefInflateA_NAME := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_NAME.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_NAME.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_EXTRA.
Module RefInflateA_EXTRA := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_EXTRA.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_EXTRA.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_HDR.
Module RefInflateA_HDR := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HDR.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HDR.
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
Definition fl_s (s : inflate_state) (hold : Z) : inflate_state := iset_flags s (swrap32 hold).

Lemma arm_FLAGS_eq : forall s c r,
  arm_FLAGS (mkW s c r) =
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) =>
        let s' := fl_s s1 (ir_hold r1) in
        if negb (Z.land (swrap32 (ir_hold r1)) 255 =? Z_DEFLATED) then ARun tt (mkW (iset_mode s' BAD) (icset_msg c1 MSG_unknown_compression_method) r1)
        else if negb (Z.land (swrap32 (ir_hold r1)) 57344 =? 0) then ARun tt (mkW (iset_mode s' BAD) (icset_msg c1 MSG_unknown_header_flags_set) r1)
        else arm_TIME (mkW (iset_mode (hcrc2 s' (ir_hold r1)) TIME) c1 (r00 r1))
    | ALeave w1 => ALeave w1
    | ARet rc w1 => ARet rc w1
    end.
Proof.
  intros s c r. unfold arm_FLAGS. rewrite abind_run. destruct (NEEDBITS 16 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1]; try reflexivity.
  mstep1 HOLD_eq. mstep1 us_eq. mstep1 (@gs_eq inflate_state). cbn [is_flags iset_flags]. cbv zeta. unfold fl_s.
  destruct (Z.land (swrap32 (ir_hold r1)) 255 =? Z_DEFLATED); cbn [negb]; [| rewrite go_bad_eq; reflexivity].
  destruct (Z.land (swrap32 (ir_hold r1)) 57344 =? 0); cbn [negb]; [| rewrite go_bad_eq; reflexivity].
  unfold hcrc2. rewrite abind_run.
  destruct (hcrc_on (iset_flags s1 (swrap32 (ir_hold r1)))); [unfold CRC2; rewrite us_eq | rewrite aret_eq]; cbv beta iota; mstep1 INITBITS_eq; mstep1 set_mode_eq; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma fl_s_facts : forall s h,
  is_mode (fl_s s h) = is_mode s /\ is_flags (fl_s s h) = swrap32 h /\ is_wrap (fl_s s h) = is_wrap s
  /\ is_head (fl_s s h) = is_head s /\ is_check (fl_s s h) = is_check s
  /\ is_lens (fl_s s h) = is_lens s /\ is_work (fl_s s h) = is_work s /\ is_codes (fl_s s h) = is_codes s
  /\ is_window (fl_s s h) = is_window s /\ is_window_blk (fl_s s h) = is_window_blk s
  /\ is_wsize (fl_s s h) = is_wsize s /\ is_self_blk (fl_s s h) = is_self_blk s /\ is_wbits (fl_s s h) = is_wbits s.
Proof. intros s h. unfold fl_s. repeat split; reflexivity. Qed.

Lemma fl_s_iwf : forall s h, iwf s -> iwf (fl_s s h).
Proof. intros s h H. unfold fl_s. apply iwf_set_flags; [apply swrap32_range | exact H]. Qed.

(* [comment removed for export] *)
Lemma swrap32_szwrap : forall h, swrap32 h = szwrap 32 h.
Proof.
  intros h. unfold swrap32, szwrap. rewrite wrap32_mod. unfold two31. change (2 ^ (32 - 1)) with 2147483648. reflexivity.
Qed.
Lemma land255_mod : forall x, Z.land x 255 = x mod 2 ^ 8.
Proof. intros x. change 255 with (Z.ones 8). apply Z.land_ones. lia. Qed.
Lemma swrap32_low8 : forall h, Z.land (swrap32 h) 255 = h mod 2 ^ 8.
Proof.
  intros h. rewrite land255_mod, swrap32_szwrap. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296.
  Z.to_euclidean_division_equations; lia.
Qed.
Lemma testbit_57344 : forall m, 0 <= m -> Z.testbit 57344 m = ((13 <=? m) && (m <? 16))%bool.
Proof.
  intros m Hm. replace 57344 with (Z.shiftl (Z.ones 3) 13) by reflexivity. rewrite Z.shiftl_spec by lia.
  destruct (Z.leb_spec 13 m).
  - rewrite Z.testbit_ones_nonneg by lia. cbn [andb]. destruct (Z.ltb_spec (m - 13) 3); destruct (Z.ltb_spec m 16); try reflexivity; lia.
  - rewrite Z.testbit_neg_r by lia. reflexivity.
Qed.
Lemma testbit_7 : forall m, 0 <= m -> Z.testbit 7 m = (m <? 3).
Proof. intros m Hm. replace 7 with (Z.ones 3) by reflexivity. apply Z.testbit_ones_nonneg; lia. Qed.
Lemma land_57344 : forall x, Z.land x 57344 = Z.shiftl (Z.land (Z.shiftr x 13) 7) 13.
Proof.
  intros x. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.shiftl_spec, (testbit_57344 n Hn) by lia.
  destruct (Z.leb_spec 13 n).
  - rewrite Z.land_spec, Z.shiftr_spec, (testbit_7 (n - 13)) by lia. replace (n - 13 + 13) with n by lia.
    cbn [andb]. destruct (Z.ltb_spec (n - 13) 3); destruct (Z.ltb_spec n 16); try reflexivity; lia.
  - rewrite (Z.testbit_neg_r _ (n - 13)) by lia. cbn [andb]. rewrite Bool.andb_false_r. reflexivity.
Qed.
Lemma land_57344_zero : forall x, Z.land x 57344 = 0 <-> (x / 2 ^ 13) mod 2 ^ 3 = 0.
Proof.
  intros x. rewrite land_57344, Z.shiftl_eq_0_iff, Z.shiftr_div_pow2 by lia.
  change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity.
Qed.
(* [comment removed for export] *)
Lemma swrap32_hi3 : forall h, (szwrap 32 h mod 2 ^ 64 / 2 ^ 13) mod 2 ^ 3 = 0 <-> Z.land (swrap32 h) 57344 = 0.
Proof.
  intros h. rewrite land_57344_zero, swrap32_szwrap.
  generalize (szwrap 32 h) as x. intros x.
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 13) with 8192. change (2 ^ 3) with 8.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma hcrc_on_fl : forall s h, hcrc_on (fl_s s h) = negb (Z.land (szwrap 32 h) 512 =? 0) && negb (Z.land (is_wrap s) 4 =? 0).
Proof. intros s h. unfold fl_s, hcrc_on. cbn [is_flags is_wrap iset_flags]. rewrite swrap32_szwrap. reflexivity. Qed.
Local Ltac inl_tac := cbn; repeat (first [left; reflexivity | right]).
Local Ltac byte_side :=
  match goal with
  | Rinb : (forall i, _ -> 0 <= arr_get (ic_input ?c) i < 256) |- 0 <= arr_get (ic_input ?c) ?i => exact (proj1 (Rinb i ltac:(lia)))
  | Rinb : (forall i, _ -> 0 <= arr_get (ic_input ?c) i < 256) |- arr_get (ic_input ?c) ?i < 256 => exact (proj2 (Rinb i ltac:(lia)))
  end.

Section ArmFLAGS.
  Variable arm_ok : Z -> iw -> bool.
  Hypothesis OK_FLAGS : forall flush w, is_mode (w_s w) = FLAGS -> arm_ok flush w = true -> leave_okb (w_s w) = true.
  (* [comment removed for export] *)
  Hypothesis OK_FLAGS_TIME : forall flush s c r f r', is_mode s = FLAGS -> Z.land f 255 = Z_DEFLATED -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_flags s f) TIME) c r') = true.
  Hypothesis OK_FLAGS_TIMEc : forall flush s c r f ck r', is_mode s = FLAGS -> Z.land f 255 = Z_DEFLATED -> hcrc_on (iset_flags s f) = true ->
    arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_check (iset_flags s f) ck) TIME) c r') = true.

  (* [comment removed for export] *)
  Definition fl_res (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
    let s' := fl_s s (ir_hold r1) in
    if negb (Z.land (swrap32 (ir_hold r1)) 255 =? Z_DEFLATED) then ARun tt (mkW (iset_mode s' BAD) (icset_msg c MSG_unknown_compression_method) r1)
    else if negb (Z.land (swrap32 (ir_hold r1)) 57344 =? 0) then ARun tt (mkW (iset_mode s' BAD) (icset_msg c MSG_unknown_header_flags_set) r1)
    else arm_TIME (mkW (iset_mode (hcrc2 s' (ir_hold r1)) TIME) c (r00 r1)).
End ArmFLAGS.
