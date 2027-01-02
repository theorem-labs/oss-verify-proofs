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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateKZ.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateInit_run.
Module RefInflateInit_run := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit_run.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma updw_core_keep : forall s src e c,
  let s' := updw_core s src e c in
  is_mode s' = is_mode s /\ is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s
  /\ is_window_blk s' = is_window_blk s /\ is_self_blk s' = is_self_blk s
  /\ is_lens s' = is_lens s /\ is_work s' = is_work s /\ is_codes s' = is_codes s /\ is_check s' = is_check s.
Proof.
  intros s src e c. cbv zeta. unfold updw_core, sA.
  destruct (is_wsize s =? 0);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try (repeat split; reflexivity);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try (repeat split; reflexivity);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try (repeat split; reflexivity);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  repeat split; reflexivity.
Qed.

(* [comment removed for export] *)
Definition uw_kept (st st' : inflate_state) : Prop :=
  is_flags st' = is_flags st /\ is_check st' = is_check st /\ is_total st' = is_total st
  /\ is_last st' = is_last st /\ is_bits st' = is_bits st /\ is_hold st' = is_hold st /\ iwfx st' = iwfx st.
Lemma updw_core_kept : forall s src e c, uw_kept s (updw_core s src e c).
Proof.
  intros s src e c. unfold uw_kept, updw_core, sA.
  destruct (is_wsize s =? 0);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try (repeat split; reflexivity);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try (repeat split; reflexivity);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try (repeat split; reflexivity);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  repeat split; reflexivity.
Qed.
Lemma uw_kept_setwin : forall st s ob w, uw_kept st s -> uw_kept st (iset_window (iset_window_blk s ob) w).
Proof. intros st s ob w H. destruct s. exact H. Qed.

(* [comment removed for export] *)
Lemma updw_core_iwfx : forall s src e c, iwfx (updw_core s src e c) = iwfx s.
Proof.
  intros s src e c. unfold updw_core, sA.
  destruct (is_wsize s =? 0);
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try reflexivity;
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try reflexivity;
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  try reflexivity;
  match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
  reflexivity.
Qed.

(* [comment removed for export] *)
Lemma updw_core_wfacts : forall s src e c,
  8 <= is_wbits s <= 15 -> arr_len (is_window s) = 2 ^ is_wbits s ->
  (is_wsize s = 0 \/ is_wsize s = arr_len (is_window s)) ->
  0 <= is_whave s < 2 ^ 32 -> 0 <= is_wnext s < 2 ^ 32 ->
  (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s) ->
  (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s) ->
  0 <= c < 2 ^ 32 ->
  let s' := updw_core s src e c in
  is_wsize s' = arr_len (is_window s) /\ 0 <= is_wnext s' <= arr_len (is_window s) /\ 0 <= is_whave s' <= arr_len (is_window s)
  /\ (is_whave s' < arr_len (is_window s) -> is_wnext s' = is_whave s')
  /\ arr_len (is_window s') = arr_len (is_window s).
Proof.
  intros s src e c Hwb HWN Hwsz Hwh Hwn Hwhn Hinv Hc. cbv zeta.
  assert (HWN0 : 256 <= arr_len (is_window s) <= 32768).
  { rewrite HWN. split; [change 256 with (2 ^ 8) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  set (WN := arr_len (is_window s)) in *.
  assert (Hsh : shl32 1 (is_wbits s) = WN).
  { unfold shl32. rewrite Z.shiftl_1_l, <- HWN. apply wrap32_id. lia. }
  unfold updw_core.
  (* [comment removed for export] *)
  assert (SA : is_wsize (sA s) = WN /\ 0 <= is_wnext (sA s) <= WN /\ 0 <= is_whave (sA s) <= WN
               /\ (is_whave (sA s) < WN -> is_wnext (sA s) = is_whave (sA s))
               /\ is_window (sA s) = is_window s).
  { unfold sA. destruct (Z.eqb_spec (is_wsize s) 0) as [Hw0|Hw0].
    - cbn [is_wsize is_wnext is_whave is_window iset_whave iset_wnext iset_wsize]. rewrite Hsh. repeat split; try reflexivity; lia.
    - specialize (Hwhn Hw0). specialize (Hinv Hw0). destruct Hwsz as [?|Hws]; [contradiction|]. rewrite <- Hws. repeat split; try reflexivity; try lia. }
  set (s1 := sA s) in *. clearbody s1. destruct SA as (W1 & W2 & W3 & W4 & W5).
  destruct (Z.leb_spec (is_wsize s1) c) as [Hle|Hgt].
  - cbn [is_wsize is_wnext is_whave is_window iset_whave iset_wnext iset_window]. rewrite W1.
    rewrite arr_len_blit, W5. repeat split; lia.
  - rewrite W1 in Hgt |- *.
    assert (Hd0 : wrap32 (WN - is_wnext s1) = WN - is_wnext s1) by (apply wrap32_id; lia).
    rewrite Hd0.
    set (dist := if c <? WN - is_wnext s1 then c else WN - is_wnext s1).
    assert (Hdist : 0 <= dist <= c /\ dist <= WN - is_wnext s1 /\ (dist = c \/ dist = WN - is_wnext s1)).
    { subst dist. destruct (Z.ltb_spec c (WN - is_wnext s1)); lia. }
    clearbody dist.
    assert (Hcd : wrap32 (c - dist) = c - dist) by (apply wrap32_id; lia). rewrite Hcd.
    destruct (Z.eqb_spec (c - dist) 0) as [Hz|Hz]; cbn [negb].
    + assert (Hnd : wrap32 (is_wnext s1 + dist) = is_wnext s1 + dist) by (apply wrap32_id; lia).
      cbn [is_wnext is_wsize is_whave is_window iset_wnext iset_window iset_whave]. rewrite ?Hnd, ?W1.
      destruct (Z.eqb_spec (is_wnext s1 + dist) WN) as [Heq|Heq];
        cbn [is_whave is_wsize is_wnext is_window iset_wnext iset_window iset_whave]; rewrite ?W1;
        destruct (Z.ltb_spec (is_whave s1) WN) as [Hlt|Hlt];
        cbn [is_whave is_wsize is_wnext is_window iset_wnext iset_window iset_whave]; rewrite ?W1;
        rewrite ?arr_len_blit, ?W5.
      * specialize (W4 Hlt). rewrite (wrap32_id (is_whave s1 + dist)) by lia. repeat split; lia.
      * repeat split; lia.
      * specialize (W4 Hlt). rewrite (wrap32_id (is_whave s1 + dist)) by lia. repeat split; lia.
      * repeat split; lia.
    + cbn [is_whave is_wsize is_wnext is_window iset_wnext iset_window iset_whave].
      rewrite !arr_len_blit, W5. repeat split; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Proofs.

  Definition pc_updatewindow : Z := 0x18744.

  Lemma mul64_1 : forall x, 0 <= x < 2 ^ 64 -> mul64 x 1 = x.
  Proof.
    intros x Hx. unfold mul64, wrap64. rewrite Z.mul_1_r. change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_ones by lia. apply Z.mod_small. lia.
  Qed.

  Lemma shl32_wbits : forall w, 8 <= w <= 15 -> shl32 1 w = 2 ^ w.
  Proof.
    intros w Hw. unfold shl32. rewrite Z.shiftl_1_l. apply wrap32_id.
    split; [apply Z.pow_nonneg; lia|]. apply (Z.pow_lt_mono_r 2); lia.
  Qed.
End Proofs.
