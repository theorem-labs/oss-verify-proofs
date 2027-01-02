(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size, added by                      ): as                's twins. *)
(** * R2.ZLeaveW — the window's shape after updatewindow's copy step (       ,           ; leave_ui_stmt,          
      item 4)

    [uw_core_shape]: on an allocated window of [2^wbits] bytes, [uw_core] keeps the window's length and block, makes
    wsize [2^wbits], keeps [whave] and [wnext] within wsize and coupled ([whave < wsize -> wnext = whave]), and keeps
    every window byte below 256 when the copied output bytes are. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac sred := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
       is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
       is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
       is_self_blk iset_window iset_wnext iset_whave iset_wsize iset_window_blk negb andb orb].

Local Ltac bsolve :=
  repeat match goal with
         | |- context [?x <=? ?y] => destruct (Z.leb_spec x y)
         | |- context [?x <? ?y] => destruct (Z.ltb_spec x y)
         | |- context [?x =? ?y] => destruct (Z.eqb_spec x y)
         end; cbn [andb orb negb]; try lia.

(** the shape facts of a window of [S] bytes *)
Definition WSH (S : Z) (s : inflate_state) : Prop :=
  is_wsize s = S /\ arr_len (is_window s) = S
  /\ 0 <= is_whave s <= S /\ 0 <= is_wnext s <= S /\ (is_whave s < S -> is_wnext s = is_whave s)
  /\ (forall i, 0 <= i < S -> 0 <= arr_get (is_window s) i < 256).

Lemma byte_blit : forall dst p src q n i,
  (forall j, 0 <= j < arr_len dst -> 0 <= arr_get dst j < 256) ->
  (forall j, q <= j < q + n -> 0 <= arr_get src j < 256) ->
  0 <= i < arr_len dst -> 0 <= arr_get (arr_blit dst p src q n) i < 256.
Proof.
  intros dst p src q n i Hd Hs Hi. rewrite arr_get_blit. unfold arr_inb.
  destruct ((p <=? i) && (i <? p + Z.max 0 n) && ((0 <=? i) && (i <? arr_len dst))) eqn:E.
  - apply Hs. repeat rewrite andb_true_iff in E. rewrite !Z.leb_le, !Z.ltb_lt in E. lia.
  - apply Hd. exact Hi.
Qed.

(** the copy step on an allocated window of [S] bytes (S = 2^wbits), from a window of size 0 or S *)
Lemma uw_core_shape : forall s src e c S,
  0 < S < 2 ^ 32 -> shl32 1 (is_wbits s) = S -> arr_len (is_window s) = S ->
  (is_wsize s = 0 \/ is_wsize s = S) ->
  0 <= is_whave s <= is_wsize s -> 0 <= is_wnext s <= is_wsize s ->
  (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s) ->
  (forall i, 0 <= i < S -> 0 <= arr_get (is_window s) i < 256) ->
  0 <= c <= e -> c < 2 ^ 64 -> (forall j, e - c <= j < e -> 0 <= arr_get src j < 256) ->
  WSH S (uw_core s src e c).
Proof.
  intros s src e c S HS Hsh Hlen Hws Hwh Hwn Hcp Hby Hc Hc32 Hsrc.
  (* the window after the init step has wsize S *)
  set (t := if is_wsize s =? 0 then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0 else s).
  assert (T : is_wsize t = S /\ arr_len (is_window t) = S /\ 0 <= is_whave t <= S /\ 0 <= is_wnext t <= S
              /\ (is_whave t < S -> is_wnext t = is_whave t) /\ (forall i, 0 <= i < S -> 0 <= arr_get (is_window t) i < 256)).
  { subst t. destruct (Z.eqb_spec (is_wsize s) 0) as [E0|E0]; sred.
    - rewrite Hsh. split; [reflexivity|]. split; [exact Hlen|]. split; [lia|]. split; [lia|].
      split; [intros _; reflexivity | exact Hby].
    - destruct Hws as [X|X]; [contradiction|]. split; [exact X|]. split; [exact Hlen|]. split; [lia|]. split; [lia|].
      split; [intros HL; apply Hcp; lia | exact Hby]. }
  destruct T as (T1 & T2 & T3 & T4 & T5 & T6).
  assert (U : uw_core s src e c =
    (if is_wsize t <=? c then
       iset_whave (iset_wnext (iset_window t (arr_blit (is_window t) 0 src (e - is_wsize t) (is_wsize t))) 0)
         (is_wsize t)
     else
       let dist := wrap32 (is_wsize t - is_wnext t) in
       let dist := if c <? dist then c else dist in
       let t1 := iset_window t (arr_blit (is_window t) (is_wnext t) src (e - c) dist) in
       let copy := wrap32 (c - dist) in
       if negb (copy =? 0) then
         iset_whave (iset_wnext (iset_window t1 (arr_blit (is_window t1) 0 src (e - copy) copy)) copy) (is_wsize t1)
       else
         let t2 := iset_wnext t1 (wrap32 (is_wnext t1 + dist)) in
         let t3 := if is_wnext t2 =? is_wsize t2 then iset_wnext t2 0 else t2 in
         if is_whave t3 <? is_wsize t3 then iset_whave t3 (wrap32 (is_whave t3 + dist)) else t3)).
  { unfold uw_core. subst t. reflexivity. }
  rewrite U. clear U. unfold WSH. rewrite T1.
  destruct (Z.leb_spec S c) as [CA|CB].
  - sred. rewrite ?T1. split; [reflexivity|]. split; [rewrite arr_len_blit; exact T2|].
    split; [lia|]. split; [lia|]. split; [lia|].
    intros i Hi. apply byte_blit; [rewrite T2; exact T6 | intros j Hj; apply Hsrc; lia | rewrite T2; exact Hi].
  - cbv zeta. rewrite (wrap32_id (S - is_wnext t)) by lia.
    set (dist := if c <? S - is_wnext t then c else S - is_wnext t).
    assert (Hd : 0 <= dist <= c /\ dist <= S - is_wnext t /\ (dist = c \/ dist = S - is_wnext t)).
    { subst dist. destruct (Z.ltb_spec c (S - is_wnext t)); lia. }
    rewrite (wrap32_id (c - dist)) by lia.
    destruct (Z.eqb_spec (c - dist) 0) as [E0|E0]; sred; rewrite ?T1.
    + rewrite (wrap32_id (is_wnext t + dist)) by lia.
      destruct (Z.eqb_spec (is_wnext t + dist) S) as [EN|EN]; sred; rewrite ?T1;
        (destruct (Z.ltb_spec (is_whave t) S) as [HL|HL]; [specialize (T5 HL)|]); sred; rewrite ?T1;
        rewrite ?(wrap32_id (is_whave t + dist)) by lia;
        (split; [reflexivity|]; split; [rewrite arr_len_blit; exact T2|];
         split; [lia|]; split; [lia|]; split; [lia|];
         intros i Hi; apply byte_blit; [rewrite T2; exact T6 | intros j Hj; apply Hsrc; lia | rewrite T2; exact Hi]).
    + split; [reflexivity|]. split; [rewrite !arr_len_blit; exact T2|].
      split; [lia|]. split; [lia|]. split; [lia|].
      intros i Hi. apply byte_blit;
        [ intros j Hj; rewrite arr_len_blit, T2 in Hj; apply byte_blit;
            [rewrite T2; exact T6 | intros k Hk; apply Hsrc; lia | rewrite T2; exact Hj]
        | intros j Hj; apply Hsrc; lia
        | rewrite arr_len_blit, T2; exact Hi ].
Qed.
