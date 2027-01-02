(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Shared the window arithmetic of UpdWin6p and UpdWin6. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState HarnessFacts.
Local Open Scope Z_scope.

Definition uw_ws (s : inflate_state) : Z := 2 ^ is_wbits s.
Definition uw_s1 (s : inflate_state) : inflate_state :=
  if is_wsize s =? 0 then iset_whave (iset_wnext (iset_wsize s (uw_ws s)) 0) 0 else s.
Definition uw_dist (s : inflate_state) (copy : Z) : Z :=
  let d0 := uw_ws s - is_wnext (uw_s1 s) in if copy <? d0 then copy else d0.

Definition uwc (s : inflate_state) (src : arr) (e copy : Z) : inflate_state :=
  let s1 := uw_s1 s in let ws := uw_ws s in
  if ws <=? copy then iset_whave (iset_wnext (iset_window s1 (arr_blit (is_window s1) 0 src (e - ws) ws)) 0) ws else
  let dist := uw_dist s copy in
  let s2 := iset_window s1 (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist) in
  let copy' := copy - dist in
  if negb (copy' =? 0)
  then iset_whave (iset_wnext (iset_window s2 (arr_blit (is_window s2) 0 src (e - copy') copy')) copy') ws
  else
    let wn := is_wnext s1 + dist in
    let s3 := iset_wnext s2 (if wn =? ws then 0 else wn) in
    if is_whave s1 <? ws then iset_whave s3 (is_whave s1 + dist) else s3.

Lemma uw_ws_range : forall s, 1 <= is_wbits s <= 23 -> 2 <= uw_ws s <= 2 ^ 23.
Proof.
  intros s H. unfold uw_ws. split.
  - replace 2 with (2 ^ 1) at 1 by reflexivity. apply Z.pow_le_mono_r; lia.
  - apply Z.pow_le_mono_r; lia.
Qed.

Lemma shl32_1_pow : forall k, 0 <= k <= 23 -> shl32 1 k = 2 ^ k.
Proof.
  intros k Hk. unfold shl32. rewrite Z.shiftl_1_l. apply wrap32_id.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

Lemma uw_s1_facts : forall s,
  (is_wsize s = 0 \/ is_wsize s = uw_ws s) -> 0 <= is_wnext s /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s) -> 0 <= is_whave s /\ (is_wsize s <> 0 -> is_whave s <= is_wsize s) ->
  is_wsize (uw_s1 s) = uw_ws s /\ 0 <= is_wnext (uw_s1 s) <= uw_ws s /\ 0 <= is_whave (uw_s1 s) <= uw_ws s
  /\ is_wbits (uw_s1 s) = is_wbits s /\ is_window (uw_s1 s) = is_window s /\ is_window_blk (uw_s1 s) = is_window_blk s
  /\ is_mode (uw_s1 s) = is_mode s /\ is_lens (uw_s1 s) = is_lens s /\ is_work (uw_s1 s) = is_work s /\ is_codes (uw_s1 s) = is_codes s
  /\ uw_ws (uw_s1 s) = uw_ws s.
Proof.
  intros s Hws Hwn Hwh. pose proof (Z.pow_nonneg 2 (is_wbits s) ltac:(lia)) as P0. unfold uw_s1, uw_ws in *.
  destruct (Z.eqb_spec (is_wsize s) 0) as [E|E]; destruct s; cbn in *; repeat split; try reflexivity; lia.
Qed.

Lemma uw_core_eq : forall s src e copy,
  0 <= is_wbits s <= 23 -> (is_wsize s = 0 \/ is_wsize s = uw_ws s) -> 0 <= is_wnext s /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s) -> 0 <= is_whave s /\ (is_wsize s <> 0 -> is_whave s <= is_wsize s) ->
  0 <= copy ->
  uw_core s src e copy = uwc s src e copy.
Proof.
  intros s src e copy Hwb Hws Hwn Hwh Hc0.
  pose proof (uw_s1_facts s Hws Hwn Hwh) as (F1 & F2 & F3 & _ & _ & _ & _ & _ & _ & _ & F11).
  assert (Hws32 : 0 < uw_ws s < 2 ^ 31) by (unfold uw_ws; split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
  unfold uw_core, uwc, uw_dist. rewrite (shl32_1_pow (is_wbits s) Hwb). fold (uw_ws s). fold (uw_s1 s).
  remember (uw_s1 s) as s1 eqn:Es1. clear Es1. remember (uw_ws s) as ws eqn:Ews. clear Ews.
  destruct s1; cbn -[Z.sub Z.add Z.ltb Z.leb Z.eqb arr_blit wrap32] in *. subst is_wsize.
  destruct (Z.leb_spec ws copy) as [Hbig|Hsmall]; [reflexivity|].
  assert (Hc : 0 <= copy < ws) by lia.
  rewrite (wrap32_id (ws - is_wnext)) by lia.
  set (dist := if copy <? ws - is_wnext then copy else ws - is_wnext).
  assert (Hd : 0 <= dist <= copy /\ dist <= ws - is_wnext) by (subst dist; destruct (Z.ltb_spec copy (ws - is_wnext)); lia).
  rewrite (wrap32_id (copy - dist)) by lia.
  destruct (negb (copy - dist =? 0)) eqn:E; [reflexivity|].
  rewrite (wrap32_id (is_wnext + dist)) by lia.
  destruct (is_wnext + dist =? ws); cbn -[Z.sub Z.add Z.ltb Z.leb Z.eqb arr_blit wrap32];
    destruct (is_whave <? ws); rewrite ?(wrap32_id (is_whave + dist)) by lia; reflexivity.
Qed.
