(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition set_oa (s : deflate_state) (o : list Z) (a : Z) : deflate_state :=
  set_strm s (cset_avail_out (cset_out_rev (ds_strm s) o) a).

Section OA.
Variables (o : list Z) (a : Z).
Local Notation oa s := (set_oa s o a).

Lemma oa_w_size s : ds_w_size (oa s) = ds_w_size s. Proof. reflexivity. Qed.
Lemma oa_w_mask s : ds_w_mask (oa s) = ds_w_mask s. Proof. reflexivity. Qed.
Lemma oa_window s : ds_window (oa s) = ds_window s. Proof. reflexivity. Qed.
Lemma oa_window_size s : ds_window_size (oa s) = ds_window_size s. Proof. reflexivity. Qed.
Lemma oa_prev s : ds_prev (oa s) = ds_prev s. Proof. reflexivity. Qed.
Lemma oa_head s : ds_head (oa s) = ds_head s. Proof. reflexivity. Qed.
Lemma oa_ins_h s : ds_ins_h (oa s) = ds_ins_h s. Proof. reflexivity. Qed.
Lemma oa_hash_size s : ds_hash_size (oa s) = ds_hash_size s. Proof. reflexivity. Qed.
Lemma oa_hash_shift s : ds_hash_shift (oa s) = ds_hash_shift s. Proof. reflexivity. Qed.
Lemma oa_hash_mask s : ds_hash_mask (oa s) = ds_hash_mask s. Proof. reflexivity. Qed.
Lemma oa_block_start s : ds_block_start (oa s) = ds_block_start s. Proof. reflexivity. Qed.
Lemma oa_strstart s : ds_strstart (oa s) = ds_strstart s. Proof. reflexivity. Qed.
Lemma oa_match_start s : ds_match_start (oa s) = ds_match_start s. Proof. reflexivity. Qed.
Lemma oa_lookahead s : ds_lookahead (oa s) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma oa_insert s : ds_insert (oa s) = ds_insert s. Proof. reflexivity. Qed.
Lemma oa_high_water s : ds_high_water (oa s) = ds_high_water s. Proof. reflexivity. Qed.
Lemma oa_wrap s : ds_wrap (oa s) = ds_wrap s. Proof. reflexivity. Qed.
Lemma oa_avail_in s : cs_avail_in (ds_strm (oa s)) = cs_avail_in (ds_strm s). Proof. reflexivity. Qed.
Lemma oa_input s : cs_input (ds_strm (oa s)) = cs_input (ds_strm s). Proof. reflexivity. Qed.
Lemma oa_next_in s : cs_next_in (ds_strm (oa s)) = cs_next_in (ds_strm s). Proof. reflexivity. Qed.
Lemma oa_adler s : cs_adler (ds_strm (oa s)) = cs_adler (ds_strm s). Proof. reflexivity. Qed.
Lemma oa_total_in s : cs_total_in (ds_strm (oa s)) = cs_total_in (ds_strm s). Proof. reflexivity. Qed.
Lemma oa_update_hash s h c : update_hash (oa s) h c = update_hash s h c. Proof. reflexivity. Qed.

Lemma oa_set_window s v : set_window (oa s) v = oa (set_window s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_match_start s v : set_match_start (oa s) v = oa (set_match_start s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_strstart s v : set_strstart (oa s) v = oa (set_strstart s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_block_start s v : set_block_start (oa s) v = oa (set_block_start s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_insert s v : set_insert (oa s) v = oa (set_insert s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_lookahead s v : set_lookahead (oa s) v = oa (set_lookahead s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_ins_h s v : set_ins_h (oa s) v = oa (set_ins_h s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_prev s v : set_prev (oa s) v = oa (set_prev s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_head s v : set_head (oa s) v = oa (set_head s v). Proof. destruct s; reflexivity. Qed.
Lemma oa_set_high_water s v : set_high_water (oa s) v = oa (set_high_water s v). Proof. destruct s; reflexivity. Qed.

Lemma oa_slide_hash s : slide_hash (oa s) = oa (slide_hash s).
Proof. unfold slide_hash. rewrite oa_w_size, oa_hash_size, oa_head, oa_set_head, oa_prev, oa_set_prev. reflexivity. Qed.

Lemma read_buf_set_oa s off n :
  read_buf (oa s) (RB_window off) n = (oa (fst (read_buf s (RB_window off) n)), snd (read_buf s (RB_window off) n)).
Proof.
  unfold read_buf. cbv beta iota zeta. rewrite oa_avail_in.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  unfold set_oa. destruct s; cbn -[arr_slice arr_upd adler32_upd crc32_upd wrap64 Z.ltb Z.eqb Z.sub Z.add].
  match goal with |- context [if ?w =? 1 then _ else _] => destruct (w =? 1); [reflexivity|]; destruct (w =? 2); reflexivity end.
Qed.
End OA.

Create HintDb oa.
#[export] Hint Rewrite oa_w_size oa_w_mask oa_window oa_window_size oa_prev oa_head oa_ins_h oa_hash_size oa_hash_shift oa_hash_mask oa_block_start
  oa_strstart oa_match_start oa_lookahead oa_insert oa_high_water oa_wrap oa_avail_in oa_input oa_next_in oa_adler oa_total_in oa_update_hash
  oa_set_window oa_set_match_start oa_set_strstart oa_set_block_start oa_set_insert oa_set_lookahead oa_set_ins_h oa_set_prev oa_set_head
  oa_set_high_water oa_slide_hash read_buf_set_oa : oa.

Lemma fill_window_insert_set_oa : forall k s str o a, fill_window_insert k (set_oa s o a) str = set_oa (fill_window_insert k s str) o a.
Proof.
  induction k as [|k IH]; intros s str o a; [reflexivity|].
  cbn [fill_window_insert]. autorewrite with oa.
  destruct (negb (ds_insert s =? 0)); [| reflexivity].
  autorewrite with oa. destruct (_ <? _); [reflexivity | apply IH].
Qed.

Lemma fw_more_set_oa : forall s o a, fw_more (set_oa s o a) = fw_more s.
Proof. intros. unfold fw_more. autorewrite with oa. reflexivity. Qed.

Lemma fw_slide_set_oa : forall s ws m o a, fw_slide (set_oa s o a) ws m = set_oa (fw_slide s ws m) o a.
Proof.
  intros s ws m o a. unfold fw_slide. autorewrite with oa.
  destruct (_ <? _); autorewrite with oa; reflexivity.
Qed.

Lemma fw_insert_set_oa : forall s o a, fw_insert (set_oa s o a) = set_oa (fw_insert s) o a.
Proof.
  intros s o a. unfold fw_insert. autorewrite with oa.
  destruct (MIN_MATCH <=? _); autorewrite with oa; [apply fill_window_insert_set_oa | reflexivity].
Qed.

Lemma fill_window_body_set_oa : forall s ws o a,
  fill_window_body (set_oa s o a) ws = (set_oa (fst (fill_window_body s ws)) o a, snd (fill_window_body s ws)).
Proof.
  intros s ws o a. rewrite !fill_window_body_eq. autorewrite with oa. rewrite fw_more_set_oa, fw_slide_set_oa.
  destruct (ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s);
    match goal with |- (if cs_avail_in (ds_strm (set_oa ?x o a)) =? 0 then _ else _) = _ =>
      rewrite (oa_avail_in o a x); destruct (cs_avail_in (ds_strm x) =? 0); [reflexivity|];
      autorewrite with oa; destruct (read_buf x _ _) as [s2 n2]; cbn [fst snd];
      autorewrite with oa; rewrite fw_insert_set_oa; reflexivity
    end.
Qed.

Lemma fill_window_loop_set_oa : forall k s ws o a, fill_window_loop k (set_oa s o a) ws = set_oa (fill_window_loop k s ws) o a.
Proof.
  induction k as [|k IH]; intros s ws o a; [reflexivity|].
  cbn [fill_window_loop]. rewrite fill_window_body_set_oa. destruct (fill_window_body s ws) as [s1 b]. cbn [fst snd].
  destruct b; [reflexivity|]. autorewrite with oa. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma fill_window_high_set_oa : forall s o a, fill_window_high (set_oa s o a) = set_oa (fill_window_high s) o a.
Proof.
  intros s o a. unfold fill_window_high. autorewrite with oa.
  destruct (_ <? _); [| reflexivity]. destruct (_ <? _); autorewrite with oa; [reflexivity|].
  destruct (_ <? _); autorewrite with oa; reflexivity.
Qed.

Theorem fill_window_set_oa : forall s o a, fill_window (set_oa s o a) = set_oa (fill_window s) o a.
Proof. intros s o a. unfold fill_window. autorewrite with oa. rewrite fill_window_loop_set_oa. apply fill_window_high_set_oa. Qed.

Lemma setdict_inner_set_oa : forall k s str n o a,
  setdict_inner k (set_oa s o a) str n = (set_oa (fst (setdict_inner k s str n)) o a, snd (setdict_inner k s str n)).
Proof.
  induction k as [|k IH]; intros s str n o a; [reflexivity|].
  cbn [setdict_inner]. autorewrite with oa. destruct (negb _); [apply IH | reflexivity].
Qed.

