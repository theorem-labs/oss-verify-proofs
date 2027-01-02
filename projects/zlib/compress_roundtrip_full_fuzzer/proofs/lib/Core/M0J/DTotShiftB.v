(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DTotShiftB — W3, the S5 / DS shift lemma, part B (            ,           ;           s2): every function of
      live [Z/DeflateBlk.v] commutes with [shiftS d].  [deflate_stored_body] holds the other two add sites.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith Lia List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum
  ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz
  ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTotShiftK Core.M0J.DTotShiftT
  Core.M0J.DTotShiftL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.

Local Open Scope Z_scope.
Set Keyed Unification.
Local Opaque shiftS shc.
Local Opaque STORED_BLOCK STATIC_TREES DYN_TREES MIN_MATCH MAX_MATCH PRESET_DICT OS_CODE ERR_MSG LENGTH_CODES LITERALS L_CODES D_CODES BL_CODES HEAP_SIZE MAX_BITS Buf_size INIT_STATE GZIP_STATE EXTRA_STATE NAME_STATE COMMENT_STATE HCRC_STATE BUSY_STATE FINISH_STATE MIN_LOOKAHEAD WIN_INIT MAX_BL_BITS END_BLOCK REP_3_6 REPZ_3_10 REPZ_11_138 DIST_CODE_LEN SMALLEST NIL TOO_FAR MAX_STORED LIT_BUFS SIZEOF_deflate_state static_ltree_code_l static_ltree_len_l static_dtree_code_l static_dtree_len_l dist_code_l length_code_l base_length_l base_dist_l extra_lbits_l extra_dbits_l extra_blbits_l bl_order_l static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl dist_code_a length_code_a base_length_a base_dist_a extra_lbits_a extra_dbits_a extra_blbits_a bl_order_a d_code arr_u8_of arr_u16_of arr_s32_of cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out cset_msg cset_data_type cset_adler cs_in_at cs_emit cs_output cstrm_of_call zstrm_of_cs zret_of_cs set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_strm ds_of_oracle tree_fc tree_dl set_tree_fc set_tree_dl Freq Code Dad Len set_Freq set_Code set_Dad set_Len max_code set_max_code stree_has stree_Len sd_extra_bits sd_extra_base sd_elems sd_max_length sym_buf_get sym_buf_set put_byte heap_get heap_set depth_get depth_set bl_count_get bl_count_set put_short bi_reverse_loop bi_reverse bi_flush bi_windup send_bits send_code send_dcode init_block tr_init smaller pqdownheap_loop pqdownheap gen_bitlen_loop1 gen_bitlen_find gen_bitlen_loop2 gen_bitlen_loop3i gen_bitlen_loop3 gen_bitlen gen_codes_loop1 gen_codes_loop2 gen_codes build_tree_loop1 build_tree_loop2 build_tree_loop3 build_tree_loop4 build_tree tree_counts scan_tree_loop scan_tree send_tree_rep send_tree_loop send_tree build_bl_tree_loop build_bl_tree send_all_trees_loop send_all_trees tr_stored_block tr_flush_bits tr_align compress_block_sym compress_block_loop compress_block detect_loop1 detect_loop2 detect_data_type tr_flush_block tr_tally_lit tr_tally_dist tr_tally adler_csub adler32_len1 adler32_upd adler32_init crc32_upd crc32_init block_state_eqb update_hash insert_string clear_hash slide_hash_loop slide_hash read_buf fill_window_insert fill_window_body fill_window_loop fill_window_high fill_window configuration_table lm_init lm_cmpk lm_cmp_loop longest_match_body longest_match_loop longest_match putShortMSB flush_pending flush_block_only flush_block deflate_tail lz_fuel MIN deflate_stored_body deflate_stored_loop deflate_stored deflate_fast_insert deflate_fast_body deflate_fast_loop deflate_fast deflate_slow_insert deflate_slow_body deflate_slow_loop deflate_slow rle_cmpk rle_cmp_loop deflate_rle_body deflate_rle_loop deflate_rle deflate_huff_body deflate_huff_loop deflate_huff.

(** Both sides of every goal here unfold the same body, the left one at [shiftS d s]; the proof walks them in lockstep.
    - A term still carrying [shiftS] / [shc] (a let's bound term, a condition, a scrutinee) is normalized alone, in
      an equation, and put back: rewriting the whole goal retypes it per step (56 s once over deflate_stored_body).
      There [sh_if] / [shp_if] also pull a shift out of an [if], so a state-valued [if] is never split.
    - A term the two sides now share is named by [set] and its body forgotten, never inlined (the bodies rebind [s]
      ten times; inlining every let at once gave a 300 KB goal); but only once it occurs on BOTH sides, or the two
      sides would part ways.  A small let is inlined by [change_no_check] (a single zeta step; [change] retyped the
      goal, 10-30 s a call).
    - A pair scrutinee both sides share is destructed whole (no case split on its [if]s: splitting gave 541 goals on
      deflate_stored); an [if] is split only as the last resort. *)

(** (No pair-folding rewrite: folding [(shiftS d x, r)] into [shp d (x, r)] loops with [cbv delta [shp]] whenever
    the pair cannot be merged further, as in deflate_stored_body's [(s, 0, true)].  A pair-valued [if] is split.) *)

Ltac sh_has t := lazymatch t with context [shiftS _ _] => idtac | context [shc _ _] => idtac end.
Ltac sh_free t := tryif sh_has t then fail else idtac.

Ltac sh_both t :=
  lazymatch goal with |- ?L = ?R =>
    lazymatch L with context [t] => lazymatch R with context [t] => idtac end end end.

Ltac sh_small v :=
  first [ is_var v
        | lazymatch v with shiftS _ ?w => is_var w end
        | lazymatch v with shc _ ?w => is_var w end
        | lazymatch v with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac | true => idtac | false => idtac end ].

Ltac sh_zeta1 :=
  match goal with |- context [?L] =>
    lazymatch L with (let x := ?v in @?B x) =>
      sh_small v; let b := eval cbv beta in (B v) in change_no_check L with b end end.

Ltac sh_name E :=
  sh_free E; tryif sh_small E then fail else
  lazymatch E with
  | (_, _) => fail | Some _ => fail | None => fail
  | _ => sh_both E; let e := fresh "e" in set (e := E) in *; clearbody e
  end.

Ltac sh_abs1 :=
  match goal with
  | |- context [let _ := shiftS _ ?E in _] => sh_name E
  | |- context [let _ := shc _ ?E in _] => sh_name E
  | |- context [let _ := (shiftS _ ?E, _) in _] => sh_name E
  | |- context [let _ := ?E in _] => sh_name E
  end.

Ltac sh_norm3 := autorewrite with sh shout; cbn beta iota delta [fst snd].

Ltac sh_normsub E :=
  let v := fresh "v" in let Hv := fresh "Hv" in
  remember E as v eqn:Hv; progress (autorewrite with sh shout in Hv); cbn beta iota delta [fst snd] in Hv;
  subst v.

Ltac sh_head :=
  match goal with
  | |- context [let _ := ?E in _] =>
      sh_has E; tryif sh_small E then fail else
        lazymatch E with
        | shiftS _ ?w => tryif sh_free w then fail else sh_normsub E
        | shc _ ?w => tryif sh_free w then fail else sh_normsub E
        | (shiftS _ ?w, ?r) => tryif sh_free w then (tryif sh_free r then fail else sh_normsub E) else sh_normsub E
        | _ => sh_normsub E
        end
  | |- context [if ?c then _ else _] => sh_has c; sh_normsub c
  | |- context [match ?p with pair _ _ => _ end] =>
      sh_has p; lazymatch p with (_, _) => fail | _ => sh_normsub p end
  | |- context [match ?o with Some _ => _ | None => _ end] => sh_has o; sh_normsub o
  end.

Ltac sh_destr3 :=
  match goal with
  | x : rb_dst |- _ => destruct x
  | x : loop_out |- _ => destruct x
  | x : block_state |- _ => destruct x
  | |- context [match ?p with pair _ _ => _ end] =>
      sh_free p;
      lazymatch p with
      | (_, _) => fail
      | context [match _ with pair _ _ => _ end] => fail
      | _ => sh_both p; destruct p
      end
  | |- context [match ?o with Some _ => _ | None => _ end] =>
      sh_free o; lazymatch o with Some _ => fail | None => fail | _ => sh_both o; destruct o end
  | t : tree_id |- _ => destruct t
  end.

Ltac sh_split_if :=
  match goal with
  | |- context [if ?c then ?x else _] =>
      sh_free c; lazymatch c with true => fail | false => fail | _ =>
        let T := type of x in lazymatch T with context [deflate_state] => sh_both c; destruct c end end
  end.

Ltac sh_go3 :=
  repeat (first [ sh_zeta1 | sh_head | sh_abs1 | progress (cbv beta delta [shp])
                | progress (cbn beta iota delta [fst snd]) | sh_destr3 | progress sh_norm3 | sh_split_if ]);
  try first [ sh_refl | reflexivity ].
Ltac sh_go3_ih H :=
  repeat (first [ sh_zeta1 | progress (rewrite ?H) | sh_head | sh_abs1 | progress (cbv beta delta [shp])
                | progress (cbn beta iota delta [fst snd]) | sh_destr3 | progress sh_norm3 | sh_split_if ]);
  try first [ sh_refl | reflexivity ].

Local Transparent flush_block.
(** One let at a time ([LetStep.lock_step]): a let value on the shifted state is the shift of the value on the state,
    and the rest of the body sees a variable. *)
Local Ltac sh_lets d :=
  LetStep.lock_step (shiftS d) (shc d) ltac:(autorewrite with sh; unfold shp; cbn [fst snd]; sh_refl).

Lemma sh_flush_block : forall d s l, flush_block (shiftS d s) l = shp d (flush_block s l).
Proof. intros. cbv beta delta [flush_block]. sh_go3. Qed.
Local Opaque flush_block.
Global Hint Rewrite sh_flush_block : sh.

Local Transparent deflate_tail.
Lemma sh_deflate_tail : forall d s f, deflate_tail (shiftS d s) f = shp d (deflate_tail s f).
Proof. intros. cbv beta delta [deflate_tail]. sh_go3. Qed.
Local Opaque deflate_tail.

Local Transparent lz_fuel.
Lemma shv_lz_fuel : forall d s, lz_fuel (shiftS d s) = lz_fuel s.
Proof. intros. cbv beta delta [lz_fuel]. sh_go3. Qed.
Local Opaque lz_fuel.
Global Hint Rewrite sh_deflate_tail shv_lz_fuel : sh.

(** ** 1. deflate_stored: the second and third add sites *)

Local Transparent deflate_stored_body.
Lemma sh_deflate_stored_body : forall d s f m,
  deflate_stored_body (shiftS d s) f m
  = let '(s', a, b) := deflate_stored_body s f m in (shiftS d s', a, b).
Proof. intros. cbv beta delta [deflate_stored_body]. sh_go3. Qed.
Local Opaque deflate_stored_body.
Global Hint Rewrite sh_deflate_stored_body : sh.

Local Transparent deflate_stored_loop.
Lemma sh_deflate_stored_loop : forall n d s f m,
  deflate_stored_loop n (shiftS d s) f m = shp d (deflate_stored_loop n s f m).
Proof.
  induction n as [|n IH]; intros d s f m; cbn [deflate_stored_loop]; [reflexivity|]. sh_go3_ih IH.
Qed.
Local Opaque deflate_stored_loop.
Global Hint Rewrite sh_deflate_stored_loop : sh.

(** deflate_stored itself is never unfolded here: the kernel takes about 70 s to check ONE unfolding of it (measured,
    ZzPcd2KExp7: deflate_stored_body and deflate_fast_body take 0 s), since comparing two unshared copies of its
    eight sequential state-valued [if]s is exponential.  The live decomposition of Z/RefDeflStored6 (its equations
    deflate_stored_eq1 / post_loop_eq / post_hw_eq / post_slide_eq, checked once there) is rewritten instead, and
    each small helper is shifted on its own. *)

Lemma shv_t_have : forall d s, t_have (shiftS d s) = t_have s.
Proof. intros. cbv beta delta [t_have]. sh_go3. Qed.
Lemma shv_t_mb : forall d s, t_mb (shiftS d s) = t_mb s.
Proof. intros. cbv beta delta [t_mb]. sh_go3. Qed.
Global Hint Rewrite shv_t_have shv_t_mb : sh.

Lemma sh_hw_st : forall d s, hw_st (shiftS d s) = shiftS d (hw_st s).
Proof. intros. cbv beta delta [hw_st]. sh_go3. Qed.
Lemma sh_st_wupd : forall d s u, st_wupd (shiftS d s) u = shiftS d (st_wupd s u).
Proof. intros. cbv beta delta [st_wupd]. sh_go3. Qed.
Lemma sh_st_slide3 : forall d s h, st_slide3 (shiftS d s) h = shp d (st_slide3 s h).
Proof. intros. cbv beta delta [st_slide3]. sh_go3. Qed.
Lemma sh_st_fillw : forall d s h, st_fillw (shiftS d s) h = shiftS d (st_fillw s h).
Proof. intros. cbv beta delta [st_fillw]. sh_go3. Qed.
Lemma sh_st_final : forall d s f, st_final (shiftS d s) f = shp d (st_final s f).
Proof. intros. cbv beta delta [st_final]. sh_go3. Qed.
Global Hint Rewrite sh_hw_st sh_st_wupd sh_st_slide3 sh_st_fillw sh_st_final : sh.

Lemma sh_post_slide : forall d s h f, post_slide (shiftS d s) h f = shp d (post_slide s h f).
Proof. intros. rewrite !post_slide_eq. sh_go3. Qed.
Global Hint Rewrite sh_post_slide : sh.

Lemma sh_post_hw : forall d s l f, post_hw (shiftS d s) l f = shp d (post_hw s l f).
Proof. intros. rewrite !post_hw_eq. sh_go3. Qed.
Global Hint Rewrite sh_post_hw : sh.

Lemma sh_deflate_stored : forall d s f, deflate_stored (shiftS d s) f = shp d (deflate_stored s f).
Proof.
  intros. rewrite !deflate_stored_eq1. autorewrite with sh.
  destruct (deflate_stored_loop _ s f _) as [s1 last]. cbv beta delta [shp]. cbn [fst snd].
  rewrite !post_loop_eq. autorewrite with sh. cbv beta delta [shp]. cbn [fst snd]. reflexivity.
Qed.
Global Hint Rewrite sh_deflate_stored : sh.

(** ** 2. deflate_fast *)

Local Transparent deflate_fast_insert.
Lemma sh_deflate_fast_insert : forall n d s, deflate_fast_insert n (shiftS d s) = shiftS d (deflate_fast_insert n s).
Proof.
  induction n as [|n IH]; intros d s; cbn [deflate_fast_insert]; [reflexivity|]. sh_go3_ih IH.
Qed.
Local Opaque deflate_fast_insert.
Global Hint Rewrite sh_deflate_fast_insert : sh.

Local Transparent deflate_fast_body.
Lemma sh_deflate_fast_body : forall d s f, deflate_fast_body (shiftS d s) f = shp d (deflate_fast_body s f).
Proof. intros. cbv beta delta [deflate_fast_body]. sh_lets d. Qed.
Local Opaque deflate_fast_body.
Global Hint Rewrite sh_deflate_fast_body : sh.

Local Transparent deflate_fast_loop.
Lemma sh_deflate_fast_loop : forall n d s f, deflate_fast_loop n (shiftS d s) f = shp d (deflate_fast_loop n s f).
Proof.
  induction n as [|n IH]; intros d s f; cbn [deflate_fast_loop]; [reflexivity|]. sh_go3_ih IH.
Qed.
Local Opaque deflate_fast_loop.
Global Hint Rewrite sh_deflate_fast_loop : sh.

Local Transparent deflate_fast.
Lemma sh_deflate_fast : forall d s f, deflate_fast (shiftS d s) f = shp d (deflate_fast s f).
Proof. intros. cbv beta delta [deflate_fast]. sh_go3. Qed.
Local Opaque deflate_fast.
Global Hint Rewrite sh_deflate_fast : sh.

(** ** 3. deflate_slow *)

Local Transparent deflate_slow_insert.
Lemma sh_deflate_slow_insert : forall n d s m,
  deflate_slow_insert n (shiftS d s) m = shiftS d (deflate_slow_insert n s m).
Proof.
  induction n as [|n IH]; intros d s m; cbn [deflate_slow_insert]; [reflexivity|]. sh_go3_ih IH.
Qed.
Local Opaque deflate_slow_insert.
Global Hint Rewrite sh_deflate_slow_insert : sh.

Local Transparent deflate_slow_body.
Lemma sh_deflate_slow_body : forall d s f, deflate_slow_body (shiftS d s) f = shp d (deflate_slow_body s f).
Proof. intros. cbv beta delta [deflate_slow_body]. sh_lets d. Qed.
Local Opaque deflate_slow_body.
Global Hint Rewrite sh_deflate_slow_body : sh.

Local Transparent deflate_slow_loop.
Lemma sh_deflate_slow_loop : forall n d s f, deflate_slow_loop n (shiftS d s) f = shp d (deflate_slow_loop n s f).
Proof.
  induction n as [|n IH]; intros d s f; cbn [deflate_slow_loop]; [reflexivity|]. sh_go3_ih IH.
Qed.
Local Opaque deflate_slow_loop.
Global Hint Rewrite sh_deflate_slow_loop : sh.

Local Transparent deflate_slow.
Lemma sh_deflate_slow : forall d s f, deflate_slow (shiftS d s) f = shp d (deflate_slow s f).
Proof. intros. cbv beta delta [deflate_slow]. sh_go3. Qed.
Local Opaque deflate_slow.
Global Hint Rewrite sh_deflate_slow : sh.

(** ** 4. deflate_rle, deflate_huff *)

Local Transparent deflate_rle_body.
Lemma sh_deflate_rle_body : forall d s f, deflate_rle_body (shiftS d s) f = shp d (deflate_rle_body s f).
Proof. intros. cbv beta delta [deflate_rle_body]. sh_lets d. Qed.
Local Opaque deflate_rle_body.
Global Hint Rewrite sh_deflate_rle_body : sh.

Local Transparent deflate_rle_loop.
Lemma sh_deflate_rle_loop : forall n d s f, deflate_rle_loop n (shiftS d s) f = shp d (deflate_rle_loop n s f).
Proof.
  induction n as [|n IH]; intros d s f; cbn [deflate_rle_loop]; [reflexivity|]. sh_go3_ih IH.
Qed.
Local Opaque deflate_rle_loop.
Global Hint Rewrite sh_deflate_rle_loop : sh.

Local Transparent deflate_rle.
Lemma sh_deflate_rle : forall d s f, deflate_rle (shiftS d s) f = shp d (deflate_rle s f).
Proof. intros. cbv beta delta [deflate_rle]. sh_go3. Qed.
Local Opaque deflate_rle.

Local Transparent deflate_huff_body.
Lemma sh_deflate_huff_body : forall d s f, deflate_huff_body (shiftS d s) f = shp d (deflate_huff_body s f).
Proof. intros. cbv beta delta [deflate_huff_body]. sh_go3. Qed.
Local Opaque deflate_huff_body.
Global Hint Rewrite sh_deflate_rle sh_deflate_huff_body : sh.

Local Transparent deflate_huff_loop.
Lemma sh_deflate_huff_loop : forall n d s f, deflate_huff_loop n (shiftS d s) f = shp d (deflate_huff_loop n s f).
Proof.
  induction n as [|n IH]; intros d s f; cbn [deflate_huff_loop]; [reflexivity|]. sh_go3_ih IH.
Qed.
Local Opaque deflate_huff_loop.
Global Hint Rewrite sh_deflate_huff_loop : sh.

Local Transparent deflate_huff.
Lemma sh_deflate_huff : forall d s f, deflate_huff (shiftS d s) f = shp d (deflate_huff s f).
Proof. intros. cbv beta delta [deflate_huff]. sh_go3. Qed.
Local Opaque deflate_huff.
Global Hint Rewrite sh_deflate_huff : sh.
