(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.Br_reset: deflateReset keeps [dinv] ([DA_PathBr.dinv_reset])

    gz_comp resets a finished stream before the next member ([state->reset]).  On a gzio stream ([PATG4]: wrap 2,
    or -2 after the trailer) deflateReset is [rst s := LM (tr_init (RK0 (set_wrap s 2)))] ([dreset_eq4]; the kit's
    [RefDeflateInitLib.deflateReset_eq] at wrap 2, GzW.DReset's [deflateReset_eq_any] at -2, restated here
    because DReset sits on the machine layer).  [rst_DD] is the kit's [DD] after it, field by field: the
    projections of [rst s] are [rst_*] (each by conversion), the fresh trees give [BQ] ([BQ_fresh], as
    [RefDeflSafeI5b.dFg_BQ]), the cleared head gives the hash chains ([CHAIN_heads0], [cleared_get]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.TreeModel
  ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeL1 ubsan_halts.Z.RefDeflSafeFBT
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_pat.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** deflateReset's state on a gzio stream *)
Definition rst (s : deflate_state) : deflate_state := LM (tr_init (RK0 (set_wrap s 2))).

Lemma set_wrap_same : forall s, ds_wrap s = 2 -> set_wrap s 2 = s.
Proof. intros s W. destruct s; cbn in W |- *. subst. reflexivity. Qed.

Lemma dreset_eq4 : forall s, deflateStateCheck s = false -> PATG4 s -> deflateReset s = (rst s, Z_OK).
Proof.
  intros s Hc P. unfold rst. destruct (PATG4_wrap2 s P) as [W|W].
  - rewrite (deflateReset_eq s Hc ltac:(rewrite W; lia)). rewrite (set_wrap_same s W). reflexivity.
  - cbv beta zeta delta [deflateReset deflateResetKeep RK0]. rewrite Hc.
    replace (ds_wrap (set_pending_out (set_pending (set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
      with true by (symmetry; apply Z.ltb_lt; destruct s; cbn in W |- *; lia).
    cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM.
    destruct s; cbn in W. subst. reflexivity.
Qed.

(** the projections of [rst s] *)
Lemma rst_status : forall s, ds_status (rst s) = GZIP_STATE. Proof. intros; reflexivity. Qed.
Lemma rst_dsc : forall s, deflateStateCheck (rst s) = false. Proof. intros; reflexivity. Qed.
Lemma rst_wrap : forall s, ds_wrap (rst s) = 2. Proof. intros; reflexivity. Qed.
Lemma rst_window_blk : forall s, ds_window_blk (rst s) = ds_window_blk s. Proof. intros; reflexivity. Qed.
Lemma rst_prev_blk : forall s, ds_prev_blk (rst s) = ds_prev_blk s. Proof. intros; reflexivity. Qed.
Lemma rst_head_blk : forall s, ds_head_blk (rst s) = ds_head_blk s. Proof. intros; reflexivity. Qed.
Lemma rst_pending_buf_blk : forall s, ds_pending_buf_blk (rst s) = ds_pending_buf_blk s. Proof. intros; reflexivity. Qed.
Lemma rst_w_bits : forall s, ds_w_bits (rst s) = ds_w_bits s. Proof. intros; reflexivity. Qed.
Lemma rst_w_size : forall s, ds_w_size (rst s) = ds_w_size s. Proof. intros; reflexivity. Qed.
Lemma rst_w_mask : forall s, ds_w_mask (rst s) = ds_w_mask s. Proof. intros; reflexivity. Qed.
Lemma rst_window_size : forall s, ds_window_size (rst s) = 2 * ds_w_size s. Proof. intros; reflexivity. Qed.
Lemma rst_hash_bits : forall s, ds_hash_bits (rst s) = ds_hash_bits s. Proof. intros; reflexivity. Qed.
Lemma rst_hash_size : forall s, ds_hash_size (rst s) = ds_hash_size s. Proof. intros; reflexivity. Qed.
Lemma rst_hash_mask : forall s, ds_hash_mask (rst s) = ds_hash_mask s. Proof. intros; reflexivity. Qed.
Lemma rst_hash_shift : forall s, ds_hash_shift (rst s) = ds_hash_shift s. Proof. intros; reflexivity. Qed.
Lemma rst_lit_bufsize : forall s, ds_lit_bufsize (rst s) = ds_lit_bufsize s. Proof. intros; reflexivity. Qed.
Lemma rst_pending_buf_size : forall s, ds_pending_buf_size (rst s) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma rst_sym_end : forall s, ds_sym_end (rst s) = ds_sym_end s. Proof. intros; reflexivity. Qed.
Lemma rst_window : forall s, ds_window (rst s) = ds_window s. Proof. intros; reflexivity. Qed.
Lemma rst_prev : forall s, ds_prev (rst s) = ds_prev s. Proof. intros; reflexivity. Qed.
Lemma rst_head : forall s,
  ds_head (rst s) = arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0.
Proof. intros; reflexivity. Qed.
Lemma rst_pending_buf : forall s, ds_pending_buf (rst s) = ds_pending_buf s. Proof. intros; reflexivity. Qed.
Lemma rst_ltree_fc : forall s,
  ds_dyn_ltree_fc (rst s) = arr_set (arr_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) END_BLOCK (wrap16 1).
Proof. intros; reflexivity. Qed.
Lemma rst_ltree_dl : forall s, ds_dyn_ltree_dl (rst s) = ds_dyn_ltree_dl s. Proof. intros; reflexivity. Qed.
Lemma rst_dtree_fc : forall s, ds_dyn_dtree_fc (rst s) = arr_fill (ds_dyn_dtree_fc s) 0 D_CODES 0. Proof. intros; reflexivity. Qed.
Lemma rst_dtree_dl : forall s, ds_dyn_dtree_dl (rst s) = ds_dyn_dtree_dl s. Proof. intros; reflexivity. Qed.
Lemma rst_bltree_fc : forall s, ds_bl_tree_fc (rst s) = arr_fill (ds_bl_tree_fc s) 0 BL_CODES 0. Proof. intros; reflexivity. Qed.
Lemma rst_bltree_dl : forall s, ds_bl_tree_dl (rst s) = ds_bl_tree_dl s. Proof. intros; reflexivity. Qed.
Lemma rst_bl_count : forall s, ds_bl_count (rst s) = ds_bl_count s. Proof. intros; reflexivity. Qed.
Lemma rst_heap : forall s, ds_heap (rst s) = ds_heap s. Proof. intros; reflexivity. Qed.
Lemma rst_depth : forall s, ds_depth (rst s) = ds_depth s. Proof. intros; reflexivity. Qed.
Lemma rst_gzhead : forall s, ds_gzhead (rst s) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma rst_method : forall s, ds_method (rst s) = ds_method s. Proof. intros; reflexivity. Qed.
Lemma rst_level : forall s, ds_level (rst s) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma rst_strategy : forall s, ds_strategy (rst s) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma rst_strstart : forall s, ds_strstart (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_insert : forall s, ds_insert (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_lookahead : forall s, ds_lookahead (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_match_start : forall s, ds_match_start (rst s) = ds_match_start s. Proof. intros; reflexivity. Qed.
Lemma rst_ins_h : forall s, ds_ins_h (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_high_water : forall s, ds_high_water (rst s) = ds_high_water s. Proof. intros; reflexivity. Qed.
Lemma rst_last_flush : forall s, ds_last_flush (rst s) = -2. Proof. intros; reflexivity. Qed.
Lemma rst_pending_out : forall s, ds_pending_out (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_pending : forall s, ds_pending (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_bi_valid : forall s, ds_bi_valid (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_bi_buf : forall s, ds_bi_buf (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_good : forall s, ds_good_match (rst s) = cfg_good (ds_level s). Proof. intros; reflexivity. Qed.
Lemma rst_lazy : forall s, ds_max_lazy_match (rst s) = cfg_lazy (ds_level s). Proof. intros; reflexivity. Qed.
Lemma rst_nice : forall s, ds_nice_match (rst s) = cfg_nice (ds_level s). Proof. intros; reflexivity. Qed.
Lemma rst_chain : forall s, ds_max_chain_length (rst s) = cfg_chain (ds_level s). Proof. intros; reflexivity. Qed.
Lemma rst_match_length : forall s, ds_match_length (rst s) = MIN_MATCH - 1. Proof. intros; reflexivity. Qed.
Lemma rst_prev_length : forall s, ds_prev_length (rst s) = MIN_MATCH - 1. Proof. intros; reflexivity. Qed.
Lemma rst_match_available : forall s, ds_match_available (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_prev_match : forall s, ds_prev_match (rst s) = ds_prev_match s. Proof. intros; reflexivity. Qed.
Lemma rst_matches : forall s, ds_matches (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_sym_next : forall s, ds_sym_next (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_opt_len : forall s, ds_opt_len (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_static_len : forall s, ds_static_len (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_block_start : forall s, ds_block_start (rst s) = 0. Proof. intros; reflexivity. Qed.
Lemma rst_nsym : forall s, nsym (rst s) = 0. Proof. intros; reflexivity. Qed.

#[local] Hint Rewrite rst_status rst_dsc rst_wrap rst_window_blk rst_prev_blk rst_head_blk rst_pending_buf_blk rst_w_bits
  rst_w_size rst_w_mask rst_window_size rst_hash_bits rst_hash_size rst_hash_mask rst_hash_shift rst_lit_bufsize
  rst_pending_buf_size rst_sym_end rst_window rst_prev rst_head rst_pending_buf rst_ltree_fc rst_ltree_dl rst_dtree_fc
  rst_dtree_dl rst_bltree_fc rst_bltree_dl rst_bl_count rst_heap rst_depth rst_gzhead rst_method rst_level
  rst_strategy rst_strstart rst_insert rst_lookahead rst_match_start rst_ins_h rst_high_water rst_last_flush
  rst_pending_out rst_pending rst_bi_valid rst_bi_buf rst_good rst_lazy rst_nice rst_chain rst_match_length
  rst_prev_length rst_match_available rst_prev_match rst_matches rst_sym_next rst_opt_len rst_static_len
  rst_block_start rst_nsym : rstdb.

Lemma rst_dwf : forall s, dwf s -> ds_w_size s = 32768 -> dwf (rst s).
Proof.
  intros s D WS.
  pose proof (df_hl _ D) as Hhl. pose proof (df_tl _ D) as Htl. pose proof (df_pend _ D) as Hpend.
  destruct D. constructor; autorewrite with rstdb; try assumption; try reflexivity; try lia;
    first
    [ rewrite arr_len_fill, arr_len_set; exact Hhl
    | unfold tree_lens in *; autorewrite with rstdb; rewrite ?arr_len_set, ?arr_len_fill; exact Htl
    | intros i Hi; rewrite (cleared_get (ds_head s) (ds_hash_size s) i Hhl Hi); lia
    | unfold GZIP_STATE; lia ].
Qed.

Lemma rst_BQ : forall s, tree_lens s -> BQ (rst s) /\ nsym (rst s) = 0.
Proof.
  intros s (FL & _ & FD & _ & FB & _).
  apply BQ_fresh; autorewrite with rstdb.
  - reflexivity.
  - intros c Hc. unfold L_CODES, LITERALS, LENGTH_CODES in *. rewrite arr_get_set. unfold arr_inb. rewrite arr_len_fill, FL.
    unfold END_BLOCK. destruct (Z.eqb_spec 256 c) as [<-|Hne].
    + replace ((256 =? 256) && ((0 <=? 256) && (256 <? 573))) with true by reflexivity. reflexivity.
    + replace (256 =? c) with false by (symmetry; apply Z.eqb_neq; exact Hne). cbn [andb].
      rewrite arr_get_fill. unfold arr_inb. rewrite FL.
      replace ((0 <=? c) && (c <? 0 + Z.max 0 286) && ((0 <=? c) && (c <? 573))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      try replace (c =? 256) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - intros d Hd. unfold D_CODES in *. rewrite arr_get_fill. unfold arr_inb. rewrite FD.
    replace ((0 <=? d) && (d <? 0 + Z.max 0 30) && ((0 <=? d) && (d <? 61))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  - intros b Hb. unfold BL_CODES in *. rewrite arr_get_fill. unfold arr_inb. rewrite FB.
    replace ((0 <=? b) && (b <? 0 + Z.max 0 19) && ((0 <=? b) && (b <? 39))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
Qed.

(** [RefDeflSafeI5b.fill_cells], restated outside that file's section (its proof may take the section's
    hypotheses along) *)
Lemma fill_cells4 : forall (a : arr) ofs n i, (forall j, 0 <= arr_get a j < 65536) ->
  0 <= arr_get (arr_fill a ofs n 0) i < 65536.
Proof. intros a ofs n i Ha. rewrite arr_get_fill. destruct (_ && _); [lia | apply Ha]. Qed.

Lemma rst_DX : forall s, dwf s -> DX s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 -> DX (rst s).
Proof.
  intros s D X WS LBS.
  pose proof (df_hl _ D) as Hhl. pose proof (df_wsz _ D) as Hwsz.
  destruct (rst_BQ s (df_tl _ D)) as [(Q1 & Q2 & Q3 & Q4) Qn].
  pose proof (dx_tfc _ X) as Xtfc. pose proof (dx_tdl _ X) as Xtdl.
  destruct X. constructor; autorewrite with rstdb; try assumption; unfold MIN_MATCH, MAX_MATCH in *; try lia;
    first
    [ symmetry; apply cfg_eta
    | exact Q3
    | exact Q4
    | intros t i; destruct t; cbn [tree_fc]; autorewrite with rstdb;
      [ rewrite arr_get_set; destruct (_ && _);
        [ pose proof (wrap16_range 1) as W; change (2 ^ 16) with 65536 in W; lia
        | apply fill_cells4; intros j; exact (Xtfc TL j) ]
      | apply fill_cells4; intros j; exact (Xtfc TD j)
      | apply fill_cells4; intros j; exact (Xtfc TB j) ]
    | intros t i; destruct t; exact (Xtdl _ i)
    | intros _; apply CHAIN_heads0; intros h Hh; autorewrite with rstdb in *;
      exact (cleared_get (ds_head s) (ds_hash_size s) h Hhl Hh) ].
Qed.

Lemma rst_zok : forall s, zstrm_okP (zstrm_of_cs (ds_strm (rst s))).
Proof.
  intros s. unfold zstrm_okP.
  change (zs_total_in (zstrm_of_cs (ds_strm (rst s)))) with 0.
  change (zs_total_out (zstrm_of_cs (ds_strm (rst s)))) with 0.
  change (zs_adler (zstrm_of_cs (ds_strm (rst s)))) with crc32_init.
  change (zs_data_type (zstrm_of_cs (ds_strm (rst s)))) with Z_UNKNOWN.
  unfold crc32_init, Z_UNKNOWN. lia.
Qed.

Theorem dinv_reset_g4 : forall ds, dinv ds -> dinv (fst (deflateReset ds)).
Proof.
  intros s (HDD & P & WS & HS & LBS & ZOK). pose proof HDD as [D X].
  rewrite (dreset_eq4 s (df_status _ D) P). cbn [fst].
  split; [split; [exact (rst_dwf s D WS) | exact (rst_DX s D X WS LBS)]|].
  split; [constructor; [left; apply rst_wrap | left; apply rst_status]|].
  split; [rewrite rst_w_size; exact WS|]. split; [rewrite rst_hash_size; exact HS|].
  split; [rewrite rst_lit_bufsize; exact LBS | exact (rst_zok s)].
Qed.
