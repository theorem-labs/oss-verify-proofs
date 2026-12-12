(** * M0J.DTotShiftC — W3, the S5 / DS shift lemma, part C (            ,           ;           s2): [Z.Deflate]'s
      [deflate_core] and its helpers commute with [shiftS d].
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith Lia List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZChecksum asan_agrees.Z.ZProg asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz asan_agrees.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.DTotShiftK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.DTotShiftT
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.DTotShiftL OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.DTotShiftB.
Import ListNotations.

Local Open Scope Z_scope.
Set Keyed Unification.
Local Opaque shiftS shc.
Local Opaque STORED_BLOCK STATIC_TREES DYN_TREES MIN_MATCH MAX_MATCH PRESET_DICT OS_CODE ERR_MSG LENGTH_CODES LITERALS L_CODES D_CODES BL_CODES HEAP_SIZE MAX_BITS Buf_size INIT_STATE GZIP_STATE EXTRA_STATE NAME_STATE COMMENT_STATE HCRC_STATE BUSY_STATE FINISH_STATE MIN_LOOKAHEAD WIN_INIT MAX_BL_BITS END_BLOCK REP_3_6 REPZ_3_10 REPZ_11_138 DIST_CODE_LEN SMALLEST NIL TOO_FAR MAX_STORED LIT_BUFS SIZEOF_deflate_state static_ltree_code_l static_ltree_len_l static_dtree_code_l static_dtree_len_l dist_code_l length_code_l base_length_l base_dist_l extra_lbits_l extra_dbits_l extra_blbits_l bl_order_l static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl dist_code_a length_code_a base_length_a base_dist_a extra_lbits_a extra_dbits_a extra_blbits_a bl_order_a d_code arr_u8_of arr_u16_of arr_s32_of cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out cset_msg cset_data_type cset_adler cs_in_at cs_emit cs_output cstrm_of_call zstrm_of_cs zret_of_cs set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_strm ds_of_oracle tree_fc tree_dl set_tree_fc set_tree_dl Freq Code Dad Len set_Freq set_Code set_Dad set_Len max_code set_max_code stree_has stree_Len sd_extra_bits sd_extra_base sd_elems sd_max_length sym_buf_get sym_buf_set put_byte heap_get heap_set depth_get depth_set bl_count_get bl_count_set put_short bi_reverse_loop bi_reverse bi_flush bi_windup send_bits send_code send_dcode init_block tr_init smaller pqdownheap_loop pqdownheap gen_bitlen_loop1 gen_bitlen_find gen_bitlen_loop2 gen_bitlen_loop3i gen_bitlen_loop3 gen_bitlen gen_codes_loop1 gen_codes_loop2 gen_codes build_tree_loop1 build_tree_loop2 build_tree_loop3 build_tree_loop4 build_tree tree_counts scan_tree_loop scan_tree send_tree_rep send_tree_loop send_tree build_bl_tree_loop build_bl_tree send_all_trees_loop send_all_trees tr_stored_block tr_flush_bits tr_align compress_block_sym compress_block_loop compress_block detect_loop1 detect_loop2 detect_data_type tr_flush_block tr_tally_lit tr_tally_dist tr_tally adler_csub adler32_len1 adler32_upd adler32_init crc32_upd crc32_init block_state_eqb update_hash insert_string clear_hash slide_hash_loop slide_hash read_buf fill_window_insert fill_window_body fill_window_loop fill_window_high fill_window configuration_table lm_init lm_cmpk lm_cmp_loop longest_match_body longest_match_loop longest_match putShortMSB flush_pending flush_block_only flush_block deflate_tail lz_fuel MIN deflate_stored_body deflate_stored_loop deflate_stored deflate_fast_insert deflate_fast_body deflate_fast_loop deflate_fast deflate_slow_insert deflate_slow_body deflate_slow_loop deflate_slow rle_cmpk rle_cmp_loop deflate_rle_body deflate_rle_loop deflate_rle deflate_huff_body deflate_huff_loop deflate_huff deflateStateCheck deflateResetKeep deflateReset setdict_inner setdict_outer deflateSetDictionary_m deflateBound_m compressBound_m RANK err_return run_compress_func deflate_zlib_header deflate_gzip_header deflate_trailer deflate_blocks deflate_core deflate_m C2_MAX compress2_body compress2_loop deflate_model.

Local Transparent deflateStateCheck.
Lemma shv_deflateStateCheck : forall d s, deflateStateCheck (shiftS d s) = deflateStateCheck s.
Proof. intros. cbv beta delta [deflateStateCheck]. sh_go3. Qed.
Local Opaque deflateStateCheck.
Global Hint Rewrite shv_deflateStateCheck : sh.

Local Transparent err_return.
Lemma sh_err_return : forall d s e, err_return (shiftS d s) e = shp d (err_return s e).
Proof. intros. cbv beta delta [err_return]. sh_go3. Qed.
Local Opaque err_return.
Local Transparent run_compress_func.
Lemma sh_run_compress_func : forall d s f, run_compress_func (shiftS d s) f = shp d (run_compress_func s f).
Proof. intros. cbv beta delta [run_compress_func]. sh_go3. Qed.
Local Opaque run_compress_func.
Global Hint Rewrite sh_err_return sh_run_compress_func : sh.

Local Transparent deflate_zlib_header.
Lemma sh_deflate_zlib_header : forall d s, deflate_zlib_header (shiftS d s) = shp d (deflate_zlib_header s).
Proof. intros. cbv beta delta [deflate_zlib_header]. sh_go3. Qed.
Local Opaque deflate_zlib_header.
Local Transparent deflate_gzip_header.
Lemma sh_deflate_gzip_header : forall d s, deflate_gzip_header (shiftS d s) = shp d (deflate_gzip_header s).
Proof. intros. cbv beta delta [deflate_gzip_header]. sh_go3. Qed.
Local Opaque deflate_gzip_header.
Local Transparent deflate_trailer.
Lemma sh_deflate_trailer : forall d s, deflate_trailer (shiftS d s) = shp d (deflate_trailer s).
Proof. intros. cbv beta delta [deflate_trailer]. sh_go3. Qed.
Local Opaque deflate_trailer.
Global Hint Rewrite sh_deflate_zlib_header sh_deflate_gzip_header sh_deflate_trailer : sh.

Local Transparent deflate_blocks.
Lemma sh_deflate_blocks : forall d s f, deflate_blocks (shiftS d s) f = shp d (deflate_blocks s f).
Proof. intros. cbv beta delta [deflate_blocks]. sh_go3. Qed.
Local Opaque deflate_blocks.
Global Hint Rewrite sh_deflate_blocks : sh.

Local Transparent deflate_core.
Lemma sh_deflate_core : forall d s f, deflate_core (shiftS d s) f = shp d (deflate_core s f).
Proof. intros. cbv beta delta [deflate_core]. sh_go3. Time Qed.
Local Opaque deflate_core.
