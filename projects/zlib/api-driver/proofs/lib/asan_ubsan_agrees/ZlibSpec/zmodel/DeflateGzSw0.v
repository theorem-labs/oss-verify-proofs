(*              (Part D, E15 M5, GZH_BLIND;                     shape (A),           owner): the deflate model reads
   a state's gzhead only as a zero test (DeflateGz.deflate_gzip_header_g), so deflate_core_g run on a state whose gzhead
   holds another value of the same zero-ness gives the same result with that value in gzhead. E7 at gzhead <> 0 needs
   it: srep_def's twin keys the header record by its ID, the walk's run state holds its ADDRESS (ZdDeflRepU's
   set_gzhead ds gh).
   GENERATED bottom-up from the model's call tree (                  ,                       ,                  ,
                       ,                    ): one commutation lemma per state function, in the rewrite base gzsw; the
   few bodies the walk cannot pair (N-tuple matches, the two readers of gzhead) are written by hand in
                     *.v and placed bottom-up like the rest. The two readers of gzhead go through copies with the
   zero test as a parameter (deflate_gzip_header_gz / deflate_core_gz), so the premise forms need no "gzhead kept"
   lemma. The results: gzh_blind_core / gzh_blind_gm (last file). Model level, lia-neutral: no `::=`, no global
   opacity change. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
Local Open Scope Z_scope.
Lemma gzsw_ds_status : forall s g, ds_status (set_gzhead s g) = ds_status s.
Proof. reflexivity. Qed.
Lemma gzsw_set_status : forall s g v, set_status (set_gzhead s g) v = set_gzhead (set_status s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_buf : forall s g, ds_pending_buf (set_gzhead s g) = ds_pending_buf s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_buf : forall s g v, set_pending_buf (set_gzhead s g) v = set_gzhead (set_pending_buf s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_buf_size : forall s g, ds_pending_buf_size (set_gzhead s g) = ds_pending_buf_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_buf_size : forall s g v, set_pending_buf_size (set_gzhead s g) v = set_gzhead (set_pending_buf_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_out : forall s g, ds_pending_out (set_gzhead s g) = ds_pending_out s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_out : forall s g v, set_pending_out (set_gzhead s g) v = set_gzhead (set_pending_out s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending : forall s g, ds_pending (set_gzhead s g) = ds_pending s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending : forall s g v, set_pending (set_gzhead s g) v = set_gzhead (set_pending s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_wrap : forall s g, ds_wrap (set_gzhead s g) = ds_wrap s.
Proof. reflexivity. Qed.
Lemma gzsw_set_wrap : forall s g v, set_wrap (set_gzhead s g) v = set_gzhead (set_wrap s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_gzhead : forall s g, ds_gzhead (set_gzhead s g) = g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_gzindex : forall s g, ds_gzindex (set_gzhead s g) = ds_gzindex s.
Proof. reflexivity. Qed.
Lemma gzsw_set_gzindex : forall s g v, set_gzindex (set_gzhead s g) v = set_gzhead (set_gzindex s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_method : forall s g, ds_method (set_gzhead s g) = ds_method s.
Proof. reflexivity. Qed.
Lemma gzsw_set_method : forall s g v, set_method (set_gzhead s g) v = set_gzhead (set_method s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_last_flush : forall s g, ds_last_flush (set_gzhead s g) = ds_last_flush s.
Proof. reflexivity. Qed.
Lemma gzsw_set_last_flush : forall s g v, set_last_flush (set_gzhead s g) v = set_gzhead (set_last_flush s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_w_size : forall s g, ds_w_size (set_gzhead s g) = ds_w_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_w_size : forall s g v, set_w_size (set_gzhead s g) v = set_gzhead (set_w_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_w_bits : forall s g, ds_w_bits (set_gzhead s g) = ds_w_bits s.
Proof. reflexivity. Qed.
Lemma gzsw_set_w_bits : forall s g v, set_w_bits (set_gzhead s g) v = set_gzhead (set_w_bits s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_w_mask : forall s g, ds_w_mask (set_gzhead s g) = ds_w_mask s.
Proof. reflexivity. Qed.
Lemma gzsw_set_w_mask : forall s g v, set_w_mask (set_gzhead s g) v = set_gzhead (set_w_mask s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_window : forall s g, ds_window (set_gzhead s g) = ds_window s.
Proof. reflexivity. Qed.
Lemma gzsw_set_window : forall s g v, set_window (set_gzhead s g) v = set_gzhead (set_window s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_window_size : forall s g, ds_window_size (set_gzhead s g) = ds_window_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_window_size : forall s g v, set_window_size (set_gzhead s g) v = set_gzhead (set_window_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev : forall s g, ds_prev (set_gzhead s g) = ds_prev s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev : forall s g v, set_prev (set_gzhead s g) v = set_gzhead (set_prev s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_head : forall s g, ds_head (set_gzhead s g) = ds_head s.
Proof. reflexivity. Qed.
Lemma gzsw_set_head : forall s g v, set_head (set_gzhead s g) v = set_gzhead (set_head s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_ins_h : forall s g, ds_ins_h (set_gzhead s g) = ds_ins_h s.
Proof. reflexivity. Qed.
Lemma gzsw_set_ins_h : forall s g v, set_ins_h (set_gzhead s g) v = set_gzhead (set_ins_h s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_size : forall s g, ds_hash_size (set_gzhead s g) = ds_hash_size s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_size : forall s g v, set_hash_size (set_gzhead s g) v = set_gzhead (set_hash_size s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_bits : forall s g, ds_hash_bits (set_gzhead s g) = ds_hash_bits s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_bits : forall s g v, set_hash_bits (set_gzhead s g) v = set_gzhead (set_hash_bits s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_mask : forall s g, ds_hash_mask (set_gzhead s g) = ds_hash_mask s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_mask : forall s g v, set_hash_mask (set_gzhead s g) v = set_gzhead (set_hash_mask s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_hash_shift : forall s g, ds_hash_shift (set_gzhead s g) = ds_hash_shift s.
Proof. reflexivity. Qed.
Lemma gzsw_set_hash_shift : forall s g v, set_hash_shift (set_gzhead s g) v = set_gzhead (set_hash_shift s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_block_start : forall s g, ds_block_start (set_gzhead s g) = ds_block_start s.
Proof. reflexivity. Qed.
Lemma gzsw_set_block_start : forall s g v, set_block_start (set_gzhead s g) v = set_gzhead (set_block_start s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_match_length : forall s g, ds_match_length (set_gzhead s g) = ds_match_length s.
Proof. reflexivity. Qed.
Lemma gzsw_set_match_length : forall s g v, set_match_length (set_gzhead s g) v = set_gzhead (set_match_length s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev_match : forall s g, ds_prev_match (set_gzhead s g) = ds_prev_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev_match : forall s g v, set_prev_match (set_gzhead s g) v = set_gzhead (set_prev_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_match_available : forall s g, ds_match_available (set_gzhead s g) = ds_match_available s.
Proof. reflexivity. Qed.
Lemma gzsw_set_match_available : forall s g v, set_match_available (set_gzhead s g) v = set_gzhead (set_match_available s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_strstart : forall s g, ds_strstart (set_gzhead s g) = ds_strstart s.
Proof. reflexivity. Qed.
Lemma gzsw_set_strstart : forall s g v, set_strstart (set_gzhead s g) v = set_gzhead (set_strstart s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_match_start : forall s g, ds_match_start (set_gzhead s g) = ds_match_start s.
Proof. reflexivity. Qed.
Lemma gzsw_set_match_start : forall s g v, set_match_start (set_gzhead s g) v = set_gzhead (set_match_start s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_lookahead : forall s g, ds_lookahead (set_gzhead s g) = ds_lookahead s.
Proof. reflexivity. Qed.
Lemma gzsw_set_lookahead : forall s g v, set_lookahead (set_gzhead s g) v = set_gzhead (set_lookahead s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev_length : forall s g, ds_prev_length (set_gzhead s g) = ds_prev_length s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev_length : forall s g v, set_prev_length (set_gzhead s g) v = set_gzhead (set_prev_length s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_max_chain_length : forall s g, ds_max_chain_length (set_gzhead s g) = ds_max_chain_length s.
Proof. reflexivity. Qed.
Lemma gzsw_set_max_chain_length : forall s g v, set_max_chain_length (set_gzhead s g) v = set_gzhead (set_max_chain_length s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_max_lazy_match : forall s g, ds_max_lazy_match (set_gzhead s g) = ds_max_lazy_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_max_lazy_match : forall s g v, set_max_lazy_match (set_gzhead s g) v = set_gzhead (set_max_lazy_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_level : forall s g, ds_level (set_gzhead s g) = ds_level s.
Proof. reflexivity. Qed.
Lemma gzsw_set_level : forall s g v, set_level (set_gzhead s g) v = set_gzhead (set_level s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_strategy : forall s g, ds_strategy (set_gzhead s g) = ds_strategy s.
Proof. reflexivity. Qed.
Lemma gzsw_set_strategy : forall s g v, set_strategy (set_gzhead s g) v = set_gzhead (set_strategy s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_good_match : forall s g, ds_good_match (set_gzhead s g) = ds_good_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_good_match : forall s g v, set_good_match (set_gzhead s g) v = set_gzhead (set_good_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_nice_match : forall s g, ds_nice_match (set_gzhead s g) = ds_nice_match s.
Proof. reflexivity. Qed.
Lemma gzsw_set_nice_match : forall s g v, set_nice_match (set_gzhead s g) v = set_gzhead (set_nice_match s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_ltree_fc : forall s g, ds_dyn_ltree_fc (set_gzhead s g) = ds_dyn_ltree_fc s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_ltree_fc : forall s g v, set_dyn_ltree_fc (set_gzhead s g) v = set_gzhead (set_dyn_ltree_fc s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_ltree_dl : forall s g, ds_dyn_ltree_dl (set_gzhead s g) = ds_dyn_ltree_dl s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_ltree_dl : forall s g v, set_dyn_ltree_dl (set_gzhead s g) v = set_gzhead (set_dyn_ltree_dl s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_dtree_fc : forall s g, ds_dyn_dtree_fc (set_gzhead s g) = ds_dyn_dtree_fc s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_dtree_fc : forall s g v, set_dyn_dtree_fc (set_gzhead s g) v = set_gzhead (set_dyn_dtree_fc s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_dyn_dtree_dl : forall s g, ds_dyn_dtree_dl (set_gzhead s g) = ds_dyn_dtree_dl s.
Proof. reflexivity. Qed.
Lemma gzsw_set_dyn_dtree_dl : forall s g v, set_dyn_dtree_dl (set_gzhead s g) v = set_gzhead (set_dyn_dtree_dl s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_tree_fc : forall s g, ds_bl_tree_fc (set_gzhead s g) = ds_bl_tree_fc s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_tree_fc : forall s g v, set_bl_tree_fc (set_gzhead s g) v = set_gzhead (set_bl_tree_fc s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_tree_dl : forall s g, ds_bl_tree_dl (set_gzhead s g) = ds_bl_tree_dl s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_tree_dl : forall s g v, set_bl_tree_dl (set_gzhead s g) v = set_gzhead (set_bl_tree_dl s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_l_max_code : forall s g, ds_l_max_code (set_gzhead s g) = ds_l_max_code s.
Proof. reflexivity. Qed.
Lemma gzsw_set_l_max_code : forall s g v, set_l_max_code (set_gzhead s g) v = set_gzhead (set_l_max_code s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_d_max_code : forall s g, ds_d_max_code (set_gzhead s g) = ds_d_max_code s.
Proof. reflexivity. Qed.
Lemma gzsw_set_d_max_code : forall s g v, set_d_max_code (set_gzhead s g) v = set_gzhead (set_d_max_code s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_max_code : forall s g, ds_bl_max_code (set_gzhead s g) = ds_bl_max_code s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_max_code : forall s g v, set_bl_max_code (set_gzhead s g) v = set_gzhead (set_bl_max_code s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bl_count : forall s g, ds_bl_count (set_gzhead s g) = ds_bl_count s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bl_count : forall s g v, set_bl_count (set_gzhead s g) v = set_gzhead (set_bl_count s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_heap : forall s g, ds_heap (set_gzhead s g) = ds_heap s.
Proof. reflexivity. Qed.
Lemma gzsw_set_heap : forall s g v, set_heap (set_gzhead s g) v = set_gzhead (set_heap s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_heap_len : forall s g, ds_heap_len (set_gzhead s g) = ds_heap_len s.
Proof. reflexivity. Qed.
Lemma gzsw_set_heap_len : forall s g v, set_heap_len (set_gzhead s g) v = set_gzhead (set_heap_len s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_heap_max : forall s g, ds_heap_max (set_gzhead s g) = ds_heap_max s.
Proof. reflexivity. Qed.
Lemma gzsw_set_heap_max : forall s g v, set_heap_max (set_gzhead s g) v = set_gzhead (set_heap_max s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_depth : forall s g, ds_depth (set_gzhead s g) = ds_depth s.
Proof. reflexivity. Qed.
Lemma gzsw_set_depth : forall s g v, set_depth (set_gzhead s g) v = set_gzhead (set_depth s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_lit_bufsize : forall s g, ds_lit_bufsize (set_gzhead s g) = ds_lit_bufsize s.
Proof. reflexivity. Qed.
Lemma gzsw_set_lit_bufsize : forall s g v, set_lit_bufsize (set_gzhead s g) v = set_gzhead (set_lit_bufsize s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_sym_next : forall s g, ds_sym_next (set_gzhead s g) = ds_sym_next s.
Proof. reflexivity. Qed.
Lemma gzsw_set_sym_next : forall s g v, set_sym_next (set_gzhead s g) v = set_gzhead (set_sym_next s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_sym_end : forall s g, ds_sym_end (set_gzhead s g) = ds_sym_end s.
Proof. reflexivity. Qed.
Lemma gzsw_set_sym_end : forall s g v, set_sym_end (set_gzhead s g) v = set_gzhead (set_sym_end s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_opt_len : forall s g, ds_opt_len (set_gzhead s g) = ds_opt_len s.
Proof. reflexivity. Qed.
Lemma gzsw_set_opt_len : forall s g v, set_opt_len (set_gzhead s g) v = set_gzhead (set_opt_len s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_static_len : forall s g, ds_static_len (set_gzhead s g) = ds_static_len s.
Proof. reflexivity. Qed.
Lemma gzsw_set_static_len : forall s g v, set_static_len (set_gzhead s g) v = set_gzhead (set_static_len s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_matches : forall s g, ds_matches (set_gzhead s g) = ds_matches s.
Proof. reflexivity. Qed.
Lemma gzsw_set_matches : forall s g v, set_matches (set_gzhead s g) v = set_gzhead (set_matches s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_insert : forall s g, ds_insert (set_gzhead s g) = ds_insert s.
Proof. reflexivity. Qed.
Lemma gzsw_set_insert : forall s g v, set_insert (set_gzhead s g) v = set_gzhead (set_insert s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bi_buf : forall s g, ds_bi_buf (set_gzhead s g) = ds_bi_buf s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bi_buf : forall s g v, set_bi_buf (set_gzhead s g) v = set_gzhead (set_bi_buf s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_bi_valid : forall s g, ds_bi_valid (set_gzhead s g) = ds_bi_valid s.
Proof. reflexivity. Qed.
Lemma gzsw_set_bi_valid : forall s g v, set_bi_valid (set_gzhead s g) v = set_gzhead (set_bi_valid s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_high_water : forall s g, ds_high_water (set_gzhead s g) = ds_high_water s.
Proof. reflexivity. Qed.
Lemma gzsw_set_high_water : forall s g v, set_high_water (set_gzhead s g) v = set_gzhead (set_high_water s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_self_blk : forall s g, ds_self_blk (set_gzhead s g) = ds_self_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_self_blk : forall s g v, set_self_blk (set_gzhead s g) v = set_gzhead (set_self_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_window_blk : forall s g, ds_window_blk (set_gzhead s g) = ds_window_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_window_blk : forall s g v, set_window_blk (set_gzhead s g) v = set_gzhead (set_window_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_prev_blk : forall s g, ds_prev_blk (set_gzhead s g) = ds_prev_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_prev_blk : forall s g v, set_prev_blk (set_gzhead s g) v = set_gzhead (set_prev_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_head_blk : forall s g, ds_head_blk (set_gzhead s g) = ds_head_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_head_blk : forall s g v, set_head_blk (set_gzhead s g) v = set_gzhead (set_head_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_pending_buf_blk : forall s g, ds_pending_buf_blk (set_gzhead s g) = ds_pending_buf_blk s.
Proof. reflexivity. Qed.
Lemma gzsw_set_pending_buf_blk : forall s g v, set_pending_buf_blk (set_gzhead s g) v = set_gzhead (set_pending_buf_blk s v) g.
Proof. reflexivity. Qed.
Lemma gzsw_ds_strm : forall s g, ds_strm (set_gzhead s g) = ds_strm s.
Proof. reflexivity. Qed.
Lemma gzsw_set_strm : forall s g v, set_strm (set_gzhead s g) v = set_gzhead (set_strm s v) g.
Proof. reflexivity. Qed.
#[export] Hint Rewrite gzsw_ds_status gzsw_set_status gzsw_ds_pending_buf gzsw_set_pending_buf gzsw_ds_pending_buf_size gzsw_set_pending_buf_size : gzsw.
#[export] Hint Rewrite gzsw_ds_pending_out gzsw_set_pending_out gzsw_ds_pending gzsw_set_pending gzsw_ds_wrap gzsw_set_wrap : gzsw.
#[export] Hint Rewrite gzsw_ds_gzindex gzsw_set_gzindex gzsw_ds_method gzsw_set_method gzsw_ds_last_flush gzsw_set_last_flush : gzsw.
#[export] Hint Rewrite gzsw_ds_w_size gzsw_set_w_size gzsw_ds_w_bits gzsw_set_w_bits gzsw_ds_w_mask gzsw_set_w_mask : gzsw.
#[export] Hint Rewrite gzsw_ds_window gzsw_set_window gzsw_ds_window_size gzsw_set_window_size gzsw_ds_prev gzsw_set_prev : gzsw.
#[export] Hint Rewrite gzsw_ds_head gzsw_set_head gzsw_ds_ins_h gzsw_set_ins_h gzsw_ds_hash_size gzsw_set_hash_size : gzsw.
#[export] Hint Rewrite gzsw_ds_hash_bits gzsw_set_hash_bits gzsw_ds_hash_mask gzsw_set_hash_mask gzsw_ds_hash_shift gzsw_set_hash_shift : gzsw.
#[export] Hint Rewrite gzsw_ds_block_start gzsw_set_block_start gzsw_ds_match_length gzsw_set_match_length gzsw_ds_prev_match gzsw_set_prev_match : gzsw.
#[export] Hint Rewrite gzsw_ds_match_available gzsw_set_match_available gzsw_ds_strstart gzsw_set_strstart gzsw_ds_match_start gzsw_set_match_start : gzsw.
#[export] Hint Rewrite gzsw_ds_lookahead gzsw_set_lookahead gzsw_ds_prev_length gzsw_set_prev_length gzsw_ds_max_chain_length gzsw_set_max_chain_length : gzsw.
#[export] Hint Rewrite gzsw_ds_max_lazy_match gzsw_set_max_lazy_match gzsw_ds_level gzsw_set_level gzsw_ds_strategy gzsw_set_strategy : gzsw.
#[export] Hint Rewrite gzsw_ds_good_match gzsw_set_good_match gzsw_ds_nice_match gzsw_set_nice_match gzsw_ds_dyn_ltree_fc gzsw_set_dyn_ltree_fc : gzsw.
#[export] Hint Rewrite gzsw_ds_dyn_ltree_dl gzsw_set_dyn_ltree_dl gzsw_ds_dyn_dtree_fc gzsw_set_dyn_dtree_fc gzsw_ds_dyn_dtree_dl gzsw_set_dyn_dtree_dl : gzsw.
#[export] Hint Rewrite gzsw_ds_bl_tree_fc gzsw_set_bl_tree_fc gzsw_ds_bl_tree_dl gzsw_set_bl_tree_dl gzsw_ds_l_max_code gzsw_set_l_max_code : gzsw.
#[export] Hint Rewrite gzsw_ds_d_max_code gzsw_set_d_max_code gzsw_ds_bl_max_code gzsw_set_bl_max_code gzsw_ds_bl_count gzsw_set_bl_count : gzsw.
#[export] Hint Rewrite gzsw_ds_heap gzsw_set_heap gzsw_ds_heap_len gzsw_set_heap_len gzsw_ds_heap_max gzsw_set_heap_max : gzsw.
#[export] Hint Rewrite gzsw_ds_depth gzsw_set_depth gzsw_ds_lit_bufsize gzsw_set_lit_bufsize gzsw_ds_sym_next gzsw_set_sym_next : gzsw.
#[export] Hint Rewrite gzsw_ds_sym_end gzsw_set_sym_end gzsw_ds_opt_len gzsw_set_opt_len gzsw_ds_static_len gzsw_set_static_len : gzsw.
#[export] Hint Rewrite gzsw_ds_matches gzsw_set_matches gzsw_ds_insert gzsw_set_insert gzsw_ds_bi_buf gzsw_set_bi_buf : gzsw.
#[export] Hint Rewrite gzsw_ds_bi_valid gzsw_set_bi_valid gzsw_ds_high_water gzsw_set_high_water gzsw_ds_self_blk gzsw_set_self_blk : gzsw.
#[export] Hint Rewrite gzsw_ds_window_blk gzsw_set_window_blk gzsw_ds_prev_blk gzsw_set_prev_blk gzsw_ds_head_blk gzsw_set_head_blk : gzsw.
#[export] Hint Rewrite gzsw_ds_pending_buf_blk gzsw_set_pending_buf_blk gzsw_ds_strm gzsw_set_strm : gzsw.
(* 66 fields *)

(* ===================================================================== *)
(** ** The pair wrapper; pulling set_gzhead out of a branch *)
(* ===================================================================== *)

(** a pair-valued function's result with set_gzhead on its state: one copy of the call (its body when unfolded) *)
Definition gzP {T : Type} (g : Z) (p : deflate_state * T) : deflate_state * T := (set_gzhead (fst p) g, snd p).
Lemma gzsw_gzP_pair : forall {T} g (a : deflate_state) (b : T), gzP g (a, b) = (set_gzhead a g, b).
Proof. reflexivity. Qed.
Lemma gzsw_if : forall (c : bool) (a b : deflate_state) g,
  (if c then set_gzhead a g else set_gzhead b g) = set_gzhead (if c then a else b) g.
Proof. intros [] a b g; reflexivity. Qed.
Lemma gzsw_ifp : forall {T} (c : bool) (a b : deflate_state) (x y : T) g,
  (if c then (set_gzhead a g, x) else (set_gzhead b g, y)) = gzP g (if c then (a, x) else (b, y)).
Proof. intros T [] a b x y g; reflexivity. Qed.
(* fst / snd of a pair by rewriting: `cbn [fst snd]` also zeta-expands every let of the goal (build_tree_loop2,
           the walk's lets were gone after gzpairs, and the right side's recursive call was destructed before IH) *)
Lemma gzsw_fst_pair : forall {A B} (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma gzsw_snd_pair : forall {A B} (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.
#[export] Hint Rewrite @gzsw_gzP_pair @gzsw_fst_pair @gzsw_snd_pair : gzsw.

(* ===================================================================== *)
(** ** The walk: one outermost let / pair match at a time (no zeta blow-up), conditions split only at the top *)
(* ===================================================================== *)

(* push set_gzhead out of the applications that are not under a binder, and out of branches *)
Ltac gzpush0 :=
  repeat progress (autorewrite with gzsw; cbv beta iota; repeat rewrite gzsw_if; repeat rewrite gzsw_ifp).
(* a callee's result pair (an application, never an if / match), on both sides: name it *)
(* never a gzP application itself: `fst (gzP g (f w))` destructed as a pair lost its link to the right side's
   `fst (f w)` (deflate_slow_insert,        trace GzTrcA1); its argument is taken by the gzP branch instead *)
Ltac gzpairs :=
  repeat (match goal with
          | |- context [fst ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [snd ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [gzP _ ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          end; autorewrite with gzsw; cbv beta iota).
(* a tree id only where a match on it is visible: a tree-id PARAMETER destructed everywhere tripled every walk
   (build_tree 176 s -> 58 s) *)
Ltac gzvars :=
  repeat match goal with
  | |- context [match ?t with TL => _ | TD => _ | TB => _ end] => is_var t; destruct t
  | x : option _ |- _ => destruct x
  | x : block_state |- _ => destruct x
  | x : loop_out |- _ => destruct x
  | x : rb_dst |- _ => destruct x
  | x : bool |- _ => destruct x
  | x : _ * _ |- _ => destruct x
  | x : _ + _ |- _ => destruct x
  end.
Ltac gzsums :=
  repeat match goal with
  | |- context [extra_loop ?a ?b ?c ?d ?e] =>
      lazymatch c with set_gzhead _ _ => fail | _ => destruct (extra_loop a b c d e) as [[[? ?] ?] | ?] end
  | |- context [str_loop ?a ?b ?c ?d ?e] =>
      lazymatch d with set_gzhead _ _ => fail | _ => destruct (str_loop a b c d e) as [[? ?] | ?] end
  end.
Ltac gzifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.
(* the outermost let of the left side and its twin on the right: rewrite the value, name it, step in *)
Ltac gzlet g :=
  match goal with
  | |- (let x := ?v in _) = ?R =>
      match R with
      | context [let y := ?v0 in _] =>
          (* the left side's value in v0's form; `rewrite E` also turns the left side's OTHER occurrences of v (in
             the let body: `ds_strstart (set_gzhead s g)` beside `let scan := ds_strstart ..`) into v0's form, so
             the generalize below abstracts both sides alike (longest_match,         the bodies were read BEFORE the
             rewrite, the change restored the unpushed form, and v0 was abstracted on the right side only) *)
          let E := fresh "E" in
          first [ assert (E : v = set_gzhead v0 g) by (gzsolve3 g)
                | assert (E : v = gzP g v0) by (gzsolve3 g)
                | assert (E : v = v0) by (gzsolve3 g) ];
          try rewrite E; clear E;
          (* both lets consumed, read AFTER the rewrite: `change` to the whole new goal (convertible by zeta), never
             `change .. with`, which matches syntactically and silently does nothing *)
          match goal with
          | |- (let x := ?v1 in @?b x) = ?R1 =>
              match R1 with
              | context C [let y := v0 in @?b0 y] =>
                  let R2 := context C [b0 v0] in
                  let R3 := eval cbv beta in R2 in
                  let L := eval cbv beta in (b v1) in
                  change (L = R3)
              end
          end;
          let w := fresh "w" in generalize v0; intro w
      end
  end
(* the outermost pair match of the left side (a `let '(..) :=` over an if or a let) and its twin: the scrutinee by
   itself, then destruct it *)
with gzmatch g :=
  match goal with
  | |- (match ?e with (_, _) => _ end) = ?R =>
      match R with
      | context [match ?e0 with (_, _) => _ end] =>
          first [ let E := fresh "E" in assert (E : e = gzP g e0) by (gzsolve3 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | let E := fresh "E" in assert (E : e = e0) by (gzsolve3 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | (* an N-tuple callee (N > 2; deflate_stored_body,       ): its rule's right side is a match on
                     the call itself, so push the left scrutinee alone; when it then holds e0, case on e0 *)
                  lazymatch e0 with ?h _ => idtac | _ => fail end;
                  let ee := fresh "ee" in let E := fresh "E" in
                  remember e as ee eqn:E; autorewrite with gzsw in E; cbv beta iota in E; subst ee;
                  lazymatch goal with |- (match ?e1 with (_, _) => _ end) = _ =>
                    lazymatch e1 with context [e0] => idtac | _ => fail end end;
                  destruct e0 ];
          autorewrite with gzsw; cbv beta iota
      end
  end
(* a condition at the top of the left side and its twin on the right: the condition by itself, then split it *)
with gzif2 g :=
  match goal with
  | |- (if ?c then _ else _) = ?R =>
      match R with
      | context [if ?c0 then _ else _] =>
          let E := fresh "E" in assert (E : c = c0) by (gzsolve3 g); try rewrite E; clear E;
          destruct c0; cbv beta iota
      end
  end
(* walk v5 (      ): never push over a left side whose head is a let / if / pair match. rewrite sees through
   let-bound variables, so a whole-goal push after a let's value became set_gzhead-headed inlined the let into its
   body (gen_bitlen_loop3i lost its let alone; build_bl_tree's doubled uses blew up past 40 s). Lets / pair matches /
   conditions at the top are taken by gzlet / gzmatch / gzif2, each proving its piece on a small goal; the
   whole-goal push runs only when none applies (build_bl_tree 40+ -> 1.0 s, gen_bitlen 23 -> 1.4 s) *)
with gzwalk g :=
  repeat progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzpairs; gzsums) ])
with gzsolve3 g :=
  gzwalk g;
  first [ reflexivity
        | cbv beta iota zeta delta [gzP]; gzpush0; gzpairs; gzvars; gzpush0; cbn [fst snd]; reflexivity
        | gzifs; cbv beta iota zeta delta [gzP]; gzpush0; gzpairs; gzvars; gzpush0; cbn [fst snd]; reflexivity ].
(* IH only on a left side whose head is not a let / if / pair match: rewrite sees through let-bound variables, so
   an IH rewrite inside a let body consumed the left side's let alone (gen_bitlen_loop3i,        trace GzDbgZ1) *)
Ltac gzih IH :=
  match goal with
  | |- (let _ := _ in _) = _ => idtac
  | |- (if _ then _ else _) = _ => idtac
  | |- (match _ with (_, _) => _ end) = _ => idtac
  | |- _ => try rewrite IH
  end.
Ltac gzsolve3_ih g IH :=
  repeat progress (first [ gzlet g | gzmatch g | gzif2 g | progress gzvars | (gzpush0; gzih IH; gzpairs; gzsums) ]);
  first [ reflexivity
        | cbv beta iota zeta delta [gzP]; repeat progress (gzpush0; try rewrite IH); gzpairs; gzvars; gzpush0;
          cbn [fst snd]; reflexivity
        | gzifs; cbv beta iota zeta delta [gzP]; repeat progress (gzpush0; try rewrite IH); gzpairs; gzvars;
          gzpush0; cbn [fst snd]; reflexivity ].

(* the brute form, for the hand-picked bodies the walk cannot pair (an N-tuple match over an if or a let, N > 2):
   the caller unfolds WITH zeta; then rewrite, and case on one closed scrutinee at a time (a callee's result under
   gzP or a pair match, never an if / match term; or a condition), both sides at once since the left side's
   scrutinees are already in the right side's form after the rewrite. IH (if any) is tried before each case split. *)
Ltac gzbrute_step :=
  match goal with
  | x : _ * _ |- _ => destruct x
  | |- context [gzP _ ?p] => lazymatch p with (_, _) => fail | ?h _ => destruct p | _ => fail end
  | |- context [match ?p with (_, _) => _ end] => lazymatch p with (_, _) => fail | ?h _ => destruct p | _ => fail end
  | |- context [if ?c then _ else _] => destruct c
  end.
Ltac gzbrute :=
  repeat progress (gzpush0; try gzbrute_step); first [ reflexivity | cbv beta iota delta [gzP]; reflexivity ].
Ltac gzbrute_ih IH :=
  repeat progress (gzpush0; try rewrite IH; try gzbrute_step);
  first [ reflexivity | cbv beta iota delta [gzP]; reflexivity ].

(* ===================================================================== *)
(** ** The model's state functions, bottom-up (generated) *)
(* ===================================================================== *)

Lemma gzsw_deflateStateCheck : forall (s : deflate_state) (g : Z),
  deflateStateCheck (set_gzhead s g) = (deflateStateCheck s).
Proof. intros; cbv beta iota delta [deflateStateCheck]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflateStateCheck : gzsw.
Lemma gzsw_clear_hash : forall (s : deflate_state) (g : Z),
  clear_hash (set_gzhead s g) = set_gzhead (clear_hash s) g.
Proof. intros; cbv beta iota delta [clear_hash]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_clear_hash : gzsw.
Lemma gzsw_put_byte : forall (s : deflate_state) (c : Z) (g : Z),
  put_byte (set_gzhead s g) c = set_gzhead (put_byte s c) g.
Proof. intros; cbv beta iota delta [put_byte]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_put_byte : gzsw.
Lemma gzsw_put_short : forall (s : deflate_state) (w : Z) (g : Z),
  put_short (set_gzhead s g) w = set_gzhead (put_short s w) g.
Proof. intros; cbv beta iota delta [put_short]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_put_short : gzsw.
Lemma gzsw_bi_flush : forall (s : deflate_state) (g : Z),
  bi_flush (set_gzhead s g) = set_gzhead (bi_flush s) g.
Proof. intros; cbv beta iota delta [bi_flush]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_bi_flush : gzsw.
Lemma gzsw_tr_flush_bits : forall (s : deflate_state) (g : Z),
  tr_flush_bits (set_gzhead s g) = set_gzhead (tr_flush_bits s) g.
Proof. intros; cbv beta iota delta [tr_flush_bits]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tr_flush_bits : gzsw.
Lemma gzsw_flush_pending : forall (s : deflate_state) (g : Z),
  flush_pending (set_gzhead s g) = set_gzhead (flush_pending s) g.
Proof. intros; cbv beta iota delta [flush_pending]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_flush_pending : gzsw.
Lemma gzsw_update_hash : forall (s : deflate_state) (h : Z) (c : Z) (g : Z),
  update_hash (set_gzhead s g) h c = (update_hash s h c).
Proof. intros; cbv beta iota delta [update_hash]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_update_hash : gzsw.
Lemma gzsw_insert_string : forall (s : deflate_state) (str : Z) (g : Z),
  insert_string (set_gzhead s g) str = gzP g (insert_string s str).
Proof. intros; cbv beta iota delta [insert_string]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_insert_string : gzsw.
Lemma gzsw_deflate_fast_insert : forall (fuel : nat) (s : deflate_state) (g : Z),
  deflate_fast_insert fuel (set_gzhead s g) = set_gzhead (deflate_fast_insert fuel s) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s g; cbv beta iota delta [deflate_fast_insert]; fold deflate_fast_insert; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_deflate_fast_insert : gzsw.
Lemma gzsw_fill_window_high : forall (s : deflate_state) (g : Z),
  fill_window_high (set_gzhead s g) = set_gzhead (fill_window_high s) g.
Proof. intros; cbv beta iota delta [fill_window_high]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_fill_window_high : gzsw.
Lemma gzsw_fill_window_insert : forall (fuel : nat) (s : deflate_state) (str : Z) (g : Z),
  fill_window_insert fuel (set_gzhead s g) str = set_gzhead (fill_window_insert fuel s str) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s str g; cbv beta iota delta [fill_window_insert]; fold fill_window_insert; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_fill_window_insert : gzsw.
Lemma gzsw_read_buf : forall (s : deflate_state) (dst : rb_dst) (size : Z) (g : Z),
  read_buf (set_gzhead s g) dst size = gzP g (read_buf s dst size).
Proof. intros; cbv beta iota delta [read_buf]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_read_buf : gzsw.
Lemma gzsw_slide_hash : forall (s : deflate_state) (g : Z),
  slide_hash (set_gzhead s g) = set_gzhead (slide_hash s) g.
Proof. intros; cbv beta iota delta [slide_hash]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_slide_hash : gzsw.
(*              speed edition (          ): fill_window_body (DeflateLz.v l.141-166, 4.8 s by gzsolve3) in stages, by
   hand. Each stage is a stretch of the model text; the split lemma is cbv delta + reflexivity. *)
#[local] Hint Rewrite gzsw_ds_strstart gzsw_ds_insert gzsw_ds_window gzsw_set_ins_h gzsw_update_hash gzsw_ds_ins_h
  gzsw_fill_window_insert : gz0.
(* l.151 *)
Local Definition gzsw0_fwAi (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s.
(* l.147-152: the slide *)
Local Definition gzsw0_fwA (s : deflate_state) (wsize more : Z) : deflate_state :=
      let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) wsize (wrap32 (wsize - more))) in
      let s := set_match_start s (wrap32 (ds_match_start s - wsize)) in
      let s := set_strstart s (ds_strstart s - wsize) in
      let s := set_block_start s (ds_block_start s - wsize) in
      slide_hash (gzsw0_fwAi s).
(* l.161-164: the hash insert *)
Local Definition gzsw0_fwI (s : deflate_state) : deflate_state :=
        let str := ds_strstart s - ds_insert s in
        let s := set_ins_h s (arr_get (ds_window s) str) in
        let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
        fill_window_insert (Z.to_nat (ds_insert s)) s str.
(* l.159-166 *)
Local Definition gzsw0_fwC (s : deflate_state) : deflate_state * bool :=
  (if Z.leb MIN_MATCH (ds_lookahead s + ds_insert s) then gzsw0_fwI s else s, false).
(* l.155-166: the read *)
Local Definition gzsw0_fwB (s : deflate_state) (more : Z) : deflate_state * bool :=
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else
    let '(s, n) := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
    gzsw0_fwC (set_lookahead s (ds_lookahead s + n)).

Lemma gzsw0_fw_split : forall s wsize,
  fill_window_body s wsize
  = let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
    let '(s, more) :=
      if Z.leb (wsize + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s) then (gzsw0_fwA s wsize more, wrap32 (more + wsize))
      else (s, more) in
    gzsw0_fwB s more.
Proof.
  intros. cbv beta delta [fill_window_body gzsw0_fwAi gzsw0_fwA gzsw0_fwI gzsw0_fwC gzsw0_fwB]. reflexivity.
Qed.

Lemma gzsw0_fwAi_gz : forall s g, gzsw0_fwAi (set_gzhead s g) = set_gzhead (gzsw0_fwAi s) g.
Proof.
  intros. cbv beta delta [gzsw0_fwAi]. rewrite gzsw_ds_strstart, gzsw_ds_insert.
  destruct (Z.ltb (ds_strstart s) (ds_insert s)); [apply gzsw_set_insert|reflexivity].
Qed.
Lemma gzsw0_fwA_gz : forall s wsize more g, gzsw0_fwA (set_gzhead s g) wsize more = set_gzhead (gzsw0_fwA s wsize more) g.
Proof.
  intros. cbv beta delta [gzsw0_fwA]. cbv zeta.
  rewrite gzsw_ds_window, gzsw_set_window, gzsw_ds_match_start, gzsw_set_match_start, gzsw_ds_strstart, gzsw_set_strstart,
    gzsw_ds_block_start, gzsw_set_block_start, gzsw0_fwAi_gz.
  apply gzsw_slide_hash.
Qed.
Lemma gzsw0_fwI_gz : forall s g, gzsw0_fwI (set_gzhead s g) = set_gzhead (gzsw0_fwI s) g.
Proof. intros. cbv beta delta [gzsw0_fwI]. cbv zeta. autorewrite with gz0. reflexivity. Qed.
Lemma gzsw0_fwC_gz : forall s g, gzsw0_fwC (set_gzhead s g) = gzP g (gzsw0_fwC s).
Proof.
  intros. cbv beta delta [gzsw0_fwC]. rewrite gzsw_ds_lookahead, gzsw_ds_insert.
  destruct (Z.leb MIN_MATCH (ds_lookahead s + ds_insert s)); [rewrite gzsw0_fwI_gz|]; rewrite gzsw_gzP_pair; reflexivity.
Qed.
Lemma gzsw0_fwB_gz : forall s more g, gzsw0_fwB (set_gzhead s g) more = gzP g (gzsw0_fwB s more).
Proof.
  intros. cbv beta delta [gzsw0_fwB]. rewrite gzsw_ds_strm.
  destruct (Z.eqb (cs_avail_in (ds_strm s)) 0); [rewrite gzsw_gzP_pair; reflexivity|].
  rewrite gzsw_ds_strstart, gzsw_ds_lookahead, gzsw_read_buf.
  destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) as [s1 n].
  cbv beta iota delta [gzP]; cbn [fst snd]. rewrite gzsw_ds_lookahead, gzsw_set_lookahead. apply gzsw0_fwC_gz.
Qed.

Lemma gzsw_fill_window_body : forall (s : deflate_state) (wsize : Z) (g : Z),
  fill_window_body (set_gzhead s g) wsize = gzP g (fill_window_body s wsize).
Proof.
  intros. rewrite !gzsw0_fw_split. cbv zeta.
  rewrite gzsw_ds_window_size, gzsw_ds_lookahead, gzsw_ds_strstart, gzsw_ds_w_size.
  destruct (Z.leb (wsize + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)); cbv beta iota;
    [rewrite gzsw0_fwA_gz|]; apply gzsw0_fwB_gz.
Qed.
#[export] Hint Rewrite gzsw_fill_window_body : gzsw.
Lemma gzsw_fill_window_loop : forall (fuel : nat) (s : deflate_state) (wsize : Z) (g : Z),
  fill_window_loop fuel (set_gzhead s g) wsize = set_gzhead (fill_window_loop fuel s wsize) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s wsize g; cbv beta iota delta [fill_window_loop]; fold fill_window_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_fill_window_loop : gzsw.
Lemma gzsw_fill_window : forall (s : deflate_state) (g : Z),
  fill_window (set_gzhead s g) = set_gzhead (fill_window s) g.
Proof.
  intros. cbv beta delta [fill_window]. cbv zeta.
  rewrite gzsw_ds_w_size, gzsw_fill_window_loop, gzsw_fill_window_high. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_fill_window : gzsw.
Lemma gzsw_bi_windup : forall (s : deflate_state) (g : Z),
  bi_windup (set_gzhead s g) = set_gzhead (bi_windup s) g.
Proof. intros; cbv beta iota delta [bi_windup]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_bi_windup : gzsw.
Lemma gzsw_tree_dl : forall (s : deflate_state) (t : tree_id) (g : Z),
  tree_dl (set_gzhead s g) t = (tree_dl s t).
Proof. intros; cbv beta iota delta [tree_dl]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tree_dl : gzsw.
Lemma gzsw_Len : forall (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  Len (set_gzhead s g) t n = (Len s t n).
Proof. intros; cbv beta iota delta [Len]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_Len : gzsw.
Lemma gzsw_build_bl_tree_loop : forall (fuel : nat) (s : deflate_state) (max_blindex : Z) (g : Z),
  build_bl_tree_loop fuel (set_gzhead s g) max_blindex = (build_bl_tree_loop fuel s max_blindex).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s max_blindex g; cbv beta iota delta [build_bl_tree_loop]; fold build_bl_tree_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_build_bl_tree_loop : gzsw.
Lemma gzsw_tree_fc : forall (s : deflate_state) (t : tree_id) (g : Z),
  tree_fc (set_gzhead s g) t = (tree_fc s t).
Proof. intros; cbv beta iota delta [tree_fc]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_tree_fc : gzsw.
Lemma gzsw_Freq : forall (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  Freq (set_gzhead s g) t n = (Freq s t n).
Proof. intros; cbv beta iota delta [Freq]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_Freq : gzsw.
Lemma gzsw_depth_set : forall (s : deflate_state) (i : Z) (v : Z) (g : Z),
  depth_set (set_gzhead s g) i v = set_gzhead (depth_set s i v) g.
Proof. intros; cbv beta iota delta [depth_set]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_depth_set : gzsw.
Lemma gzsw_heap_set : forall (s : deflate_state) (i : Z) (v : Z) (g : Z),
  heap_set (set_gzhead s g) i v = set_gzhead (heap_set s i v) g.
Proof. intros; cbv beta iota delta [heap_set]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_heap_set : gzsw.
Lemma gzsw_max_code : forall (s : deflate_state) (t : tree_id) (g : Z),
  max_code (set_gzhead s g) t = (max_code s t).
Proof. intros; cbv beta iota delta [max_code]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_max_code : gzsw.
Lemma gzsw_set_tree_dl : forall (s : deflate_state) (t : tree_id) (a : arr) (g : Z),
  set_tree_dl (set_gzhead s g) t a = set_gzhead (set_tree_dl s t a) g.
Proof. intros; cbv beta iota delta [set_tree_dl]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_tree_dl : gzsw.
Lemma gzsw_set_Dad : forall (s : deflate_state) (t : tree_id) (n : Z) (v : Z) (g : Z),
  set_Dad (set_gzhead s g) t n v = set_gzhead (set_Dad s t n v) g.
Proof. intros; cbv beta iota delta [set_Dad]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_Dad : gzsw.
(* MANUAL post (zd/gzsw/gen/manual.v): set_Dad *)
(** the alias set_Len := set_Dad *)
Lemma gzsw_set_Len : forall (s : deflate_state) (t : tree_id) (n v : Z) (g : Z),
  set_Len (set_gzhead s g) t n v = set_gzhead (set_Len s t n v) g.
Proof. intros. unfold set_Len. apply gzsw_set_Dad. Qed.
#[export] Hint Rewrite gzsw_set_Len : gzsw.

Lemma gzsw_build_tree_loop1 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (elems : Z) (n : Z) (max_code : Z) (g : Z),
  build_tree_loop1 fuel (set_gzhead s g) t elems n max_code = gzP g (build_tree_loop1 fuel s t elems n max_code).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t elems n max_code g; cbv beta iota delta [build_tree_loop1]; fold build_tree_loop1; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_build_tree_loop1 : gzsw.
Lemma gzsw_set_tree_fc : forall (s : deflate_state) (t : tree_id) (a : arr) (g : Z),
  set_tree_fc (set_gzhead s g) t a = set_gzhead (set_tree_fc s t a) g.
Proof. intros; cbv beta iota delta [set_tree_fc]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_tree_fc : gzsw.
