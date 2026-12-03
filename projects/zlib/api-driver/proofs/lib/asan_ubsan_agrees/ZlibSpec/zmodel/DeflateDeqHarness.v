(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInv DeflateInvKeep DeflInvFbo DeflInvFw DeflInvCore DeflInvSlow2 DeflInvMain RefDeflateRel RefDeflatePost DeflInitLib
  HarnessKit HarnessSmall HarnessSmallStages HarnessFacts HarnessSmallFacts BoundCall HarnessSmallBound
  DeflateDeq DeflateDeqBits DeflateDeqLz DeflateDeqLz2 DeflateDeqLm DeflateDeqCore DeflateDeqSlow DeflateDeqApi.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma smatch_mid_holds : smatch_mid_stmt.
Proof. exact smatch_mid_run. Qed.
Lemma slit_mid_holds : slit_mid_stmt.
Proof. exact slit_mid_run. Qed.
Lemma stail_mid_holds : stail_mid_stmt.
Proof. exact stail_mid_run. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Ltac iwred6 := cbv beta iota zeta delta [sLM sTI sRK sIF sI5 sI1 LM RK0 s_fin s_pb s_lbs s_hd s_prv s_win s_setup dinit_twin ds_of_oracle reset_keep lm_init tr_init init_block clear_hash ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm ds_slid
       set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_strm set_slid
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg cs_data_type cs_adler
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out cset_msg cset_data_type cset_adler
       tree_fc tree_dl set_tree_fc set_tree_dl Freq Code Dad Len set_Freq set_Code set_Dad set_Len max_code set_max_code
       heap_get heap_set depth_get depth_set bl_count_get bl_count_set sym_buf_get sym_buf_set put_byte
       fst snd].

Theorem sLM_rel : forall g0 gw gp gh gb g0' gw' gp' gh' gb' b0 bw bp bh bb cs wrp wb9 meml lv method,
  0 <= wrp <= 2 ->
  DREL (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method)
       (sLM g0' gw' gp' gh' gb' b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method)
  /\ HWL (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method).
Proof.
  intros g0 gw gp gh gb g0' gw' gp' gh' gb' b0 bw bp bh bb cs wrap wbits memLevel level method Hw.
  iwred6.
  assert (LH1 : arr_len (blk_ush gh (Z.shiftl 1 (memLevel + 7))) = Z.shiftl 1 (memLevel + 7)) by apply len_blk_ush.
  assert (LH2 : arr_len (blk_ush gh' (Z.shiftl 1 (memLevel + 7))) = Z.shiftl 1 (memLevel + 7)) by apply len_blk_ush.
  split.
  - unfold DREL, DRELh, dcoreq. dproj_cbn. split; [reflexivity|].
    split; [intros [A|A]; exfalso; lia|]. split; [intros A; exfalso; lia|].
    split.
    { rewrite ?arr_len_set, ?arr_len_fill, ?arr_len_set, ?len_blk_bytes, ?len_blk_ush, ?len_u16_of, ?len_s32_of, ?len_u8_of. repeat split; reflexivity. }
    split; [intros i Hi; rewrite (clear_cells _ _ i LH1 Hi), (clear_cells _ _ i LH2 Hi); reflexivity|].
    split; [apply agree_nil; lia|]. split; [apply agree_nil; lia|]. split; [apply agree_nil; lia|].
    split.
    { apply agree_set; [| rewrite !arr_len_fill, !len_u16_of; reflexivity].
      apply agree_fill0; [rewrite !len_u16_of; reflexivity | unfold L_CODES, LITERALS, LENGTH_CODES; lia | rewrite len_u16_of; unfold L_CODES, LITERALS, LENGTH_CODES; lia]. }
    split; [apply agree_fill0; [rewrite !len_u16_of; reflexivity | unfold D_CODES; lia | rewrite len_u16_of; unfold D_CODES; lia]|].
    split; [apply agree_fill0; [rewrite !len_u16_of; reflexivity | unfold BL_CODES; lia | rewrite len_u16_of; unfold BL_CODES; lia]|].
    intros _. exists (fun _ => False). split; [apply hc_inv_empty; intros h Hh; apply (clear_cells _ _ h LH1 Hh) | intros p []].
  - split.
    + unfold HWI. dproj_cbn. split; [lia|]. intros _ X. exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in X. lia.
    + dproj_cbn. intros _. unfold lz_strat. dproj_cbn. unfold Z_DEFAULT_STRATEGY, Z_HUFFMAN_ONLY, Z_RLE. lia.
Qed.

Theorem sLM_DEQ : forall g0 gw gp gh gb g0' gw' gp' gh' gb' b0 bw bp bh bb cs wrp wb9 meml lv method,
  0 <= wrp <= 2 ->
  DEQ (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method)
      (sLM g0' gw' gp' gh' gb' b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method).
Proof. intros. apply sLM_rel. assumption. Qed.

Lemma DEQ_eqs : forall s1 s2, DEQ s1 s2 -> ds_strm s1 = ds_strm s2 /\ dcoreq s1 = dcoreq s2.
Proof. intros s1 s2 [DR _]. pose proof (DREL_core _ _ _ DR) as C. split; [| symmetry; exact C]. unfold dcoreq in C. congruence. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

Section DATA.
  Variable d : list Z.
  Hypothesis Hd : Forall (fun b => 0 <= b < 256) d.
  Hypothesis Hn : 1 <= zlength d <= 2 ^ 20.

  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition DLR (x x' : (deflate_state * czs * arr * lexit) * bool) : Prop :=
    DEQ (fst (fst (fst (fst x)))) (fst (fst (fst (fst x'))))
    /\ snd (fst (fst (fst x'))) = snd (fst (fst (fst x)))
    /\ snd (fst (fst x')) = snd (fst (fst x))
    /\ snd (fst x') = snd (fst x)
    /\ snd x' = snd x
    /\ LI d (fst (fst (fst (fst x)))) (snd (fst (fst (fst x)))) (snd (fst (fst x))).

  Ltac dlr_close q l := split; [exact q|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity | exact l].

(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)
End DATA.
