(*         (Part D, RDI partial un-hold:           /       ,                    ): the RDI's GROUPS, the named
   per-group predicates the option-independent per-API lemmas are stated over (            's ZdRdi{Tune, Header, Copy,
   Prime, Dict}U).  Each group collects the dinvR 3 0 true / dcfg fields (spec/zmodel/DeflateInv, after the any-world
   weakenings of aw-weak1) that read the same API-written fields, so an API that writes none of a group's fields keeps
   the group by its frame, and only the groups it writes need a re-establishment lemma.
   Who writes what (model definitions,                             s1; fill_window's fields as DeflInvFw.fwzap):
     deflateTune          good, lazy, nice, chain                                   -> rdi_tune
     deflateSetHeader     gzhead                                                    -> rdi_hdr
     deflateCopy          the five blocks                                           -> rdi_blk
     deflatePrime         bi_buf, bi_valid, pending, pending_buf                    -> rdi_bits, rdi_cty, rdi_init, rdi_syms
     deflateSetDictionary strm, wrap (restored), window, prev, head, ins_h, strstart, block_start, insert, lookahead,
                          high_water, match_start, match_length, prev_length, match_available
                                                                                    -> rdi_win, rdi_cty, rdi_init, rdi_bs0
   rdi_core = the groups that hold under every closing option (17b, 17x + D2, 17x + 17c): FINAL.
   rdi_opt  = the option-dependent groups, DRAFT under the recommended 17x + D2 (the patch-17 option is still open):
     rdi_bs0  (di_bs0: kept by D2 and 17c, broken under 17b),
     rdi_syms (di_syms without its coverage conjunct: coverage is broken under 17b and 17x + D2, kept by 17c),
     rdi_hdr  (cf_gzhead / di_live: E15 replaces them with HDRP and the DEF slot).
   Model-level, image free. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep DeflateSetters OverlayFBS DeflateInv.
Local Open Scope Z_scope.

(** fields no API above writes: the sizes, the method / level / strategy, last_flush, the symbol room *)
Record rdi_keep (s : deflate_state) : Prop := MkRK {
  rk_check : deflateStateCheck s = false;
  rk_wbits : 9 <= ds_w_bits s <= 15;
  rk_wsize : ds_w_size s = 2 ^ ds_w_bits s;
  rk_wmask : ds_w_mask s = ds_w_size s - 1;
  rk_wsz : ds_window_size s = 2 * ds_w_size s;
  rk_hbits : 8 <= ds_hash_bits s <= 16;
  rk_hsize : ds_hash_size s = 2 ^ ds_hash_bits s;
  rk_hmask : ds_hash_mask s = ds_hash_size s - 1;
  rk_hshift : ds_hash_shift s = (ds_hash_bits s + MIN_MATCH - 1) / MIN_MATCH;
  rk_lbs : ds_lit_bufsize s = 2 ^ (ds_hash_bits s - 1);
  rk_pbs : ds_pending_buf_size s = ds_lit_bufsize s * 4;
  rk_symend : ds_sym_end s = (ds_lit_bufsize s - 1) * 3;
  rk_tl : fbs_tree_lens s;
  rk_method : ds_method s = Z_DEFLATED;
  rk_level : 0 <= ds_level s <= 9;
  rk_strategy : 0 <= ds_strategy s <= 4;
  rk_pm : 0 <= ds_prev_match s < 2 ^ 32;
  rk_matches : 0 <= ds_matches s <= 2;
  rk_room : ds_sym_next s + 3 <= ds_sym_end s;
  rk_pout : 0 <= ds_pending_out s;
  rk_lf : -2 <= ds_last_flush s <= 5;
  rk_sn0 : ds_level s = 0 -> ds_sym_next s = 0 }.

(** deflateTune's group: the four tuning ranges *)
Record rdi_tune (s : deflate_state) : Prop := MkRT {
  rt_table : cfg_ok s }.

(** deflateCopy's group: the blocks *)
Record rdi_blk (s : deflate_state) : Prop := MkRB {
  rb_blkw : ds_window_blk s <> None;
  rb_blkp : ds_prev_blk s <> None;
  rb_blkh : ds_head_blk s <> None;
  rb_blkb : ds_pending_buf_blk s <> None }.

(** deflatePrime's group: the bit buffer and the pending counts *)
Record rdi_bits (s : deflate_state) : Prop := MkRBI {
  rbi_bv : 0 <= ds_bi_valid s <= 16;
  rbi_bb : 0 <= ds_bi_buf s < 2 ^ 16;
  rbi_pend : 0 <= ds_pending s;
  rbi_pop : 8 * (ds_pending_out s + ds_pending s) + ds_bi_valid s <= 8 * (ds_lit_bufsize s * 4);
  rbi_po0 : ds_pending s = 0 -> ds_pending_out s = 0;
  rbi_pobv : ds_pending_out s <> 0 -> ds_bi_valid s < 8;
  rbi_pendsym : ds_pending s <> 0 -> ds_sym_next s = 0;
  rbi_bl : arr_len (ds_pending_buf s) = ds_lit_bufsize s * 4 }.

(** the cell types (pending_buf: Prime; window / prev / head / the input: SetDictionary) *)
Record rdi_cty (s : deflate_state) : Prop := MkRC {
  rc_cty : cty s }.

(** deflateSetDictionary's group: positions, window and hash, the match state, and the wrap / status facts that read
    them (SetDictionary restores wrap and leaves lookahead 0) *)
Record rdi_win (s : deflate_state) : Prop := MkRW {
  rw_str : 0 <= ds_strstart s;
  rw_look : 0 <= ds_lookahead s;
  rw_sl : ds_strstart s + ds_lookahead s <= 2 * ds_w_size s;
  rw_ins : 0 <= ds_insert s <= ds_strstart s;
  rw_bs : ds_block_start s <= ds_strstart s;
  rw_hw : 0 <= ds_high_water s <= 2 * ds_w_size s;
  rw_ih : 0 <= ds_ins_h s < 2 ^ 16;
  rw_ms : 0 <= ds_match_start s < 2 ^ 32;
  rw_ml : 0 <= ds_match_length s <= MAX_MATCH;
  rw_pl : 0 <= ds_prev_length s <= MAX_MATCH;
  rw_ma : ds_match_available s = 0 \/ ds_match_available s = 1;
  rw_ma1 : ds_match_available s = 1 -> ds_level s <> 0 -> 1 <= ds_strstart s;
  rw_fast : 1 <= ds_level s <= 3 -> lz_strat s -> ds_match_length s < MIN_MATCH;
  rw_fastpl : fastpl_ok s;
  rw_slow : 4 <= ds_level s -> lz_strat s -> MIN_MATCH <= ds_match_length s ->
            1 <= ds_strstart s
            /\ 1 <= wrap32 (ds_strstart s - 1 - ds_match_start s) <= ds_w_size s - MIN_LOOKAHEAD
            /\ ds_match_length s <= ds_lookahead s + 1;
  rw_slow1 : slow1_ok s;
  rw_hash : ds_level s <> 0 -> dhashb 0 s;
  rw_look0 : ds_level s = 0 -> ds_lookahead s = 0;
  rw_maslow : ds_match_available s <> 0 -> 4 <= ds_level s /\ lz_strat s;
  rw_gz : ds_status s = GZIP_STATE -> ds_wrap s = 2;
  rw_negwrap : ds_wrap s < 0 -> ds_status s = FINISH_STATE /\ ds_lookahead s = 0;
  rw_initw : ds_status s = INIT_STATE -> ds_wrap s <= 1;
  rw_finlook : ds_status s = FINISH_STATE -> ds_lookahead s = 0 /\ ds_sym_next s = 0;
  rw_wl : arr_len (ds_window s) = 2 * ds_w_size s;
  rw_pl_len : arr_len (ds_prev s) = ds_w_size s;
  rw_hl : arr_len (ds_head s) = ds_hash_size s;
  rw_wrap : -2 <= ds_wrap s <= 2 }.

(** the header-state fact (pending: Prime; wrap: SetDictionary, restored) *)
Record rdi_init (s : deflate_state) : Prop := MkRI {
  ri_init : init_ok s }.

(** DRAFT (17x + D2): level-0 states have block_start >= 0 *)
Record rdi_bs0 (s : deflate_state) : Prop := MkRBS {
  rbs_bs0 : ds_level s = 0 -> 0 <= ds_block_start s }.

(** DRAFT (17x + D2): the symbol buffer and its frequencies, WITHOUT di_syms' coverage conjunct *)
Record rdi_syms (s : deflate_state) : Prop := MkRS {
  rs_syms : exists syms, dsyms syms s }.

(** DRAFT until E15: no header record, no mid-header state *)
Record rdi_hdr (s : deflate_state) : Prop := MkRH {
  rh_gzhead : ds_gzhead s = 0;
  rh_live : ds_status s <> 69 /\ ds_status s <> 73 /\ ds_status s <> 91 /\ ds_status s <> 103 }.

(** the option-independent part (FINAL) and the option-dependent part (DRAFT) *)
Definition rdi_core (s : deflate_state) : Prop :=
  rdi_keep s /\ rdi_tune s /\ rdi_blk s /\ rdi_bits s /\ rdi_cty s /\ rdi_win s /\ rdi_init s.
Definition rdi_opt (s : deflate_state) : Prop := rdi_bs0 s /\ rdi_syms s /\ rdi_hdr s.

(** the groups are exactly fields of dinvR 3 0 true / dcfg: every state with both has every group *)
Lemma rdi_core_of : forall s, dinvR 3 0 true s -> dcfg s -> rdi_core s.
Proof.
  intros s I C.
  pose proof (di_fast _ _ _ _ I eq_refl) as F. pose proof (di_slow _ _ _ _ I eq_refl) as S.
  destruct I, C. unfold rdi_core.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); constructor; assumption.
Qed.

Lemma rdi_opt_of : forall s, dinvR 3 0 true s -> dcfg s -> rdi_opt s.
Proof.
  intros s I C.
  destruct (di_syms _ _ _ _ I) as [syms [D _]].
  destruct I, C. unfold rdi_opt.
  refine (conj _ (conj _ _)); constructor; try assumption. exists syms. exact D.
Qed.
