(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefFlushPend1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import
  DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FillWin6uA DeflSlow6u_9.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

   
  Lemma gz_fstP : forall {T} (p : deflate_state * T), fst (gzP g p) = set_gzhead (fst p) g.
  Proof. reflexivity. Qed.
  Lemma gz_sndP : forall {T} (p : deflate_state * T), snd (gzP g p) = snd p.
  Proof. reflexivity. Qed.
  #[local] Hint Rewrite @gz_fstP @gz_sndP : gzsl.

   
  Lemma gz_fp_lenM : forall s, DeflM.fp_len (set_gzhead s g) = DeflM.fp_len s.
  Proof. intros s. unfold DeflM.fp_len. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_fp_lenR : forall s, RefFlushPend1.fp_len (set_gzhead s g) = RefFlushPend1.fp_len s.
  Proof. intros s. unfold RefFlushPend1.fp_len. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sl_lm_cond : forall s hh, sl_lm_cond (set_gzhead s g) hh = sl_lm_cond s hh.
  Proof. intros s hh. unfold sl_lm_cond. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sl_filter : forall s, sl_filter (set_gzhead s g) = sl_filter s.
  Proof. intros s. unfold sl_filter. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_dist_cond : forall s, dist_cond (set_gzhead s g) = dist_cond s.
  Proof. intros s. unfold dist_cond. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sdist_D : forall s, sdist_D (set_gzhead s g) = sdist_D s.
  Proof. intros s. unfold sdist_D. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_fp_lenM gz_fp_lenR gz_sl_lm_cond gz_sl_filter gz_dist_cond gz_sdist_D : gzsw.

  Lemma gz_lm_curs : forall fuel s cm ch bl nm lim se1 se,
    lm_curs fuel (set_gzhead s g) cm ch bl nm lim se1 se = lm_curs fuel s cm ch bl nm lim se1 se.
  Proof.
    induction fuel as [|f IH]; intros s cm ch bl nm lim se1 se; cbn [lm_curs]; [reflexivity|].
    rewrite gzsw_longest_match_body.
    destruct (longest_match_body s cm ch bl nm lim se1 se) as [[[[[[s' b'] se1'] se'] cur'] ch'] cont].
    cbv beta iota. destruct cont; [rewrite IH|]; reflexivity.
  Qed.
  #[local] Hint Rewrite gz_lm_curs : gzsw.
  Lemma gz_lm_visited : forall s cur, lm_visited (set_gzhead s g) cur = lm_visited s cur.
  Proof. intros s cur. unfold lm_visited. cbv zeta. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_lm_visited : gzsw.

   
  Lemma gz_ltail_st : forall X, ltail_st (set_gzhead X g) = set_gzhead (ltail_st X) g.
  Proof. intros X. unfold ltail_st. gzsolve3 g. Qed.
  Lemma gz_prev_st : forall X, prev_st (set_gzhead X g) = set_gzhead (prev_st X) g.
  Proof. intros X. unfold prev_st. gzsolve3 g. Qed.
  Lemma gz_avail0_st : forall X, avail0_st (set_gzhead X g) = set_gzhead (avail0_st X) g.
  Proof. intros X. unfold avail0_st. gzsolve3 g. Qed.
  Lemma gz_slit1 : forall X, slit1 (set_gzhead X g) = set_gzhead (slit1 X) g.
  Proof. intros X. destruct X; reflexivity. Qed.    
  #[local] Hint Rewrite gz_ltail_st gz_prev_st gz_avail0_st gz_slit1 : gzsw.
  Lemma gz_break1_st : forall X, break1_st (set_gzhead X g) = set_gzhead (break1_st X) g.
  Proof. intros X. unfold break1_st. gzsolve3 g. Qed.
  Lemma gz_tail_st : forall X, tail_st (set_gzhead X g) = set_gzhead (tail_st X) g.
  Proof. intros X. unfold tail_st. gzsolve3 g. Qed.
  Lemma gz_st_lm : forall s hh, st_lm (set_gzhead s g) hh = set_gzhead (st_lm s hh) g.
  Proof.
    intros s hh. unfold st_lm. rewrite gz_sl_lm_cond. destruct (sl_lm_cond s hh); cbv beta iota zeta; [|reflexivity].
    rewrite gzsw_longest_match, gz_fstP, gz_sndP, gzsw_set_match_length, gz_sl_filter.
    destruct (sl_filter (set_match_length (fst (longest_match s hh)) (snd (longest_match s hh))));
      [apply gzsw_set_match_length | reflexivity].
  Qed.
  #[local] Hint Rewrite gz_break1_st gz_tail_st gz_st_lm : gzsw.

  Lemma gz_st_fill : forall s flush, st_fill (set_gzhead s g) flush = gzP g (st_fill s flush).
  Proof.
    intros s flush. unfold st_fill. rewrite gzsw_ds_lookahead.
    destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD); cbv beta iota zeta; [|rewrite gzsw_gzP_pair; reflexivity].
    rewrite gzsw_fill_window, !gzsw_ds_lookahead.
    destruct (_ && _); cbv beta iota; [rewrite gzsw_gzP_pair; reflexivity|].
    destruct (_ =? 0); cbv beta iota; rewrite gzsw_gzP_pair; reflexivity.
  Qed.
  Lemma gz_st_hash : forall s, st_hash (set_gzhead s g) = gzP g (st_hash s).
  Proof. intros s. unfold st_hash. gzsolve3 g. Qed.
  Lemma gz_st_bflush : forall s b, st_bflush (set_gzhead s g) b = gzP g (st_bflush s b).
  Proof.
    intros s b. unfold st_bflush. destruct b; cbv beta iota; [|rewrite gzsw_gzP_pair; reflexivity].
    rewrite gzsw_flush_block.
    destruct (flush_block s 0) as [s1 [bs|]]; rewrite gzsw_gzP_pair; cbv beta iota; rewrite gzsw_gzP_pair; reflexivity.
  Qed.
  Lemma gz_st_sdist : forall s, st_sdist (set_gzhead s g) = gzP g (st_sdist s).
  Proof.
    intros s. unfold st_sdist. cbv zeta.
    rewrite !gzsw_ds_strstart, !gzsw_ds_lookahead, !gzsw_ds_prev_match, !gzsw_ds_prev_length, gzsw_tr_tally_dist.
    destruct (tr_tally_dist s _ _) as [s1 b].
    cbv beta iota. rewrite !gzsw_gzP_pair. cbv beta iota.
    rewrite !gzsw_ds_lookahead, !gzsw_ds_prev_length, gzsw_set_lookahead, !gzsw_ds_prev_length, gzsw_set_prev_length,
      !gzsw_ds_prev_length, gzsw_deflate_slow_insert, gzsw_set_match_available, gzsw_set_match_length, !gzsw_ds_strstart,
      gzsw_set_strstart.
    reflexivity.
  Qed.
  Lemma gz_st_slit : forall s, st_slit (set_gzhead s g) = gzP g (st_slit s).
  Proof.
    intros s. unfold st_slit. cbv zeta.
    rewrite !gzsw_ds_window, !gzsw_ds_strstart, gzsw_tr_tally_lit.
    destruct (tr_tally_lit s _) as [s1 b].
    cbv beta iota. rewrite !gzsw_gzP_pair. cbv beta iota.
    destruct b; cbv beta iota.
    - rewrite gzsw_flush_block_only, !gzsw_ds_strstart, gzsw_set_strstart, !gzsw_ds_lookahead, gzsw_set_lookahead,
        !gzsw_ds_strm. reflexivity.
    - rewrite !gzsw_ds_strstart, gzsw_set_strstart, !gzsw_ds_lookahead, gzsw_set_lookahead, !gzsw_ds_strm. reflexivity.
  Qed.
  Lemma gz_st_avail : forall s, st_avail (set_gzhead s g) = gzP g (st_avail s).
  Proof. intros s. unfold st_avail. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_st_fill gz_st_hash gz_st_bflush gz_st_sdist gz_st_slit gz_st_avail : gzsw.
  Lemma gz_st_decide : forall s, st_decide (set_gzhead s g) = gzP g (st_decide s).
  Proof.
    intros s. unfold st_decide. rewrite gz_dist_cond, gzsw_ds_match_available.
    destruct (dist_cond s); cbv beta iota.
    - rewrite gz_st_sdist. destruct (st_sdist s) as [s1 b]. rewrite gzsw_gzP_pair. cbn [fst snd]. apply gz_st_bflush.
    - destruct (negb (ds_match_available s =? 0)); cbv beta iota; [apply gz_st_slit | apply gz_st_avail].
  Qed.
  #[local] Hint Rewrite gz_st_decide : gzsw.
  Lemma gz_st_srest : forall s, st_srest (set_gzhead s g) = gzP g (st_srest s).
  Proof.
    intros s. unfold st_srest. rewrite gz_st_hash. destruct (st_hash s) as [s1 hh]. rewrite gzsw_gzP_pair. cbn [fst snd].
    rewrite gz_prev_st, gz_st_lm. apply gz_st_decide.
  Qed.
  #[local] Hint Rewrite gz_st_srest : gzsw.
  Lemma gz_st_sbody : forall s flush, st_sbody (set_gzhead s g) flush = gzP g (st_sbody s flush).
  Proof.
    intros s flush. unfold st_sbody. rewrite gz_st_fill.
    destruct (st_fill s flush) as [s1 [o|]]; rewrite gzsw_gzP_pair; cbn [fst snd]; [reflexivity|].
    rewrite gz_st_srest. reflexivity.
  Qed.
  #[local] Hint Rewrite gz_st_sbody : gzsw.

   
  Lemma gz_strip_inv : forall s, strip_inv (set_gzhead s g) <-> strip_inv s.
  Proof. intros s. split; intros []; constructor; assumption. Qed.
  Lemma gz_fw_wf : forall ws hs s, fw_wf ws hs (set_gzhead s g) <-> fw_wf ws hs s.
  Proof. intros ws hs s. split; intros []; constructor; assumption. Qed.
  Lemma gz_lm_ok6 : forall s cur, lm_ok6 (set_gzhead s g) cur <-> lm_ok6 s cur.
  Proof.
    intros s cur. unfold lm_ok6.
    rewrite ?gzsw_ds_w_size, ?gzsw_ds_window, ?gzsw_ds_prev, ?gzsw_ds_strstart, ?gzsw_ds_w_mask, ?gzsw_ds_prev_length,
      ?gzsw_ds_nice_match, ?gzsw_ds_lookahead, ?gzsw_ds_good_match, ?gzsw_ds_max_chain_length, ?gz_lm_visited,
      ?gzsw_longest_match, ?gz_sndP.
    reflexivity.
  Qed.

  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Context (FBgz : forall s b l t, FBSAFE (set_gzhead s g) b l t <-> FBSAFE s b l t).

   
  #[local] Hint Rewrite gzsw_ds_lit_bufsize gzsw_ds_block_start gzsw_ds_strstart gzsw_ds_w_size gzsw_ds_window
    gzsw_ds_bi_valid gzsw_ds_bi_buf gzsw_ds_pending gzsw_ds_pending_out gzsw_ds_strm gzsw_set_block_start
    gzsw_tr_flush_block gzsw_tr_flush_bits gz_fp_lenM gz_fp_lenR : gzfo.
  Lemma gz_flush_ok6 : forall s last, flush_ok6 FBSAFE (set_gzhead s g) last <-> flush_ok6 FBSAFE s last.
  Proof. intros s last. unfold flush_ok6, BINV. cbv zeta. autorewrite with gzfo. rewrite FBgz. reflexivity. Qed.
  Lemma gz_sdist_ok : forall s4, sdist_ok FBSAFE (set_gzhead s4 g) <-> sdist_ok FBSAFE s4.
  Proof. intros s4. unfold sdist_ok. autorewrite with gzsw gzsl. rewrite gz_flush_ok6. reflexivity. Qed.
  Lemma gz_slit_ok6 : forall ws s4, slit_ok6 FBSAFE ws (set_gzhead s4 g) <-> slit_ok6 FBSAFE ws s4.
  

  Proof.
    intros ws s4. unfold slit_ok6. cbv zeta. rewrite gzsw_ds_sym_next, gzsw_ds_sym_end, gz_slit1, gz_flush_ok6.
    destruct (Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4)); cbv beta iota;
      [rewrite gzsw_flush_block_only; generalize (flush_block_only (slit1 s4) 0) | generalize (slit1 s4)];
      intros X; autorewrite with gzsw; reflexivity.
  Qed.
  Lemma gz_sdec_ok : forall ws s4, sdec_ok FBSAFE ws (set_gzhead s4 g) <-> sdec_ok FBSAFE ws s4.
  Proof.
    intros ws s4. unfold sdec_ok. autorewrite with gzsw. rewrite gz_strip_inv.
    destruct (dist_cond s4); [rewrite gz_sdist_ok; reflexivity|].
    destruct (negb _); [rewrite gz_slit_ok6|]; reflexivity.
  Qed.
  Lemma gz_shash_ok : forall ws s1, shash_ok FBSAFE ws (set_gzhead s1 g) <-> shash_ok FBSAFE ws s1.
  Proof.
    intros ws s1. unfold shash_ok. rewrite gzsw_ds_lookahead, gz_st_hash.
    destruct (st_hash s1) as [s2 hh]. rewrite gzsw_gzP_pair. cbn [fst snd].
    rewrite gz_prev_st, gz_sl_lm_cond, gz_lm_ok6, gz_st_lm, gz_sdec_ok, gz_strip_inv. reflexivity.
  Qed.
  Lemma gz_strip_ok : forall ws hs s flush,
    strip_ok FBSAFE ws hs (set_gzhead s g) flush <-> strip_ok FBSAFE ws hs s flush.
  Proof.
    intros ws hs s flush. unfold strip_ok. autorewrite with gzsw gzsl. rewrite gz_fw_wf, gz_shash_ok. reflexivity.
  Qed.
  Lemma gz_sloop_ok : forall ws hs fuel s flush,
    sloop_ok FBSAFE ws hs fuel (set_gzhead s g) flush <-> sloop_ok FBSAFE ws hs fuel s flush.
  Proof.
    intros ws hs fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !sloop_ok_S. autorewrite with gzsw gzsl. rewrite gz_strip_ok.
    destruct (snd (st_sbody s flush)); try rewrite IH; reflexivity.
  Qed.
  Lemma gz_stail_ok : forall ws s flush, stail_ok FBSAFE ws (set_gzhead s g) flush <-> stail_ok FBSAFE ws s flush.
  Proof.
    intros ws s flush. unfold stail_ok. cbv zeta. rewrite gzsw_ds_match_available, gz_strip_inv, gz_break1_st.
    destruct (negb (ds_match_available s =? 0)); cbv beta iota.
    - generalize (break1_st s). intros X. rewrite gz_tail_st, !gz_flush_ok6. autorewrite with gzsw. reflexivity.
    - rewrite gz_tail_st, !gz_flush_ok6. autorewrite with gzsw. reflexivity.
  Qed.

  Lemma slow_safe6_gz : forall ds f, slow_safe6 FBSAFE (set_gzhead ds g) f <-> slow_safe6 FBSAFE ds f.
  Proof.
    intros ds f. unfold slow_safe6. autorewrite with gzsw gzsl. rewrite gz_sloop_ok.
    destruct (deflate_slow_loop (lz_fuel ds) ds f) as [X [o|]]; cbn [fst snd]; [reflexivity|].
    rewrite gz_stail_ok. reflexivity.
  Qed.

   
  Lemma gz_strip_oku : forall s, DeflSlow6u_9.strip_oku (set_gzhead s g) <-> DeflSlow6u_9.strip_oku s.
  Proof. intros s. unfold DeflSlow6u_9.strip_oku, FillWin6uA.BSI. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sloop_oku : forall fuel s flush,
    DeflSlow6u_9.sloop_oku fuel (set_gzhead s g) flush <-> DeflSlow6u_9.sloop_oku fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s flush; [reflexivity|].
    rewrite !DeflSlow6u_9.sloop_oku_S. autorewrite with gzsw gzsl. rewrite gz_strip_oku.
    destruct (snd (st_sbody s flush)); try rewrite IH; reflexivity.
  Qed.

   
  Theorem slow_safe6u_gz : forall ds f,
    DeflSlow6u_9.slow_safe6u FBSAFE (set_gzhead ds g) f <-> DeflSlow6u_9.slow_safe6u FBSAFE ds f.
  Proof.
    intros ds f. unfold DeflSlow6u_9.slow_safe6u. autorewrite with gzsw gzsl. rewrite slow_safe6_gz, gz_sloop_oku.
    reflexivity.
  Qed.
End Gz.
