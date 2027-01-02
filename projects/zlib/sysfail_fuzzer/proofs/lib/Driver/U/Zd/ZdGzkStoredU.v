(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefDeflStored2 RefDeflStored3 RefDeflStored4 RefFlushPend1 AdlerModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_3 DeflStored6u_4 DeflStored6u_5 DeflStored6u_6 DeflStored6u_7 DeflStored6u_9 DeflStored6u_A DeflStored6u_B FlushPend6u.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

   
  Lemma gz_hdrb : forall s, hdrb (set_gzhead s g) = hdrb s.
  Proof. intros s. unfold hdrb. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sleft : forall s, sleft (set_gzhead s g) = sleft s.
  Proof. intros s. unfold sleft. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sL1 : forall s, sL1 (set_gzhead s g) = sL1 s.
  Proof. intros s. unfold sL1. rewrite gz_sleft. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_slen : forall s, slen (set_gzhead s g) = slen s.
  Proof. intros s. unfold slen. rewrite gz_hdrb, gz_sL1. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_hdrb gz_sleft gz_sL1 gz_slen : gzsw.
  Lemma gz_sbrk : forall f mb s, sbrk f mb (set_gzhead s g) = sbrk f mb s.
  Proof. intros f mb s. unfold sbrk. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sbrkB : forall mb s, sbrkB mb (set_gzhead s g) = sbrkB mb s.
  Proof. intros mb s. unfold sbrkB. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_slast : forall s, slast (set_gzhead s g) = slast s.
  Proof. intros s. unfold slast. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_sL : forall s, sL (set_gzhead s g) = sL s.
  Proof. intros s. unfold sL. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_fp_len : forall s, fp_len (set_gzhead s g) = fp_len s.
  Proof. intros s. unfold fp_len. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_sbrk gz_sbrkB gz_slast gz_sL gz_fp_len : gzsw.

  Lemma gz_hdr4 : forall s len, hdr4 (set_gzhead s g) len = set_gzhead (hdr4 s len) g.
  Proof.
    intros s len. unfold hdr4. rewrite ?gzsw_ds_pending_buf, ?gzsw_ds_pending. apply gzsw_set_pending_buf.
  Qed.
  Lemma gz_awpost : forall s left, awpost (set_gzhead s g) left = set_gzhead (awpost s left) g.
  Proof.
    intros s left. unfold awpost.
    rewrite ?gzsw_ds_strm, ?gzsw_ds_window, ?gzsw_ds_block_start, ?gzsw_set_strm, ?gzsw_ds_block_start.
    apply gzsw_set_block_start.
  Qed.
  Lemma gz_rbpost : forall s len, rbpost (set_gzhead s g) len = set_gzhead (rbpost s len) g.
  Proof. intros s len. unfold rbpost. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_hdr4 gz_awpost gz_rbpost : gzsw.

  Lemma gz_BINV : forall P s, BINV P (set_gzhead s g) <-> BINV P s.
  Proof. intros P s. unfold BINV. autorewrite with gzsw. reflexivity. Qed.

   
  Lemma gz_strip : forall s l, DeflStored6u_3.strip (set_gzhead s g) l = set_gzhead (DeflStored6u_3.strip s l) g.
  Proof.
    intros s l. unfold DeflStored6u_3.strip.
    rewrite ?gz_sleft, ?gz_slen, ?gz_sL, ?gzsw_tr_stored_block, ?gz_hdr4, ?gzsw_flush_pending, ?gz_awpost.
    destruct (negb (sleft s =? 0)); cbv beta iota;
      (destruct (negb (_ =? 0)); cbv beta iota; [apply gz_rbpost | reflexivity]).
  Qed.
  Lemma gz_hbrk : forall ds f s, DeflStored6u_3.hbrk (set_gzhead ds g) f (set_gzhead s g) = DeflStored6u_3.hbrk ds f s.
  Proof. intros ds f s. unfold DeflStored6u_3.hbrk. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_hlast : forall f s, DeflStored6u_3.hlast f (set_gzhead s g) = DeflStored6u_3.hlast f s.
  Proof. intros f s. unfold DeflStored6u_3.hlast. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_hstop : forall ds f s, DeflStored6u_3.hstop (set_gzhead ds g) f (set_gzhead s g) = DeflStored6u_3.hstop ds f s.
  Proof. intros ds f s. unfold DeflStored6u_3.hstop. rewrite gz_hbrk. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_strip gz_hbrk gz_hlast gz_hstop : gzsw.

  Lemma gz_lbounds : forall s, DeflStored6u_3.lbounds (set_gzhead s g) <-> DeflStored6u_3.lbounds s.
  Proof. intros s. unfold DeflStored6u_3.lbounds. autorewrite with gzsw. reflexivity. Qed.

  Lemma gz_fp_pre : forall ds s, FlushPend6u.fp_pre (set_gzhead ds g) (set_gzhead s g) <-> FlushPend6u.fp_pre ds s.
  Proof.
    intros ds s. unfold FlushPend6u.fp_pre. cbv zeta.
    rewrite ?gzsw_ds_lit_bufsize, ?gzsw_tr_flush_bits, ?gzsw_ds_pending, ?gzsw_ds_pending_out, ?gzsw_ds_strm.
    rewrite gz_BINV. reflexivity.
  Qed.

  Lemma gz_trip_pre : forall ds s l,
    DeflStored6u_3.trip_pre (set_gzhead ds g) (set_gzhead s g) l <-> DeflStored6u_3.trip_pre ds s l.
  Proof.
    

    intros ds s l. unfold DeflStored6u_3.trip_pre. split.
    - intros H s3 s4 len' E3 E4 E5.
      assert (P3 : set_gzhead s3 g = flush_pending (hdr4 (tr_stored_block (set_gzhead s g) None 0 l) (slen (set_gzhead s g))))
        by (rewrite E3; gzpush0; reflexivity).
      assert (P4 : set_gzhead s4 g = (if negb (sleft (set_gzhead s g) =? 0) then awpost (set_gzhead s3 g) (sL (set_gzhead s g))
                                      else set_gzhead s3 g))
        by (rewrite E4; gzpush0; reflexivity).
      assert (P5 : len' = (if negb (sleft (set_gzhead s g) =? 0) then slen (set_gzhead s g) - sL (set_gzhead s g)
                           else slen (set_gzhead s g)))
        by (rewrite E5; gzpush0; reflexivity).
      specialize (H _ _ _ P3 P4 P5). clear E3 E4 E5 P3 P4 P5.
      revert H.
      rewrite ?gzsw_ds_lit_bufsize, ?gzsw_tr_stored_block, ?gzsw_ds_pending, ?gz_slen, ?gz_hdr4, ?gz_sleft,
        ?gzsw_ds_block_start, ?gz_sL, ?gzsw_ds_w_size, ?gzsw_ds_strm, ?gzsw_ds_wrap.
      rewrite gz_BINV, gz_fp_pre. intros H. exact H.
    - intros H s3 s4 len' E3 E4 E5.
      remember (flush_pending (hdr4 (tr_stored_block s None 0 l) (slen s))) as s3p eqn:Es3p.
      remember (if negb (sleft s =? 0) then awpost s3p (sL s) else s3p) as s4p eqn:Es4p.
      assert (Q3 : s3 = set_gzhead s3p g) by (rewrite E3, Es3p; gzpush0; reflexivity).
      assert (Q4 : s4 = set_gzhead s4p g) by (rewrite E4, Q3, Es4p; gzpush0; reflexivity).
      assert (E5' : len' = (if negb (sleft s =? 0) then slen s - sL s else slen s)) by (rewrite E5; gzpush0; reflexivity).
      specialize (H s3p s4p len' eq_refl Es4p E5'). clear E3 E4 E5 E5'.
      subst s3 s4.
      rewrite ?gzsw_ds_lit_bufsize, ?gzsw_tr_stored_block, ?gzsw_ds_pending, ?gz_slen, ?gz_hdr4, ?gz_sleft,
        ?gzsw_ds_block_start, ?gz_sL, ?gzsw_ds_w_size, ?gzsw_ds_strm, ?gzsw_ds_wrap.
      rewrite gz_BINV, gz_fp_pre. exact H.
  Qed.

  Lemma gz_lpre : forall ds f n s,
    DeflStored6u_3.lpre (set_gzhead ds g) f n (set_gzhead s g) <-> DeflStored6u_3.lpre ds f n s.
  Proof.
    intros ds f n. induction n as [|n IH]; intros s; cbn [DeflStored6u_3.lpre]; autorewrite with gzsw;
      rewrite gz_lbounds; [reflexivity|].
    rewrite gz_trip_pre, IH. reflexivity.
  Qed.

   
  Lemma gz_mhave : forall s, DeflStored6u_6.mhave (set_gzhead s g) = DeflStored6u_6.mhave s.
  Proof. intros s. unfold DeflStored6u_6.mhave. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_m3_have : forall s h, DeflStored6u_6.m3_have (set_gzhead s g) h = DeflStored6u_6.m3_have s h.
  Proof. intros s h. unfold DeflStored6u_6.m3_have. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_MSC : forall s, DeflStored6u_A.MSC (set_gzhead s g) = DeflStored6u_A.MSC s.
  Proof. intros s. unfold DeflStored6u_A.MSC. rewrite gz_mhave. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_m6_hh : forall s, DeflStored6u_7.m6_hh (set_gzhead s g) = DeflStored6u_7.m6_hh s.
  Proof. intros s. unfold DeflStored6u_7.m6_hh. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_m6_h : forall s, DeflStored6u_7.m6_h (set_gzhead s g) = DeflStored6u_7.m6_h s.
  Proof. intros s. unfold DeflStored6u_7.m6_h. rewrite gz_m6_hh. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_FLEFT : forall s, DeflStored6u_9.FLEFT (set_gzhead s g) = DeflStored6u_9.FLEFT s.
  Proof. intros s. unfold DeflStored6u_9.FLEFT. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_mhave gz_m3_have gz_MSC gz_m6_hh gz_m6_h gz_FLEFT : gzsw.
  Lemma gz_FCOND : forall f s, DeflStored6u_9.FCOND f (set_gzhead s g) = DeflStored6u_9.FCOND f s.
  Proof. intros f s. unfold DeflStored6u_9.FCOND. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_FLEN : forall s, DeflStored6u_9.FLEN (set_gzhead s g) = DeflStored6u_9.FLEN s.
  Proof. intros s. unfold DeflStored6u_9.FLEN. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_FCOND gz_FLEN : gzsw.
  Lemma gz_FLAST : forall f s, DeflStored6u_9.FLAST f (set_gzhead s g) = DeflStored6u_9.FLAST f s.
  Proof. intros f s. unfold DeflStored6u_9.FLAST. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_e10_ret : forall f s l, DeflStored6u_4.e10_ret f (set_gzhead s g) l = DeflStored6u_4.e10_ret f s l.
  Proof. intros f s l. unfold DeflStored6u_4.e10_ret. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_FLAST gz_e10_ret : gzsw.

  Lemma gz_FTSB : forall f s, DeflStored6u_9.FTSB f (set_gzhead s g) = set_gzhead (DeflStored6u_9.FTSB f s) g.
  Proof. intros f s. unfold DeflStored6u_9.FTSB. gzsolve3 g. Qed.
  Lemma gz_e3_st : forall s, DeflStored6u_4.e3_st (set_gzhead s g) = set_gzhead (DeflStored6u_4.e3_st s) g.
  Proof.
    intros s. unfold DeflStored6u_4.e3_st. rewrite ?gzsw_ds_matches, ?gzsw_set_matches.
    destruct (ds_matches s <? 2); cbv beta iota;
      (rewrite ?gzsw_ds_strstart, ?gzsw_ds_insert; destruct (_ <? _); cbv beta iota; [apply gzsw_set_insert | reflexivity]).
  Qed.
  Lemma gz_e9_st : forall s, DeflStored6u_4.e9_st (set_gzhead s g) = set_gzhead (DeflStored6u_4.e9_st s) g.
  Proof. intros s. unfold DeflStored6u_4.e9_st. gzsolve3 g. Qed.
  Lemma gz_SL3 : forall s, DeflStored6u_A.SL3 (set_gzhead s g) = set_gzhead (DeflStored6u_A.SL3 s) g.
  Proof. intros s. destruct s; reflexivity. Qed.    
  Lemma gz_MRD : forall s h, DeflStored6u_A.MRD (set_gzhead s g) h = set_gzhead (DeflStored6u_A.MRD s h) g.
  Proof.
    intros s h. unfold DeflStored6u_A.MRD. destruct (negb (h =? 0)); cbv beta iota; [|reflexivity].
    rewrite gzsw_ds_strstart, gzsw_read_buf. destruct (read_buf s (RB_window (ds_strstart s)) h) as [s0 n].
    rewrite gzsw_gzP_pair. cbv beta iota.
    rewrite ?gzsw_ds_strstart, ?gzsw_set_strstart, ?gzsw_ds_insert, ?gzsw_ds_w_size. apply gzsw_set_insert.
  Qed.
  #[local] Hint Rewrite gz_FTSB gz_e3_st gz_e9_st gz_SL3 gz_MRD : gzsw.
  Lemma gz_MIDS : forall s, DeflStored6u_A.MIDS (set_gzhead s g) = set_gzhead (DeflStored6u_A.MIDS s) g.
  Proof.
    intros s. unfold DeflStored6u_A.MIDS. rewrite gz_MSC, ?gz_mhave, gzsw_deflate_stored_slide.
    destruct (DeflStored6u_A.MSC s); cbv beta iota.
    - destruct (deflate_stored_slide s (DeflStored6u_6.mhave s)) as [s0 hv]. rewrite gzsw_gzP_pair. cbv beta iota.
      rewrite gz_m3_have. apply gz_MRD.
    - rewrite gz_m3_have. apply gz_MRD.
  Qed.
  Lemma gz_MIDN : forall s, DeflStored6u_A.MIDN (set_gzhead s g) = DeflStored6u_A.MIDN s.
  Proof. intros s. unfold DeflStored6u_A.MIDN. autorewrite with gzsw. destruct (DeflStored6u_A.MSC s); autorewrite with gzsw; reflexivity. Qed.
  #[local] Hint Rewrite gz_MIDS gz_MIDN : gzsw.

  Lemma gz_UPRE : forall ds s, DeflStored6u_5.UPRE (set_gzhead ds g) (set_gzhead s g) <-> DeflStored6u_5.UPRE ds s.
  Proof.
    intros ds s. unfold DeflStored6u_5.UPRE.
    rewrite ?gzsw_ds_strm, ?gzsw_ds_window_size, ?gzsw_ds_w_size, ?gzsw_ds_strstart, ?gzsw_ds_window, ?gzsw_ds_insert,
      ?gzsw_ds_matches, ?gzsw_ds_high_water.
    reflexivity.
  Qed.
  Lemma gz_MPRE : forall ds s, DeflStored6u_A.MPRE (set_gzhead ds g) (set_gzhead s g) <-> DeflStored6u_A.MPRE ds s.
  Proof.
    intros ds s. unfold DeflStored6u_A.MPRE.
    rewrite ?gzsw_ds_window_size, ?gzsw_ds_w_size, ?gzsw_ds_block_start, ?gzsw_ds_strstart, ?gzsw_ds_strm, ?gzsw_ds_insert,
      ?gzsw_ds_matches, ?gzsw_ds_high_water, ?gzsw_ds_window, ?gzsw_ds_wrap, ?gz_MIDN.
    reflexivity.
  Qed.

   
  Theorem stored_safe6u_gz : forall ds f,
    DeflStored6u_B.stored_safe6u (set_gzhead ds g) f <-> DeflStored6u_B.stored_safe6u ds f.
  Proof.
    intros ds f. unfold DeflStored6u_B.stored_safe6u, DeflStored6u_B.SPRE.
    rewrite ?gzsw_ds_pending_buf_size, ?gzsw_ds_w_size, ?gzsw_ds_strm, ?gzsw_ds_lit_bufsize, ?gzsw_deflate_stored_loop.
    rewrite gz_lpre.
    destruct (deflate_stored_loop _ ds f _) as [XL last].
    rewrite ?gzsw_gzP_pair. cbn [fst snd].
    rewrite ?gzsw_deflate_stored_used, ?gz_MIDS, ?gz_e9_st.
    cbv zeta.
    rewrite ?gzsw_ds_strstart, ?gzsw_ds_strm, ?gzsw_ds_block_start, ?gzsw_ds_bi_valid, ?gzsw_ds_pending_buf_size,
      ?gzsw_ds_window, ?gz_e10_ret, ?gz_FCOND, ?gz_FTSB, ?gz_FLEN, ?gzsw_ds_pending, ?gzsw_ds_block_start,
      ?gzsw_set_block_start.
    rewrite gz_UPRE, gz_MPRE, gz_BINV, gz_fp_pre. reflexivity.
  Qed.
End Gz.
