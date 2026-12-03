(*         (Part D, FG arm transfers,           item 2): the stored arm's SAFE reads no gzhead:
   stored_safe6u (set_gzhead ds g) f <-> stored_safe6u ds f. By unfolding and             's gzsw rewrite base
   (spec/zmodel/DeflateGzSw0-4), with a commutation lemma for each model / D6U function the predicate reads: the readers
   (values) and the state functions are added to gzsw locally, the Prop readers are iffs. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefDeflStored2 RefDeflStored3 RefDeflStored4 RefFlushPend1 AdlerModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflStored6u_3 DeflStored6u_4 DeflStored6u_5 DeflStored6u_6 DeflStored6u_7
  DeflStored6u_9 DeflStored6u_A DeflStored6u_B FlushPend6u.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*          step 1 (    speed, proof-only;          ) *)
Local Open Scope Z_scope.

Section Gz.
  Variable g : Z.

  (** *** the model's stored-block helpers *)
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
  Proof. intros s len. unfold hdr4. gzsolve3 g. Qed.
  Lemma gz_awpost : forall s left, awpost (set_gzhead s g) left = set_gzhead (awpost s left) g.
  Proof. intros s left. unfold awpost. gzsolve3 g. Qed.
  Lemma gz_rbpost : forall s len, rbpost (set_gzhead s g) len = set_gzhead (rbpost s len) g.
  Proof. intros s len. unfold rbpost. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_hdr4 gz_awpost gz_rbpost : gzsw.

  Lemma gz_BINV : forall P s, BINV P (set_gzhead s g) <-> BINV P s.
  Proof. intros P s. unfold BINV. autorewrite with gzsw. reflexivity. Qed.

  (** *** DeflStored6u_3: the copy loop's trip and its precondition *)
  Lemma gz_strip : forall s l, DeflStored6u_3.strip (set_gzhead s g) l = set_gzhead (DeflStored6u_3.strip s l) g.
  Proof. intros s l. unfold DeflStored6u_3.strip. gzsolve3 g. Qed.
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
  Proof. intros ds s. unfold FlushPend6u.fp_pre. cbv zeta. autorewrite with gzsw. rewrite gz_BINV. reflexivity. Qed.

  Lemma gz_trip_pre : forall ds s l,
    DeflStored6u_3.trip_pre (set_gzhead ds g) (set_gzhead s g) l <-> DeflStored6u_3.trip_pre ds s l.
  Proof.
    (*      speed (         ): no subst of the three bound states (it copied their expressions ~25 times under the gzsw pushes,
       14.4 s + 7.5 s): one side enters as set_gzhead s3 g / s4 g, the other as remembered plain states *)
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
      revert H. autorewrite with gzsw.
      gzpush0. rewrite gz_BINV, gz_fp_pre. intros H. exact H.
    - intros H s3 s4 len' E3 E4 E5.
      remember (flush_pending (hdr4 (tr_stored_block s None 0 l) (slen s))) as s3p eqn:Es3p.
      remember (if negb (sleft s =? 0) then awpost s3p (sL s) else s3p) as s4p eqn:Es4p.
      assert (Q3 : s3 = set_gzhead s3p g) by (rewrite E3, Es3p; gzpush0; reflexivity).
      assert (Q4 : s4 = set_gzhead s4p g) by (rewrite E4, Q3, Es4p; gzpush0; reflexivity).
      assert (E5' : len' = (if negb (sleft s =? 0) then slen s - sL s else slen s)) by (rewrite E5; gzpush0; reflexivity).
      specialize (H s3p s4p len' eq_refl Es4p E5'). clear E3 E4 E5 E5'.
      subst s3 s4. autorewrite with gzsw.
      gzpush0. rewrite gz_BINV, gz_fp_pre. exact H.
  Qed.

  Lemma gz_lpre : forall ds f n s,
    DeflStored6u_3.lpre (set_gzhead ds g) f n (set_gzhead s g) <-> DeflStored6u_3.lpre ds f n s.
  Proof.
    intros ds f n. induction n as [|n IH]; intros s; cbn [DeflStored6u_3.lpre]; autorewrite with gzsw;
      rewrite gz_lbounds; [reflexivity|].
    rewrite gz_trip_pre, IH. reflexivity.
  Qed.

  (** *** DeflStored6u_4 / _5 / _6 / _7 / _9 / _A: the used part, the mid part and the fin *)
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
  Proof. intros s. unfold DeflStored6u_4.e3_st. gzsolve3 g. Qed.
  Lemma gz_e9_st : forall s, DeflStored6u_4.e9_st (set_gzhead s g) = set_gzhead (DeflStored6u_4.e9_st s) g.
  Proof. intros s. unfold DeflStored6u_4.e9_st. gzsolve3 g. Qed.
  Lemma gz_SL3 : forall s, DeflStored6u_A.SL3 (set_gzhead s g) = set_gzhead (DeflStored6u_A.SL3 s) g.
  Proof. intros s. destruct s; reflexivity. Qed.   (*      speed (         ): record destruct + conversion; was unfold + gzsolve3 *)
  Lemma gz_MRD : forall s h, DeflStored6u_A.MRD (set_gzhead s g) h = set_gzhead (DeflStored6u_A.MRD s h) g.
  Proof. intros s h. unfold DeflStored6u_A.MRD. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_FTSB gz_e3_st gz_e9_st gz_SL3 gz_MRD : gzsw.
  Lemma gz_MIDS : forall s, DeflStored6u_A.MIDS (set_gzhead s g) = set_gzhead (DeflStored6u_A.MIDS s) g.
  Proof. intros s. unfold DeflStored6u_A.MIDS. gzsolve3 g. Qed.
  Lemma gz_MIDN : forall s, DeflStored6u_A.MIDN (set_gzhead s g) = DeflStored6u_A.MIDN s.
  Proof. intros s. unfold DeflStored6u_A.MIDN. autorewrite with gzsw. destruct (DeflStored6u_A.MSC s); autorewrite with gzsw; reflexivity. Qed.
  #[local] Hint Rewrite gz_MIDS gz_MIDN : gzsw.

  Lemma gz_UPRE : forall ds s, DeflStored6u_5.UPRE (set_gzhead ds g) (set_gzhead s g) <-> DeflStored6u_5.UPRE ds s.
  Proof. intros ds s. unfold DeflStored6u_5.UPRE. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_MPRE : forall ds s, DeflStored6u_A.MPRE (set_gzhead ds g) (set_gzhead s g) <-> DeflStored6u_A.MPRE ds s.
  Proof. intros ds s. unfold DeflStored6u_A.MPRE. autorewrite with gzsw. reflexivity. Qed.

  (** *** the arm *)
  Theorem stored_safe6u_gz : forall ds f,
    DeflStored6u_B.stored_safe6u (set_gzhead ds g) f <-> DeflStored6u_B.stored_safe6u ds f.
  Proof.
    intros ds f. unfold DeflStored6u_B.stored_safe6u, DeflStored6u_B.SPRE. cbv zeta. autorewrite with gzsw.
    rewrite gz_lpre.
    destruct (deflate_stored_loop _ ds f _) as [XL last]. autorewrite with gzsw.
    rewrite gz_UPRE, gz_MPRE, gz_BINV, gz_fp_pre. reflexivity.
  Qed.
End Gz.
