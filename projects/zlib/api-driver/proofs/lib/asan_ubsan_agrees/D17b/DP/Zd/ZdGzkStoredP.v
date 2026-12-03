(*              (Part D, FG P,          ): the P stored arm's SAFE reads no gzhead:
   stored_safe6p (set_gzhead ds g) f <-> stored_safe6p ds f. The P twin of        's                    (          ),
   by                           each D6U name goes to the D6P module that defines it (DeflStored6p_3 / _3b / _4 / _5 /
   _6 / _7 / _8 / _9 / _B; FlushPend6u.fp_pre is DeflStored6p_3.fp_pre on P). By unfolding and the gzsw rewrite base
   (spec/zmodel/DeflateGzSw0-4): the readers (values) and the state functions are added to gzsw locally, the Prop
   readers are iffs. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefDeflStored2 RefDeflStored3 RefDeflStored4 RefFlushPend1 AdlerModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflStored6p_3 DeflStored6p_3b DeflStored6p_4 DeflStored6p_5 DeflStored6p_6 DeflStored6p_7
  DeflStored6p_8 DeflStored6p_9 DeflStored6p_B.
Import ListNotations.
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

  (** *** DeflStored6p_3 / _3b: the copy loop's trip and its precondition *)
  Lemma gz_strip : forall s l, DeflStored6p_3.strip (set_gzhead s g) l = set_gzhead (DeflStored6p_3.strip s l) g.
  Proof. intros s l. unfold DeflStored6p_3.strip. gzsolve3 g. Qed.
  Lemma gz_hbrk : forall ds f s, DeflStored6p_3b.hbrk (set_gzhead ds g) f (set_gzhead s g) = DeflStored6p_3b.hbrk ds f s.
  Proof. intros ds f s. unfold DeflStored6p_3b.hbrk. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_hlast : forall f s, DeflStored6p_3b.hlast f (set_gzhead s g) = DeflStored6p_3b.hlast f s.
  Proof. intros f s. unfold DeflStored6p_3b.hlast. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_hstop : forall ds f s, DeflStored6p_3b.hstop (set_gzhead ds g) f (set_gzhead s g) = DeflStored6p_3b.hstop ds f s.
  Proof. intros ds f s. unfold DeflStored6p_3b.hstop. rewrite gz_hbrk. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_strip gz_hbrk gz_hlast gz_hstop : gzsw.

  Lemma gz_lbounds : forall s, DeflStored6p_3b.lbounds (set_gzhead s g) <-> DeflStored6p_3b.lbounds s.
  Proof. intros s. unfold DeflStored6p_3b.lbounds. autorewrite with gzsw. reflexivity. Qed.

  Lemma gz_fp_pre : forall ds s, DeflStored6p_3.fp_pre (set_gzhead ds g) (set_gzhead s g) <-> DeflStored6p_3.fp_pre ds s.
  Proof. intros ds s. unfold DeflStored6p_3.fp_pre. cbv zeta. autorewrite with gzsw. rewrite gz_BINV. reflexivity. Qed.

  Lemma gz_trip_pre : forall ds s l,
    DeflStored6p_3b.trip_pre (set_gzhead ds g) (set_gzhead s g) l <-> DeflStored6p_3b.trip_pre ds s l.
  Proof.
    intros ds s l. unfold DeflStored6p_3b.trip_pre. autorewrite with gzsw.
    split; intros H s3 s4 len' E3 E4 E5; subst s3 s4 len'.
    - specialize (H _ _ _ eq_refl eq_refl eq_refl). revert H. gzpush0. rewrite gz_BINV, gz_fp_pre. intros H. exact H.
    - gzpush0. rewrite gz_BINV, gz_fp_pre. exact (H _ _ _ eq_refl eq_refl eq_refl).
  Qed.

  Lemma gz_lpre : forall ds f n s,
    DeflStored6p_3b.lpre (set_gzhead ds g) f n (set_gzhead s g) <-> DeflStored6p_3b.lpre ds f n s.
  Proof.
    intros ds f n. induction n as [|n IH]; intros s; cbn [DeflStored6p_3b.lpre]; autorewrite with gzsw;
      rewrite gz_lbounds; [reflexivity|].
    rewrite gz_trip_pre, IH. reflexivity.
  Qed.

  (** *** DeflStored6p_4 / _5 / _6 / _7 / _8 / _9: the used part, the mid part and the fin *)
  Lemma gz_mhave : forall s, DeflStored6p_6.mhave (set_gzhead s g) = DeflStored6p_6.mhave s.
  Proof. intros s. unfold DeflStored6p_6.mhave. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_m3_have : forall s h, DeflStored6p_6.m3_have (set_gzhead s g) h = DeflStored6p_6.m3_have s h.
  Proof. intros s h. unfold DeflStored6p_6.m3_have. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_MSC : forall s, DeflStored6p_7.MSC (set_gzhead s g) = DeflStored6p_7.MSC s.
  Proof. intros s. unfold DeflStored6p_7.MSC. rewrite gz_mhave. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_m6_hh : forall s, DeflStored6p_8.m6_hh (set_gzhead s g) = DeflStored6p_8.m6_hh s.
  Proof. intros s. unfold DeflStored6p_8.m6_hh. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_m6_h : forall s, DeflStored6p_8.m6_h (set_gzhead s g) = DeflStored6p_8.m6_h s.
  Proof. intros s. unfold DeflStored6p_8.m6_h. rewrite gz_m6_hh. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_FLEFT : forall s, DeflStored6p_9.FLEFT (set_gzhead s g) = DeflStored6p_9.FLEFT s.
  Proof. intros s. unfold DeflStored6p_9.FLEFT. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_mhave gz_m3_have gz_MSC gz_m6_hh gz_m6_h gz_FLEFT : gzsw.
  Lemma gz_FCOND : forall f s, DeflStored6p_9.FCOND f (set_gzhead s g) = DeflStored6p_9.FCOND f s.
  Proof. intros f s. unfold DeflStored6p_9.FCOND. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_FLEN : forall s, DeflStored6p_9.FLEN (set_gzhead s g) = DeflStored6p_9.FLEN s.
  Proof. intros s. unfold DeflStored6p_9.FLEN. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_FCOND gz_FLEN : gzsw.
  Lemma gz_FLAST : forall f s, DeflStored6p_9.FLAST f (set_gzhead s g) = DeflStored6p_9.FLAST f s.
  Proof. intros f s. unfold DeflStored6p_9.FLAST. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_e10_ret : forall f s l, DeflStored6p_4.e10_ret f (set_gzhead s g) l = DeflStored6p_4.e10_ret f s l.
  Proof. intros f s l. unfold DeflStored6p_4.e10_ret. autorewrite with gzsw. reflexivity. Qed.
  #[local] Hint Rewrite gz_FLAST gz_e10_ret : gzsw.

  Lemma gz_FTSB : forall f s, DeflStored6p_9.FTSB f (set_gzhead s g) = set_gzhead (DeflStored6p_9.FTSB f s) g.
  Proof. intros f s. unfold DeflStored6p_9.FTSB. gzsolve3 g. Qed.
  Lemma gz_e3_st : forall s, DeflStored6p_4.e3_st (set_gzhead s g) = set_gzhead (DeflStored6p_4.e3_st s) g.
  Proof. intros s. unfold DeflStored6p_4.e3_st. gzsolve3 g. Qed.
  Lemma gz_e9_st : forall s, DeflStored6p_4.e9_st (set_gzhead s g) = set_gzhead (DeflStored6p_4.e9_st s) g.
  Proof. intros s. unfold DeflStored6p_4.e9_st. gzsolve3 g. Qed.
  Lemma gz_SL3 : forall s, DeflStored6p_7.SL3 (set_gzhead s g) = set_gzhead (DeflStored6p_7.SL3 s) g.
  Proof. intros s. unfold DeflStored6p_7.SL3. gzsolve3 g. Qed.
  Lemma gz_MRD : forall s h, DeflStored6p_7.MRD (set_gzhead s g) h = set_gzhead (DeflStored6p_7.MRD s h) g.
  Proof. intros s h. unfold DeflStored6p_7.MRD. gzsolve3 g. Qed.
  #[local] Hint Rewrite gz_FTSB gz_e3_st gz_e9_st gz_SL3 gz_MRD : gzsw.
  Lemma gz_MIDS : forall s, DeflStored6p_7.MIDS (set_gzhead s g) = set_gzhead (DeflStored6p_7.MIDS s) g.
  Proof. intros s. unfold DeflStored6p_7.MIDS. gzsolve3 g. Qed.
  Lemma gz_MIDN : forall s, DeflStored6p_7.MIDN (set_gzhead s g) = DeflStored6p_7.MIDN s.
  Proof. intros s. unfold DeflStored6p_7.MIDN. autorewrite with gzsw. destruct (DeflStored6p_7.MSC s); autorewrite with gzsw; reflexivity. Qed.
  #[local] Hint Rewrite gz_MIDS gz_MIDN : gzsw.

  Lemma gz_UPRE : forall ds s, DeflStored6p_5.UPRE (set_gzhead ds g) (set_gzhead s g) <-> DeflStored6p_5.UPRE ds s.
  Proof. intros ds s. unfold DeflStored6p_5.UPRE. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_MPRE : forall ds s, DeflStored6p_7.MPRE (set_gzhead ds g) (set_gzhead s g) <-> DeflStored6p_7.MPRE ds s.
  Proof. intros ds s. unfold DeflStored6p_7.MPRE. autorewrite with gzsw. reflexivity. Qed.

  (** *** the arm *)
  Theorem stored_safe6p_gz : forall ds f,
    DeflStored6p_B.stored_safe6p (set_gzhead ds g) f <-> DeflStored6p_B.stored_safe6p ds f.
  Proof.
    intros ds f. unfold DeflStored6p_B.stored_safe6p, DeflStored6p_B.SPRE. cbv zeta. autorewrite with gzsw.
    rewrite gz_lpre.
    destruct (deflate_stored_loop _ ds f _) as [XL last]. autorewrite with gzsw.
    rewrite gz_UPRE, gz_MPRE, gz_BINV, gz_fp_pre. reflexivity.
  Qed.
End Gz.
