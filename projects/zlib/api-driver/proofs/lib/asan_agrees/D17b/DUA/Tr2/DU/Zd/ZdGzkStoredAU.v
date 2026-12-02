(*              (W4b part a,           ): stored's ASan SAFE reads no gzhead:
   DStA6a_Y.DSTORED_SAFEA (set_gzhead Y g) f <-> DStA6a_Y.DSTORED_SAFEA Y f (TopGA's STAgz0 at g = 0).        's
   ZdGzkStoredU.stored_safe6u_gz at the A walk's predicates: U's commutation lemmas re-registered in the gzsw base, the
   A pieces that are U's by conversion (hstopA, hlastA, stripA, u10_ret, MIDSA, u9_st, FCONDA / FTSBA / FLENA, lbA,
   fp1_pre, UPREA) stated as their U lemma, and the A preconditions (trip_preA, lpreA, MPREA, FPREA) by unfolding.
   Model level, image free. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 RefDeflStored3 RefDeflStored4 RefFlushPend1 AdlerModel DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflStored6u_3 DeflStored6u_4 DeflStored6u_5 DeflStored6u_6 DeflStored6u_7 DeflStored6u_9 DeflStored6u_A DeflStored6u_B FlushPend6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y DStA6a_X DStA6a_H DStA6a_N DStA6a_T DStA6a_W DStA6a_K DStA6a_U DStA6a_G DStA6a_3 DStA6a_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdGzkStoredU.
Import ListNotations.
Local Open Scope Z_scope.

(** U's commutations (ZdGzkStoredU), in the base here *)
#[local] Hint Rewrite ZdGzkStoredU.gz_hdrb ZdGzkStoredU.gz_sleft ZdGzkStoredU.gz_sL1 ZdGzkStoredU.gz_slen : gzsw.
#[local] Hint Rewrite ZdGzkStoredU.gz_sbrk ZdGzkStoredU.gz_sbrkB ZdGzkStoredU.gz_slast ZdGzkStoredU.gz_sL
  ZdGzkStoredU.gz_fp_len : gzsw.
#[local] Hint Rewrite ZdGzkStoredU.gz_hdr4 ZdGzkStoredU.gz_awpost ZdGzkStoredU.gz_rbpost : gzsw.
#[local] Hint Rewrite ZdGzkStoredU.gz_strip ZdGzkStoredU.gz_hbrk ZdGzkStoredU.gz_hlast ZdGzkStoredU.gz_hstop : gzsw.
#[local] Hint Rewrite ZdGzkStoredU.gz_mhave ZdGzkStoredU.gz_m3_have ZdGzkStoredU.gz_MSC ZdGzkStoredU.gz_m6_hh
  ZdGzkStoredU.gz_m6_h ZdGzkStoredU.gz_FLEFT : gzsw.
#[local] Hint Rewrite ZdGzkStoredU.gz_FCOND ZdGzkStoredU.gz_FLEN ZdGzkStoredU.gz_FLAST ZdGzkStoredU.gz_e10_ret : gzsw.
#[local] Hint Rewrite ZdGzkStoredU.gz_FTSB ZdGzkStoredU.gz_e3_st ZdGzkStoredU.gz_e9_st ZdGzkStoredU.gz_SL3
  ZdGzkStoredU.gz_MRD : gzsw.
#[local] Hint Rewrite ZdGzkStoredU.gz_MIDS ZdGzkStoredU.gz_MIDN : gzsw.

Section Gz.
  Variable g : Z.

  (** *** the A pieces that are U's *)
  Lemma gz_hstopA : forall ds f s,
    DStA6a_3.hstopA (set_gzhead ds g) f (set_gzhead s g) = DStA6a_3.hstopA ds f s.
  Proof. exact (ZdGzkStoredU.gz_hstop g). Qed.
  Lemma gz_hlastA : forall f s, DStA6a_3.hlastA f (set_gzhead s g) = DStA6a_3.hlastA f s.
  Proof. exact (ZdGzkStoredU.gz_hlast g). Qed.
  Lemma gz_stripA : forall s l, DStA6a_G.stripA (set_gzhead s g) l = set_gzhead (DStA6a_G.stripA s l) g.
  Proof. exact (ZdGzkStoredU.gz_strip g). Qed.
  Lemma gz_u10_ret : forall f s l, DStA6a_K.u10_ret f (set_gzhead s g) l = DStA6a_K.u10_ret f s l.
  Proof. exact (ZdGzkStoredU.gz_e10_ret g). Qed.
  Lemma gz_MIDSA : forall s, DStA6a_T.MIDSA (set_gzhead s g) = set_gzhead (DStA6a_T.MIDSA s) g.
  Proof. exact (ZdGzkStoredU.gz_MIDS g). Qed.
  Lemma gz_u9_st : forall s, DStA6a_K.u9_st (set_gzhead s g) = set_gzhead (DStA6a_K.u9_st s) g.
  Proof. exact (ZdGzkStoredU.gz_e9_st g). Qed.
  Lemma gz_FCONDA : forall f s, DStA6a_U.FCONDA f (set_gzhead s g) = DStA6a_U.FCONDA f s.
  Proof. exact (ZdGzkStoredU.gz_FCOND g). Qed.
  Lemma gz_FLENA : forall s, DStA6a_U.FLENA (set_gzhead s g) = DStA6a_U.FLENA s.
  Proof. exact (ZdGzkStoredU.gz_FLEN g). Qed.
  Lemma gz_FTSBA : forall f s, DStA6a_U.FTSBA f (set_gzhead s g) = set_gzhead (DStA6a_U.FTSBA f s) g.
  Proof. change DStA6a_U.FTSBA with DeflStored6u_9.FTSB. exact (ZdGzkStoredU.gz_FTSB g). Qed.
  #[local] Hint Rewrite gz_hstopA gz_hlastA gz_stripA gz_u10_ret gz_MIDSA gz_u9_st gz_FCONDA gz_FLENA gz_FTSBA : gzsw.

  Lemma gz_lbA : forall s, DStA6a_H.lbA (set_gzhead s g) <-> DStA6a_H.lbA s.
  Proof. exact (ZdGzkStoredU.gz_lbounds g). Qed.
  Lemma gz_fp1_pre : forall ds s, DStA6a_6.fp1_pre (set_gzhead ds g) (set_gzhead s g) <-> DStA6a_6.fp1_pre ds s.
  Proof. exact (ZdGzkStoredU.gz_fp_pre g). Qed.
  Lemma gz_UPREA : forall ds s, DStA6a_N.UPREA (set_gzhead ds g) (set_gzhead s g) <-> DStA6a_N.UPREA ds s.
  Proof. exact (ZdGzkStoredU.gz_UPRE g). Qed.

  (** *** the A walk's preconditions *)
  Lemma gz_trip_preA : forall ds s l,
    DStA6a_H.trip_preA (set_gzhead ds g) (set_gzhead s g) l <-> DStA6a_H.trip_preA ds s l.
  Proof.
    intros ds s l. unfold DStA6a_H.trip_preA. autorewrite with gzsw.
    split; intros H s3 s4 len' E3 E4 E5; subst s3 s4 len'.
    - specialize (H _ _ _ eq_refl eq_refl eq_refl). revert H. gzpush0.
      rewrite ZdGzkStoredU.gz_BINV, gz_fp1_pre. intros H. exact H.
    - gzpush0. rewrite ZdGzkStoredU.gz_BINV, gz_fp1_pre. exact (H _ _ _ eq_refl eq_refl eq_refl).
  Qed.

  Lemma gz_lpreA : forall ds f n s,
    DStA6a_H.lpreA (set_gzhead ds g) f n (set_gzhead s g) <-> DStA6a_H.lpreA ds f n s.
  Proof.
    intros ds f n. induction n as [|n IH]; intros s; cbn [DStA6a_H.lpreA]; autorewrite with gzsw;
      rewrite gz_lbA; [reflexivity|].
    rewrite gz_trip_preA, IH. reflexivity.
  Qed.

  Lemma gz_MPREA : forall ds s, DStA6a_T.MPREA (set_gzhead ds g) (set_gzhead s g) <-> DStA6a_T.MPREA ds s.
  Proof. intros ds s. unfold DStA6a_T.MPREA. autorewrite with gzsw. reflexivity. Qed.

  Lemma gz_FPREA : forall ds f s, DStA6a_W.FPREA (set_gzhead ds g) f (set_gzhead s g) <-> DStA6a_W.FPREA ds f s.
  Proof.
    (* (C) setter-chain cure, proof only (s5,           ): this text's own A-level commutations by name, and
       three projection / setter equations as local asserts, for `autorewrite with gzsw` (its kernel check
       re-converted the U-level hint lemmas against the A-level names) *)
    intros ds f s. unfold DStA6a_W.FPREA. cbv zeta.
    assert (PP : forall X, ds_pending (set_gzhead X g) = ds_pending X) by reflexivity.
    assert (PB : forall X, ds_block_start (set_gzhead X g) = ds_block_start X) by reflexivity.
    assert (SB : forall X n, set_block_start (set_gzhead X g) n = set_gzhead (set_block_start X n) g)
      by reflexivity.
    rewrite gz_u9_st, gz_FCONDA, gz_FLENA, gz_FTSBA, ZdGzkStoredU.gz_BINV.
    rewrite !PB, PP, SB, gz_fp1_pre. reflexivity.
  Qed.

  (** *** the arm *)
  Theorem dstored_safeA_gz : forall Y f, DStA6a_Y.DSTORED_SAFEA (set_gzhead Y g) f <-> DStA6a_Y.DSTORED_SAFEA Y f.
  Proof.
    intros Y f. unfold DStA6a_Y.DSTORED_SAFEA, DStA6a_X.SPREA. cbv zeta. autorewrite with gzsw.
    rewrite gz_lpreA.
    destruct (deflate_stored_loop _ Y f _) as [XL last]. autorewrite with gzsw.
    rewrite gz_UPREA, gz_MPREA, gz_FPREA. reflexivity.
  Qed.
End Gz.
