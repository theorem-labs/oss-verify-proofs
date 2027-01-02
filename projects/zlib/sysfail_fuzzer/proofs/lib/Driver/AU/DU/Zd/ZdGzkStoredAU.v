(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefDeflStored2 RefDeflStored3 RefDeflStored4 RefFlushPend1 AdlerModel
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_9. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FlushPend6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_YW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_X. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_H. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_N. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_T. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_W. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_G. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FlushPendF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdGzkStoredU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_hdrb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_sleft OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_sL1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_slen : gzsw.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_sbrk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_sbrkB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_slast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_sL
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_fp_len : gzsw.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_hdr4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_awpost OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_rbpost : gzsw.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_strip OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_hbrk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_hlast OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_hstop : gzsw.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_mhave OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_m3_have OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_MSC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_m6_hh
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_m6_h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FLEFT : gzsw.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FCOND OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FLEN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FLAST OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_e10_ret : gzsw.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FTSB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_e3_st OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_e9_st OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_SL3
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_MRD : gzsw.
#[local] Hint Rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_MIDS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_MIDN : gzsw.
#[local] Set Keyed Unification.
Section Gz.
  Variable g : Z.
  Lemma gz_hstopA : forall ds f s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_3.hstopA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead ds g) f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_3.hstopA ds f s.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_hstop g). Qed.
  Lemma gz_hlastA : forall f s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_3.hlastA f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_3.hlastA f s.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_hlast g). Qed.
  Lemma gz_stripA : forall s l, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_G.stripA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) l = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_G.stripA s l) g.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_strip g). Qed.
  Lemma gz_u10_ret : forall f s l, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_K.u10_ret f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) l = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_K.u10_ret f s l.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_e10_ret g). Qed.
  Lemma gz_MIDSA : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_T.MIDSA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_T.MIDSA s) g.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_MIDS g). Qed.
  Lemma gz_u9_st : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_K.u9_st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_K.u9_st s) g.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_e9_st g). Qed.
  Lemma gz_FCONDA : forall f s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FCONDA f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FCONDA f s.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FCOND g). Qed.
  Lemma gz_FLENA : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FLENA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FLENA s.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FLEN g). Qed.
  #[local] Strategy opaque [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_stored_block].
  Lemma gz_FTSBA : forall f s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FTSBA f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FTSBA f s) g.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_FTSB g). Qed.
  #[local] Strategy transparent [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_stored_block].
  #[local] Hint Rewrite gz_hstopA gz_hlastA gz_stripA gz_u10_ret gz_MIDSA gz_u9_st gz_FCONDA gz_FLENA gz_FTSBA : gzsw.
  Lemma gz_lbA : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.lbA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.lbA s.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_lbounds g). Qed.
  Lemma gz_fp1_pre : forall ds s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FlushPendF6a.fp_preA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead ds g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FlushPendF6a.fp_preA ds s.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_fp_pre g). Qed.
  Lemma gz_UPREA : forall ds s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_N.UPREA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead ds g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_N.UPREA ds s.
  Proof using . exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_UPRE g). Qed.
  Lemma gz_trip_preA : forall ds s l,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.trip_preA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead ds g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) l <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.trip_preA ds s l.
  Proof using .
    intros ds s l. unfold DStA6a_H.trip_preA. autorewrite with gzsw.
    split; intros H s3 s4 len' E3 E4 E5; subst s3 s4 len'.
    - specialize (H _ _ _ eq_refl eq_refl eq_refl). revert H. gzpush0.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_BINV, gz_fp1_pre. intros H. exact H.
    - gzpush0. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_BINV, gz_fp1_pre. exact (H _ _ _ eq_refl eq_refl eq_refl).
  Qed.
  Lemma gz_lpreA : forall ds f n s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.lpreA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead ds g) f n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.lpreA ds f n s.
  Proof using .
    intros ds f n. induction n as [|n IH]; intros s; cbn [DStA6a_H.lpreA]; autorewrite with gzsw;
      rewrite gz_lbA; [reflexivity|].
    rewrite gz_trip_preA, IH. reflexivity.
  Qed.
  Lemma gz_MPREA : forall ds s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_T.MPREA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead ds g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_T.MPREA ds s.
  Proof using . intros ds s. unfold DStA6a_T.MPREA. autorewrite with gzsw. reflexivity. Qed.
  Lemma gz_FPREA : forall ds f s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_W.FPREA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead ds g) f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead s g) <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_W.FPREA ds f s.
  Proof using .
    intros ds f s. unfold DStA6a_W.FPREA. cbv zeta.
    assert (PP : forall X, ds_pending (set_gzhead X g) = ds_pending X) by reflexivity.
    assert (PB : forall X, ds_block_start (set_gzhead X g) = ds_block_start X) by reflexivity.
    assert (SB : forall X n, set_block_start (set_gzhead X g) n = set_gzhead (set_block_start X n) g)
      by reflexivity.
    rewrite gz_u9_st, gz_FCONDA, gz_FLENA, gz_FTSBA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdGzkStoredU.gz_BINV.
    rewrite !PB, PP, SB, gz_fp1_pre. reflexivity.
  Qed.
  Theorem dstored_safeA_gz : forall Y f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzhead Y g) f <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA Y f.
  Proof using .
    intros Y f. unfold DStA6a_YW.DSTORED_SAFEA, DStA6a_X.SPREA. cbv zeta. autorewrite with gzsw.
    rewrite gz_lpreA.
    destruct (deflate_stored_loop _ Y f _) as [XL last]. autorewrite with gzsw.
    rewrite gz_UPREA, gz_MPREA, gz_FPREA. reflexivity.
  Qed.
End Gz.
