(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DFsA6a_Y DFsA6a_YE DHuA6a_Y DHuA6a_YE DRlA6a_Y DRlA6a_YE DSlA6a_Y DSlA6a_YE DStA6a_3 DStA6a_3E DStA6a_G DStA6a_GE DStA6a_H DStA6a_HE DStA6a_K DStA6a_KE DStA6a_N DStA6a_NE DStA6a_O DStA6a_OE DStA6a_R DStA6a_RE DStA6a_T DStA6a_TE DStA6a_U DStA6a_UE DStA6a_W DStA6a_WE DStA6a_X DStA6a_XE DStA6a_YW DStA6a_YWE DeflInstWAE DeflSafeDefsA DflA6a_F DflA6a_FE FlushPendF6a FlushPendF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require HnzAtSAU ZdDeflHkzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateHooksAU.
Section Instance.
Context {rc : RunConst.runConstT}.
Lemma same : DeflInstWAE.CSAFEA = DeflSafeDefsA.CSAFEA.
Proof.
  cbv beta iota zeta delta [
    DFsA6a_Y.DFAST_SAFEA DFsA6a_YE.DFAST_SAFEA DHuA6a_Y.DHUF_SAFEA DHuA6a_YE.DHUF_SAFEA DRlA6a_Y.DRLE_SAFEA
    DRlA6a_YE.DRLE_SAFEA DSlA6a_Y.DSLOW_SAFEA DSlA6a_YE.DSLOW_SAFEA DStA6a_3.hbrkA DStA6a_3.hlastA
    DStA6a_3.hstopA DStA6a_3E.hbrkA DStA6a_3E.hlastA DStA6a_3E.hstopA DStA6a_G.stripA DStA6a_GE.stripA
    DStA6a_H.lbA DStA6a_H.lpreA DStA6a_H.trip_preA DStA6a_HE.lbA DStA6a_HE.lpreA DStA6a_HE.trip_preA
    DStA6a_K.u10_ret DStA6a_K.u9_st DStA6a_KE.u10_ret DStA6a_KE.u9_st DStA6a_N.UPREA DStA6a_NE.UPREA
    DStA6a_O.m6_have DStA6a_OE.m6_have DStA6a_R.MRDA DStA6a_RE.MRDA DStA6a_T.MIDSA DStA6a_T.MPREA DStA6a_T.MSCA
    DStA6a_T.mhaveA DStA6a_TE.MIDSA DStA6a_TE.MPREA DStA6a_TE.MSCA DStA6a_TE.mhaveA DStA6a_U.FCONDA
    DStA6a_U.FLASTA DStA6a_U.FLEFTA DStA6a_U.FLENA DStA6a_U.FTSBA DStA6a_U.m6_hA DStA6a_UE.FCONDA
    DStA6a_UE.FLASTA DStA6a_UE.FLEFTA DStA6a_UE.FLENA DStA6a_UE.FTSBA DStA6a_UE.m6_hA DStA6a_W.FPREA
    DStA6a_WE.FPREA DStA6a_X.SPREA DStA6a_XE.SPREA DStA6a_YW.DSTORED_SAFEA DStA6a_YWE.DSTORED_SAFEA
    DeflInstWAE.CSAFEA DeflSafeDefsA.CSAFEA DflA6a_F.strat_safeA DflA6a_FE.strat_safeA FlushPendF6a.fp_preA
    FlushPendF6aE.fp_preA
  ]. reflexivity.
Qed.

Lemma empty : ZdDeflHkzA.HNZ_stmtA AInstanceFSAU.AI_SA.
Proof.
  apply HnzAtSAU.hnz_at_SA_of_erun. intros fx.
  assert (geo : FrameShA.frame_geo_a AInstanceFSAU.AI_SA).
  { intros L R st bs m heap. rewrite AInstanceFSAU.AI_SA_E in heap.
    exact (AInstanceFSAU.AHI_fake_geo L R st bs m heap). }
  pose proof (@DeflInstWAE.deflate_run6agF_AIw fx rc AInstanceFSAU.AI_SA geo
    ZcDeflStmtA.DEFL_STACK_A (proj1 (Z.leb_le 32768 ZcDeflStmtA.DEFL_STACK_A) eq_refl)) as H.
  rewrite same in H. exact H.
Qed.
Definition deflate resv := GzipDeflateHooksAU.cv_of_empty resv empty.
End Instance.
