(*                   (       team              ;                  ): more DEFLATE-side sites at the CONCRETE plain instance
   (ArmI/InstP), for the leaves ARM08_P / ARM10_P (rows P_A08 deflateSetHeader, P_A10 deflatePush): deflateReset,
   dsethdr (+ hd_new), deflate_push, the LibRepDef / LibRepDef2 / LibRepCurDef themes, keep_cur_defO, minvc_reframe_h,
   cstr / take / zinl_grant. Each is the published site proof applied at librepP, its few premises closed from a small pool
   of the instance laws (InstP, ZdLawsP, ZiLawsP, Tr2/Sp/LibRepNoWin13, Tr2/Sp/ZtLawsPfP, the kill x forms, MALLOC, FREE).
   The one entry-point CONTRACT reached is ZD2_P : ZdStmt2DP.zd_lib2DP ZdRepP.srep_def ZtRepP.trep (Section hypothesis, named
   after ZContractsP's lemma; the convention of all ArmI leaves). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_free_spec RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZdKillP ZiKillP ZdStmt2DP LibRepNoWin13 ZtLawsPfP
  A_hdnewO A_hdnewO_stmt A_keepcurO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require deflateReset_siteO_r2 deflateReset_siteO_r2_proof
  LibRepDef_r2 LibRepDef_r2_proof minvc_reframe_h_r2 minvc_reframe_h_r2_proof dsethdr_siteO_r2 dsethdr_siteO_r2_proof
  cstr_siteG_r2 cstr_siteG_r2_proof take_siteG_r2 take_siteG_r2_proof zinl_grantO_r2 zinl_grantO_r2_proof
  deflate_push_site_r2 deflate_push_site_r2_proof blk_deflate_gm_r2_proof LibRepCurDef_r2 LibRepCurDef_r2_proof
  LibRepDef2_r2 LibRepDef2_r2_proof keep_cur_defO_stmt_r2 keep_cur_defO_stmt_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation SDP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def.
#[local] Abbreviation SIP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf.
#[local] Abbreviation TRP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep.
#[local] Abbreviation TFP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp.
#[local] Abbreviation LIBP := (librepP SDP SIP TRP TFP).
#[local] Abbreviation I_sdf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_frame.
#[local] Abbreviation I_sif := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_frame.
#[local] Abbreviation I_sdm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_map.
#[local] Abbreviation I_sim := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_map.
#[local] Abbreviation I_tf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame.
#[local] Abbreviation I_tfp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp.
#[local] Abbreviation FREE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof.

(** the small pool: one exact per law the site proofs here take (each matches one goal shape) *)
Local Ltac pool := first
  [ exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_arena
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_cur_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_cur_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_cur_frame_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_cur_frame_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_zs_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.LibRepNoWin13.srep_def_rdi_P
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_HA_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_HA_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_HA_at_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_HA_at_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtLawsPfP.trep_new_head_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.blk_deflate_gm_r2_proof.blk_deflate_gm_r2_proof
  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdKillP.kill_def_P_ok _ _ _ I_sif I_sim I_tf I_tfp FREE)
  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiKillP.kill_inf_P_ok _ _ _ I_sdf I_sdm I_tf I_tfp FREE) ].

Section SitesP2.
  Context {rc : runConstT}.
  Hypothesis ZD2_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.zd_lib2DP SDP TRP.

  Lemma sP2_dreset : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateReset_siteO_r2_proof.deflateReset_siteO_r2_proof.
    all: first [ exact ZD2_P | pool ]. Qed.
  Lemma sP2_hnclear : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_DEF_HN_CLEAR_stmt LIBP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok. all: pool. Qed.
  Lemma sP2_wapart : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_WORDS_APART_stmt LIBP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok. all: pool. Qed.
  Lemma sP2_mreh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.minvc_reframe_h_r2.minvc_reframe_h_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.minvc_reframe_h_r2_proof.minvc_reframe_h_r2_proof. all: pool. Qed.
  Lemma sP2_hdnew : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.A_hdnewO_stmt.hd_new_site_stmtO SDP SIP TRP TFP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.A_hdnewO.hd_new_siteO. all: pool. Qed.
  Lemma sP2_dsethdr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.dsethdr_siteO_r2.dsethdr_siteO_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.dsethdr_siteO_r2_proof.dsethdr_siteO_r2_proof.
    all: first [ exact ZD2_P | exact sP2_hdnew | pool ]. Qed.
  Lemma sP2_cstr : forall R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.cstr_siteG_r2.cstr_siteG_r2_stmt R hpP.
  Proof. intros R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.cstr_siteG_r2_proof.cstr_siteG_r2_proof. all: pool. Qed.
  Lemma sP2_take : forall R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.take_siteG_r2.take_siteG_r2_stmt R hpP.
  Proof. intros R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.take_siteG_r2_proof.take_siteG_r2_proof. all: pool. Qed.
  Lemma sP2_grant : forall R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_grantO_r2.zinl_grantO_r2_stmt R hpP.
  Proof. intros R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_grantO_r2_proof.zinl_grantO_r2_proof. all: pool. Qed.
  Lemma sP2_push : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflate_push_site_r2.deflate_push_site_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflate_push_site_r2_proof.deflate_push_site_r2_proof.
    all: first [ exact ZD2_P | pool ]. Qed.
  Lemma sP2_curcells : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cells_r2_ok. all: pool. Qed.
  Lemma sP2_curframe : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_frame_r2_ok. all: pool. Qed.
  Lemma sP2_curcnt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurDef_r2.LibRepCur_def_cnt_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cnt_r2_ok. all: pool. Qed.
  Lemma sP2_defmsg : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef2_r2.LR_DEF_MSG_stmt LIBP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef2_r2_proof.LR_DEF_MSG_ok. all: pool. Qed.
  Lemma sP2_keepcur : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_cur_defO_stmt_r2.keep_cur_defO_stmt_r2_stmt LIBP hpP.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_cur_defO_stmt_r2_proof.keep_cur_defO_stmt_r2_proof. all: pool. Qed.
End SitesP2.
