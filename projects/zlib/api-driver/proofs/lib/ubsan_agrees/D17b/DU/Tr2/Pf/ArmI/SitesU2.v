(*                      (claim                                ; assigned by              ): more DU sites at the CONCRETE
   UBSan instance (ArmI/InstU 444f3aca), for the leaves ARM08_U / ARM10_U; a second file so that ArmI/SitesU (4a7d2dda, under
   ARM05_U / ARM06_U / ARM07_U) is unchanged. Each lemma is the published du site proof eapplied at librepP ZdRepU.srep_def
   ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp / hpP, one exact per goal in its Section order (private listing src/ArmI/Lst_U2.v):
     sU_hdnew (Tr2/Sp/A_hdnewO.hd_new_siteO; HA laws ZdReadU.srep_def_HA_at_ok / ZiLawsU.srep_inf_HA_at_ok, ZtLawsPfU.trep_new_head_ok),
     sU_dreset (du deflateReset_siteO_r2_proof), sU_dsethdr (du dsethdr_siteO_r2_proof over sU_hdnew), sU_dpush (du
     deflate_push_site_r2_proof, SREP_DEF_RDI_P = LibRepNoWin13.srep_def_rdi_U), sU_ccells / sU_cframe / sU_ccnt (du
     LibRepCurDef_r2_proof: SDC / SDCF / SREP_DEF_ZS of ZContractsU), sU_calign (LibRepCurDef_align_r2_proof), sU_minvch
     (minvc_reframe_h_r2_proof), sU_defmsg (LibRepDef2_r2_proof.LR_DEF_MSG_ok), sU_wapart / sU_hnclear (du LibRepDef_r2_proof),
     sU_keepcur (du keep_cur_defO_stmt_r2_proof; cursor laws ZdLawsU / ZiLawsU srep_*_cur_ok and the bridges sdcf_curw_U /
     sicf_curw_U below (ZdLawsU / ZiLawsU srep_*_cur_frame_ok at LibRepP.cur_ivl, the ZContractsU.SDCF pattern); kills
     ZdKillP / ZiKillP with FREE).
   Section hypothesis: the OPEN entry-point contract ZD2_U : ZdStmt2DU.zd_lib2DU ZdRepU.srep_def ZtRepU.trep (= ZContractsU.ZD2_U,
   same name as ArmI/SitesU; used by sU_dreset / sU_dsethdr / sU_dpush). Every other lemma has no hypothesis. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_free_spec RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdReadU ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtLawsPfU ZdKillP ZiKillP ZdStmt2DU ZContractsU LibRepNoWin13
  A_hdnewO_stmt A_hdnewO.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require deflateReset_siteO_r2 deflateReset_siteO_r2_proof
  dsethdr_siteO_r2 dsethdr_siteO_r2_proof deflate_push_site_r2 deflate_push_site_r2_proof
  LibRepCurDef_r2 LibRepCurDef_r2_proof LibRepCurDef_align_r2_proof minvc_reframe_h_r2 minvc_reframe_h_r2_proof
  LibRepDef2_r2 LibRepDef2_r2_proof LibRepDef_r2_proof keep_cur_defO_stmt_r2 keep_cur_defO_stmt_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation SDU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def.
#[local] Abbreviation SIU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf.
#[local] Abbreviation TRU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep.
#[local] Abbreviation TFU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp.
#[local] Abbreviation LIBU := (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp).
#[local] Abbreviation I_sdf := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_frame.
#[local] Abbreviation I_sif := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_frame.
#[local] Abbreviation I_sdm := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_map.
#[local] Abbreviation I_sim := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_map.
#[local] Abbreviation I_tf := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_frame.
#[local] Abbreviation I_tfp := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_fp.
#[local] Abbreviation I_ta := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_arena.
#[local] Abbreviation FREE := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof.
#[local] Abbreviation MALLOC := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec.

(** the cursor-frame laws at LibRepP's cursor cells (LibRepP.cur_ivl: the four cells next_in / avail_in / next_out /
    avail_out = [pv, pv+12) u [pv+24, pv+36) = ZdLawsU.cur_ivl), from ZdLawsU / ZiLawsU's form; the same bridge as
    ZContractsU.SDCF / SREP_INF_CUR_FRAME, at LibRepP's cur_ivl and zs_curw (= ZdLawsU.zs_cur) *)
Lemma sdcf_curw_U : forall m m' L HA pv z ds, SDU m L HA pv z ds ->
  (forall a, (fp_strm pv a /\ ~ cur_ivl pv a) \/ fp_blks L (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.LibInvD.def_blks ds) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, zs_curw m' pv ni ai no ao) -> SDU m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds H AG CW.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.srep_def_cur_frame_ok m m' L HA pv z ds H).
  - intros a [[FS NC]|FB]; apply AG; [left; split; [exact FS|] | right; exact FB].
    intros CP. apply NC. unfold cur_ivl in CP. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.cur_ivl. lia.
  - exact CW.
Qed.
Lemma sicf_curw_U : forall m m' L HA pv z st, SIU m L HA pv z st ->
  (forall a, (fp_strm pv a /\ ~ cur_ivl pv a) \/ fp_blks L (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.LibInvD.inf_blks st) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, zs_curw m' pv ni ai no ao) -> SIU m' L HA pv z st.
Proof.
  intros m m' L HA pv z st H AG CW.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_cur_frame_ok m m' L HA pv z st H).
  - intros a [[FS NC]|FB]; apply AG; [left; split; [exact FS|] | right; exact FB].
    intros CP. apply NC. unfold cur_ivl in CP. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.cur_ivl. lia.
  - exact CW.
Qed.

Section SitesU2.
  Context {rc : runConstT}.
  Hypothesis ZD2_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmt2DU.zd_lib2DU SDU TRU.

  Lemma sU_hdnew : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hdnewO_stmt.hd_new_site_stmtO SDU SIU TRU TFU.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hdnewO.hd_new_siteO.
    all: [> exact I_sdf | exact I_sif | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdReadU.srep_def_HA_at_ok
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_HA_at_ok | exact I_tf
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtLawsPfU.trep_new_head_ok ].
  Qed.

  Lemma sU_dreset : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateReset_siteO_r2_proof.deflateReset_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact ZD2_U ].
  Qed.

  Lemma sU_dsethdr : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsethdr_siteO_r2.dsethdr_siteO_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsethdr_siteO_r2_proof.dsethdr_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact ZD2_U | exact sU_hdnew ].
  Qed.

  Lemma sU_dpush : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflate_push_site_r2.deflate_push_site_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflate_push_site_r2_proof.deflate_push_site_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact ZD2_U
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.LibRepNoWin13.srep_def_rdi_U ].
  Qed.

  Lemma sU_ccells : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cells_r2_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SDC ].
  Qed.

  Lemma sU_cframe : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_frame_r2_ok.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SDCF ].
  Qed.

  Lemma sU_ccnt : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2.LibRepCur_def_cnt_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cnt_r2_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_DEF_ZS ].
  Qed.

  Lemma sU_calign : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2.LibRepCur_def_align_r2_stmt LIBU hpP.
  Proof. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_align_r2_proof.LibRepCur_def_align_r2_ok. Qed.

  Lemma sU_minvch : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_reframe_h_r2.minvc_reframe_h_r2_stmt LIBU hpP.
  Proof. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_reframe_h_r2_proof.minvc_reframe_h_r2_proof. Qed.

  Lemma sU_defmsg : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef2_r2.LR_DEF_MSG_stmt LIBU.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef2_r2_proof.LR_DEF_MSG_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_DEF_ZS ].
  Qed.

  Lemma sU_wapart : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_WORDS_APART_stmt LIBU.
  Proof. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok. Qed.

  Lemma sU_hnclear : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_DEF_HN_CLEAR_stmt LIBU.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf ].
  Qed.

  Lemma sU_keepcur : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_cur_defO_stmt_r2.keep_cur_defO_stmt_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_cur_defO_stmt_r2_proof.keep_cur_defO_stmt_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact I_ta
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.srep_def_cur_ok
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_cur_ok
         | exact sdcf_curw_U
         | exact sicf_curw_U
         | exact MALLOC
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdKillP.kill_def_P_ok _ _ _ I_sif I_sim I_tf I_tfp FREE)
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiKillP.kill_inf_P_ok _ _ _ I_sdf I_sdm I_tf I_tfp FREE) ].
  Qed.
End SitesU2.
