(*                      (claim                                   ;        team                      via              ): the
   INFLATE-side DU sites at the CONCRETE UBSan instance (ArmI/InstU 444f3aca), for the leaves ARM18_U / ARM20_U (and ARM24_U's
   window laws); a third file, so ArmI/SitesU (        ) and SitesU2 (28884275) are unchanged. Each lemma is the published du
   site proof eapplied at librepP ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp / hpP, one exact per goal in its Section
   order (private listing src/ArmI/Lst_U3.v):
     sU_iinit2 (inflateInit2_siteF_r2_proof; kills ZdKillP / ZiKillP with FREE), sU_witail (want_inf_tail_stmtO_r2_proof over
     sU_iinit2 and SitesU.sU_hput), sU_wisite (want_inf_site_stmtO_r2_proof), sU_igethdr (igethdr_siteO_r2_proof; HA laws
     ZdReadU.srep_def_HA_at_ok / ZiLawsU.srep_inf_HA_at_ok), sU_cicnt / sU_ci4cells / sU_ci4frame (LibRepCurInf_r2_proof:
     ZiLawsU.srep_inf_zs_ok, ZContractsU.SREP_INF_CUR / SREP_INF_CUR_FRAME), sU_inflate (inflate_siteP_r2_proof over sU_cicnt),
     sU_keepci (keep_cur_infO_stmt_r2_proof; cursor laws ZdLawsU / ZiLawsU srep_*_cur_ok and SitesU2's bridges sdcf_curw_U /
     sicf_curw_U), sU_infmsg (LibRepMsg_r2_proof, ZContractsU.SREP_INF_MSG_P), sU_rih (LibRepRih_r2_proof with its own
     rih_cells_of_trep), sU_lblrel / sU_winget / sU_winset (LibRepWin_r2_proof; ZtLawsPfU.trep_win_get_ok / trep_win_set_ok /
     trep_win_tfp_ok).
   Section hypotheses = the OPEN inflate entry-point contracts, typed exactly as the du sites state them, named after
   ZContractsP's lemma for the field (      's convention; ZContractsU has no lemma per field: they are fields of its ZI_U / ZI2_U):
     ZI_INIT2_U : ZiStmtDU.inflateInit2_stmtU ZiRepU.srep_inf                       (ZContractsP.ZI_INIT2_P; inflateInit2_siteF)
     ZI_GH_U    : ZiStmt2DU.inflateGetHeader_stmtU ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp  (ZContractsP's ZI_GH_P2; igethdr)
     ZI_INFL_U  : ZiStmt2DU.inflate_stmtU ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp    (ZContractsP.ZI_INFL_P; inflate_siteP)
   Every other lemma has no hypothesis. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtHrepU ZtLawsPfU ZdKillP ZiKillP ZiStmtDU ZiStmt2DU ZContractsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_inf_site_stmtO_r2 want_inf_site_stmtO_r2_proof
  want_inf_tail_stmtO_r2 want_inf_tail_stmtO_r2_proof inflateInit2_siteF_r2 inflateInit2_siteF_r2_proof igethdr_siteO_r2
  igethdr_siteO_r2_proof inflate_siteP_r2 inflate_siteP_r2_proof keep_cur_infO_stmt_r2 keep_cur_infO_stmt_r2_proof
  LibRepCurInf_r2 LibRepCurInf_r2_proof LibRepMsg_r2 LibRepMsg_r2_proof LibRepRih_r2 LibRepRih_r2_proof LibRepWin_r2
  LibRepWin_r2_proof note_siteG_r2_proof new_stream_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU SitesU SitesU2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation SIU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf.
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
#[local] Abbreviation TW := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof.
#[local] Abbreviation HRU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtHrepU.hrep.
#[local] Abbreviation HFU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtHrepU.hfp.

Section SitesU3.
  Context {rc : runConstT}.
  Hypothesis ZI_INIT2_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmtDU.inflateInit2_stmtU SIU.
  Hypothesis ZI_GH_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmt2DU.inflateGetHeader_stmtU SIU HRU HFU.
  Hypothesis ZI_INFL_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmt2DU.inflate_stmtU SIU HRU HFU.

  Lemma sU_iinit2 : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateInit2_siteF_r2.inflateInit2_siteF_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateInit2_siteF_r2_proof.inflateInit2_siteF_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact I_ta | exact ZI_INIT2_U
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdKillP.kill_def_P_ok _ _ _ I_sif I_sim I_tf I_tfp FREE)
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiKillP.kill_inf_P_ok _ _ _ I_sdf I_sdm I_tf I_tfp FREE) ].
  Qed.

  Lemma sU_witail : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_tail_stmtO_r2.want_inf_tail_stmtO_r2_stmt LIBU hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_tail_stmtO_r2_proof.want_inf_tail_stmtO_r2_proof.
    all: [> exact L1 | exact L3 | exact TW | exact sU_iinit2
         | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU.sU_hput ].
  Qed.

  Lemma sU_wisite : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_site_stmtO_r2.want_inf_site_stmtO_r2_stmt LIBU hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_site_stmtO_r2_proof.want_inf_site_stmtO_r2_proof.
    all: [> exact L1 | exact L3 | exact L5 | exact L11 | exact L9 | exact L14 | exact MALLOC | exact TW | exact sU_witail
         | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.new_stream_siteA_r2_proof.new_stream_siteA_r2_proof ].
  Qed.

  Lemma sU_igethdr : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.igethdr_siteO_r2.igethdr_siteO_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.igethdr_siteO_r2_proof.igethdr_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdReadU.srep_def_HA_at_ok
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_HA_at_ok | exact ZI_GH_U ].
  Qed.

  Lemma sU_cicnt : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurInf_r2_proof.LibRepCur_inf_cnt_r2_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_zs_ok ].
  Qed.

  Lemma sU_ci4cells : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurInf_r2.LibRepCur_inf4_cells_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_cells_r2_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_CUR ].
  Qed.

  Lemma sU_ci4frame : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurInf_r2.LibRepCur_inf4_frame_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_frame_r2_ok.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_CUR_FRAME ].
  Qed.

  Lemma sU_inflate : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflate_siteP_r2.inflate_siteP_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflate_siteP_r2_proof.inflate_siteP_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact ZI_INFL_U | exact sU_cicnt ].
  Qed.

  Lemma sU_keepci : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_cur_infO_stmt_r2.keep_cur_infO_stmt_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_cur_infO_stmt_r2_proof.keep_cur_infO_stmt_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact I_ta
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.srep_def_cur_ok
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.srep_inf_cur_ok
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sdcf_curw_U
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sicf_curw_U
         | exact MALLOC
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdKillP.kill_def_P_ok _ _ _ I_sif I_sim I_tf I_tfp FREE)
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiKillP.kill_inf_P_ok _ _ _ I_sdf I_sdm I_tf I_tfp FREE) ].
  Qed.

  Lemma sU_infmsg : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepMsg_r2.LR_INF_MSG_stmt LIBU.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_MSG_P ].
  Qed.

  Lemma sU_rih : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepRih_r2.LR_RIH_stmt LIBU.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepRih_r2_proof.LR_RIH_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepRih_r2_proof.rih_cells_of_trep ].
  Qed.

  Lemma sU_lblrel : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepWin_r2.LR_LBL_REL_stmt LIBU.
  Proof. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepWin_r2_proof.LR_LBL_REL_ok. Qed.

  Lemma sU_winget : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepWin_r2.LR_WIN_GET_stmt LIBU.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepWin_r2_proof.LR_WIN_GET_ok.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtLawsPfU.trep_win_get_ok ].
  Qed.

  Lemma sU_winset : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepWin_r2.LR_WIN_SET_stmt LIBU.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepWin_r2_proof.LR_WIN_SET_ok.
    all: [> exact I_sdf | exact I_sif | exact I_tfp
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtLawsPfU.trep_win_set_ok
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtLawsPfU.trep_win_tfp_ok ].
  Qed.
End SitesU3.
