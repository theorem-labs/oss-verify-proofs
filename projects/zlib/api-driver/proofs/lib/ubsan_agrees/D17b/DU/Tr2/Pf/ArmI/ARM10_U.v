(*                      (claim                                ; assigned by              ): the leaf ARM10_I of
   D17b/DU/Tr2/Pf/U_C_inst1.v (                   ; taken as (ARM10_U ZSD ZSI) once its contracts close) at the CONCRETE UBSan
   instance (ArmI/InstU         ), for every zser_def / zser_inf, from the row proof D17b/DU/Tr2/Seg/U_A10_proof.v (         ,
   the       copy         ), its 28 Section hypotheses closed one tactic per goal in its Section order (   ; order from the
   private listing src/ArmI/Lst_U2.v):
     LR_FRAME / LR_VM / LR_ZSTRM / LR_KINDS / LR_HP_SOME: InstU.instU_lib_laws fields 1 / 3 / 15 / 11 / 13;  Z10: reflexivity;
     want_def_site / stage: ArmI/SitesU.sU_wdsite / sU_stage;  LR_PSD: SitesU.sU_psd;  LibRepCur_def_cells / frame / align / cnt,
     deflate_push, LR_WORDS_APART, minvc_reframe_h, LR_DEF_MSG, keep_cur_defO: ArmI/SitesU2.sU_ccells / sU_cframe / sU_calign /
     sU_ccnt / sU_dpush / sU_wapart / sU_minvch / sU_defmsg / sU_keepcur;  acct_from_tailK_r2 / tail_generic_r2 / hset_siteA_r2 /
     note_siteG_r2 / report_siteGP_r2 / note_counters_siteA_r2 / note_msg_siteO_r2: their du site proofs;  TW:
     DU/Pf/F_vfprintf.towrite_proof;  BK10 / BKK10 (at BudKeepC.PSd): BudConc.bud_keep_push / BlkConc.blk_keep_push.
   The two OPEN entry-point contracts the site chain reaches are Section hypotheses (      's convention, as ArmI/SitesU):
     ZD2_U      : ZdStmt2DU.zd_lib2DU ZdRepU.srep_def ZtRepU.trep   (ZContractsU.ZD2_U; deflate_push)
     ZD_INIT2_U : ZdStmtDU.deflateInit2_stmtU ZdRepU.srep_def        (field zd_init2 of ZContractsU.ZD_U; deflateInit2_siteF) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2_proof report_siteGP_r2_proof acct_tailK_r2_proof
  hset_siteA_r2_proof note_counters_siteA_r2_proof note_msg_siteO_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A10 U_A10_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU SitesU SitesU2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation SDU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def.
#[local] Abbreviation TRU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep.

Section ARM10U.
  Context {rc : runConstT}.
  Hypothesis ZD2_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmt2DU.zd_lib2DU SDU TRU.
  Hypothesis ZD_INIT2_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmtDU.deflateInit2_stmtU SDU.
  Theorem ARM10_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 10%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A10_proof.U_A10_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A10.U_A10_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of U_A10_proof's Section hypotheses (28 goals) *)
    all: [> exact L1
    | exact L3
    | reflexivity
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU.sU_wdsite ZD_INIT2_U)
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_tailK_r2_proof.tail_generic_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU.sU_stage
    | exact L15
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_ccells
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_cframe
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_calign
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_dpush ZD2_U)
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.hset_siteA_r2_proof.hset_siteA_r2_proof
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_wapart
    | exact L11
    | exact L13
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_minvch
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.report_siteGP_r2_proof.report_siteGP_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_counters_siteA_r2_proof.note_counters_siteA_r2_proof
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_ccnt
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_msg_siteO_r2_proof.note_msg_siteO_r2_proof
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_defmsg
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU2.sU_keepcur
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU.sU_psd
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_push
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_push ].
  Qed.
End ARM10U.

(* Print Assumptions: in the unpublished check file src/ArmI/Chk_ArmU2.v (    ). *)
