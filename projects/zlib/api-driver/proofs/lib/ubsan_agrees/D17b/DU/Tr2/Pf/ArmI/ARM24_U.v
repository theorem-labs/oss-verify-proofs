(*                      (claim                                   ;        team                      via              ): the leaf
   ARM24_I of D17b/DU/Tr2/Pf/U_C_inst1.v (                   ; taken as (ARM24_U ZSD ZSI) once its contract closes) at the
   CONCRETE UBSan instance (ArmI/InstU 444f3aca), for every zser_def / zser_inf, from the row proof D17b/DU/Tr2/Pf/U_A24_proof.v
   (                  , in      ), its 16 Section hypotheses closed one tactic per goal in its Section order (   ; order from
   the private listing src/ArmI/Lst_U3.v):
     LR_FRAME / LR_VM / LR_FRAME_S / LR_FA_READY: InstU.instU_lib_laws fields 1 / 3 / 2 / 9;  dsl_flag_spec_r2: its du site
     proof;  stage: ArmI/SitesU.sU_stage;  Z24: reflexivity;  LR_LBL_REL / LR_WIN_GET / LR_WIN_SET: ArmI/SitesU3.sU_lblrel /
     sU_winget / sU_winset;  TW: DU/Pf/F_vfprintf.towrite_proof;  note_siteG_r2 / acct_post_generic_r2: their du site proofs;
     BK24 / BKK24: BudConc.bud_keep_nd / BlkConc.blk_keep_nd (              row U 24).
   The OPEN entry-point contract is a Section hypothesis (      's convention): the row's own inflateBack record, typed exactly as
   the row and the du site state it, named after ZContractsU's lemma for that record:
     ZIB_U : zib_libDP_r2.zib_libDP_r2_stmt   (ZContractsU.ZIB_U; du/zib_libDP_r2_proof builds it from ZIB_INIT / ZIB_BACK / ZIB_END) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2_proof acct_post_r2_proof dsl_flag_spec_r2_proof
  zib_libDP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A24.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U_A24_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU SitesU SitesU3.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

Section ARM24U.
  Context {rc : runConstT}.
  Hypothesis ZIB_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2.zib_libDP_r2_stmt.
  Theorem ARM24_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 24%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_proof.U_A24_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A24.U_A24_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of U_A24_proof's Section hypotheses (16 goals) *)
    all: [> exact L1
    | exact L3
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2_proof.dsl_flag_spec_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU.sU_stage
    | reflexivity
    | exact L2
    | exact L9
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU3.sU_lblrel
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU3.sU_winget
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU3.sU_winset
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_generic_r2
    | exact ZIB_U
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity ].
  Qed.
End ARM24U.

(* Print Assumptions: in the unpublished check file src/ArmI/Chk_ArmU3.v (    ). *)
