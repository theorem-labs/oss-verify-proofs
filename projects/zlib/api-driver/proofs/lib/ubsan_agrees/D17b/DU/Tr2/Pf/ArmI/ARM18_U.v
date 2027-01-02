(*                      (claim                                   ;        team                      via              ): the leaf
   ARM18_I of D17b/DU/Tr2/Pf/U_C_inst1.v (                   ; taken as (ARM18_U ZSD ZSI) once its contracts close) at the
   CONCRETE UBSan instance (ArmI/InstU 444f3aca), for every zser_def / zser_inf, from the row proof D17b/DU/Tr2/Seg/U_A18_proof.v
   (                  , in      ), its 14 Section hypotheses closed one tactic per goal in its Section order (   ; order from
   the private listing src/ArmI/Lst_U3.v):
     LR_FRAME / LR_VM / LR_ARENA / LR_STATICS: InstU.instU_lib_laws fields 1 / 3 / 5 / 8;  MALLOC: DU/RF_malloc_spec.rmalloc_spec;
     TW: DU/Pf/F_vfprintf.towrite_proof;  want_inf_site / igethdr: ArmI/SitesU3.sU_wisite / sU_igethdr;  zalloc_siteA_r2 /
     note_siteG_r2 / acct_post_generic_r2: their du site proofs;  Z18: reflexivity;  BK18 / BKK18: BudConc.bud_keep_nd /
     BlkConc.blk_keep_nd (              row U 18).
   The OPEN inflate entry-point contracts the site chain reaches are Section hypotheses (      's convention, as ArmI/SitesU3):
     ZI_INIT2_U : ZiStmtDU.inflateInit2_stmtU ZiRepU.srep_inf                            (inflateInit2_siteF, under want_inf_tail)
     ZI_GH_U    : ZiStmt2DU.inflateGetHeader_stmtU ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp  (igethdr) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtHrepU ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2_proof acct_post_r2_proof zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A18 U_A18_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU SitesU3.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation SIU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf.
#[local] Abbreviation HRU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtHrepU.hrep.
#[local] Abbreviation HFU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtHrepU.hfp.

Section ARM18U.
  Context {rc : runConstT}.
  Hypothesis ZI_INIT2_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmtDU.inflateInit2_stmtU SIU.
  Hypothesis ZI_GH_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmt2DU.inflateGetHeader_stmtU SIU HRU HFU.
  Theorem ARM18_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 18%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A18_proof.U_A18_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A18.U_A18_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of U_A18_proof's Section hypotheses (14 goals) *)
    all: [> exact L1
    | exact L3
    | exact L5
    | exact L8
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU3.sU_wisite ZI_INIT2_U)
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.SitesU3.sU_igethdr ZI_GH_U)
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_generic_r2
    | reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity ].
  Qed.
End ARM18U.

(* Print Assumptions: in the unpublished check file src/ArmI/Chk_ArmU3.v (    ). *)
