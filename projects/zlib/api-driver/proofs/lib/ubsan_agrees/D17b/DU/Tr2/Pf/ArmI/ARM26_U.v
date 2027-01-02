(*                      (claim                             ; assigned by              ): the leaf ARM26_I of
   D17b/DU/Tr2/Pf/U_C_inst1.v (                   ; taken as (ARM26_U ZSD ZSI)) at the CONCRETE UBSan instance (ArmI/InstU
           ), for every zser_def / zser_inf, from the row proof D17b/DU/Tr2/Seg/U_A26_proof.v (                  , in      ),
   its 12 Section hypotheses closed one tactic per goal in its Section order (   ; order from the private listing
   src/ArmI/Lst_U.v):
     LR_FRAME / LR_VM: InstU.instU_lib_laws fields 1 / 3;  TW: DU/Pf/F_vfprintf.towrite_proof;  STAGE: du/stage_siteP_stmt_r2_proof
     with InstU.instU_lib_laws fields 1 / 3 / 10 / 11 / 12;  CK: du/CkCallDP_r2_proof with ZContractsU.CK_U (PROVED by
     CkLibDU.ck_libDU_all);  Z26: reflexivity;  note_siteG_r2 / og_t292c_r2 / tail_generic_r2 / acct_from_tailK_r2: their du site
     proofs;  BK26 / BKK26: D17b/DslSpec BudConc.bud_keep_nd / BlkConc.blk_keep_nd (              row U 26).
   No Section hypothesis: the checksum contract CK is closed. Self-contained (over       only; the same two closers as
   ArmI/SitesU.sU_stage / sU_ck, written inline so this leaf needs no unplaced text). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZContractsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteG_r2_proof acct_tailK_r2_proof stage_siteP_stmt_r2_proof
  CkCallDP_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A26 U_A26_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

Section ARM26U.
  Context {rc : runConstT}.
  Theorem ARM26_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 26%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A26_proof.U_A26_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A26.U_A26_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of U_A26_proof's Section hypotheses (12 goals) *)
    all: [> exact L1
    | exact L3
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.stage_siteP_stmt_r2_proof.stage_siteP_stmt_r2_proof;
        [exact L1 | exact L3 | exact L10 | exact L11 | exact L12]
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.CkCallDP_r2_proof.CkCallDP_r2_proof;
        exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.CK_U
    | reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_tailK_r2_proof.og_t292c_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_tailK_r2_proof.tail_generic_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity ].
  Qed.
End ARM26U.

(* Print Assumptions: in the unpublished check file src/ArmI/Chk_ArmU.v (    ). *)
