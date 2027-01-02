(*                   (       team                     ): the leaf ARM00_I of D17b/DU/Tr2/Pf/U_C_inst.v (        ) at the
   CONCRETE UBSan instance (ArmI/InstU), CLOSED, for every zser_def / zser_inf, from the published row proof
   D17b/DU/Tr2/Seg/U_A00_proof.v (                  , with U_A00_walk          / U_A00_lib         ), every Section
   hypothesis closed by exact: LR_FRAME / LR_VM: InstU.instU_lib_laws; TW: DU/Pf/F_vfprintf.towrite_proof; Z0: reflexivity;
   BK0 / BKK0: BudConc.bud_keep_nd / BlkConc.blk_keep_nd; the ten sites by their published DU proofs. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zlibVersion_seg_r2_proof zlibCompileFlags_seg_r2_proof
  compressBound_seg_r2_proof strlen_spec_r2_proof note_siteG_r2_proof report_siteGP_r2_proof acct_tailK_r2_proof
  minv_reframe_r2_proof u8_pre_ofA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A00 U_A00_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

Section ARM00U.
  Context {rc : runConstT}.
  Theorem ARM00_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 0%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A00_proof.U_A00_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A00.U_A00_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of U_A00_proof's Section hypotheses (16 goals) *)
    - exact L1.
    - exact L3.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof.
    - (*      unfold the dispatcher and both op_info_r2 heads; the two sides are then the same term *)
      cbv delta [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsGen.z_stepD_allP
                 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsGen.z_stepD_all] beta iota.
      cbv delta [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsGen.op_info_r2
                 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op0_r2.op_info_r2] beta.
      reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zlibVersion_seg_r2_proof.zlibVersion_seg_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zlibCompileFlags_seg_r2_proof.zlibCompileFlags_seg_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.compressBound_seg_r2_proof.compressBound_seg_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.strlen_spec_r2_proof.strlen_spec_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_tailK_r2_proof.tail_generic_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.report_siteGP_r2_proof.report_siteGP_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minv_reframe_r2_proof.minv_reframe_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof.
  Qed.
End ARM00U.

(* Print Assumptions: in       's check file Chk_ArmI_L4 (     the sentence walks the row's closure), see the .DONE note. *)
