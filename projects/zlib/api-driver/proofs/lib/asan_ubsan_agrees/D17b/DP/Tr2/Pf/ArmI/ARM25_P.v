(*                   (       team                     ): the leaf ARM25_I of D17b/DP/Tr2/Pf/P_C_inst.v (        ) at the
   CONCRETE instance (ArmI/InstP), CLOSED, for every zser_def / zser_inf, from the published row proof
   D17b/DP/Tr2/Seg/P_A25_proof.v (                 , P_A25_proof_lemma), every Section hypothesis closed by exact:
     LR_FRAME / LR_VM / LR_KINDS / LR_HP_NONE (twice): the lib_lawsP record at the instance (InstP.instP_lib_laws);
     TW: DP/Pf/F_vfprintf.towrite_proof;  Z25: reflexivity;  BK25 / BKK25: BudConc.bud_keep_nd / BlkConc.blk_keep_nd;
     KILL_DEF / KILL_INF:          's Sites/KILL_DEF_r2_proof / KILL_INF_r2_proof at the instance, their premises the instance
       laws (InstP) and FREE = DP/RF_free_spec.rfree_spec_proof;
     anote_siteL_r2, P_dsl_hclear_seg_r2, acct_from_tailK_r2, tail_rc0_s3_r2, og_t26c0_r2, tail_rc2_r2: their site proofs. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require KILL_DEF_r2_proof KILL_INF_r2_proof anote_siteL_r2_proof
  P_dsl_hclear_seg_r2_proof acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A25 P_A25_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

Section ARM25.
  Context {rc : runConstT}.
  Theorem ARM25_P : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp) hpP 25%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A25_proof.P_A25_proof_lemma rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A25.P_A25_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of P_A25_proof_lemma's Section hypotheses (16 goals) *)
    all: [> exact L1
    | exact L3
    | exact L11
    | exact L12
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2_proof.KILL_DEF_r2_proof;
        [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_frame
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_map
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ]
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_INF_r2_proof.KILL_INF_r2_proof;
        [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_frame
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_map
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ]
    | reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.anote_siteL_r2_proof.anote_siteL_r2_proof
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.P_dsl_hclear_seg_r2_proof.P_dsl_hclear_seg_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.tail_rc0_s3_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.og_t26c0_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.tail_rc2_r2 ].
  Qed.
End ARM25.

(* Print Assumptions: in       's check file Chk_ArmI_L4 (     the sentence walks the row's closure), see the .DONE note. *)
