(*                   (       team                     ; ROUTE X,                          r2): the leaf ARM27_I of
   D17b/DP/Tr2/Pf/P_C_inst.v (        ) at the CONCRETE instance (ArmI/InstP), CLOSED, for every zser_def / zser_inf.
   P_A27_proof (          980c6639) takes LR_FILE directly, and lr_file holds only at a FIXED header map: so the arm is proved
   at librep := librepPH HA for every HA and lifted by D17b/DP/Tr2/LibRepP.arm_stmtPxB_of_H. Its premises at librepPH HA:
     LR_FRAME / VM / CLEAR / ARENA / BYTES / KINDS / ZSTRM / FILE: LibRepP.lrH_* (their own premises: the instance laws, InstP);
     LR_HP_NONE / SOME / NZ: the hp laws of InstP.instP_lib_laws;  AM_KILL_DEF / INF:       's Sites/KILL_DEF_r2H_proof /
     KILL_INF_r2H_proof (premises: the instance laws and FREE = DP/RF_free_spec.rfree_spec_proof);  TW: F_vfprintf.towrite_proof;
     MALLOC: DP/RF_malloc_spec.rmalloc_spec;  anote_sitePx_r2, acct_post_t3788_r2: their site proofs;
     BK27 / BKK27: BudConc.bud_keep_nd / BlkConc.blk_keep_nd. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require KILL_DEF_r2 KILL_INF_r2 KILL_DEF_r2H_proof KILL_INF_r2H_proof
  anote_sitePx_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_A27_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the ten instance laws (InstP), for the premises of LibRepP's lifts and of the kill laws *)
Local Ltac laws := first
  [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_arena
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_cells
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_begin
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_t
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ].

Section ARM27.
  Context {rc : runConstT}.
  Theorem ARM27_P : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp) hpP 27%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply arm_stmtPxB_of_H.
    all: try laws.
    intros HA.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.P_A27_proof.P_A27_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A27.P_A27_stmt in H.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2H_proof.KILL_DEF_r2H_proof rc) as KD.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_INF_r2H_proof.KILL_INF_r2H_proof rc) as KI.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2.KILL_DEF_r2_stmt in KD.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_INF_r2.KILL_INF_r2_stmt in KI.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of P_A27_proof's Section hypotheses (19 goals), at librepPH HA *)
    all: [> eapply lrH_frame; laws
    | eapply lrH_vm; laws
    | eapply lrH_clear; laws
    | eapply lrH_arena; laws
    | eapply lrH_bytes; laws
    | eapply lrH_kinds; laws
    | exact L12
    | exact L13
    | exact L14
    | eapply lrH_zstrm; laws
    | eapply KD; laws
    | eapply KI; laws
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
    | eapply lrH_file; laws
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.anote_sitePx_r2_proof.anote_sitePx_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_post_r2_proof.acct_post_t3788_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity ].
  Qed.
End ARM27.

(* Print Assumptions: in       's check file Chk_ArmI_L4 (     the sentence walks the row's closure), see the .DONE note. *)
