(*                       (api r2          PLAIN, lps         ): P_C_COMPOSE layer A (plain), made by                      
   The layer-G theorem of                                               (        ) applied to the published spine
   segment proofs (P_S02_R, P_S03_L, P_S04_FL, P_S05_J, P_S06_VOP, P_S07_U0, P_S08_TD, P_S09_E, P_S10_SRE, P_S11_X; copies in the overlay                      , by md5 in                         , P_S01_T from      ),
   each applied to the LEAVES below. The closed sites, towrite and free are discharged here from their       proofs.
   Conclusion: D17b/DP/RDriver_ifaceX.ptarget_run_stmtx RUN.    PLACEABLE edition (                      ): target path       AgentSubmission/D17b/DP/Tr2/Pf/P_C_assemble.v;
   imports through AgentSubmission roots only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.   (*            Orig r1: the exit kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_ifaceX.   (* the x form of the top *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S01_T P_S02_R P_S03_L P_S04_FL P_S05_J
  P_S06_VOP P_S07_U0 P_S08_TD P_S09_E P_S10_SRE P_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2 snprintf_c_proof_r2 fwrite_stdout_proof_r2 P_dsl_hclear_seg_r2 minvK_reframe_r2 minv_reframe_clear_r2 towrite_proof_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require note_siteP_r2_proof snprintf_c_proof_r2_proof fwrite_stdout_proof_r2_proof P_dsl_hclear_seg_r2_proof minvK_reframe_r2_proof minv_reframe_clear_r2_proof towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require SpineGlue2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_S01_T_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_S02_R_proof P_S03_L_proof P_S04_FL_proof P_S05_J_proof P_S06_VOP_proof P_S07_U0_proof P_S08_TD_proof P_S09_E_proof P_S10_SRE_proof P_S11_X_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Asm.
  Context {rc : runConstT}.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation RUN := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the leaves (                sections 2 and 4); each is discharged at the instance (layer I) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis ARMS : forall k, (k < 28)%N -> arm_stmtPxB zstepD zkill_def zkill_inf zser_def zser_inf librep hp k.   (* the 28 arm rows P_A00 .. P_A27 *)
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 -> V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp sub.   (* rows P_V2 .. P_V6 *)
  Hypothesis HSNAP : V_snap_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row P_V1 *)
  Hypothesis MALLOC : rmalloc_stmt.   (* RF_malloc_spec.rmalloc_spec: not built in       yet *)

  Ltac ghead t := lazymatch t with ?f _ => ghead f | _ => t end.

  Theorem target_run_asmP : ptarget_run_stmtx RUN.
  Proof.
    pose proof (lr_frame _ _ _ _ _ _ _ AMP) as LR_FRAME.
    pose proof (lr_frame_s _ _ _ _ _ _ _ AMP) as LR_FRAME_S.
    pose proof (lr_vm _ _ _ _ _ _ _ AMP) as LR_VM.
    pose proof (lr_clear _ _ _ _ _ _ _ AMP) as LR_CLEAR.
    pose proof (lr_arena _ _ _ _ _ _ _ AMP) as LR_ARENA.
    pose proof (lr_begin _ _ _ _ _ _ _ AMP) as LR_BEGIN.
    pose proof (lr_empty _ _ _ _ _ _ _ AMP) as LR_EMPTY.
    pose proof (lr_statics _ _ _ _ _ _ _ AMP) as LR_STATICS.
    pose proof (lr_fa_ready _ _ _ _ _ _ _ AMP) as LR_FA_READY.
    pose proof (lr_bytes _ _ _ _ _ _ _ AMP) as LR_BYTES.
    pose proof (lr_kinds _ _ _ _ _ _ _ AMP) as LR_KINDS.
    pose proof (lr_hp_none _ _ _ _ _ _ _ AMP) as LR_HP_NONE.
    pose proof (lr_hp_some _ _ _ _ _ _ _ AMP) as LR_HP_SOME.
    pose proof (lr_hp_nz _ _ _ _ _ _ _ AMP) as LR_HP_NZ.
    pose proof (lr_zstrm _ _ _ _ _ _ _ AMP) as LR_ZSTRM.
    pose proof (am_step _ _ _ _ _ _ _ AMP) as AM_STEP.
    pose proof (am_kill_def _ _ _ _ _ _ _ AMP) as AM_KILL_DEF.
    pose proof (am_kill_inf _ _ _ _ _ _ _ AMP) as AM_KILL_INF.
    pose proof (am_ser_def _ _ _ _ _ _ _ AMP) as AM_SER_DEF.
    pose proof (am_ser_inf _ _ _ _ _ _ _ AMP) as AM_SER_INF.
    pose proof (am_ser_raw _ _ _ _ _ _ _ AMP) as AM_SER_RAW.
    pose proof (am_ser_zbuf _ _ _ _ _ _ _ AMP) as AM_SER_ZBUF.
    pose proof (lr_ser_nowin13 _ _ _ _ _ _ _ AMP) as LR_SER_NOWIN13.
    pose proof (towrite_proof_r2_proof.towrite_proof_r2 : towrite_stmt) as TW.
    pose proof (note_siteP_r2_proof.note_siteP_r2_proof : note_siteP_r2_stmt) as NSP.
    pose proof (snprintf_c_proof_r2_proof.snprintf_c_proof_r2 : snprintf_c_proof_r2_stmt) as SNP.
    pose proof (fwrite_stdout_proof_r2_proof.fwrite_stdout_proof_r2 : fwrite_stdout_proof_r2_stmt) as FWS.
    pose proof (P_dsl_hclear_seg_r2_proof.P_dsl_hclear_seg_r2_proof : P_dsl_hclear_seg_r2_stmt) as HCL.
    pose proof (RF_free_spec.rfree_spec_proof : rfree_stmt) as FREE.
    pose proof (minvK_reframe_r2_proof.minvK_reframe_r2_proof librep hp : minvK_reframe_r2_stmt librep hp) as MKR.
    pose proof (minv_reframe_clear_r2_proof.minv_reframe_clear_r2_proof librep hp : minv_reframe_clear_r2_stmt librep hp) as MRC.
    eapply SpineGlue2.target_run_glueP;
      lazymatch goal with
      | |- ?G =>
        let h := ghead G in
        lazymatch h with
          | @arm_machP => exact AMP
          | @frag_T_stmtP => eapply P_S01_T_proof.frag_T_proof
          | @frag_R_stmtP => eapply P_S02_R_proof.frag_R_proof
          | @frag_L0x_stmtP => eapply P_S03_L_proof.frag_L0x_proof
          | @frag_L0_stmtP => eapply P_S03_L_proof.frag_L0_proof
          | @frag_FLx_stmtP => eapply P_S04_FL_proof.frag_FLx_proof
          | @frag_J_stmtP => eapply P_S05_J_proof.frag_J_proof
          | @frag_VOP_stmtP => eapply P_S06_VOP_proof.frag_VOP_proof
          | @frag_U0_stmtP => eapply P_S07_U0_proof.frag_U0_proof
          | @frag_TD_head_stmtP => eapply P_S08_TD_proof.frag_TD_head_proof
          | @frag_TD_ohead_stmtP => eapply P_S08_TD_proof.frag_TD_ohead_proof
          | @frag_TD1_body_stmtP => eapply P_S08_TD_proof.frag_TD1_body_proof
          | @frag_TD_itail_stmtP => eapply P_S08_TD_proof.frag_TD_itail_proof
          | @frag_TD_otail_stmtP => eapply P_S08_TD_proof.frag_TD_otail_proof
          | @frag_TD2_body_stmtP => eapply P_S08_TD_proof.frag_TD2_body_proof
          | @frag_TD2_tail_stmtP => eapply P_S08_TD_proof.frag_TD2_tail_proof
          | @frag_E0a_stmtP => eapply P_S09_E_proof.frag_E0a_proof
          | @frag_E0_stmtP => eapply P_S09_E_proof.frag_E0_proof
          | @frag_S0_stmtP => eapply P_S10_SRE_proof.frag_S0_proof
          | @frag_RE_stmtP => eapply P_S10_SRE_proof.frag_RE_proof
          | @frag_X_stmtP => eapply P_S11_X_proof.frag_X_proof
        | _ => idtac
        end
      end.
    all: try eassumption.
  Qed.
End Asm.
