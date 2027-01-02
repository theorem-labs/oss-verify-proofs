(*                       (api r2          UBSAN, lps         ): P_C_COMPOSE layer A (UBSan), made by                      
   The layer-G theorem of                                               (        ) applied to the published spine
   segment proofs (U_S01_T, U_S03_L, U_S04_FL, U_S05_J, U_S06_VOP, U_S07_U0, U_S08_TD, U_S09_E, U_S10_SRE, U_S11_X; copies in the overlay                      , by md5 in                         ),
   each applied to the LEAVES below. The closed sites, towrite and free are discharged here from their       proofs.
   Conclusion: D17b/DU/RDriver_ifaceX.ptarget_run_stmtx RUN (C4: the UBSan driver proves ExitKitU.exit_kitU at its call).    PLACEABLE edition (                      ): target path       AgentSubmission/D17b/DU/Tr2/Pf/U_C_assemble.v;
   imports through AgentSubmission roots only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_ifaceX.   (* the x form of the top *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S01_T U_S02_R U_S03_L U_S04_FL U_S05_J
  U_S06_VOP U_S07_U0 U_S08_TD U_S09_E U_S10_SRE U_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A00 U_A01 U_A02 U_A03 U_A04 U_A05 U_A06 U_A07 U_A08 U_A09 U_A10 U_A11 U_A12 U_A13 U_A14 U_A15 U_A16 U_A17 U_A18 U_A19 U_A20 U_A21 U_A22 U_A23 U_A24 U_A25 U_A26 U_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2 snprintf_c_proof_r2 fwrite_stdout_proof_r2 P_dsl_hclear_seg_r2 minv_reframe_r2 dsl_frame_hdr_spec_r2 towrite_proof_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require note_siteP_r2_proof snprintf_c_proof_r2_proof fwrite_stdout_proof_r2_proof P_dsl_hclear_seg_r2_proof minv_reframe_r2_proof dsl_frame_hdr_spec_r2_proof towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require SpineGlue2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U_S01_T_proof U_S03_L_proof U_S04_FL_proof U_S05_J_proof U_S06_VOP_proof U_S07_U0_proof U_S08_TD_proof U_S09_E_proof U_S10_SRE_proof U_S11_X_proof.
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
  Hypothesis A00 : U_A00_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A00 *)
  Hypothesis A01 : U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A01 *)
  Hypothesis A02 : U_A02_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A02 *)
  Hypothesis A03 : U_A03_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A03 *)
  Hypothesis A04 : U_A04_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A04 *)
  Hypothesis A05 : U_A05_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A05 *)
  Hypothesis A06 : U_A06_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A06 *)
  Hypothesis A07 : U_A07_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A07 *)
  Hypothesis A08 : U_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A08 *)
  Hypothesis A09 : U_A09_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A09 *)
  Hypothesis A10 : U_A10_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A10 *)
  Hypothesis A11 : U_A11_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A11 *)
  Hypothesis A12 : U_A12_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A12 *)
  Hypothesis A13 : U_A13_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A13 *)
  Hypothesis A14 : U_A14_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A14 *)
  Hypothesis A15 : U_A15_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A15 *)
  Hypothesis A16 : U_A16_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A16 *)
  Hypothesis A17 : U_A17_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A17 *)
  Hypothesis A18 : U_A18_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A18 *)
  Hypothesis A19 : U_A19_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A19 *)
  Hypothesis A20 : U_A20_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A20 *)
  Hypothesis A21 : U_A21_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A21 *)
  Hypothesis A22 : U_A22_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A22 *)
  Hypothesis A23 : U_A23_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A23 *)
  Hypothesis A24 : U_A24_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A24 *)
  Hypothesis A25 : U_A25_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A25 *)
  Hypothesis A26 : U_A26_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A26 *)
  Hypothesis A27 : U_A27_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_A27 *)
  Hypothesis FRR : frag_R_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp.   (* row U_S02_R (open) *)
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 -> V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp sub.   (* rows U_V2 .. U_V6 *)
  Hypothesis HSNAP : V_snap_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.   (* row U_V1 *)

  Ltac ghead t := lazymatch t with ?f _ => ghead f | _ => t end.

  Theorem target_run_asmU : ptarget_run_stmtx RUN.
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
    pose proof (minv_reframe_r2_proof.minv_reframe_r2 librep hp : minv_reframe_r2_stmt librep hp) as MRR.
    pose proof (dsl_frame_hdr_spec_r2_proof.dsl_frame_hdr_spec_r2_proof : dsl_frame_hdr_spec_r2_stmt) as DFH.
    eapply SpineGlue2.target_run_glueP;
      lazymatch goal with
      | |- ?G =>
        let h := ghead G in
        lazymatch h with
          | @arm_machP => exact AMP
          | @frag_T_stmtP => eapply U_S01_T_proof.frag_T_proof
          | @frag_L0x_stmtP => eapply U_S03_L_proof.frag_L0x_proof
          | @frag_L0_stmtP => eapply U_S03_L_proof.frag_L0_proof
          | @frag_FLx_stmtP => eapply U_S04_FL_proof.frag_FLx_proof
          | @frag_J_stmtP => eapply U_S05_J_proof.frag_J_proof
          | @frag_VOP_stmtP => eapply U_S06_VOP_proof.frag_VOP_proof
          | @frag_U0_stmtP => eapply U_S07_U0_proof.frag_U0_proof
          | @frag_TD_head_stmtP => eapply U_S08_TD_proof.frag_TD_head_proof
          | @frag_TD_ohead_stmtP => eapply U_S08_TD_proof.frag_TD_ohead_proof
          | @frag_TD1_body_stmtP => eapply U_S08_TD_proof.frag_TD1_body_proof
          | @frag_TD_itail_stmtP => eapply U_S08_TD_proof.frag_TD_itail_proof
          | @frag_TD_otail_stmtP => eapply U_S08_TD_proof.frag_TD_otail_proof
          | @frag_TD2_body_stmtP => eapply U_S08_TD_proof.frag_TD2_body_proof
          | @frag_TD2_tail_stmtP => eapply U_S08_TD_proof.frag_TD2_tail_proof
          | @frag_E0a_stmtP => eapply U_S09_E_proof.frag_E0a_proof
          | @frag_E0_stmtP => eapply U_S09_E_proof.frag_E0_proof
          | @frag_S0_stmtP => eapply U_S10_SRE_proof.frag_S0_proof
          | @frag_RE_stmtP => eapply U_S10_SRE_proof.frag_RE_proof
          | @frag_X_stmtP => eapply U_S11_X_proof.U_S11_X_proof
        | _ => idtac
        end
      end.
    all: try eassumption.
  Qed.
End Asm.
