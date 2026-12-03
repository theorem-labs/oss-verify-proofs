(*                      (api r2          PLAIN, pin            , lps         ): THE PROOF of target_run segment P_A01 = ARM 1
   (OP_COMPRESS): the fixed statement                 (w2 D17b/DP/Tr2/Seg/P_A01.v), P_A01_stmt = Tr2/ArmStmtP.arm_stmtPxB 1.
   Route (           ): the core lemma P_A01_core.compress_O : arm_stmtP 1 (the port of 11-15 D17b/DP/Sp/P_compressO.v over
   the r2 walk P_A01_walk.v), lifted to the x form by Tr2/ArmStmtP.arm_stmtPx_of and to the xB form by the shared site
   ArmBud_r2.arm_stmtPxB_of0 (         ) with BK1 / BKK1.
   SECTION HYPOTHESES = the core lemma's (see P_A01_core.v's header: LR_FRAME, LR_FRAME_S, LR_VM, TW, zc_libDP_r2, STAGE,
   keep_siteO_stmt_r2, note_siteG_r2, report_siteGP_r2, compressBound_seg_r2, tail_generic_r2, acct_from_tailK_r2, Z1)
   plus BK1, BKK1 (     bud_keep / blk_keep at k = 1 over the image-free DslSpec/BudLift / BlkLift; 11-15: discharged
   outside the arm proof, D17b/DslSpec/ArmBudP.v:68-99 with BudKeepB.kb_op1 / BlkKeepOps.kk_op1).
   DRAFT until       holds the core lemma's libraries. Closed proofs only (no open goal, no assumed constant). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zc_libDP_r2 compressBound_seg_r2 stage_siteP_stmt_r2
     keep_siteO_stmt_r2 acct_tailK_r2 note_siteG_r2 report_siteGP_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.A01 Require Import P_A01_core_split.   (* the core split at its seams (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A01.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ArmA01.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  Hypothesis zc_libDP_r2 : zc_libDP.
  Hypothesis STAGE : stage_siteP_stmt librep hp.   (*                   's published name *)
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  (**      the model's budget and block keep facts at k = 1 *)
  Hypothesis BK1 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.
  Hypothesis BKK1 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.

  Theorem P_A01_proof : P_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A01_stmt.
    apply (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N); [| exact BK1 | exact BKK1].
    apply arm_stmtPx_of.
    eapply compress_O; eassumption.
  Qed.
End ArmA01.
