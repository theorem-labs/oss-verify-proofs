(*           (               ),             THE CLOSING THEOREM of segment P_A04 (arm 4, OP_DEF_PARAMS, r2 plain pin):
   Tr2/Seg/P_A04.P_A04_stmt = Tr2/ArmStmtP.arm_stmtPxB ... 4, from the core lemma Tr2/Pf/P_A04_core.dparams_core (arm_stmtP 4,
   the port of the 11-15 D17b/DP/Sp/P_dparams.v dparams_O) by the shared budget lift                                        at
   BudKeepC.PSd (           ,       op 4 keeps its budget under PSd: 11-15 BudKeepC.v l.501 kb_op4, BlkKeepPs.v l.153 kk_op4).
   The Section hypotheses are dparams_core's (listed in P_A04_core.v's header with their 11-15 sources) plus
     LR_PSD : sites/LibRepBud_r2.LR_PSD_stmt librep hp (    ;        proves it at librepP);
     BK4 : BudLift.bud_keep ... BudKeepC.PSd 4, BKK4 : BlkLift.blk_keep ... BudKeepC.PSd 4 (   ; the composition discharges them
       from Z4 + 11-15 BudConc.bud_keep_params / BlkConc's params row).
   Print Assumptions of P_A04_proof (check file P_A04_check.v,     ): the 13 kernel primitives (PrimInt63 int, eqb, leb,
   ltb, land, lor, lsl, lsr, sub; PrimString string, length, get; PrimArray array) and nothing else. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslMonad DslZlibD SpinePure BudDef BudLift BlkLift ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2 note_msg_siteO_r2 deflatePending_siteO_r2
     deflateParams_siteO_r2 LibRepCurDef_r2 LibRepDef_r2 LibRepDef2_r2 LibRepBud_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A04_core.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section A04Top.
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
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis TW : towrite_stmt.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateParams_siteO_r2 : deflateParams_siteO_r2_stmt librep hp.
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_rdi_r2 : LibRepCur_def_rdi_r2_stmt librep hp.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis LR_DEF_HN_SET : LR_DEF_HN_SET_stmt librep.
  Hypothesis LR_DEF_BLK : LR_DEF_BLK_stmt librep.
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps.   (*      the r2 op *)
  Hypothesis LR_PSD : LR_PSD_stmt librep hp.
  Hypothesis BK4 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.
  Hypothesis BKK4 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.

  Theorem P_A04_proof : P_A04_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A04_stmt.
    apply (arm_stmtPxB_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 4%N LR_PSD); [| exact BK4| exact BKK4].
    apply arm_stmtPx_of.
    eapply (dparams_core zstepD zkill_def zkill_inf zser_def zser_inf librep hp); eassumption.
  Qed.
End A04Top.
(* Print Assumptions: in the check file P_A04_check.v (    ). *)
