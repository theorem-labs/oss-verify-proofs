(*                       THE TOP of r2 UBSan arm 8 at the FIXED statement                 (U_A08_stmt = arm_stmtPxB 8 over
   D17b/DU/Tr2/ArmStmtP), from the grant stage [a8_grant_stmt] (still open: the explicit premise of U_A08_of_grant):
     arm_stmtP 8   = U_A08_head.u8_core_of_body (U_A08_reset.u8_body_of_parts GRANT (U_A08_hset2.u8_hset_of_grant GRANT));
     arm_stmtPx 8  = ArmStmtP.arm_stmtPx_of;
     arm_stmtPxB 8 = du/ArmBud_r2.arm_stmtPxB_of0 with BK8 / BKK8 (RULING    ).
   Section Hypotheses (each with its 11-15 source in            ): LR_FRAME, LR_VM, LR_KINDS, LR_HP_SOME (arm_machP fields,    ),
   LR_DEF_HN_CLEAR, LR_WORDS_APART (sites/LibRepDef_r2,    ), want_def_site_stmtO_r2, deflateReset_siteO_r2, hset_siteA_r2,
   tail_generic_r2, acct_from_tailK_r2 (sites/du), Z8, BK8, BKK8. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslMonad DslZlibD BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2 acct_tailK_r2 deflateReset_siteO_r2 hset_siteA_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_head U_A08_reset U_A08_hset2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section U8Top.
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
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2.deflateReset_siteO_r2_stmt librep hp.
  Hypothesis hset_siteA_r2 : hset_siteA_r2.hset_siteA_r2_stmt hp.
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK8 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.
  Hypothesis BKK8 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.

  Theorem U_A08_of_grant : a8_grant_stmt (rc:=rc) librep hp ->
    U_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    intros GRANT. unfold U_A08_stmt.
    apply (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 8%N); [| exact BK8| exact BKK8].
    apply arm_stmtPx_of.
    apply (u8_core_of_body zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM want_def_site_stmtO_r2
             tail_generic_r2 acct_from_tailK_r2 Z8).
    apply (u8_body_of_parts librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 deflateReset_siteO_r2 GRANT).
    exact (u8_hset_of_grant librep hp LR_FRAME LR_KINDS LR_HP_SOME LR_DEF_HN_CLEAR LR_WORDS_APART hset_siteA_r2 GRANT).
  Qed.
End U8Top.
