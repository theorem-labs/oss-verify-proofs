(*                       THE ASSEMBLY of r2 UBSan arm 8 from its stages: U_A08_stmt (arm_stmtPxB 8) from
   G (U_A08_grant, mine), T (U_A08_T,          ), C and N (SegUS05J.U_A08_C / U_A08_N,            ), and the two stage steps still
   open as premises of U_A08_of_RE: R (a8_extra_stmt -> a8_fields_stmt, mine) and E (a8_name_stmt -> a8_extra_stmt,          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslMonad DslZlibD BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2 acct_tailK_r2 deflateReset_siteO_r2 hset_siteA_r2
     ArmBud_r2 zalloc_siteA_r2 dsethdr_siteO_r2 note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_stages U_A08_reset U_A08_grant U_A08_top U_A08_T U_A08_R2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_N U_A08_C.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section U8Top2.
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
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2.deflateReset_siteO_r2_stmt librep hp.
  Hypothesis hset_siteA_r2 : hset_siteA_r2.hset_siteA_r2_stmt hp.
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2.zalloc_siteA_r2_stmt librep hp.
  Hypothesis dsethdr_siteO_r2 : dsethdr_siteO_r2.dsethdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2.note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK8 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.
  Hypothesis BKK8 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.

  (** stages T, C, N closed *)
  Theorem U_A08_name_closed : a8_name_stmt librep hp.
  Proof.
    apply (u8_name_of_comm librep hp LR_FRAME MALLOC TW).
    apply (u8_comm_of_tail librep hp LR_FRAME MALLOC TW).
    exact (a8_tail_proof librep hp LR_FRAME LR_VM TW dsethdr_siteO_r2 note_siteG_r2 tail_generic_r2 acct_from_tailK_r2).
  Qed.

  (** the arm from the two open stage steps R and E *)
  Theorem U_A08_of_RE :
    (a8_extra_stmt librep hp -> a8_fields_stmt librep hp) -> (a8_name_stmt librep hp -> a8_extra_stmt librep hp) ->
    U_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    intros RSTEP ESTEP.
    apply (U_A08_of_grant zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM LR_KINDS LR_HP_SOME
             LR_DEF_HN_CLEAR LR_WORDS_APART want_def_site_stmtO_r2 deflateReset_siteO_r2 hset_siteA_r2 tail_generic_r2
             acct_from_tailK_r2 Z8 BK8 BKK8).
    apply (u8_grant_of_fields librep hp LR_FRAME LR_VM LR_ARENA MALLOC TW zalloc_siteA_r2 tail_generic_r2 acct_from_tailK_r2).
    apply RSTEP. apply ESTEP. exact U_A08_name_closed.
  Qed.

  (** stage R closed (U_A08_R2.u8_fields_of_extra): the arm from stage E alone *)
  Theorem U_A08_of_E : (a8_name_stmt librep hp -> a8_extra_stmt librep hp) ->
    U_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    intros ESTEP. exact (U_A08_of_RE (u8_fields_of_extra librep hp LR_FRAME) ESTEP).
  Qed.
End U8Top2.
