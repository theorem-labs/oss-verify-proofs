(*                       the proof of segment P_A20 (target_run arm 20, inf_push, r2 PLAIN pin            , api         ,
   lps         ) = Tr2/Seg/P_A20.P_A20_stmt = arm_stmtPxB .. 20 over the FREE zstepD, zkill_*, zser_*, librep, hp.
   Parts under the one tree root D17b/DP/Tr2/Seg: P_A20_head (the r2 machine walk, symbol plus offset), P_A20_core (the core
   infpush_core : arm_stmtP .. 20, the port of 11-15 D17b/DP/Sp/P_infpushO.infpush_O), this file (the budget lift    ).
   Section hypotheses (        R1,    , R3, R4,    ,    ,    ;                ), each with its 11-15 source (w2
   D17b/DP/Sp/P_infpushO.v unless named) in                      *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt (   ) *)
(* the shared sites (R3,      one root) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import
  note_siteG_r2 report_siteGP_r2 note_msg_siteO_r2 want_inf_site_stmtO_r2 stage_siteP_stmt_r2 inflate_siteP_r2
  keep_cur_infO_stmt_r2 LibRepMsg_r2 LibRepCurInf_r2 LibRepRih_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A20_core.   (* the core (same tree root) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A20.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section P_A20_proof.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlib.zt DslZlib.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (*      the arm_machP fields the proof uses (11-15 lr_frame_ok / lr_vm_ok from the srep laws, P_infpushO.v l.1041-1042;
     lr_zstrm, Tr2/ArmStmtP l.397, for 11-15 P_infpushO.v l.2007-2010 LibRepP.lux_slot_rep) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
           
  Hypothesis TW : towrite_stmt.
  (* R3 sites *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis inflate_siteP_r2 : inflate_siteP_r2_stmt librep hp.
  Hypothesis keep_cur_infO_stmt_r2 : keep_cur_infO_stmt_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  (*     librep sites *)
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.
  Hypothesis LibRepCur_inf4_cells_r2 : LibRepCur_inf4_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_inf4_frame_r2 : LibRepCur_inf4_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_inf_cnt_r2 : LibRepCur_inf_cnt_r2_stmt librep hp.
  Hypothesis LR_RIH : LR_RIH_stmt librep.
  (* R4: the model op (dsl.c fa6ddf48 l.1350-1380 = ZArmsGen.op_inf_push,            ) *)
  Hypothesis Z20 : zstepD 20%N = ZArmsGen.op_inf_push raw_malloc raw_free ps_so set_so_ps.
  (*      the budget lift *)
  Hypothesis BK20 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 20%N.
  Hypothesis BKK20 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 20%N.

  (** THE ROW: the fixed statement                 (arm_stmtPxB 20), by the shared budget lift ArmBud_r2 (   ) over the core *)
  Theorem P_A20_proof : P_A20_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A20_stmt.
    apply (arm_stmtPxB_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp (fun _ => True) 20%N).
    - intros; exact I.
    - apply arm_stmtPx_of. eapply infpush_core; eassumption.
    - exact BK20.
    - exact BKK20.
  Qed.
End P_A20_proof.
