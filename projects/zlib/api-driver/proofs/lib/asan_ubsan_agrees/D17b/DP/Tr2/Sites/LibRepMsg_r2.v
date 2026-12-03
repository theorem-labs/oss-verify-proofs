(*                              SITE THEME FILE LibRepMsg_r2 (        R3,    ), from 11-15 D17b/DP/Sp/P_setdictO.v l.113 (SREP_INF_MSG_P)
   and l.591 (the 8-alignment of the slot's z_stream word, from LibRepP.slot_rep's [pv = A + 16] and the heap block's alignment):
   the law of the FREE library representation [librep] (Tr2/ArmStmtP's binder) that arm 16 (OP_INF_SETDICT) took from the
   concrete LibRepP.librepP for its note_msg call (note_msg_siteO_r2's premises ZM, MC, PV8) and that is not a field of
   Tr2/ArmStmtP.arm_machP. Stated generically over librep, named after its role;        proves it at the concrete librepP
   (from the 11-15 SREP_INF_MSG_P at srep_inf and LibRepP.slot_rep); the composition takes it as a hypothesis.
   The message table map is note_msg_siteO_r2's zmsgP_r2 (ZdStmtDP.zmsgP carried,       ), so the two texts agree.
   Use as the Section Hypothesis  LR_INF_MSG : LR_INF_MSG_stmt librep  (it carries the 11-15 hypothesis SREP_INF_MSG_P).
   r2 (                ,            's     finding): the premise RHEAP stH (LB ++ LA ++ LBL) m added after librep (binders stH,
   LB appended): the 8-alignment comes from the heap block's 16-alignment (RHEAP_block_range_proof), as at the 11-15 call site
   (P_setdictO.v l.591 used SB2'); librepPx alone does not constrain the block address. Old text md5          (sites/attic). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require note_msg_siteO_r2.   (* zmsgP_r2, qualified only; LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section LibRepMsg.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  (** a K_INF slot's stream: its msg cell holds the table address of the model's message id, and the slot's z_stream word
      is 8-aligned (11-15: SREP_INF_MSG_P at srep_inf, and slot_rep's pv = A + 16 over a 16-aligned arena block) *)
  Definition LR_INF_MSG_stmt : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) (i : N) (z : zstrm) (st : inflate_state) (hn : Z)
           (stH : PState) (LB : list block),
      librep m d ps LA LBL -> RHEAP stH (LB ++ LA ++ LBL) m -> (i < 16)%N ->
      nthN i (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      exists ma, note_msg_siteO_r2.zmsgP_r2 (zs_msg z) = Some ma
                 /\ rw_cells psegs m (nthN i ps 0 + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
                 /\ nthN i ps 0 mod 8 = 0.
End LibRepMsg.
