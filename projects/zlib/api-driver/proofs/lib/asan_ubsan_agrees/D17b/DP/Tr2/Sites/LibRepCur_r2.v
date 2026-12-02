(*                              THEME FILE LibRepCur_r2 (RULING      librep facts that are not arm_machP fields; owner       ),
   the CURSOR family: the next_in / avail_in words of a library inflate stream that an inlined arm sets before a library call and
   clears after it. From 11-15 D17b/DP/Sp/P_syncO.v: the interims SREP_INF_CUR (l.117; used l.476 at the call, l.840 at the clears)
   and SREP_INF_CUR_FRAME (l.118; used l.488-516 across the arm's cursor stores and l.845-931 across its clears, with the
   LibRepP re-file and the RHEAP /     / errno / auxv / stack transports of the 12 written heap bytes), carried to r2 over the
   FREE librep / hp at the level of the relation MemInvPc (Tr2/ArmStmtP), where the arms use them. Nothing stronger than the
   11-15 facts at those points: the cells exist and the z_stream lies in the heap (P_syncO.v l.455-461: the slot's stream in a
   non-scratch arena block, RHEAP_block_range), and a write confined to the 12 cursor bytes that leaves them writable words keeps
   the relation. Use as Section Hypotheses named LibRepCur_inf_cells_r2 : LibRepCur_inf_cells_r2_stmt librep hp and
   LibRepCur_inf_frame_r2 : LibRepCur_inf_frame_r2_stmt librep hp. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section LibRepCur.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** SREP_INF_CUR at the relation: a K_INF slot's z_stream (at the slot's address word) lies in the heap, below the stack
      floor's bound ATOP, and its next_in / avail_in cells are writable words *)
  Definition LibRepCur_inf_cells_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= ATOP
      /\ exists ni ai : word,
           rw_cells psegs m (nthN slot (pws c) 0 + AddrP.o_z_stream__next_in) [C8 ni]
           /\ rw_cells psegs m (nthN slot (pws c) 0 + AddrP.o_z_stream__avail_in) [C4 ai].

  (** SREP_INF_CUR_FRAME at the relation: a write confined to the 12 bytes of next_in / avail_in of a K_INF slot's z_stream that
      leaves them writable words keeps the relation (same D-state, same V cell record) *)
  Definition LibRepCur_inf_frame_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m m' : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state)
           (ni ai : word),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      munch [(nthN slot (pws c) 0, nthN slot (pws c) 0 + 12)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      rw_cells psegs m' (nthN slot (pws c) 0 + AddrP.o_z_stream__next_in) [C8 ni] ->
      rw_cells psegs m' (nthN slot (pws c) 0 + AddrP.o_z_stream__avail_in) [C4 ai] ->
      MemInvPc librep hp F d st m' c.
End LibRepCur.
