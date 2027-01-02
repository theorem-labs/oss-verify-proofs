(*                              THEME FILE LibRepCurInf_r2 (           ,    ,    ,    ; placement by       's word       ; proof
   owner       ): the FOUR-cursor family for a library INFLATE stream, the K_INF
   twin of          's LibRepCurDef_r2 (K_DEF, four cursors) and the four-cursor extension of          's LibRepCur_r2 (K_INF,
   next_in / avail_in only). Arm 20 (OP_INF_PUSH) sets all four cursors before inflate (r2 target_run+0x2198 .. +0x21b0) and
   clears all four after keep (target_run+0x231c .. +0x2328); its note_counters reads the four counter cells (target_run+0x2224).
   From the 11-15 arm-20 proof D17b/DP/Sp/P_infpushO.v (w2 plain text = the 15 Nov package's text, Section Arm20O):
     SREP_INF_CUR       (l.994; used at the stores and the clears)      -> LibRepCur_inf4_cells_r2
     SREP_INF_CUR_FRAME (l.995-997; used across the stores and clears)  -> LibRepCur_inf4_frame_r2
     SREP_INF_CNT_P     (l.1008-1013; used at the counters line)        -> LibRepCur_inf_cnt_r2
   carried to r2 over the FREE librep / hp at the level of the relation MemInvPc, as LibRepCur_r2 / LibRepCurDef_r2 are; the
   cells part adds the heap facts (the stream below ATOP), as those do. zs_curwR / cur_ivlsR / zs_cntR are LibRepCurDef_r2's
   (imported, not copied). Nothing stronger than the 11-15 facts at those points. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section LibRepCurInf.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** SREP_INF_CUR at the relation: a K_INF slot's z_stream lies in the heap below ATOP and its four cursor cells are writable
      words *)
  Definition LibRepCur_inf4_cells_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= ATOP
      /\ exists ni ai no ao : word, zs_curwR m (nthN slot (pws c) 0) ni ai no ao.

  (** SREP_INF_CUR_FRAME at the relation: a write confined to the 24 cursor bytes of a K_INF slot's z_stream that leaves them
      writable words keeps the relation (same D-state, same V cell record) *)
  Definition LibRepCur_inf4_frame_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m m' : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state)
           (ni ai no ao : word),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      munch (cur_ivlsR (nthN slot (pws c) 0)) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      zs_curwR m' (nthN slot (pws c) 0) ni ai no ao ->
      MemInvPc librep hp F d st m' c.

  (** SREP_INF_CNT_P at the relation: a K_INF slot's stream shows the model stream's four counters *)
  Definition LibRepCur_inf_cnt_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      zs_cntR m (nthN slot (pws c) 0) z.
End LibRepCurInf.
