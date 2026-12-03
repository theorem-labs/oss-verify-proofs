(*                              THEME FILE LibRepCurDef_r2 (           ,    ; the     's word of       ; owner of the proofs:       ),
   the DEFLATE CURSOR family, twin of          's LibRepCur_r2 (K_INF, two cursors) for a library DEFLATE stream with its FOUR cursors
   (next_in / avail_in / next_out / avail_out), plus the two stream facts the same arm reads at those points. From the 11-15 arm-10
   proof D17b/DP/Sp/P_dpushO.v (plain text in w2; the graded package file of the same path, Section Arm10O), its laws of the
   representation over the concrete srep_def (discharged there by LibRepPNoWin13.srep_def_rdi_P, ZdLawsP.srep_def_zs_ok,
   ZdLawsP.srep_def_cur_ok, ZdLawsP.srep_def_cur_frame_ok):
     SDC            (l.445; used l.715 before the cursor stores)       -> LibRepCur_def_cells_r2
     SDCF           (l.446-450; used l.727-756 across the stores)       -> LibRepCur_def_frame_r2
     SREP_DEF_RDI_P (l.443; used l.662: the patch-14x guard is false)   -> LibRepCur_def_rdi_r2
     SREP_DEF_ZS_P  (l.444; used l.1097 / l.1139: the counters the arm's note_counters reads) -> LibRepCur_def_cnt_r2 (weakened
                    to the four counter cells and their ranges of ZRepP.zsrep_hz l.100-103, l.109)
   carried to r2 over the FREE librep / hp at the level of the relation MemInvPc (Tr2/ArmStmtP), as LibRepCur_r2 is. The cells
   part adds the heap facts of P_dpushO.v's def_slot_lowO10 (l.464: the stream below ATOP), as LibRepCur_r2 does. Nothing stronger
   than the 11-15 facts at those points. Use as Section Hypotheses named <name> : <name>_stmt librep hp. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.   (* image free (     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the four cursor cells of the z_stream at [pv] (ZRepLawsP.zs_curwP l.113, word for word) and their 24 bytes as two intervals *)
Definition zs_curwR (m : word -> option byte) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrP.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_out) [C4 ao].
Definition cur_ivlsR (pv : Z) : list (Z * Z) :=
  [(pv + AddrP.o_z_stream__next_in, pv + AddrP.o_z_stream__avail_in + 4);
   (pv + AddrP.o_z_stream__next_out, pv + AddrP.o_z_stream__avail_out + 4)].

(** the counter cells of the z_stream at [pv] and their ranges (ZRepP.zsrep_hz l.100-103 and l.109) *)
Definition zs_cntR (m : word -> option byte) (pv : Z) (z : zstrm) : Prop :=
  rw_cells psegs m (pv + AddrP.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ 0 <= zs_adler z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.

Section LibRepCurDef.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** SDC at the relation: a K_DEF slot's z_stream lies in the heap below ATOP and its four cursor cells are writable words *)
  Definition LibRepCur_def_cells_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= ATOP
      /\ exists ni ai no ao : word, zs_curwR m (nthN slot (pws c) 0) ni ai no ao.

  (** SDCF at the relation: a write confined to the 24 cursor bytes of a K_DEF slot's z_stream that leaves them writable words
      keeps the relation (same D-state, same V cell record) *)
  Definition LibRepCur_def_frame_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m m' : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state)
           (ni ai no ao : word),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      munch (cur_ivlsR (nthN slot (pws c) 0)) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      zs_curwR m' (nthN slot (pws c) 0) ni ai no ao ->
      MemInvPc librep hp F d st m' c.

  (** SREP_DEF_RDI_P at the relation: a represented K_DEF state satisfies ZdRdiDefU.dsk_rdi *)
  Definition LibRepCur_def_rdi_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      ZdRdiDefU.dsk_rdi ds z.

  (** SREP_DEF_ZS_P at the relation, weakened to the counters *)
  Definition LibRepCur_def_cnt_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      zs_cntR m (nthN slot (pws c) 0) z.
End LibRepCurDef.
