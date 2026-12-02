(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition zs_curwR (m : word -> option byte) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegsS m (pv + AddrPS.o_z_stream__next_in) [C8 ni] /\ rw_cells psegsS m (pv + AddrPS.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegsS m (pv + AddrPS.o_z_stream__next_out) [C8 no] /\ rw_cells psegsS m (pv + AddrPS.o_z_stream__avail_out) [C4 ao].
Definition cur_ivlsR (pv : Z) : list (Z * Z) :=
  [(pv + AddrPS.o_z_stream__next_in, pv + AddrPS.o_z_stream__avail_in + 4);
   (pv + AddrPS.o_z_stream__next_out, pv + AddrPS.o_z_stream__avail_out + 4)].

 
Definition zs_cntR (m : word -> option byte) (pv : Z) (z : zstrm) : Prop :=
  rw_cells psegsS m (pv + AddrPS.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
  /\ rw_cells psegsS m (pv + AddrPS.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))]
  /\ rw_cells psegsS m (pv + AddrPS.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))]
  /\ rw_cells psegsS m (pv + AddrPS.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ 0 <= zs_adler z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.

Section LibRepCurDef.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition LibRepCur_def_cells_r2_stmt : Prop :=
    forall (F : actxS) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      sactx_ok F -> MemInvSc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= ATOP
      /\ exists ni ai no ao : word, zs_curwR m (nthN slot (pws c) 0) ni ai no ao.

  

  Definition LibRepCur_def_frame_r2_stmt : Prop :=
    forall (F : actxS) (d : DS) (st : PState) (m m' : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state)
           (ni ai no ao : word),
      sactx_ok F -> MemInvSc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      munch (cur_ivlsR (nthN slot (pws c) 0)) m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      zs_curwR m' (nthN slot (pws c) 0) ni ai no ao ->
      MemInvSc librep hp F d st m' c.

   
  Definition LibRepCur_def_rdi_r2_stmt : Prop :=
    forall (F : actxS) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      sactx_ok F -> MemInvSc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      ZdRdiDefU.dsk_rdi ds z.

   
  Definition LibRepCur_def_cnt_r2_stmt : Prop :=
    forall (F : actxS) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      sactx_ok F -> MemInvSc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      zs_cntR m (nthN slot (pws c) 0) z.
End LibRepCurDef.
