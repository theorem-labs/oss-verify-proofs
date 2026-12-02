(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section LibRepCurInf.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  

  Definition LibRepCur_inf4_cells_r2_stmt : Prop :=
    forall (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state),
      suactx_ok F -> MemInvSUc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= ATOP
      /\ exists ni ai no ao : word, zs_curwR m (nthN slot (pws c) 0) ni ai no ao.

  

  Definition LibRepCur_inf4_frame_r2_stmt : Prop :=
    forall (F : actxSU) (d : DS) (st : PState) (m m' : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state)
           (ni ai no ao : word),
      suactx_ok F -> MemInvSUc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      munch (cur_ivlsR (nthN slot (pws c) 0)) m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      zs_curwR m' (nthN slot (pws c) 0) ni ai no ao ->
      MemInvSUc librep hp F d st m' c.

   
  Definition LibRepCur_inf_cnt_r2_stmt : Prop :=
    forall (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state),
      suactx_ok F -> MemInvSUc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      zs_cntR m (nthN slot (pws c) 0) z.
End LibRepCurInf.
