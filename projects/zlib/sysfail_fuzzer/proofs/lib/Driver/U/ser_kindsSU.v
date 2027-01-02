(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg SUSpFrame ArmStmtSU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SerKindsSU.
  Context {rc : runConstT}.
  

  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition ser_rawz_stmtSU : Prop :=
    ser_stmtSU librep hp K_RAW ser_bytes_streamfSU
    /\ ser_stmtSU librep hp K_ZBUF ser_bytes_streamfSU.
   
  Definition ser_def_stmtSU : Prop := ser_stmtSU librep hp K_DEF (ser_def_streamfSU zser_def).
   
  Definition ser_inf_stmtSU : Prop := ser_stmtSU librep hp K_INF (ser_inf_streamfSU zser_inf).
   
  Definition ser_gz_stmtSU : Prop := ser_stmtSU librep hp K_GZ (ser_gz_streamfSU zser_gz).
   
  Definition ser_fd_stmtSU : Prop := ser_stmtSU librep hp K_FD (ser_fd_streamfSU zser_fd).
End SerKindsSU.
