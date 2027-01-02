(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section FwStmt27.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Definition FW27_stmt : Prop :=
    forall (F : actxA) RNG (d d0 : DS) s (m m' : mem) (c : vmc) (LA0 LBL : list ablk3) errv
      (p : aptrA) (A k : Z) (W : list (Z * Z)),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m c ((p, A, k) :: LA0) LBL errv ->
    actx_siteA F ->
    librep m d0 (pws c) LA0 LBL ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, k) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d0 ->
    Forall (fun iv : Z * Z => A + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= A + k) W ->
    munch W m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m' c ((p, A, k) :: LA0) LBL errv
    /\ librep m' d0 (pws c) LA0 LBL.
End FwStmt27.
