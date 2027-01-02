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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).



Definition dslc_cells0SA (m : mem) : Prop :=
  rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]
  /\ rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegsAS m AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz 0)] /\ rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz 0)]
  /\ rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz 0)] /\ rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz 0)].



Definition trun_cells1SA (m : mem) (bitmap : Z) : Prop :=
  aef_cells0 psegsAS PAEF_BLOCK PAEF_EXT m bitmap /\ dslc_cells0SA m /\ astdout_ptr_cells m
  /\ (exists S : SysState.sysS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m S).

 
Definition SYSZ_SA (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m SysState.sys_zero.

Lemma SYSZ_SA_sys_cells : forall m, SYSZ_SA m ->
  exists S : SysState.sysS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m S.
Proof. intros m H. exists SysState.sys_zero. exact H. Qed.



Definition PTARGET_RUN_STACK_SA : Z := TR_STACK_SA + 16.

 
Lemma PTARGET_RUN_STACK_SA_covers : forall SPE, 512 <= SPE -> SPE mod 16 = 0 ->
  SPE - PTARGET_RUN_STACK_SA <= sa_tr_s1 SPE - ARM_STACK_A.
Proof.
  intros SPE H1 H2. destruct (sa_tr_s1_cases SPE H1 H2) as [[E | E] _];
    rewrite E; unfold PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME; lia.
Qed.
