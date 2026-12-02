(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).



Definition dslc_cells0SAU (m : mem) : Prop :=
  rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]
  /\ rw_cells psegsAUS m AddrAUS.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegsAUS m AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz 0)] /\ rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz 0)]
  /\ rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz 0)] /\ rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz 0)].



Definition trun_cells1SAU (m : mem) (bitmap : Z) : Prop :=
  aef_cells0 psegsAUS PAEF_BLOCK PAEF_EXT m bitmap /\ dslc_cells0SAU m /\ astdout_ptr_cells m
  /\ (exists S : SysState.sysS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m S).

 
Definition SYSZ_SAU (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m SysState.sys_zero.

Lemma SYSZ_SAU_sys_cells : forall m, SYSZ_SAU m ->
  exists S : SysState.sysS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m S.
Proof. intros m H. exists SysState.sys_zero. exact H. Qed.



Definition PTARGET_RUN_STACK_SAU : Z := TR_STACK_SAU + 16.

 
Lemma PTARGET_RUN_STACK_SAU_covers : forall SPE, 448 <= SPE -> SPE mod 16 = 0 ->
  SPE - PTARGET_RUN_STACK_SAU <= sau_tr_s1 SPE - ARM_STACK_A.
Proof.
  intros SPE H1 H2. destruct (sau_tr_s1_cases SPE H1 H2) as [[E | E] _];
    rewrite E; unfold PTARGET_RUN_STACK_SAU, TR_STACK_SAU, SAU_TR_FRAME; lia.
Qed.
