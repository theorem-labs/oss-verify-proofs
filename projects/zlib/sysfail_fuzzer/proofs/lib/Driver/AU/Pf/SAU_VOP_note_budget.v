(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Frame Arr FP RunConst Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From Stdlib Require Import Lia.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Section NoteBudget.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation site n := (SAU_VNoteSite.vnote_site_stmtSAU n librep hp AI).

  Definition VOP_note_callerSAU : Prop := site (ARM_STACK_A - 128).
  Definition VOP_note_mono_stmtSAU : Prop := forall n budget : Z, n <= budget -> site n -> site budget.
  Definition VOP_note_bind_stmtSAU : Prop := forall n : Z, n <= ARM_STACK_A - 128 -> site n -> VOP_note_callerSAU.
  Lemma VOP_note_monoSAU : VOP_note_mono_stmtSAU.
  Proof.
    unfold VOP_note_mono_stmtSAU, SAU_VNoteSite.vnote_site_stmtSAU.
    intros n budget NB H. intros until fc. intros S FP MI F0 F3 DEP REST AL BY FM AR RN FL L B OB FC.
    eapply H; try eassumption. lia.
  Qed.
  Lemma VOP_note_bindSAU : VOP_note_bind_stmtSAU.
  Proof. unfold VOP_note_bind_stmtSAU, VOP_note_callerSAU. intros n LE H. eapply VOP_note_monoSAU; eassumption. Qed.
End NoteBudget.
