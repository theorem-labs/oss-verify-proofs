(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocTree MallocFacts_A MallocHINV Malloc_fp MallocFacts_AS ASlot_I ASlot_M0 MallocFacts_AM MallocFacts_AMP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_fp RAllocSlot_iface RASlot_I RF_am_P RF_alloc_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocEKit RAllocSlot_ifaceE RASlot_IE RF_alloc_metaE RASlot_M6E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_inv4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
 
Lemma ras_pre2E_intro : forall st LB t sc n, RAREACH st LB -> RMFACTS st LB -> (s_tick st < t)%N -> 0 <= sc < 48 -> 0 <= n < 2^32 ->
  n + 4 <= 16 * size_class sc -> ras_pre2E st (set_tick t st) sc n FUEL.
Proof.
  intros st LB t sc n AR MF TT SC N FIT. split; [exact (ras_pre2_intro st LB t sc n AR MF TT SC N FIT)|].
  apply rback_of_eq. reflexivity.
Qed.

Theorem ralloc_slot_specE : ralloc_slot_stmtE ras_pre2E as_inv2.
Proof.
  unfold ralloc_slot_stmtE. intros fuel.
  exact (ralloc_slot_okE ram_pre ralloc_meta_specE MallocFacts_inv4.ist_ampre_proof fuel).
Qed.
End CANSEC1.
