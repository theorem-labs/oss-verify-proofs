(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainMain_asm.v (lines 1-47), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; removed the Require of Exit, Startup and StdioFiles, which it does not
   use; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 2 section lemmas; the Require of
   F_fwritex_stdout removed, as another of its Requires already loads it (the Import of F_fwritex_stdout kept). *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_1a.v in the place of the removed
   PlainUT files that it replaces. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells Exec MachineStepsAndNumberGoals Frame Tac ITree Nodes Decode RegsEquiv
  Image.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode RegsEquiv Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Import F_printf_iface Stdio_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require UbsanPrintfEntryAndCore
  F_fwritex_stderr F_stdio_flush F_stdio_exit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_Ubsan_1a.
Import UbsanPrintfEntryAndCore.F_fprintf
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_fwritex_stderr
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_stdio_flush
  W_Ubsan_1a.F_fwrite
  UbsanPrintfEntryAndCore.F_vfprintf
  UbsanPrintfEntryAndCore.F_vfprintf_stdout
  W_Ubsan_1a.F_fwritex_stdout
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_stdio_exit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require RMalloc_iface
  UbsanAllocSlotAndMeta.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RMalloc_iface
  UbsanAllocSlotAndMeta.RF_malloc_spec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_Ubsan_1a. Import W_Ubsan_1a.RF_free_spec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Harness_iface
  RDriver_iface UbsanDriver.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.Harness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.RDriver_iface
  UbsanDriver.RF_target_run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require W_Ubsan_1a. Import W_Ubsan_1a.RF_main.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Import PlainImpl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import PState Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma plain_target_run_closed : fuzz_one_stmt -> ptarget_run_stmt.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros FUZZ.
  exact (ptarget_run_proof rmalloc_spec rfree_spec_proof FUZZ
           (emit_printf_proof PState ps_so set_so_ps) fwritex_stdout_proof).
Qed.

Lemma plain_main_closed : fuzz_one_stmt -> pmain_stmt.
Proof using rc rl. ltac2:(PinC.pin_clear [@rc; @rl]).
  intros FUZZ.
  exact (plain_main_proof rmalloc_spec rfree_spec_proof (fprintf_diag_proof PState) fwritex_stderr_proof
           stdio_write_flush_proof fwrite_diag_proof towrite_proof (plain_target_run_closed FUZZ)).
Qed.
End CANSEC1.

Theorem plain_impl : (forall rc : runConstT, @fuzz_one_stmt rc) ->
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage psegs p_init_pc p_phdrs) en inp ->
    valid_input_either inp ->
    impl psegs (at_node psegs) (Prog.prog psegs PREAD_STAGE inp en) (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 psegs p_init_pc p_phdrs en inp).
Proof.
  intros FUZZ. exact (plain_impl_from_main stdio_exit_proof_ps (fun rc rl => @plain_main_closed rc rl (FUZZ rc))).
Qed.
