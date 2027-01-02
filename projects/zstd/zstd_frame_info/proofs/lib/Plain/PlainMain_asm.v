(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (plain_main_closed taken over the launch values in a launchT section, plain_impl passing them; imports InitMem, which defines them). *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
(* LPS 727298f3: launchT (the launch values) lives in InitMem; imported first so later imports keep their names *)
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib Require Import InitMem.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib Require Import PropExec MState Mem Cells Exec Step Frame Tac ITree Nodes Decode RegsEquiv Image.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Plain Require Import PImg StdioFiles Startup Exit F_printf_iface Stdio_iface.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Plain Require Import F_fprintf F_fwritex_stderr F_stdio_flush F_fwrite F_vfprintf F_vfprintf_stdout F_fwritex_stdout F_stdio_exit.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Plain Require Import RMalloc_iface RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Plain Require Import Harness_iface RDriver_iface RF_target_run RF_main PlainImpl.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Spec Require Import PState Monad Stdio Driver Prog.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib Require Import TopLevel.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* [comment removed for export] *)
From OSSVerify.Proofs.zstd.zstd_frame_info.lib Require Import Ubsan.RunDraw.

Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
#[using="Type"] Lemma plain_target_run_closed : fuzz_one_stmt -> ptarget_run_stmt.
Proof.
  intros FUZZ.
  exact (ptarget_run_proof rmalloc_spec rfree_spec_proof FUZZ
           (emit_printf_proof PState ps_so set_so_ps) fwritex_stdout_proof).
Qed.

(* [comment removed for export] *)
Section CANSEC2. Context {lx : launchT}.
#[using="Type"] Lemma plain_main_closed : fuzz_one_stmt -> pmain_stmt.
Proof.
  intros FUZZ.
  exact (plain_main_proof rmalloc_spec rfree_spec_proof (fprintf_diag_proof PState) fwritex_stderr_proof
           stdio_write_flush_proof fwrite_diag_proof towrite_proof (plain_target_run_closed FUZZ)).
Qed.
End CANSEC2.
End CANSEC1.

(* [comment removed for export] *)
Theorem plain_impl : (forall rc : runConstT, @fuzz_one_stmt rc) ->
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage psegs p_init_pc p_phdrs) en inp ->
    valid_input_either inp ->
    impl psegs (at_node psegs) (Prog.prog psegs PREAD_STAGE inp en) (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 psegs p_init_pc p_phdrs en inp).
Proof.
  intros FUZZ. exact (plain_impl_from_main stdio_exit_proof_ps (fun rc lx => @plain_main_closed rc lx (FUZZ rc))).
Qed.
