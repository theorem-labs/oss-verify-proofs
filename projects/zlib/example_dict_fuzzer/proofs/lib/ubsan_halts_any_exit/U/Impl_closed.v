(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and names changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.PropExec
  asan_agrees_alloc_forced_only.Lib.MState asan_agrees_alloc_forced_only.Lib.Mem asan_agrees_alloc_forced_only.Lib.Cells
  asan_agrees_alloc_forced_only.Lib.Exec asan_agrees_alloc_forced_only.Lib.Step asan_agrees_alloc_forced_only.Lib.Frame
  asan_agrees_alloc_forced_only.Lib.Tac asan_agrees_alloc_forced_only.Lib.ITree asan_agrees_alloc_forced_only.Lib.Nodes
  asan_agrees_alloc_forced_only.Lib.RegsEquiv asan_agrees_alloc_forced_only.Lib.Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio asan_agrees_alloc_forced_only.Spec.Driver
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMalloc_iface RMalloc_ifaceP RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Stdio_iface Printf_stdio_iface Printf_closed F_towrite F_fwrite F_fprintf F_vfprintf_stdout Zlib_iface Z_irep Zd_h_iface Driver_iface Drv_kit Drv_target Drv_main Impl Zh_closed F_calloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RCalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.TopLevel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma rtarget_run_closed : rfuzz_oneD_stmt -> rtarget_run_stmt.
Proof.
  intros FUZZ.
  exact (rtarget_run_proof rmalloc_spec rfree_spec_proof rfree_null_spec FUZZ
           (emit_printf_proof PState ps_so set_so_ps) fwritex_stdout_ok
           RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof).
Qed.

Lemma rmain_closed : rfuzz_oneD_stmt -> rmain_stmt.
Proof.
  intros FUZZ.
  exact (main_proof rmalloc_spec rfree_spec_proof (fprintf_diag_proof PState) fwritex_stderr_ok stdio_write_flush_ok
           (fwrite_diag_proof towrite_proof) (rtarget_run_closed FUZZ)).
Qed.
End WithCeiling0.

Theorem impl_U_closed : (forall (CE__ : Ceiling) (RN__ : RunRnd), @rfuzz_oneD_stmt CE__ RN__) ->
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage usegs Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs) (@prog (ceiling_of_sp (bv_unsigned (en_sp en))) usegs ustage (in_argv inp))
         (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 usegs Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs en inp).
Proof. intros FUZZ. exact (impl_U_from_main (fun CE__ RN__ => @rmain_closed CE__ RN__ (FUZZ CE__ RN__))). Qed.

Theorem impl_U_of_zlib : forall R : Ceiling -> zreps,
  (forall (CE__ : Ceiling) (RN__ : RunRnd), @zlib_okDI CE__ RN__ (R CE__)) ->
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage usegs Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs) (@prog (ceiling_of_sp (bv_unsigned (en_sp en))) usegs ustage (in_argv inp))
         (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 usegs Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs en inp).
Proof.
  intros R ZOK. exact (impl_U_closed (fun CE__ RN__ => @rfuzz_one_of_zlibI CE__ RN__ (R CE__) (ZOK CE__ RN__) (@rcalloc_proof CE__ RN__))).
Qed.
