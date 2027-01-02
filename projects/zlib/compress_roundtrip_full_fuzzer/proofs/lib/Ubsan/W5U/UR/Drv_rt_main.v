(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-reloc (       ): W5P/P/Drv_rt_main.v                                  -> W5U/UR/Drv_rt_main.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(* cli cap part 3 (unit-d           ,           s3): the round trip's target_run (       , compress's code moved) over any fuzz model (                  ). *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiL
  ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC
  ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit_cb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.UR.Drv_main.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.UR.Drv_target.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.F_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.UR.Drv_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Open Scope Z_scope.

(** ** The round trip's driver, composed: part 2's main walk (Drv_main.main_proof, generic in the target model) at
    [run_g fz], its TRUN discharged by part 3's target_run walk (Drv_target.rtarget_run_proof). What is left is the
    callees' statements, and [rfuzz_one_g_stmt fz] for the round trip's fuzz model. The cap: the main walk hands
    target_run a content of at most 2^29 bytes (the binary's own check), and the walk hands the fuzz call a payload
    with [payload_ok] (zlength d < 2^30), so the fuzz model's statement sees every input below 2^30. *)
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Theorem main_rt_proof : forall fz : list Z -> M PState Z,
  rmalloc_stmt -> rfree_stmt -> @fprintf_diag_stmt PState -> fwritex_stderr_stmt -> stdio_write_flush_stmt ->
  @fwrite_diag_stmt PState -> rfree_null_stmt -> rfuzz_one_g_stmt fz -> @emit_printf_stmt PState ps_so set_so_ps ->
  fwritex_stdout_stmt -> RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt ->
  RHEAP_blocks_disjoint_stmt -> rmain_stmt (run_g fz).
Proof.
  intros fz MALLOC FREE FPR FWX SWF FWR FREE0 FUZZ EMIT FWXO HFRAME HBR HND HBD.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.Drv_main.main_proof MALLOC FREE FPR FWX
    SWF FWR (run_g fz)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.Drv_target.rtarget_run_proof fz MALLOC
             FREE FREE0 FUZZ EMIT FWXO
              HFRAME HBR HND HBD)).
Qed.
End WithCeiling0.
