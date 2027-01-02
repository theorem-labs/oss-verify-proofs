(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         gen_twin_r3: made again from the plain text W5P/P/Drv_rt_closed.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(* unit-d            (cli cap + diagnostics): the round trip's driver theorem with every callee statement of the
   driver discharged: malloc / free / free(NULL) and the heap facts (W5P MallocP), the diagnostics' printf / fwrite,
   __stdio_write's flush, __fwritex to stdout and the harness's emit_printf (DiagBridge). What remains is m3 at the
   instance (          's RtM3Inst) and the instance's callee stacks within the fuzz call's 1 MiB. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_malloc_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_free_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.W5U.UR.Fuzz_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.W5U.UR.Drv_rt_top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.UR.DiagBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
Open Scope Z_scope.

Section Closed.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem main_rt_closed : forall (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool) (fuel : nat)
    (cstk : RtM2UDefs.rt_callee -> Z) (hstk : RtM2UMemDefs.rt_hcallee -> Z) (fcstk : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.W5U.UR.Fuzz_rt.m3_inst_stmt cu u2win cstk hstk
    fcstk ->
  (forall k, 0 <= cstk k <= RT_FUZZ_STACK - 1072) ->
  (forall h, 0 <= hstk h <= RT_FUZZ_STACK - 1072) ->
  0 <= fcstk <= RT_FUZZ_STACK - 1072 ->
  rmain_stmt (run_g (RtMSpec.rt_prog_s cu u2win fuel)).
Proof.
  intros cu u2win fuel cstk hstk fcstk M3I CST HST FST.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.W5U.UR.Drv_rt_top.main_rt_top cu u2win
    fuel cstk hstk fcstk M3I CST HST FST
           rmalloc_spec rfree_spec_proof
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.DiagBridge.fprintf_diag_rt PState)
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.DiagBridge.fwritex_stderr_rt
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.DiagBridge.stdio_write_flush_rt
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.DiagBridge.fwrite_diag_rt PState)
           rfree_null_spec
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.DiagBridge.emit_printf_rt PState ps_so
             set_so_ps)
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.DiagBridge.fwritex_stdout_rt
           RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof).
Qed.
End Closed.
