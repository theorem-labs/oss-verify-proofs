(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         gen_twin_r3: made again from the plain text W5P/P/Drv_rt_top.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(* unit-d            (cli cap r4,                     ): the empty payload's client CL0 is PROVED by RtEnvLXU r3's third rt_client case; no longer a premise. *)
(* cli cap part 3 (unit-d           ,           s3): the round trip's driver at the Spec program's fuzz model. The main
   walk (Drv_main.main_proof, generic in the target model), at run_g (RtMSpec.rt_prog_s cu u2win fuel), with its
   target_run (Drv_target.rtarget_run_proof) and its fuzz call (Fuzz_rt.rfuzz_one_rt, from ZL2W/RtM3U.m3 at the
   RtEnvLXU / RtMSpec instance). Left as premises: the callees' statements (malloc / free / the diagnostics' printf and
   fwrite / emit_printf / the heap facts), m3 at the instance ([m3_inst_stmt]: RtM3Inst,           ), the instance's
   callee stacks within the fuzz call's 1 MiB. (r4: the empty payload's client is Fuzz_rt's CL0 lemma.) *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit_cb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.UR.Drv_rt_main.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.W5U.UR.Fuzz_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtEnvLXU Ubsan.ZL2W.RtM2UDefs
  Ubsan.ZL2W.RtM2UMemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
Open Scope Z_scope.

Section Top.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem main_rt_top : forall (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool) (fuel : nat)
    (cstk : RtM2UDefs.rt_callee -> Z) (hstk : RtM2UMemDefs.rt_hcallee -> Z) (fcstk : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.W5U.UR.Fuzz_rt.m3_inst_stmt cu u2win cstk hstk
    fcstk ->
  (forall k, 0 <= cstk k <= RT_FUZZ_STACK - 1072) ->
  (forall h, 0 <= hstk h <= RT_FUZZ_STACK - 1072) ->
  0 <= fcstk <= RT_FUZZ_STACK - 1072 ->
  rmalloc_stmt -> rfree_stmt -> @fprintf_diag_stmt PState -> fwritex_stderr_stmt -> stdio_write_flush_stmt ->
  @fwrite_diag_stmt PState -> rfree_null_stmt -> @emit_printf_stmt PState ps_so set_so_ps -> fwritex_stdout_stmt ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  rmain_stmt (run_g (RtMSpec.rt_prog_s cu u2win fuel)).
Proof.
  intros cu u2win fuel cstk hstk fcstk M3I CST HST FST MALLOC FREE FPR FWX SWF FWR FREE0 EMIT FWXO HFRAME HBR HND
    HBD.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.Drv_rt_main.main_rt_proof
    (RtMSpec.rt_prog_s cu u2win fuel)
           MALLOC FREE FPR FWX SWF FWR FREE0
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.W5U.UR.Fuzz_rt.rfuzz_one_rt cu u2win
             cstk hstk fcstk M3I CST HST FST fuel)
           EMIT FWXO HFRAME HBR HND HBD).
Qed.
End Top.
