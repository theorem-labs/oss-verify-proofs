(* p2u-reloc (       ): W5P/P/Drv_rt_main.v                                  -> W5U/UR/Drv_rt_main.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(* cli cap part 3 (unit-d           ,           s3): the round trip's target_run (       , compress's code moved) over any fuzz model (                  ). *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocTree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Driver Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Printf_stdio_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Driver_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit_cb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_main.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_target.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_memcpy.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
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
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_main.main_proof MALLOC FREE FPR FWX SWF FWR (run_g fz)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.UR.Drv_target.rtarget_run_proof fz MALLOC FREE FREE0 FUZZ EMIT FWXO
              HFRAME HBR HND HBD)).
Qed.
End WithCeiling0.
