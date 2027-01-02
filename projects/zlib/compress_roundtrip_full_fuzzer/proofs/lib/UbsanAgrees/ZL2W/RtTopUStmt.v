(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     PSTAGE_U written as RtSymsU.s_read_stage + 0; rmain_stmtU takes plain's launch_ok premise (= ZL2W/RtMainUStmt.rmain_stmtU). *)
(** * ZL2W.RtTopUStmt — DRAFT r0, statements only: the UBSan round trip's internal top (       ,           ;          
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      s2: "you draft it, on the plain top's pattern;         fit-checks it against the graded UBSan rows in the
      skeleton before anything proves against it").  NEW.

    The plain pattern is W5P/P/Drv_rt_closed.main_rt_closed: m3 at the instance (W5P/P/Fuzz_rt.m3_inst_stmt) and the
    instance's callee stacks within the fuzz call's budget give the driver's main statement
    (W5P/P/Driver_iface.rmain_stmt) at run_g (RtMSpec.rt_prog_s cu u2win fuel).  The UBSan twins:
    - [m3u_inst_stmt]: RtM3UInst.m3u_inst's conclusion, at RtEnvLXU (the UBSan fuzz frame is 1008 bytes on the v6
      harness, with 48 spare below it and the callees' stack 16 lower: RtM3U);
    - [rmain_stmtU]: the RT driver's main on this image: Driver_rt's pinned model (MAX_INPUT 2^29) with cli.c's
      read_stage ([PSTAGE_U] = RtSymsU.s_read_stage + 0), from W5U/U/Startup.at_main to W5U/U/Exit.at_exit;
    - [main_rtu_top_stmt]: the internal top.
    [m3u_inst_stmt] is RtM3UInst.m3u_inst's conclusion word for word: RtM3UInst.m3u_inst_stmt_ok concludes it by
    [exact m3u_inst], so the two cannot drift apart.
    The stack-fit bound RT_FUZZ_STACK_U - 1072 (= 1008 + 48 + 16 below the fuzz call's 1 MiB; it was 960 = 896 + 48 + 16
    on the old harness) is PROVISIONAL: the UBSan Fuzz_rt twin's proof fixes it, as plain's 1024 = 992 + 32 on v6.
             (          ,              group A2): the v6 frame (1008) in [m3u_inst_stmt] (= RtM3UInst.m3u_inst's
    conclusion) and the bound 1072 in [main_rtu_top_stmt]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Cells ubsan_halts.Lib.Step.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Startup.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU Ubsan.ZL2W.RtEnvLXU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM3U Ubsan.ZL2W.RtSymsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop Core.ZL2.RtMProg
  Core.ZL2.RtMSpec.
(* the round trip's MODELS (image-free): the pinned driver model and the target run over a fuzz model *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
Local Notation usegs := RtImageU.rtu_psegs.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** cli.c's read_stage on this image (64 KiB, static) *)
Definition PSTAGE_U : Z := Eval vm_compute in (RtSymsU.s_read_stage + 0).
(** the fuzz call's stack budget, as plain's W5P/P/Driver_iface.RT_FUZZ_STACK *)
Definition RT_FUZZ_STACK_U : Z := 1048576.

Section TopU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** the driver's main on the UBSan image (the twin of                              ) *)
Definition rmain_stmtU (run : Z -> list Z -> M PState Z) : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp0 argv envp ->
    ubsan_halts.P.InitMem.launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
    at_main sp0 argv envp uid ms ->
    implM usegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io raw_malloc
                     raw_free PSTAGE_U alloc_init run
                   alloc_count (argv_Z argv))
          (ps_init (reservedZ usegs))
          (fun code s' ms' => at_exit ps_so code s' ms') ms.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (RtMSpec.rzc_spec cu u2win).

(** m3 on the UBSan image at the instance (the twin of                           ) *)
Definition m3u_inst_stmt (cstk : RtM2UDefs.rt_callee -> Z) (hstk : RtM2UMemDefs.rt_hcallee -> Z) (fcstk : Z)
    : Prop :=
  forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : RtEnvLXU.rt_cl) (s : PState) (lo D SZ : Z) (bs : list byte),
  RtEnvLXU.rt_env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 48 <= bv_unsigned sp - 1008 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp - 1008) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1008) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1008 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells usegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> RtEnvLXU.rt_client c s sp D SZ ->
  implM usegs (RtMProg.rt_fuzz_one RtMSpec.reff z fuel (map (fun b => bv_unsigned b) bs)) s
    (RtM3U.m3u_post RtEnvLXU.rt_env RtEnvLXU.rt_frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz RtImageU.rtu_entry_entry) fc None m (seg_rom usegs)).

(** the internal top (the twin of                                   's statement) *)
Definition main_rtu_top_stmt : Prop :=
  forall (fuel : nat) (cstk : RtM2UDefs.rt_callee -> Z) (hstk : RtM2UMemDefs.rt_hcallee -> Z) (fcstk : Z),
  m3u_inst_stmt cstk hstk fcstk ->
  (forall k, 0 <= cstk k <= RT_FUZZ_STACK_U - 1072) ->
  (forall h, 0 <= hstk h <= RT_FUZZ_STACK_U - 1072) ->
  0 <= fcstk <= RT_FUZZ_STACK_U - 1072 ->
  rmain_stmtU (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_g (RtMSpec.rt_prog_s cu
    u2win fuel)).

End TopU.
