(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                               pstageA = 1.4's read_stage 6197456 (= W5A/A/Layout.g_read_stage; 1.3.1 6197200). From           *)
(** * W5P.P.Driver_ifaceA — road (A) part A1 (          s1): the ASan top's main statement, the twin of
      W5P/P/Driver_iface's [rmain_stmt] at ASan's allocator (              ,           ;               for the text).
    - [lopsA], [run_gA]: Zlib_iface's lops and Target_rt's run_g at ZL2.RtMSpecA's raw_mallocA / raw_freeA.
    - [rmain_stmtA]: rmain_stmt's text with
      - the ASan image's segments [segsA] in place of psegs (implM, reservedZ);
      - [at_mainA] (       's ASan startup handoff) in place of Startup's at_main;
      - [at_exitA] (the ASan image's exit) in place of Exit's at_exit;
      - raw_mallocA / raw_freeA in main_model, and the caller's [run] (A5: run_gA (rt_prog_sA ..)).
      The three image parameters are A5's to instantiate (      ), once the ASan image root exists.
    - No heap invariant (             ): at A it is the machine's (W5A's ART), threaded by the driver walk.
    r1: the allocator is ZL2.RtMSpecA's r1 family (                   ); this text is unchanged from r0b.
    r2 (              finding): main reads the input file into the ASan image's own stage [pstageA] (6197200,
      W5A/A/Layout g_read_stage), not the plain image's Driver_rt.pstage (       ): at_node NRead fixes a1 = the
      model's buffer, so the plain stage made rmain_stmtA unrefinable by the ASan binary.
    NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.RtMSpecA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Layout.
Import ListNotations.
Open Scope Z_scope.

Section WithCeilingA. Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : AsanRes}.

(** Zlib_iface's lops at the ASan allocator *)
Definition lopsA : target_ops (M PState) bptr := Target.ops raw_mallocA raw_freeA ps_so set_so_ps.

(** Target_rt's run_g at lopsA: the round trip's [run] over a fuzz model *)
Definition run_gA (fz : list Z -> M PState Z) (cfg : Z) (payload : list Z) : M PState Z :=
  target_run_g lopsA fz payload [cfg].

(** the ASan image's read stage: main reads the input file into it (W5A/A/Layout g_read_stage; the plain image's is
    Driver_rt.pstage,        ) *)
Definition pstageA : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Layout.g_read_stage.
  (*     (         ,           ): BY NAME, so a relocation of Layout moves it too; the numbers in line 1 are the older
  values *)

Section ImageA.
Variable segsA : list Segment.
Variable at_mainA : word -> list (list byte) -> list (list byte) -> word -> machine_state -> Prop.
Variable at_exitA : Z -> PState -> machine_state -> Prop.

Definition rmain_stmtA (run : Z -> list Z -> M PState Z) : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp0 argv envp ->
    at_mainA sp0 argv envp uid ms ->
    implM segsA (Driver_rt.main_model Driver_rt.io raw_mallocA raw_freeA pstageA alloc_init run alloc_count
                   (argv_Z argv))
          (ps_init (reservedZ segsA))
          (fun code s' ms' => at_exitA code s' ms') ms.
End ImageA.
End WithCeilingA.
