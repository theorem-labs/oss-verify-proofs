(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 18, 27, 31-32, 38, 85-86: amem, ATP, AIMG_LO, AIMG_HI, iclr and 2 more); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc3.v (lines 24-43: thread_stats_spec with its section's context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN6__asan21GetCurrentThreadStatsEv_c.v, SHA-256
   c8061ac713c06fedf66be8c3567e98c18b68d893949f9de0ce8b12b82d1b593b; the end of the image is a variable or a field, not
   a number; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/_ZN6__asan21GetCurrentThreadStatsEv_c.v, SHA-256
   ba1767928ea0eb0a88472190992b6c79a2c5c063e221f2708608b5e9d481ca3d; with the module paths of this target. *)
(** * Contracts of _ZN6__asan21GetCurrentThreadStatsEv, ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and, where the builds differ, parameters ([fr] a frame size, [k<n>] a numeral
    that lies in a section but is no symbol's address); the sentences about the image that the contract uses
    are stated over the same.
    Framework: OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Specs.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More.
Import MemAnd3More.Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More.
Import RegsEquivAnd2More.Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.AModelFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module thread_stats.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition ATP : Z := (AsanS.s____environ SY + 208)%Z.
  Definition ATP88 : Z := (AsanS.s____environ SY + 120)%Z.
  Definition ATSD : Z := (AsanS.s___pthread_tsd_main SY).
  Definition AIMG_LO : Z := 0x10000.
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
  Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
End B1.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition thread_stats_c : Prop :=
    forall RNG (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : amem),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
    mem_inv segs m ->
    tp = Z_to_bv 64 ATP ->
    rw_cells segs m (AsanS.s__ZN6__asanL14tsd_key_initedE SY) [C1 (Z_to_bv 8 1)] ->
    rw_cells segs m (AsanS.s__ZN6__asanL7tsd_keyE SY) [C4 (Z_to_bv 64 0)] ->
    rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
    rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
    rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
    0 < ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
    evtF segs RNG (fun ms' => exists a1' m',
        ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (ret_pc ra) fc None m' (seg_rom segs)
        /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ stk segs m' lo (bv_unsigned sp))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN6__asan21GetCurrentThreadStatsEv SY)) fc None m (seg_rom segs)).
End B2.
End Img.
End thread_stats.
