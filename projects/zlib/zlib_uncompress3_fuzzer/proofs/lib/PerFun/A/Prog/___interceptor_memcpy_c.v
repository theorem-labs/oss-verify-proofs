(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-28: rt_got, rt_got_ric, rt_shbase, rt_inited, rt_layout and 1 more); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_memcpy.v (lines 28-38, 361-384: memcpy_i_post, memcpy_i_spec with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/___interceptor_memcpy_c.v, SHA-256
   c47f6d29bba3413ae0d5590d06ab0e5f402be2f521cdeab7c44f29f8098b2012; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/___interceptor_memcpy_c.v, SHA-256
   bdd31f75a0b51724e5eab63a198bec54ef7ea4ec9e06f58414a9573f128c1803; with the module paths of this target. *)
(** * Contracts of ___interceptor_memcpy, ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and, where the builds differ, parameters ([fr] a frame size, [k<n>] a numeral
    that lies in a section but is no symbol's address); the sentences about the image that the contract uses
    are stated over the same.
    Framework: OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module memcpy.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation rt_got m :=
  (rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                              C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]).
Local Open Scope Z_scope.
Notation rt_got_ric m := (rw_cells segs m (AsanS.g__ZN6__asan21replace_intrin_cachedE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN6__asan21replace_intrin_cachedE SY))]).
Local Open Scope Z_scope.
Notation rt_shbase m := (rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]).
Local Open Scope Z_scope.
Notation rt_inited m := (rw_cells segs m (AsanS.s__ZN6__asanL11asan_initedE SY) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Open Scope Z_scope.
Notation rt_layout m := (rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Open Scope Z_scope.
Notation rt_real_mem m := (rw_cells segs m (AsanS.s__ZN14__interception11real_memcpyE SY) [C8 (Z_to_bv 64 (AsanS.s_memcpy SY)); C8 (Z_to_bv 64 (AsanS.s_memset SY))]).
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B1.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition memcpy_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (a0 a1 a2 : word) (src : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
      /\ bytes_at segs m' (bv_unsigned a1) src.
  Definition memcpy_c : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z),
    mem_inv segs m ->
    stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2240)%Z -> (KHIGH <= lo)%Z ->
    rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
    bytes_at segs m (bv_unsigned a1) src -> length src = Z.to_nat (bv_unsigned a2) ->
    rw_cells segs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
    (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
    (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
    (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
    app_blk (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
    app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
    unpoisoned m (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
    unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
    (bv_unsigned a2 <= 2^40)%Z ->
    (RLO1 <= bv_unsigned a1 /\ bv_unsigned a1 + bv_unsigned a2 <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND)%Z ->
    (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
    wr_at segs m (shad RLO1) (shad RHI1 - shad RLO1) -> wr_at segs m (shad RLO2) (shad RHI2 - shad RLO2) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
    rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
    rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
    evtF segs RNG (memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s____interceptor_memcpy SY)) fc None m (seg_rom segs)).
End B1.
End Img.
End memcpy.
