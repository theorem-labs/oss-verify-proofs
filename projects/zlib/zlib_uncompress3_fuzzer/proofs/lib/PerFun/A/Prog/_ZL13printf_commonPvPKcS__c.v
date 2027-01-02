(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25, 27: rt_got, rt_shbase, rt_layout); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_formats.v (lines 27, 30, 32, 68-78, 80-88, 91-99, 119-138: FMT_D, FMT_TOOBIG, printf_common_int_stmt, printf_common_d_spec, printf_common_toobig_spec and 1 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_lib.v (lines 141, 188-194: printf_common_post with its section's context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZL13printf_commonPvPKcS__c.v, SHA-256
   fd8437fa32c9b787503a288bbe401187cfd7daddf354574afb85175143536447; offsets and lengths of one binary became fields of
   the record, or went to the build's own file; a contract that is stated only; names of files that are joined now;
   comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/_ZL13printf_commonPvPKcS__c.v, SHA-256
   28d1e3b15ac67b5551e8d997f463dd43d7dd9228b69c2b6c6a45b353addf75a4; with the module paths of this target. *)
(** * Contracts of _ZL13printf_commonPvPKcS_, ASan family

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
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module printf_common_d.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation rt_got m :=
  (rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                              C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]).
Local Open Scope Z_scope.
Notation rt_shbase m := (rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]).
Section B1.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition FMT_D : Z := AsanS.x_fmt_d SY.
End B1.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B2.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition printf_common_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 2320, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
End B2.
Section B3.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition printf_common_d_c : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
    mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
    rt_got m -> rt_shbase m -> a1 = Z_to_bv 64 FMT_D ->
    shadow_bytes m (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64)) (fun _ => 0%Z) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64) - shad (FMT_D - 64)) ->
    evtF segs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZL13printf_commonPvPKcS_ SY)) fc None m (seg_rom segs)).
End B3.
End Img.
End printf_common_d.

Module printf_common_int.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation rt_got m :=
  (rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                              C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]).
Local Open Scope Z_scope.
Notation rt_shbase m := (rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]).
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B1.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition printf_common_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 2320, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
End B1.
Section B2.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  (* Stated, not proved: no proof of this library uses it. *)
  Definition printf_common_int_c (A n : Z) : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
    mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
    rt_got m -> rt_shbase m -> a1 = Z_to_bv 64 A ->
    shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64)) ->
    evtF segs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZL13printf_commonPvPKcS_ SY)) fc None m (seg_rom segs)).
End B2.
End Img.
End printf_common_int.

Module printf_common_s.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation rt_got m :=
  (rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                              C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]).
Local Open Scope Z_scope.
Notation rt_shbase m := (rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]).
Local Open Scope Z_scope.
Notation rt_layout m := (rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B1.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition printf_common_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 2320, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
End B1.
Section B2.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  (* Stated, not proved: no proof of this library uses it. *)
  Definition printf_common_s_c (A n : Z) : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (Sa : Z) (sstr : list byte) (RLO RHI : Z),
    mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
    rt_got m -> rt_shbase m -> rt_layout m -> a1 = Z_to_bv 64 A ->
    shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z) ->
    rw_cells segs m (bv_unsigned a2) [C8 (Z_to_bv 64 Sa)] ->
    (bv_unsigned sp <= bv_unsigned a2 /\ bv_unsigned a2 + 8 <= 2^64)%Z ->
    bytes_at segs m Sa (sstr ++ [Z_to_bv 8 0]) -> Forall (fun b : byte => bv_unsigned b <> 0%Z) sstr ->
    (Sa + (Z.of_nat (length sstr) + 1) <= bv_unsigned sp - 2320 \/ bv_unsigned sp <= Sa)%Z ->
    app_blk Sa (Sa + (Z.of_nat (length sstr) + 1)) -> (0 < Sa)%Z ->
    unpoisoned m Sa (Sa + (Z.of_nat (length sstr) + 1)) -> (Z.of_nat (length sstr) + 1 <= 2^40)%Z ->
    (RLO <= Sa /\ Sa + (Z.of_nat (length sstr) + 1) <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z ->
    wr_at segs m (shad RLO) (shad RHI - shad RLO) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64)) ->
    rng RNG (bv_unsigned a2) 8 -> rng RNG Sa (Z.of_nat (length sstr) + 1) -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
    evtF segs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZL13printf_commonPvPKcS_ SY)) fc None m (seg_rom segs)).
End B2.
End Img.
End printf_common_s.

Module printf_common_toobig.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation rt_got m :=
  (rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                              C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]).
Local Open Scope Z_scope.
Notation rt_shbase m := (rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]).
Section B1.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition FMT_TOOBIG : Z := AsanS.x_fmt_toobig SY.
End B1.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B2.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition printf_common_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 2320, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
End B2.
Section B3.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition printf_common_toobig_c : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
    mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
    rt_got m -> rt_shbase m -> a1 = Z_to_bv 64 FMT_TOOBIG ->
    shadow_bytes m (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64)) (fun _ => 0%Z) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64) - shad (FMT_TOOBIG - 64)) ->
    evtF segs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZL13printf_commonPvPKcS_ SY)) fc None m (seg_rom segs)).
End B3.
End Img.
End printf_common_toobig.
