(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 18, 82, 87: amem, APGSZ, GOT_PGSZ); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind.v (lines 164, 280-292, 294-306: unwind_fast_post, unwind_fast_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind2.v (lines 30-42: unwind_fast_spec0 with its section's context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_c.v, SHA-256
   c11a07d28486dee358b7f23ab6802c73d2fc32e3fb59bd3fb5db0ab34905f906; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_c.v,
   SHA-256 5602aff435b744da3c177e94bb8acdc9a39af0dcf141e6fe83621ca1428a445b; with the module paths of this target. *)
(** * Contracts of _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj, ASan family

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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module unwind_fast_spec0.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition GOT_PGSZ : Z := (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY).
  Definition APGSZ : Z := (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY).
End B1.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition unwind_fast_post (S pc top : Z) (sp : word) (raf s0f s1f s2f s3f s4f s5f s6f : word)
      (gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
      (tb : list word) (tr : list Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists a2' a3' a4' a5' a6' a7' m' tb',
      ms' = MS (mkR raf sp gp tp t0 t1 t2 s0f s1f
                    (Z_to_bv 64 S) (Z_to_bv 64 pc) a2' a3' a4' a5' a6' a7'
                    s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc raf) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
      /\ u64arr segs m' (S + 16) tb' /\ length tb' = 255%nat
      /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr.
End B2.
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition unwind_fast_spec0_c : Prop :=
    forall RNG (raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) fc (m : amem) (S pc bp top bot lo : Z) (tb : list word),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp <= S ->
    mem_inv segs m ->
    a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 top -> a4 = Z_to_bv 64 bot -> a5 = Z_to_bv 64 30 ->
    rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
    (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
    0 <= bot -> bot < bp -> top - 16 <= bp -> bot < top -> 4096 <= top <= 2^47 -> bp < 2^47 -> S + 2072 <= bp -> 0 <= pc < 2^64 ->
    rng_aimg RNG -> rng RNG lo (bp - lo) ->
    evtF segs RNG (unwind_fast_post S pc top sp raf s0f s1f s2f s3f s4f s5f s6f gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo tb [] m)
      (MS (mkR raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj SY)) fc None m (seg_rom segs)).
End B3.
End Img.
End unwind_fast_spec0.

Module unwind_fast_spec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Notation uchain := (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AGen.T_uchain.uchain segs).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition GOT_PGSZ : Z := (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY).
  Definition APGSZ : Z := (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY).
End B1.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition unwind_fast_post (S pc top : Z) (sp : word) (raf s0f s1f s2f s3f s4f s5f s6f : word)
      (gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
      (tb : list word) (tr : list Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists a2' a3' a4' a5' a6' a7' m' tb',
      ms' = MS (mkR raf sp gp tp t0 t1 t2 s0f s1f
                    (Z_to_bv 64 S) (Z_to_bv 64 pc) a2' a3' a4' a5' a6' a7'
                    s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc raf) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
      /\ u64arr segs m' (S + 16) tb' /\ length tb' = 255%nat
      /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr.
  Definition unwind_fast_spec_c : Prop :=
    forall RNG (raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) fc (m : amem) (S pc bp top bot lo : Z) (tb : list word) (tr : list Z),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp <= S ->
    mem_inv segs m ->
    a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 top -> a4 = Z_to_bv 64 bot -> a5 = Z_to_bv 64 30 ->
    rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
    (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
    uchain m top pc bot bp 29%nat tr ->
    0 <= bot -> bot < bp -> bp < top - 16 -> bp mod 8 = 0 -> top <= 2^47 -> S + 2072 <= bp -> 0 <= pc < 2^64 ->
    rng_aimg RNG -> rng RNG lo (top - lo) ->
    evtF segs RNG (unwind_fast_post S pc top sp raf s0f s1f s2f s3f s4f s5f s6f gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo tb tr m)
      (MS (mkR raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj SY)) fc None m (seg_rom segs)).
End B2.
End Img.
End unwind_fast_spec.
