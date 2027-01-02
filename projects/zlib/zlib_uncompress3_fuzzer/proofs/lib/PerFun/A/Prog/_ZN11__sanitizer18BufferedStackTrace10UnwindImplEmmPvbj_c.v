(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 18, 27, 31-32, 38, 80, 82-87: amem, ATP, AIMG_LO, AIMG_HI, iclr and 7 more); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind.v (lines 365-366, 368-380, 382-404: unwind_impl_W, unwind_impl_post, unwind_impl_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind2.v (lines 30, 76-97: unwind_impl_spec0 with its section's context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.v, SHA-256
   08bf2503417c1db5a0080bacbce17103df9434687025bdd0b9964b80e6ee7c35; the end of the image is a variable or a field, not
   a number; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_c.v,
   SHA-256 8246e97428e8591290690557be48cbd668deb202ed18c30d4ec4737cef3c464f; with the module paths of this target. *)
(** * Contracts of _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj, ASan family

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

Module unwind_impl_spec0.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition ATP : Z := (AsanS.s____environ SY + 208)%Z.
  Definition AINITED : Z := (AsanS.s__ZN6__asanL11asan_initedE SY).
  Definition ATSDI : Z := (AsanS.s__ZN6__asanL14tsd_key_initedE SY).
  Definition ATSDK : Z := (AsanS.s__ZN6__asanL7tsd_keyE SY).
  Definition ATP88 : Z := (AsanS.s____environ SY + 120)%Z.
  Definition ATSD : Z := (AsanS.s___pthread_tsd_main SY).
  Definition GOT_PGSZ : Z := (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY).
  Definition APGSZ : Z := (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY).
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
  Definition AIMG_LO : Z := 0x10000.
  Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
End B1.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Local Open Scope Z_scope.
Notation unwind_impl_W sp S t :=
  ([(bv_unsigned sp - 160, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056); (S + 2056, S + 2064); (t + 3168, t + 3169)]%Z) (only parsing).
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition unwind_impl_post (S pc bp t : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo : Z) (tr : list Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' tb',
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch (unwind_impl_W sp S t) m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
      /\ u64arr segs m' (S + 16) tb' /\ length tb' = 255%nat
      /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr
      /\ rw_cells segs m' (S + 2056) [C8 (Z_to_bv 64 bp)]
      /\ rw_cells segs m' (t + 3168) [C1 (Z_to_bv 8 0)].
End B2.
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition unwind_impl_spec0_c : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) fc (m : amem) (S pc bp ctx t top bot lo : Z) (tb : list word),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 160 -> bv_unsigned sp <= S ->
    mem_inv segs m ->
    tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 0 -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 30 ->
    rw_cells segs m AINITED [C1 (Z_to_bv 8 1)] ->
    rw_cells segs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells segs m ATSDK [C4 (Z_to_bv 64 0)] ->
    rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
    rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
    rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
    rw_cells segs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
    rw_cells segs m (t + 40) [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
    (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
    (exists bpj, rw_cells segs m (S + 2056) [C8 bpj]) ->
    AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
    0 <= bot -> bot < bp -> top - 16 <= bp -> bot < top -> 4096 <= top <= 2^47 -> bp < 2^47 -> S + 2080 <= bp -> 0 <= pc < 2^64 ->
    rng_aimg RNG -> rng RNG lo (bp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
    evtF segs RNG (unwind_impl_post S pc bp t ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [] m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)) fc None m (seg_rom segs)).
End B3.
End Img.
End unwind_impl_spec0.

Module unwind_impl_spec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Notation uchain := (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AGen.T_uchain.uchain segs).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition ATP : Z := (AsanS.s____environ SY + 208)%Z.
  Definition AINITED : Z := (AsanS.s__ZN6__asanL11asan_initedE SY).
  Definition ATSDI : Z := (AsanS.s__ZN6__asanL14tsd_key_initedE SY).
  Definition ATSDK : Z := (AsanS.s__ZN6__asanL7tsd_keyE SY).
  Definition ATP88 : Z := (AsanS.s____environ SY + 120)%Z.
  Definition ATSD : Z := (AsanS.s___pthread_tsd_main SY).
  Definition GOT_PGSZ : Z := (AsanS.g__ZN11__sanitizer14PageSizeCachedE SY).
  Definition APGSZ : Z := (AsanS.s__ZN11__sanitizer14PageSizeCachedE SY).
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
  Definition AIMG_LO : Z := 0x10000.
  Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
End B1.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Local Open Scope Z_scope.
Notation unwind_impl_W sp S t :=
  ([(bv_unsigned sp - 160, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056); (S + 2056, S + 2064); (t + 3168, t + 3169)]%Z) (only parsing).
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition unwind_impl_post (S pc bp t : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo : Z) (tr : list Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' tb',
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch (unwind_impl_W sp S t) m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
      /\ u64arr segs m' (S + 16) tb' /\ length tb' = 255%nat
      /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr
      /\ rw_cells segs m' (S + 2056) [C8 (Z_to_bv 64 bp)]
      /\ rw_cells segs m' (t + 3168) [C1 (Z_to_bv 8 0)].
  Definition unwind_impl_spec_c : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) fc (m : amem) (S pc bp ctx t top bot lo : Z) (tb : list word) (tr : list Z),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 160 -> bv_unsigned sp <= S ->
    mem_inv segs m ->
    tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 0 -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 30 ->
    rw_cells segs m AINITED [C1 (Z_to_bv 8 1)] ->
    rw_cells segs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells segs m ATSDK [C4 (Z_to_bv 64 0)] ->
    rw_cells segs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells segs m ATSD [C8 (Z_to_bv 64 ctx)] ->
    rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
    rw_cells segs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells segs m APGSZ [C8 (Z_to_bv 64 4096)] ->
    rw_cells segs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
    rw_cells segs m (t + 40) [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
    (exists szj, rw_cells segs m (S + 8) [C4 szj]) -> u64arr segs m (S + 16) tb -> length tb = 255%nat ->
    (exists bpj, rw_cells segs m (S + 2056) [C8 bpj]) ->
    uchain m top pc bot bp 29%nat tr ->
    AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
    0 <= bot -> bot < bp -> bp < top - 16 -> bp mod 8 = 0 -> top <= 2^47 -> S + 2080 <= bp -> 0 <= pc < 2^64 ->
    rng_aimg RNG -> rng RNG lo (top - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
    evtF segs RNG (unwind_impl_post S pc bp t ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo tr m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)) fc None m (seg_rom segs)).
End B2.
End Img.
End unwind_impl_spec.
