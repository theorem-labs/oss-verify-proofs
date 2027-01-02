(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_mem_is_zero.v (lines 30-38, 176-190: mem_is_zero_post, mem_is_zero_spec with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer11mem_is_zeroEPKcm_c.v, SHA-256
   cb7ce3e70f31317d8d53ce45acaa5d5371fed212569f79829792eb5a191b4ee9; the end of the image is a variable or a field, not
   a number; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer11mem_is_zeroEPKcm_c.v, SHA-256
   da655180fe8fc92dc39556a268da3d5491c06b3c4027866e2593ca445810ab18; with the module paths of this target. *)
(** * Contracts of _ZN11__sanitizer11mem_is_zeroEPKcm, ASan family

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
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module mem_is_zero.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Section B1.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition mem_is_zero_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
  Definition mem_is_zero_c : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
    mem_inv segs m ->
    stk segs m lo (bv_unsigned sp) ->
    (lo <= bv_unsigned sp - 16)%Z ->
    shadow_bytes m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) (fun _ => 0%Z) ->
    ((@img_top (AsanS.top SY)) <= bv_unsigned a0)%Z ->
    (bv_unsigned a0 + bv_unsigned a1 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
    (bv_unsigned a1 <= 2^40)%Z ->
    (bv_unsigned a0 + bv_unsigned a1 + 8 <= 2^64)%Z ->
    rng RNG lo (bv_unsigned sp - lo) ->
    rng RNG (bv_unsigned a0) (bv_unsigned a1) ->
    evtF segs RNG (mem_is_zero_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)) fc None m (seg_rom segs)).
End B1.
End Img.
End mem_is_zero.
