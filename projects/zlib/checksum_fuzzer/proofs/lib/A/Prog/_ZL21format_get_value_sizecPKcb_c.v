(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_irt.v (lines 17, 82-86: find_byte with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_lib.v (lines 114, 119, 141, 151-157, 159-167: B_DIOUX, fgvs_post, fgvs_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(** * Contracts of _ZL21format_get_value_sizecPKcb, ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and, where the builds differ, parameters ([fr] a frame size, [k<n>] a numeral
    that lies in a section but is no symbol's address); the sentences about the image that the contract uses
    are stated over the same.
    Framework: OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only. *)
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
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module fgvs.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Section B1.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Fixpoint find_byte (c : Z) (l : list byte) : option nat :=
    match l with
    | [] => None
    | b :: l' => if (bv_unsigned b =? c)%Z then Some 0%nat else option_map S (find_byte c l')
    end.
End B1.
Section B2.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition B_DIOUX : list byte := [Z_to_bv 8 100; Z_to_bv 8 105; Z_to_bv 8 111; Z_to_bv 8 117; Z_to_bv 8 120; Z_to_bv 8 88; Z_to_bv 8 110].
End B2.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B3.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition fgvs_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 4) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
  Definition fgvs_c : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (c : Z) (idx : nat) (LM : Z),
    mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z ->
    find_byte c B_DIOUX = Some idx -> (0 < c < 256)%Z ->
    rw_cells segs m LM [C1 (Z_to_bv 8 0)] -> (bv_unsigned sp <= LM)%Z -> (LM < 2^64)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG LM 1 ->
    evtF segs RNG (fgvs_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 LM) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZL21format_get_value_sizecPKcb SY)) fc None m (seg_rom segs)).
End B3.
End Img.
End fgvs.
