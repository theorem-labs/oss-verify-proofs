(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_atexit.v (lines 18, 20-21, 23-24, 26-27, 30, 32-35, 37-40, 88-95, 97-107: mem, PATEXIT, PATX_CALL, PAEF_GUARD, PATX and 6 more with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Prog/atexit_c.v, SHA-256
   914387639bae6b213e2f66c86e814e956b24fa625ed43f8d012c1a9578025d89; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Prog/atexit_c.v,
   SHA-256 1c728bab1fd6a05db9555301fa91904a985fdee6cb0a921fb889acb59d7e496f; with the module paths of this target. *)
(** * Contracts of atexit, musl heap family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and [k1], the end of the image (the stack lies above it); the sentences about the
    image that the contract uses are stated over the same.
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
From LinuxProcessSemantics.LinuxProcessSem Require Import StackLayout.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Specs.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import
  RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import HeapS.
Import ListNotations.
Local Coercion zw : Z >-> bv.
(* a parameter that stands for a nat numeral (a byte count) *)
Local Coercion Z.to_nat : Z >-> nat.

Module atexit_guard_spec_F_atexit.
(* The contract of the builds Plain and Ubsan. *)
Section Img.
Context (segs : list Segment) (SY : HeapS.t) (k1 : Z).
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Notation mem := (word -> option byte).
Section B1.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition PATX : Z := (HeapS.s_finished_atexit SY).
  Definition atx_cells0 (m : mem) : Prop :=
    rw_cells segs m PATX [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                         C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (PATX + 288) [C8 (Z_to_bv 64 0)].
  Definition PLIBC : Z := (HeapS.s___libc SY).
  Definition PAEF_GUARD : Z := (HeapS.s_oft_exit_guard SY).
  Definition PATX_N : Z := 544.
  Definition PATX_CALL : Z := (HeapS.s_call SY).
  Definition atx_cellsA (m : mem) : Prop :=
    rw_cells segs m PATX [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1); C4 (Z_to_bv 64 0);
                         C8 (Z_to_bv 64 (PATX + 24)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 PATX_CALL)]
    /\ rw_cells segs m (PATX + 288) [C8 (Z_to_bv 64 PAEF_GUARD)].
  Definition atexit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (PATX, PATX + PATX_N)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ atx_cellsA m'.
  Definition PATEXIT : Z := (HeapS.s_atexit SY).
  Definition atexit_guard_spec_F_atexit_c : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (cdt thr sec : byte) (tm1 : word),
    stk segs m lo (bv_unsigned sp) ->
    atx_cells0 m ->
    rw_cells segs m PLIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    mem_inv segs m ->
    a0 = Z_to_bv 64 PAEF_GUARD ->
    (lo <= bv_unsigned sp - 48)%Z -> (k1 <= lo)%Z ->
    evt segs (atexit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 PATEXIT) fc None m (seg_rom segs)).
End B1.
End Img.
End atexit_guard_spec_F_atexit.
