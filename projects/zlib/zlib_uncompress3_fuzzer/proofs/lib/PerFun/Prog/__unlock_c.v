(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 23, 25, 45: RMLOCK, runlock_entry with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 23, 213-216, 218-222: runlock_post, runlock_spec with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; MallocCtrl Required here, which it loaded through MallocRep before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Prog/__unlock_c.v, SHA-256
   884b2ec7816f353d40ba88d40761cc8e4e5a8fc2cba3516f5ba97b71cc4ce6f5; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Prog/__unlock_c.v,
   SHA-256 36a05caf46bebad05c711d3cc8b1cb11c38025412a9b3a05021378973162bf39; with the module paths of this target. *)
(** * Contracts of __unlock, musl heap family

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
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Import WalkAndLiaTier0U.Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import
  RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import HeapS.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module runlock.
Section Img.
Context (segs : list Segment) (SY : HeapS.t).
Section B1.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition RMLOCK : Z := (HeapS.s___malloc_lock SY).
  Definition runlock_entry : Z := (HeapS.s___unlock SY).
End B1.
Section B2.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition runlock_post (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
     (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m (seg_rom segs).
  Definition runlock_c : Prop :=
    forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m,
    bv_unsigned a0 = RMLOCK ->
    rw_cells segs m (bv_unsigned a0) [C4 (wz 0)] ->
    evt segs (runlock_post ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 runlock_entry) fc None m (seg_rom segs)).
End B2.
End Img.
End runlock.
