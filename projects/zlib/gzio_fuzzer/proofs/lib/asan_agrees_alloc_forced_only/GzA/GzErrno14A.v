(* SPDX-License-Identifier: MIT *)
(** * GzA.GzErrno14A — the 1.4 errno laws on gzio's ASan image

    zlib 1.4's gz_load (inlined in gz_avail, gz_fetch's COPY arm and gz_read's direct arm) stores 0 into errno
    (musl: the thread's cell at tp - 164; [GzContractsA.ERRNO_IV] at [tp = TP_A]) before each read, through
    __errno_location ([mv a0, tp; addi a0, a0, -164; ret] at 0xb56d0).  A walk that steps that store takes these laws
    as section hypotheses, so that the instance proves each once (its env holds the errno cell, and what a caller
    keeps leaves errno out), as the plain walks take GzP.GzErrno14's:
    - [errno_cell_lawA]: the cell exists, lies apart from the free stack and from everything the gz layer owns;
    - [errno_write_lawA]: [law_push] / [law_own_write] with errno's cell among the writes.
    Word for word GzP.GzErrno14's [errno_cell_law] / [errno_write_law], with [asegs] for [psegs]. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section ErrnoA.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Definition errno_cell_lawA : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> tp = Z_to_bv 64 TP_A ->
  (exists e : word, rw_cells asegs m (bv_unsigned tp + -164) [C4 e]) /\ 164 <= bv_unsigned tp
  /\ bv_unsigned tp + -160 <= lo
  /\ Forall (fun iv => bv_unsigned tp + -160 <= fst iv \/ snd iv <= bv_unsigned tp + -164) (fp_of addr O).

Definition errno_write_lawA : Prop :=
  forall c s m m' O sp sp' tp lo,
  env c s m O sp tp lo -> tp = Z_to_bv 64 TP_A -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: (bv_unsigned tp + -164, bv_unsigned tp + -160) :: fp_of addr O) m m' ->
  wmono asegs m m' -> mem_inv asegs m' -> (exists e : word, rw_cells asegs m' (bv_unsigned tp + -164) [C4 e]) ->
  env c s m' O sp' tp lo /\ frame c s s m m' sp [(bv_unsigned tp + -164, bv_unsigned tp + -160)].
End ErrnoA.
