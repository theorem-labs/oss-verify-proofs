(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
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
  (exists e : word, rw_cells bsegs m (bv_unsigned tp + -164) [C4 e]) /\ 164 <= bv_unsigned tp
  /\ bv_unsigned tp + -160 <= lo
  /\ Forall (fun iv => bv_unsigned tp + -160 <= fst iv \/ snd iv <= bv_unsigned tp + -164) (fp_of addr O).

Definition errno_write_lawA : Prop :=
  forall c s m m' O sp sp' tp lo,
  env c s m O sp tp lo -> tp = Z_to_bv 64 TP_A -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: (bv_unsigned tp + -164, bv_unsigned tp + -160) :: fp_of addr O) m m' ->
  wmono bsegs m m' -> mem_inv bsegs m' -> (exists e : word, rw_cells bsegs m' (bv_unsigned tp + -164) [C4 e]) ->
  env c s m' O sp' tp lo /\ frame c s s m m' sp [(bv_unsigned tp + -164, bv_unsigned tp + -160)].
End ErrnoA.
