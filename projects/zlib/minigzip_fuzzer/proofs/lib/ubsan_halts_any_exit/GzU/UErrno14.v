(** * GzU.UErrno14 — GzP.GzErrno14's errno laws on the UBSan image ([usegs];        , 2026-11-08: the
    U kit's 1.4 section hypotheses; same statements, [usegs] -> [usegs], names suffixed U)

    zlib 1.4's gz_load and gz_comp (so gz_avail, gz_fetch, gz_read, gz_write, gz_zero, ...) store 0 into errno
    (musl: the thread's cell at tp - 164) before each read or write, and test it after.  A walk that steps such a
    store takes these two laws as section hypotheses, by these names, so that the instance proves each ONCE (its
    [genv] holds the errno cell; its [gstatic] leaves errno out of what a caller keeps):
    - [errno_cell_law]: the cell exists, lies apart from the free stack ([tp - 160 <= lo]) and from everything the
      gz layer owns;
    - [errno_write_law]: [law_push] / [law_own_write] with errno's cell among the writes: writes in the free stack,
      the owned allocations and errno's cell keep [env] (at a pushed stack pointer [sp'] too) and frame the client
      with nothing;
    - [errno_at_law] (       , 2026-11-07, for the error arms that read errno back through the cell, gz_avail first):
      the errno a read / write contract states ([errno_at]) is the word in errno's cell.
    The statements are GzR/PAvail's section hypotheses of r43 (37b194e8) word for word. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Step Frame Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.   (*         my tree's Lib.Image has no usegs *)
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section ErrnoU.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

(** errno's cell (musl: tp - 164), apart from the free stack and from everything the gz layer owns. *)
Definition errno_cell_lawU : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo ->
  (exists e : word, rw_cells usegs m (bv_unsigned tp + -164) [C4 e]) /\ 164 <= bv_unsigned tp
  /\ bv_unsigned tp + -160 <= lo
  /\ Forall (fun iv => bv_unsigned tp + -160 <= fst iv \/ snd iv <= bv_unsigned tp + -164) (fp_of addr O).

(** Writes in the free stack, the owned allocations and errno's cell keep [env] (at a pushed stack pointer [sp']
    too) and frame the client with nothing. *)
Definition errno_write_lawU : Prop :=
  forall c s m m' O sp sp' tp lo,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: (bv_unsigned tp + -164, bv_unsigned tp + -160) :: fp_of addr O) m m' ->
  wmono usegs m m' -> mem_inv usegs m' -> (exists e : word, rw_cells usegs m' (bv_unsigned tp + -164) [C4 e]) ->
  env c s m' O sp' tp lo /\ frame c s s m m' sp [].

(** UBSan 1.4 (       , 2026-11-08): __errno_location's result is checked for NULL and 4-alignment, so the U walks
    that call it take tp above 164 and 4-aligned (errno is at tp - 164). *)
Definition errno_ptr_lawU : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> 164 < bv_unsigned tp /\ bv_unsigned tp mod 4 = 0.

(** The errno a contract states ([errno_at], GzR.GzReadCallsG's) is the word in errno's cell. *)
Definition errno_at_lawU (errno_at : St -> mem -> Z -> Prop) : Prop :=
  forall c s m O sp tp lo e, env c s m O sp tp lo -> errno_at s m e ->
  rw_cells usegs m (bv_unsigned tp + -164) [C4 (Z_to_bv 64 e)].
End ErrnoU.
