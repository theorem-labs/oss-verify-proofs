(* SPDX-License-Identifier: MIT *)
(** * Gz.GzCallees — the contracts the gz layer's proofs assume of their callees

    The same [GzContracts.call_contract] shape over the same abstract [env], so that every gz-layer
    proof (c1, c2, c4) assumes one statement per callee and the instance discharges each once:
    the source's mallocng kit for [malloc] / [free], syscall wrappers for the file
    calls.  [env] takes the allocations the gz layer owns; [malloc] adds one, [free] removes one, and
    both leave the memory of the others alone ([keeps]).

    [gfresh] has no machine code: it is the model learning the bytes a fresh block holds, an angelic
    pick answered by the machine's memory ([gfresh_spec]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Callees.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Local Notation call := (call_contract segs env frame).

(** malloc(n), for the sizes the gz layer asks (the state block, buffers, path, message): NULL, or a
    fresh block of [n] writable bytes outside everything the gz layer owns, which it now owns. *)
Definition malloc_spec : Prop :=
  forall (O : list (ptr * Z)) (n : Z), 0 < n < 2 ^ 32 ->
  call (cpc_of CMalloc) (cstack_of CMalloc) O (gmalloc gops n) [] (fp_of addr O)
    (fun r => match r with Some p => (p, n) :: O | None => O end)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz n)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ wr_at segs m' (addr p) n
           /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at segs m' (addr p) bs)
           /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).

(** free(p) of a block the gz layer owns; it owns the rest. *)
Definition free_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (n : Z),
  call (cpc_of CFree) (cstack_of CFree) (O1 ++ (p, n) :: O2) (gfree gops (Some p)) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ O2)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz (addr p))
    (fun _ _ _ _ => True).

(** free(NULL). *)
Definition free_null_spec : Prop :=
  forall (O : list (ptr * Z)),
  call (cpc_of CFree) (cstack_of CFree) O (gfree gops None) [] (fp_of addr O)
    (fun _ => O) (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz 0) (fun _ _ _ _ => True).

(** write(fd, buf, n) on the write handle's file, which a write cannot fail on under forced-only
    ([wr_ok s fd]: fd open for writing in state [s], [GzContracts]), [n] at most 2^30 (gz_comp's chunks): all
    [n] bytes written.  It writes nothing the gz layer owns.  The buffer lies inside an owned block or above
    [sp] (write's own frame, below [sp], misses it). *)
Variable wr_ok : St -> Z -> Prop.
Definition write_ok_spec : Prop :=
  forall (O : list (ptr * Z)) (fd B : Z) (bs : list Z),
  in_int fd -> zlen bs <= GZ_MAXPUT ->
  call (cpc_of CWrite) (cstack_of CWrite) O (c_write gops fd bs) [] (fp_of addr O) (fun _ => O)
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       wr_ok s fd /\ bytes_at segs m B (gz_bytes bs) /\ a0 = gzw fd /\ a1 = wz B /\ a2 = wz (zlen bs)
       /\ ((exists p k, In (p, k) O /\ addr p <= B /\ B + zlen bs <= addr p + k) \/ bv_unsigned sp <= B))
    (fun r _ _ a0' => r = inl (zlen bs) /\ a0' = wz (zlen bs)).

(** The model learns a fresh block's [n] bytes from the machine: whatever bytes memory holds there
    answer the pick, with no step and no change of state. *)
Definition gfresh_spec : Prop :=
  forall (p : ptr) (n : Z) (s : St) (Q : list Z -> St -> machine_state -> Prop) (ms : machine_state) (bs : list Z),
  bytes_at segs (ms_mem ms) (addr p) (gz_bytes bs) -> zlen bs = n -> Forall (fun c => 0 <= c < 256) bs ->
  Q bs s ms -> implM segs (gfresh gops p n) s Q ms.

End Callees.
