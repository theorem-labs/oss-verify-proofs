(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2027-01: 45 lemmas that no proof uses are taken out, and so is what is left of the
   section Mprotect. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import Prelim Monad MSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import Malloc KInv KStep PState KLink KEv Relim.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).


Definition LIM : Z := 2^34.
Definition CORR : Z := 2^35.
Definition ABASE : Z := 3 * 2^44.
Definition ARENA (c : Z) : Z := ABASE + (c - 12) * 2^35.
Definition cls (n : Z) : Z := Z.log2_up n.
Definition esz (e : word * word) : Z := bv_unsigned (snd e).

Definition slab_entry (e : word * word) : Prop :=
  exists c i, 12 <= c <= 34 /\ 0 <= i < 2^(35 - c) /\ elo e = ARENA c + i * 2^c /\ 2^(c-1) < esz e <= 2^c.
Definition in_corr (b0 : Z) (e : word * word) : Prop := b0 <= elo e /\ ehi e <= b0 + CORR.
Definition NICE (b0 : Z) (maps : list (word * word)) : Prop :=
  (forall e, In e maps -> in_corr b0 e \/ slab_entry e) /\ 0 < b0 /\ b0 + CORR <= 2^40.

Fixpoint zremove1 (x : Z) (l : list Z) : list Z :=
  match l with [] => [] | y :: l' => if y =? x then l' else y :: zremove1 x l' end.

Definition in_arena (c : Z) (e : word * word) : bool := (ARENA c <=? elo e) && (elo e <? ARENA c + 2^35).
Definition slot_idx (c : Z) (e : word * word) : Z := (elo e - ARENA c) / 2^c.

Section Fixed.
Variables (a : Z) (mo : Model).
Let h := m_vmmaps mo.
Let aw := Z_to_bv 64 a.
Let nw := Z_to_bv 64 PGSZ.
Hypothesis Ha : 0 < a.
Hypothesis Hc : a + PGSZ <= alloc_top h.
Hypothesis Hal : a mod 4096 = 0.
Hypothesis Hrf : region_free (vm_reserved h) aw nw = true.
Hypothesis Hmc : map_contains (vm_maps h) aw nw = true.

Definition fixed_done_h : VmMaps :=
  mkVmMapsFull (vm_reserved h) (vm_maps h) ((aw, nw) :: maps_subtract (vm_noaccess h) a (a + PGSZ))
               (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h).

End Fixed.

Definition munmap_h (h : VmMaps) (aw nw : word) : VmMaps :=
  mkVmMapsFull (vm_reserved h) (map_remove (vm_maps h) aw) (maps_subtract (vm_noaccess h) (bv_unsigned aw) (bv_unsigned aw + bv_unsigned nw))
               (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h).
