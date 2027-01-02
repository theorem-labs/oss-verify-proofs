(* reloc-zl14c 832ff1957d2e58125db0c47f5492a7e7 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xbd948, [C8 (Z_to_bv 64 0xba428); C8 (Z_to_bv 64 0xb12dc)])
  ; (0xc24f0, [C8 (Z_to_bv 64 0)])
  ; (0xbd9b8, [C8 (Z_to_bv 64 0xb0d70)])
  ; (0xbd9a0, [C8 (Z_to_bv 64 0xba33c)])
  ; (0xc4480, [C8 (Z_to_bv 64 0xc4488)])
  ; (0x1567b2, [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbb480, [C8 (Z_to_bv 64 0x85530); C8 (Z_to_bv 64 0x348fc)])
  ; (0xbbb08, [C8 (Z_to_bv 64 0xc01c8)])
  ; (0xbbbe0, [C8 (Z_to_bv 64 0xab3f4); C8 (Z_to_bv 64 0)])
  ; (0xbc870, [C8 (Z_to_bv 64 0xbbb08); C8 (Z_to_bv 64 0)])
  ; (0xbc890, [C8 (Z_to_bv 64 0xc04c0); C8 (Z_to_bv 64 0xc1580)])
  ; (0xbc8d0, [C8 (Z_to_bv 64 0xbb490); C8 (Z_to_bv 64 0xbb480)])
  ; (0xbd910, [C8 (Z_to_bv 64 0xbd910)])
  ; (0xbd968, [C8 (Z_to_bv 64 0xb4674); C8 (Z_to_bv 64 0xb1564); C8 (Z_to_bv 64 0xb4690)])
  ; (0xc2450, [C4 (Z_to_bv 64 1)])
  ; (0x1567bc, [C1 (Z_to_bv 8 1)])
  ; (0x156ae0, [C1 (Z_to_bv 8 0)])
  ; (0xbd930, [C8 (Z_to_bv 64 0xb4cf4)])
  ; (0x156866, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; (0xbc880, [C8 (Z_to_bv 64 0xbbb10)])
  ; (0xbbb10, [C8 (Z_to_bv 64 0xc02b8)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b6c, 10)
  ; (0x1483e, 4)
  ; (0x158c2, 17)
  ; (0x158c0, 128)
  ; (0x19788, 33)
  ; (0x1d849, 21)
  ; (0x1d85e, 23)
  ; (0x1f9c0, 128)
  ; (0x207b1, 7)
  ; (0x261e8, 16)
  ; (0x5e7280, 16)
  ; (0xbbb08, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xbd948, 0xbd958); (0xc24f0, 0xc24f8); (0xbd9b8, 0xbd9c0); (0xbd9a0, 0xbd9a8); (0xc4480, 0xc4488); (0x1567b2, 0x1567b3);
    (0xbb480, 0xbb490); (0xbbb08, 0xbbb10); (0xbbbe0, 0xbbbf0); (0xbc870, 0xbc880); (0xbc890, 0xbc8a0); (0xbc8d0, 0xbc8e0);
    (0xbd910, 0xbd918); (0xbd968, 0xbd980); (0xc2450, 0xc2454); (0x1567bc, 0x1567bd); (0x156ae0, 0x156ae1);
    (0xbd930, 0xbd938); (0x156866, 0x156868); (0xbc880, 0xbc888); (0xbbb10, 0xbbb18) ].

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells asegs m a cs.
Proof. intros a cs Hin. destruct H as (X & _ & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells asegs m a cs.
Proof. intros a cs Hin. destruct H as (_ & X & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc asegs m a n.
Proof. intros a n Hin. destruct H as (_ & _ & X). exact (proj1 (Forall_forall _ _) X (a, n) Hin). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
