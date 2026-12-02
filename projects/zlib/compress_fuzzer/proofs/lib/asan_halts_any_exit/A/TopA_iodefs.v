                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xbd710, [C8 (Z_to_bv 64 0xba1e0); C8 (Z_to_bv 64 0xb1090)])
  ; (0xc21b0, [C8 (Z_to_bv 64 0)])
  ; (0xbd780, [C8 (Z_to_bv 64 0xb0b24)])
  ; (0xbd768, [C8 (Z_to_bv 64 0xba0f4)])
  ; (0xc4140, [C8 (Z_to_bv 64 0xc4148)])
  ; (0x156472, [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbb238, [C8 (Z_to_bv 64 0x85228); C8 (Z_to_bv 64 0x34a2c)])
  ; (0xbb8c8, [C8 (Z_to_bv 64 0xbff90)])
  ; (0xbb9a0, [C8 (Z_to_bv 64 0xab1a8); C8 (Z_to_bv 64 0)])
  ; (0xbc630, [C8 (Z_to_bv 64 0xbb8c8); C8 (Z_to_bv 64 0)])
  ; (0xbc650, [C8 (Z_to_bv 64 0xc0290); C8 (Z_to_bv 64 0xc1210)])
  ; (0xbc690, [C8 (Z_to_bv 64 0xbb248); C8 (Z_to_bv 64 0xbb238)])
  ; (0xbd6d0, [C8 (Z_to_bv 64 0xbd6d0)])
  ; (0xbd730, [C8 (Z_to_bv 64 0xb4428); C8 (Z_to_bv 64 0xb1318); C8 (Z_to_bv 64 0xb4444)])
  ; (0xc2110, [C4 (Z_to_bv 64 1)])
  ; (0x15647c, [C1 (Z_to_bv 8 1)])
  ; (0x1567a0, [C1 (Z_to_bv 8 0)])
  ; (0xbd6f0, [C8 (Z_to_bv 64 0xb4aac); C8 (Z_to_bv 64 0xb49dc)])
  ; (0x156526, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; (0xbc640, [C8 (Z_to_bv 64 0xbb8d0)])
  ; (0xbb8d0, [C8 (Z_to_bv 64 0xc0080)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10bcb, 10)
  ; (0x14885, 4)
  ; (0x1590e, 17)
  ; (0x15900, 128)
  ; (0x197bc, 33)
  ; (0x1d880, 21)
  ; (0x1d895, 23)
  ; (0x1fa00, 128)
  ; (0x2081b, 7)
  ; (0x26280, 16)
  ; (0x5e6f40, 16)
  ; (0xbb8c8, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xbd710, 0xbd720); (0xc21b0, 0xc21b8); (0xbd780, 0xbd788); (0xbd768, 0xbd770); (0xc4140, 0xc4148); (0x156472, 0x156473);
    (0xbb238, 0xbb248); (0xbb8c8, 0xbb8d0); (0xbb9a0, 0xbb9b0); (0xbc630, 0xbc640); (0xbc650, 0xbc660); (0xbc690, 0xbc6a0);
    (0xbd6d0, 0xbd6d8); (0xbd730, 0xbd748); (0xc2110, 0xc2114); (0x15647c, 0x15647d); (0x1567a0, 0x1567a1);
    (0xbd6f0, 0xbd700); (0x156526, 0x156528); (0xbc640, 0xbc648); (0xbb8d0, 0xbb8d8) ].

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
