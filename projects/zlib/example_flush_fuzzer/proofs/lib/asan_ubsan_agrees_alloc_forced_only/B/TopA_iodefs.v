(* reloc-zl14c 832ff1957d2e58125db0c47f5492a7e7 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xc0328, [C8 (Z_to_bv 64 0xbce0c); C8 (Z_to_bv 64 0xb3cc0)])
  ; (0xc4ef0, [C8 (Z_to_bv 64 0)])
  ; (0xc0398, [C8 (Z_to_bv 64 0xb3754)])
  ; (0xc0380, [C8 (Z_to_bv 64 0xbcd20)])
  ; (0xc6e80, [C8 (Z_to_bv 64 0xc6e88)])
  ; (0x1591b2, [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbde60, [C8 (Z_to_bv 64 0x856bc); C8 (Z_to_bv 64 0x34a68)])
  ; (0xbe4e8, [C8 (Z_to_bv 64 0xc2ba8)])
  ; (0xbe5c0, [C8 (Z_to_bv 64 0xaddd8); C8 (Z_to_bv 64 0)])
  ; (0xbf250, [C8 (Z_to_bv 64 0xbe4e8); C8 (Z_to_bv 64 0)])
  ; (0xbf270, [C8 (Z_to_bv 64 0xc2ea0); C8 (Z_to_bv 64 0xc3f60)])
  ; (0xbf2b0, [C8 (Z_to_bv 64 0xbde70); C8 (Z_to_bv 64 0xbde60)])
  ; (0xc02f0, [C8 (Z_to_bv 64 0xc02f0)])
  ; (0xc0348, [C8 (Z_to_bv 64 0xb7058); C8 (Z_to_bv 64 0xb3f48); C8 (Z_to_bv 64 0xb7074)])
  ; (0xc4e50, [C4 (Z_to_bv 64 1)])
  ; (0x1591bc, [C1 (Z_to_bv 8 1)])
  ; (0x1594e0, [C1 (Z_to_bv 8 0)])
  ; (0xc0310, [C8 (Z_to_bv 64 0xb76d8)])
  ; (0x159266, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; (0xbf260, [C8 (Z_to_bv 64 0xbe4f0)])
  ; (0xbe4f0, [C8 (Z_to_bv 64 0xc2c98)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b6c, 10)
  ; (0x1483e, 4)
  ; (0x158c2, 17)
  ; (0x158c0, 128)
  ; (0x19788, 33)
  ; (0x1d837, 21)
  ; (0x1d84c, 23)
  ; (0x1f9c0, 128)
  ; (0x2079f, 7)
  ; (0x261c8, 16)
  ; (0x5e9c80, 16)
  ; (0xbe4e8, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc bsegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xc0328, 0xc0338); (0xc4ef0, 0xc4ef8); (0xc0398, 0xc03a0); (0xc0380, 0xc0388); (0xc6e80, 0xc6e88); (0x1591b2, 0x1591b3);
    (0xbde60, 0xbde70); (0xbe4e8, 0xbe4f0); (0xbe5c0, 0xbe5d0); (0xbf250, 0xbf260); (0xbf270, 0xbf280); (0xbf2b0, 0xbf2c0);
    (0xc02f0, 0xc02f8); (0xc0348, 0xc0360); (0xc4e50, 0xc4e54); (0x1591bc, 0x1591bd); (0x1594e0, 0x1594e1);
    (0xc0310, 0xc0318); (0x159266, 0x159268); (0xbf260, 0xbf268); (0xbe4f0, 0xbe4f8) ].

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells bsegs m a cs.
Proof. intros a cs Hin. destruct H as (X & _ & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells bsegs m a cs.
Proof. intros a cs Hin. destruct H as (_ & X & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc bsegs m a n.
Proof. intros a n Hin. destruct H as (_ & _ & X). exact (proj1 (Forall_forall _ _) X (a, n) Hin). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
