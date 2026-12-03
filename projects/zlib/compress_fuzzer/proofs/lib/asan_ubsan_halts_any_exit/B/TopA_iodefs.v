(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_implementations/proofs/lib/B/TopA_iodefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 6 of its 64 lines of code are new or changed and 89 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xc0130, [C8 (Z_to_bv 64 0xbcc00); C8 (Z_to_bv 64 0xb3ab0)])
  ; (0xc4b70, [C8 (Z_to_bv 64 0)])
  ; (0xc01a0, [C8 (Z_to_bv 64 0xb3544)])
  ; (0xc0188, [C8 (Z_to_bv 64 0xbcb14)])
  ; (0xc6b00, [C8 (Z_to_bv 64 0xc6b08)])
  ; (0x158e32, [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbdc58, [C8 (Z_to_bv 64 0x85374); C8 (Z_to_bv 64 0x34b40)])
  ; (0xbe2e8, [C8 (Z_to_bv 64 0xc29b0)])
  ; (0xbe3c0, [C8 (Z_to_bv 64 0xadbc8); C8 (Z_to_bv 64 0)])
  ; (0xbf050, [C8 (Z_to_bv 64 0xbe2e8); C8 (Z_to_bv 64 0)])
  ; (0xbf070, [C8 (Z_to_bv 64 0xc2cb0); C8 (Z_to_bv 64 0xc3bf0)])
  ; (0xbf0b0, [C8 (Z_to_bv 64 0xbdc68); C8 (Z_to_bv 64 0xbdc58)])
  ; (0xc00f0, [C8 (Z_to_bv 64 0xc00f0)])
  ; (0xc0150, [C8 (Z_to_bv 64 0xb6e48); C8 (Z_to_bv 64 0xb3d38); C8 (Z_to_bv 64 0xb6e64)])
  ; (0xc4ad0, [C4 (Z_to_bv 64 1)])
  ; (0x158e3c, [C1 (Z_to_bv 8 1)])
  ; (0x159160, [C1 (Z_to_bv 8 0)])
  ; (0xc0110, [C8 (Z_to_bv 64 0xb74cc); C8 (Z_to_bv 64 0xb73fc)])
  ; (0x158ee6, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; (0xbf060, [C8 (Z_to_bv 64 0xbe2f0)])
  ; (0xbe2f0, [C8 (Z_to_bv 64 0xc2aa0)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b74, 10)
  ; (0x14885, 4)
  ; (0x1590e, 17)
  ; (0x15900, 128)
  ; (0x197bc, 33)
  ; (0x1d880, 21)
  ; (0x1d895, 23)
  ; (0x1fa00, 128)
  ; (0x2081b, 7)
  ; (0x26200, 16)
  ; (0x5e9900, 16)
  ; (0xbe2e8, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc bsegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xc0130, 0xc0140); (0xc4b70, 0xc4b78); (0xc01a0, 0xc01a8); (0xc0188, 0xc0190); (0xc6b00, 0xc6b08); (0x158e32, 0x158e33);
    (0xbdc58, 0xbdc68); (0xbe2e8, 0xbe2f0); (0xbe3c0, 0xbe3d0); (0xbf050, 0xbf060); (0xbf070, 0xbf080); (0xbf0b0, 0xbf0c0);
    (0xc00f0, 0xc00f8); (0xc0150, 0xc0168); (0xc4ad0, 0xc4ad4); (0x158e3c, 0x158e3d); (0x159160, 0x159161);
    (0xc0110, 0xc0120); (0x158ee6, 0x158ee8); (0xbf060, 0xbf068); (0xbe2f0, 0xbe2f8) ].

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
