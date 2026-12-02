(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_implementations/proofs/lib/B/TopA_iodefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 7 of its 68 lines of code are new or changed and 86 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/TopA_iodefs.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xca7b0, [C8 (Z_to_bv 64 0xc7248)]); (0xca7c0, [C8 (Z_to_bv 64 0xbe040)])
  ; (0xcf630, [C8 (Z_to_bv 64 0)])
  ; (0xca828, [C8 (Z_to_bv 64 0xbdad4)])
  ; (0xca810, [C8 (Z_to_bv 64 0xc715c)])
  ; (0xd15c0, [C8 (Z_to_bv 64 0xd15c8)])
  ; (0x1638f2, [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xc82d0, [C8 (Z_to_bv 64 0x87904); C8 (Z_to_bv 64 0x35b30)])
  ; (0xc8968, [C8 (Z_to_bv 64 0xcd038)])
  ; (0xc8a40, [C8 (Z_to_bv 64 0xb8158); C8 (Z_to_bv 64 0)])
  ; (0xc96d0, [C8 (Z_to_bv 64 0xc8968); C8 (Z_to_bv 64 0)])
  ; (0xc96f0, [C8 (Z_to_bv 64 0xcd330); C8 (Z_to_bv 64 0xce6b0)])
  ; (0xc9730, [C8 (Z_to_bv 64 0xc82e0); C8 (Z_to_bv 64 0xc82d0)])
  ; (0xca770, [C8 (Z_to_bv 64 0xca770)])
  ; (0xca7d8, [C8 (Z_to_bv 64 0xc1428); C8 (Z_to_bv 64 0xbe318); C8 (Z_to_bv 64 0xc1444)])
  ; (0xcf590, [C4 (Z_to_bv 64 1)])
  ; (0x1638fc, [C1 (Z_to_bv 8 1)])
  ; (0x163c20, [C1 (Z_to_bv 8 0)])
  ; (0xca798, [C8 (Z_to_bv 64 0xc1aa8)])
  ; (0x1639a6, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; (0xc96e0, [C8 (Z_to_bv 64 0xc8970)])
  ; (0xc8970, [C8 (Z_to_bv 64 0xcd128)])
  ; (0xca7b8, [C8 (Z_to_bv 64 0xc727c)])
  ; (0xca790, [C8 (Z_to_bv 64 0xc23d8)])
  ; (0xca7a8, [C8 (Z_to_bv 64 0xba714)])
  ; (0x1639a5, [C1 (Z_to_bv 8 1)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b6c, 10)
  ; (0x147d0, 4)
  ; (0x1585c, 17)
  ; (0x15840, 128)
  ; (0x19773, 33)
  ; (0x1d869, 21)
  ; (0x1d87e, 23)
  ; (0x1fa00, 128)
  ; (0x207d4, 7)
  ; (0x26780, 16)
  ; (0x5f43c0, 16)
  ; (0xc8968, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc bsegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xca7b0, 0xca7c8); (0xcf630, 0xcf638); (0xca828, 0xca830); (0xca810, 0xca818); (0xd15c0, 0xd15c8); (0x1638f2, 0x1638f3);
    (0xc82d0, 0xc82e0); (0xc8968, 0xc8970); (0xc8a40, 0xc8a50); (0xc96d0, 0xc96e0); (0xc96f0, 0xc9700); (0xc9730, 0xc9740);
    (0xca770, 0xca778); (0xca7d8, 0xca7f0); (0xcf590, 0xcf594); (0x1638fc, 0x1638fd); (0x163c20, 0x163c21);
    (0xca798, 0xca7a0); (0x1639a6, 0x1639a8); (0xc96e0, 0xc96e8); (0xc8970, 0xc8978); (0xca790, 0xca798); (0xca7a8, 0xca7b0); (0x1639a5, 0x1639a6) ].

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
