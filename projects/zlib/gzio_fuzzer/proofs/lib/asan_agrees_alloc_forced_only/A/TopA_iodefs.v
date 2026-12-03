(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_implementations/proofs/lib/A/TopA_iodefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 7 of its 68 lines of code are new or changed and 86 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/TopA_iodefs.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xc7e90, [C8 (Z_to_bv 64 0xc4940)]); (0xc7ea0, [C8 (Z_to_bv 64 0xbb738)])
  ; (0xccd30, [C8 (Z_to_bv 64 0)])
  ; (0xc7f08, [C8 (Z_to_bv 64 0xbb1cc)])
  ; (0xc7ef0, [C8 (Z_to_bv 64 0xc4854)])
  ; (0xcecc0, [C8 (Z_to_bv 64 0xcecc8)])
  ; (0x160ff2, [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xc59c8, [C8 (Z_to_bv 64 0x87584); C8 (Z_to_bv 64 0x3592c)])
  ; (0xc6048, [C8 (Z_to_bv 64 0xca718)])
  ; (0xc6120, [C8 (Z_to_bv 64 0xb5850); C8 (Z_to_bv 64 0)])
  ; (0xc6db0, [C8 (Z_to_bv 64 0xc6048); C8 (Z_to_bv 64 0)])
  ; (0xc6dd0, [C8 (Z_to_bv 64 0xcaa10); C8 (Z_to_bv 64 0xcbd90)])
  ; (0xc6e10, [C8 (Z_to_bv 64 0xc59d8); C8 (Z_to_bv 64 0xc59c8)])
  ; (0xc7e50, [C8 (Z_to_bv 64 0xc7e50)])
  ; (0xc7eb8, [C8 (Z_to_bv 64 0xbeb20); C8 (Z_to_bv 64 0xbba10); C8 (Z_to_bv 64 0xbeb3c)])
  ; (0xccc90, [C4 (Z_to_bv 64 1)])
  ; (0x160ffc, [C1 (Z_to_bv 8 1)])
  ; (0x161320, [C1 (Z_to_bv 8 0)])
  ; (0xc7e78, [C8 (Z_to_bv 64 0xbf1a0)])
  ; (0x1610a6, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; (0xc6dc0, [C8 (Z_to_bv 64 0xc6050)])
  ; (0xc6050, [C8 (Z_to_bv 64 0xca808)])
  ; (0xc7e98, [C8 (Z_to_bv 64 0xc4974)])
  ; (0xc7e70, [C8 (Z_to_bv 64 0xbfad0)])
  ; (0xc7e88, [C8 (Z_to_bv 64 0xb7e0c)])
  ; (0x1610a5, [C1 (Z_to_bv 8 1)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b6c, 10)
  ; (0x147d0, 4)
  ; (0x1585c, 17)
  ; (0x15840, 128)
  ; (0x1974b, 33)
  ; (0x1d841, 21)
  ; (0x1d856, 23)
  ; (0x1fa00, 128)
  ; (0x207d2, 7)
  ; (0x26780, 16)
  ; (0x5f1ac0, 16)
  ; (0xc6048, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xc7e90, 0xc7ea8); (0xccd30, 0xccd38); (0xc7f08, 0xc7f10); (0xc7ef0, 0xc7ef8); (0xcecc0, 0xcecc8); (0x160ff2, 0x160ff3);
    (0xc59c8, 0xc59d8); (0xc6048, 0xc6050); (0xc6120, 0xc6130); (0xc6db0, 0xc6dc0); (0xc6dd0, 0xc6de0); (0xc6e10, 0xc6e20);
    (0xc7e50, 0xc7e58); (0xc7eb8, 0xc7ed0); (0xccc90, 0xccc94); (0x160ffc, 0x160ffd); (0x161320, 0x161321);
    (0xc7e78, 0xc7e80); (0x1610a6, 0x1610a8); (0xc6dc0, 0xc6dc8); (0xc6050, 0xc6058); (0xc7e70, 0xc7e78); (0xc7e88, 0xc7e90); (0x1610a5, 0x1610a6) ].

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
