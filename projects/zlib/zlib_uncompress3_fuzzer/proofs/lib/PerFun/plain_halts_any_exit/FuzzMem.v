(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/plain_halts_any_exit/FuzzMem.v, SHA-256
   f0b84a47e2b2f0f91391f4590b4abfb6ae448c7a147f6ee6479c8838845e1713; only the library's path; names of files that are
   joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/plain_halts_any_exit/FuzzMem.v, SHA-256
   ab370a969272cf0c40f4e9d59c2024e0406dd66effee2b3380f4b668c27a8967; with the module paths of this target. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require PropExec StreamSimAnd8More
  RefMemcpyLib.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec StreamSimAnd8More.CatExec
  StreamSimAnd8More.StoreOk StreamSimAnd8More.Frame
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.RefMemcpyLib StreamSimAnd8More.Hoare.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section BYTES.
  Variable segs : list Segment.

  Definition byte_at (m : word -> option byte) (a : Z) : Z :=
    match rdn segs m (Z_to_bv 64 a) 1 with Some [b] => bv_unsigned b | _ => 0 end.

  Fixpoint bytes_at (m : word -> option byte) (a : Z) (n : nat) : list Z :=
    match n with
    | O => []
    | S n' => byte_at m a :: bytes_at m (a + 1) n'
    end.



  Lemma bytes_at_length : forall m n a, length (bytes_at m a n) = n.
  Proof. intros m n; induction n as [|n IH]; intros a; cbn; [reflexivity | now rewrite IH]. Qed.

  Lemma byte_at_range : forall m a, 0 <= byte_at m a < 256.
  Proof.
    intros m a. unfold byte_at.
    destruct (rdn segs m (Z_to_bv 64 a) 1) as [[|b [|]]|]; try lia.
    pose proof (u8_range b). lia.
  Qed.

  Lemma bytes_at_range : forall m n a, Forall (fun b => 0 <= b < 256) (bytes_at m a n).
  Proof.
    intros m n; induction n as [|n IH]; intros a; cbn; constructor; [apply byte_at_range | apply IH].
  Qed.



  Lemma byte_at_rdn : forall m a (b : byte),
    rdn segs m (Z_to_bv 64 a) 1 = Some [b] -> byte_at m a = bv_unsigned b.
  Proof. intros m a b H. unfold byte_at. now rewrite H. Qed.

End BYTES.

Arguments byte_at segs m a : simpl never.
