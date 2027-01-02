(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: byte_at and bytes_at moved here with their section's context, FuzzMem's Requires they use and its scopes, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzMem.v (lines 5-7, 9-11, 15-16, 18-25, 234, 236: byte_at, bytes_at), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PropExec.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Section BYTES.
  Variable segs : list Segment.

  Definition byte_at (m : word -> option byte) (a : Z) : Z :=
    match rdn segs m (Z_to_bv 64 a) 1 with Some [b] => bv_unsigned b | _ => 0 end.

  Fixpoint bytes_at (m : word -> option byte) (a : Z) (n : nat) : list Z :=
    match n with
    | O => []
    | S n' => byte_at m a :: bytes_at m (a + 1) n'
    end.
End BYTES.

Arguments byte_at segs m a : simpl never.
