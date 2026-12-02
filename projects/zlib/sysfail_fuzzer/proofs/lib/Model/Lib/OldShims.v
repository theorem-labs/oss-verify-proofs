(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate OldShims to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Lib/Nodes.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
Local Open Scope Z_scope.

Definition alloc_ceiling : Z := sp_window_hi - stack_max_size.
Definition alloc_ceiling_lo : Z := sp_window_lo - stack_max_size.

Lemma alloc_ceiling_val : alloc_ceiling = 0x7fffff800000.
Proof. reflexivity. Qed.

Lemma alloc_ceiling_lo_val : alloc_ceiling_lo = 0x7fff7f800000.
Proof. reflexivity. Qed.

Lemma bv_eqb_sym : forall {n} (a b : bv n), bv_eqb a b = bv_eqb b a.
Proof. intros n a b. unfold bv_eqb. apply Z.eqb_sym. Qed.
