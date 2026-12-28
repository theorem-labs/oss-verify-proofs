(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM0b.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/reac-repacer/fuzz_egress/proofs/lib/Reusable/YM0b.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 dda8ae32b814025d89cc1aadfd023041374155c5fe031c934949f5b1a845e758;
   its module paths are those of the shared proof library. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
Open Scope Z_scope.
Definition SRC_LIM_MIN : Z := 2 ^ 34.
Lemma SRC_LIM_MIN_le_source : SRC_LIM_MIN <= source_alloc_limit.
Proof. unfold SRC_LIM_MIN, source_alloc_limit. cbn. lia. Qed.
Lemma SRC_LIM_MIN_le_target : SRC_LIM_MIN <= target_alloc_limit.
Proof. unfold SRC_LIM_MIN, target_alloc_limit. cbn. lia. Qed.
Lemma SRC_LIM_MIN_le_shipped : SRC_LIM_MIN <= ShippedBudgets.lim_source.
Proof. exact SRC_LIM_MIN_le_source. Qed.
