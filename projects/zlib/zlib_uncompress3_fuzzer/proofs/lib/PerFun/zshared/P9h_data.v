(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v
   (lines 80-82, 84-87: lxor_4k_124, lor_even_1);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_bigw.v
   (lines 101-106: le4_swrap_succ);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_enframe.v
   (lines 292-309: land_m4096) at theorem-labs/oss-verify-proofs@07c9dc0b0c67: each lemma word for word under a
   p9_ name, outside any Section, and one new lemma (p9_land_ones_bv), for the walk files zshared/P9.v, P9b.v and
   P9c.v. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9h.v, SHA-256
   b1661830b94dff4bfd4e4d2cd9aa6d6fd1274e442ff97da404a5ee376eb87ec0; the items that hold data of zshared/P9h.v; names of
   files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P9h_data.v,
   SHA-256 f561da83d3fed758f450137ea8737c6d3df23ce9d9ae69df83c2aff6cd6c88be; with the module paths of this target. *)
(* 1 module: data of the program that stood in P10_generalAnd4More.P9h (P9h). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith micromega.Lia Bool.Bool.
From stdpp Require bitvector.definitions.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module P9h.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.bitvector.definitions
  asan_agrees_alloc_forced_only.Lib.LiaTuning.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma p9_lxor_4k_124 k : 3 <= k <= 12 -> Z.lxor (k * 4) 124 = 124 - 4 * k.
Proof using . ltac2:(PinC.pin_clear []). intros Hk. assert (H : k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k
  = 9 \/ k = 10 \/ k = 11 \/ k = 12) by lia.
  destruct H as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; reflexivity. Qed.
End P9h.
