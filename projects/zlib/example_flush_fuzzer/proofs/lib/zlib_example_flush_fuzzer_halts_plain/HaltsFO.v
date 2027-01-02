(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2027-01: files of example_flush_fuzzer_ubsan are loaded in place of their namesakes in
   zlib_example_flush_fuzzer_halts_plain; comments are brought up to date. *)
(** * HaltsFO: example_flush_fuzzer's plain build halts, over the filtered run

    The tree facts ([ZTopC.plain_tree_okC]) give the forced-only core through [HaltsTopFO.halts_core_of_trees]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import TopLevel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain Require Import HaltsTopFO.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import ZTopC.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import ImgFacts.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import ExFlushIface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import ModelInvC.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ITree.Exc.
Open Scope Z_scope.

Section Halts.
Variable FM : flush_model.
Variable FK : fkit.

Theorem zc_halts_plain_core :
  plain_implC_stmt FM ->
  halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes (mkImage psegs p_init_pc p_phdrs).
Proof.
  intros HP.
  apply (halts_core_of_trees psegs p_init_pc p_phdrs (tP FM)
           (epost (fun (_ : unit) (_ : machine_state) => True)) AnyExit.codes nexit_any_exit_fo).
  intros en inp Hve Hvi.
  exact (plain_tree_okC FM FK HP source_alloc_limit lim_p en inp Hve (valid_input_either_of_valid_input _ Hvi)).
Qed.

End Halts.
