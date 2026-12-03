(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv Image.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import TopLevel Obligations.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prog ModelInv ProgDetIface ProgDet ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_flush_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Definition impl_P_stmt : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage psegs SrcP.M.init_pc SrcP.M.phdrs) en inp ->
    valid_input inp ->
    impl psegs (at_node psegs) (the_prog psegs pstage inp en) (epost the_post)
         (ms0 psegs SrcP.M.init_pc SrcP.M.phdrs en inp).

Definition impl_U_stmt : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage usegs Tgt_example_flush_fuzzer_ubsan.M.init_pc Tgt_example_flush_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs) (the_prog usegs ustage inp en) (epost the_post)
         (ms0 usegs Tgt_example_flush_fuzzer_ubsan.M.init_pc Tgt_example_flush_fuzzer_ubsan.M.phdrs en inp).

Definition noenomem_P_stmt : Prop := prog_no_enomem_stmt psegs pstage SrcP.M.init_pc SrcP.M.phdrs source_alloc_limit.
Definition noenomem_U_stmt : Prop := prog_no_enomem_stmt usegs ustage Tgt_example_flush_fuzzer_ubsan.M.init_pc Tgt_example_flush_fuzzer_ubsan.M.phdrs target_alloc_limit.

