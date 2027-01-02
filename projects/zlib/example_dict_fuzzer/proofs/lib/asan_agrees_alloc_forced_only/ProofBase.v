(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/ProofBase.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 3 of its 24 lines of code are new or changed and 41 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/ProofBase.v, with its module paths and fuzz target names changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel Obligations.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog ModelInv ProgDetIface ProgDet ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_ubsan.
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
    valid_entry (mkImage usegs Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs) (the_prog usegs ustage inp en) (epost the_post)
         (ms0 usegs Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs en inp).

Definition noenomem_P_stmt : Prop := prog_no_enomem_stmt psegs pstage SrcP.M.init_pc SrcP.M.phdrs source_alloc_limit.
Definition noenomem_U_stmt : Prop := prog_no_enomem_stmt usegs ustage Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs target_alloc_limit.

