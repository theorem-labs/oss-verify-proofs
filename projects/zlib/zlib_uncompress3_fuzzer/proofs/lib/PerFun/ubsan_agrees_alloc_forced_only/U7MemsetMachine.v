(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U7MemsetMachine.v, SHA-256
   948f3888ea424f74b9bc2932988898872c98f081308dec7c44bdff9781e3ccf9; stated over the image's own segments in place of
   one run's; names of files that are joined now; lemmas name the section variables that they use. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U7MemsetMachine.v, SHA-256
   0e1982e15df88547d47c38326acea76af5e670ab1449520fc0ed7fb75a9a7dad; with the module paths of this target. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World.Tgt_zlib_uncompress3_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanStartupPlanAndStates. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.U7Adler_codeAndU7_code_21000_21d00.
Import U7Adler_codeAndU7_code_21000_21d00.U7_code_21000_21d00.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance Common.PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.L10WalkAndFuzzMemBytes.
Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.StepTac.chain_step
  ::= L10WalkAndFuzzMemBytes.L10Walk.l10_chain_step.
Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.ok_sub
  Hok ::=
  L10WalkAndFuzzMemBytes.L10Walk.l10_peel; StoreOkAnd2More.StoreOk.store_ok_peel; eapply
    StoreOkAnd2More.StoreOk.store_ok_sub; [ | exact Hok | | ];
  rewrite ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.length_N_to_le_bytes, ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.ZStores.length_zeros; OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.unorm; Stdlib.micromega.Lia.lia.

Abbreviation SEGS := Tgt_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition memset_clob : list reg := [11; 12; 13; 14; 15; 16]%list.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.StepTac.chain_step
  ::= L10WalkAndFuzzMemBytes.L10Walk.l10_chain_step_kit.
Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.ok_sub
  Hok ::=
  StoreOkAnd2More.StoreOk.store_ok_peel; eapply StoreOkAnd2More.StoreOk.store_ok_sub; [ | exact Hok | | ];
  rewrite ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.length_N_to_le_bytes, ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.ZStores.length_zeros; OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.unorm; Stdlib.micromega.Lia.lia.
