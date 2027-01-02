(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7MemsetMachine.v, SHA-256
   aab1117a7b50d49b767d43ea776b330f12c1026409904c0b58118a411a8e5dc6; stated over the image's own segments in place of
   one run's; names of files that are joined now; lemmas name the section variables that they use. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7MemsetMachine.v, SHA-256
   8df1a4b46e64cd76d196b5ad913f651fe63ce2b4bef81bac3d9e81f697645df1; with the module paths of this target. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World.TgtO_zlib_uncompress3_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanStartupPlanAndStates. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.
  Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7Adler_codeAndU7_code_21000_21d00.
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

Abbreviation SEGS := TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments.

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
