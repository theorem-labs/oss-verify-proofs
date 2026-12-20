(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/BothMain.v and projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/BaseBothU2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67: theorem halts_bothC of BothMain.v as halts_both_okr_core, with the exit set Exits.ok_or_refused in place of AnyExit.codes, asan_ubsan_halts/HaltsC.v's halts_of_srealizes_C in place of halts_of_srealizes, the trace family TAC source_alloc_limit in place of TAC (2^31), both_sideC_main of the closed instances at source_alloc_limit, and tac_ends_okr of asan_ubsan_halts/BothHaltsOkr.v in place of tree_traces_ends_in_any; theorem halts_both_u2 of BaseBothU2.v as halts_both_okr, with Exits.ok_or_refused in place of AnyExit.codes and halts_both_okr_core in place of halts_both_u2_core. *)
(** * asan_ubsan_halts.BothHaltsOkrCore: the ASan+UBSan build halts with status 0 or 2, the halting core and the row

    The halting core [halts_both_okr_core] is the proof of [BothMain.halts_bothC] of [asan_ubsan_halts_any_exit] at
    [source_alloc_limit] with the exit set [Exits.ok_or_refused]: the walk [both_sideC_main], lifted to the run's
    first configuration by [both_side_srz_lim], realizes the trace family [ZTopC.TAC], and
    [asan_ubsan_halts.BothHaltsOkr.tac_ends_okr] shows that every exit of that family has status 0 or 2.  The
    forced-only row at the shipped budget, [halts_both_okr], is read off the core by monotonicity in the
    configuration, as [BaseBothU2.halts_both_u2] reads the library's own any-exit row. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import ZTopC.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF AcctCore TopLevelGen ITreeA NodesA ModelX SysStepF CTreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import HaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainExport MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad CMonad Prog ProgA ProgC ProgAC.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import EquivPA.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import AsanOK AsanHandoffBoth ModelOKC.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto CProto ATsafeMain.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ITreeALift.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import BothMain.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeHaltsA.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.ImgFacts.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain.PlainClosed.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AMain_u2closed.
From OSSVerify.Core Require Shapes.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_halts.HaltsC.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_halts.PlainOkrTraces.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_halts Require Import BothHaltsOkr.

Local Notation OKR := OSSVerify.Core.Shapes.Exits.ok_or_refused.
Local Notation lim_p_A := OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.ImgFacts.lim_p.
Local Notation plain_closed_A := OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain.PlainClosed.plain_implC_closed.
Local Notation impl_u2_A := OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AMain_u2closed.both_implC_u2.

Theorem halts_both_okr_core :
  halts_core alloc_forced_cfg source_alloc_limit OKR (mkImage bsegs b_init_pc b_phdrs).
Proof.
  apply (OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_halts.HaltsC.halts_of_srealizes_C bsegs b_init_pc b_phdrs OKR (TAC source_alloc_limit)).
  intros en inp Hv Hi. cbv zeta. split.
  - exact (both_side_srz_lim (TAC source_alloc_limit) source_alloc_limit (Z.le_refl _)
             (both_sideC_main plain_closed_A _ impl_u2_A source_alloc_limit lim_p_A) en inp Hv
             (valid_input_either_of_valid_input inp Hi)).
  - exact (tac_ends_okr en inp Hv Hi).
Qed.

(** The forced-only row at the shipped budget, read off the core by monotonicity in the configuration. *)
Theorem halts_both_okr :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OKR (mkImage bsegs b_init_pc b_phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_both_okr_core).
Qed.
