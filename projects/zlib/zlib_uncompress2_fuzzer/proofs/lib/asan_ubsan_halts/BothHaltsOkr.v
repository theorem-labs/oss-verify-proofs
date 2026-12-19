(* SPDX-License-Identifier: MIT *)
(** * asan_ubsan_halts.BothHaltsOkr: the ASan+UBSan build halts with status 0 or 2

    [BothMain] of [asan_ubsan_halts_any_exit] proves halting with any exit status from one walk: [both_sideC_main], lifted to the run's
    first configuration by [both_side_srz_lim], realizes the trace family [ZTopC.TAC] (the plain program's tree at the plain
    entry [toP en]).  Here the same walk, at [source_alloc_limit], with the exit set [Exits.ok_or_refused]:
    every trace of that family is a trace of the plain build's tree ([EquivPA.equiv_PP_D]), so a trace of the
    plain build's run ([ZTopC.plain_side_okC]), and every exit of the plain build's run has status 0 or 2
    ([asan_halts.PlainOkrTraces.plain_traces_okr]); no trace of the family ends in a kill
    ([TopLevel.tree_traces_no_kill]).  In [asan_ubsan_halts.BothHaltsOkrCore], [asan_ubsan_halts.HaltsC.halts_of_srealizes_C]
    turns this into the halting core, and the forced-only row at the shipped budget is read off the core by
    monotonicity in the configuration, as the library's own any-exit row is. *)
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

Local Notation OKR := OSSVerify.Core.Shapes.Exits.ok_or_refused.
Local Notation ends_in_A := OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeHaltsA.ends_in.
Local Notation lim_p_A := OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.ImgFacts.lim_p.
Local Notation plain_closed_A := OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain.PlainClosed.plain_implC_closed.
Local Notation impl_u2_A := OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AMain_u2closed.both_implC_u2.

(** Every trace of [TAC source_alloc_limit] that ends in an exit carries status 0 or 2, and none ends in a kill. *)
Lemma tac_ends_okr : forall en inp,
  valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input inp ->
  ends_in_A OKR (TAC source_alloc_limit inp en).
Proof.
  intros en inp Hv Hvi.
  pose proof (valid_input_either_of_valid_input inp Hvi) as Hie.
  pose proof (toP_valid _ _ _ en inp Hv) as HvP.
  split.
  - intros tr code fs H.
    pose proof (proj2 (equiv_PP_D source_alloc_limit lim_p_A (DP inp (toP en)) D0 PREAD_STAGE PREAD_STAGE
                         (toP en) (toP en) inp HvP HvP Hie (tr ++ [ExitEv code fs])) H) as H1.
    destruct (plain_side_okC plain_closed_A source_alloc_limit lim_p_A (toP en) inp HvP Hie) as [Hside _].
    pose proof (proj2 (Hside (tr ++ [ExitEv code fs])) H1) as H2.
    exact (OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_halts.PlainOkrTraces.plain_traces_okr
             (toP en) inp HvP Hvi tr code fs (run_scfg_sub_traces _ _ _ _ _ _ H2)).
  - intros tr sig fs H. unfold TAC in H.
    apply (tree_traces_no_kill _ _ _ H sig fs). apply in_or_app. right. left. reflexivity.
Qed.
