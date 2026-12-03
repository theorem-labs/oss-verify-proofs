(* SPDX-License-Identifier: MIT *)
(** * HaltsS3rOkr: [TopHaltsA.halts_of_S3r] with the exit set narrowed to [Exits.ok_or_refused]

    From a realization of the canonical trace set at budget [lim] ([TopHaltsA.S3r_stmt]), halting on the filtered
    run with exit status 0 or 2, read through [HaltsOkr.realizes_canonT_halts_okr] under the no-check-failure
    premise [TargetSafeR.NoCkFail]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import TopLevelA TopHaltsA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts Require Import HaltsOkr.
Import ListNotations.
Open Scope Z_scope.

Theorem halts_of_S3r_okr : TargetSafeR.NoCkFail -> forall (tsegs : list Segment) (tpc : N) (tph : PhdrInfo) (lim : Z),
  S3r_stmt tsegs tpc tph lim ->
  forall en inp,
    valid_entry (mkImage tsegs tpc tph) en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused (mkImage tsegs tpc tph) lim en inp.
Proof.
  intros NOCK tsegs tpc tph lim HS en inp He Hi. pose proof (HS en inp He Hi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in Hr.
  exact (realizes_canonT_halts_okr NOCK tsegs tpc tph sp brk mb rnd lim inp _ _ (realizes_of_srealizes _ _ _ Hr)).
Qed.
