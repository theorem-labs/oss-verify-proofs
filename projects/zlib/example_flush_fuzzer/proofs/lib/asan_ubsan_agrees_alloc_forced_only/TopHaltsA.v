(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import RzMustExit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Prog Canon CanonExit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import TopLevelA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TargetSide.
Variables (tsegs : list Segment) (tpc : N) (tph : PhdrInfo).

Definition S3r_stmt (lim : Z) : Prop :=
  forall en inp,
    valid_entry (mkImage tsegs tpc tph) en inp -> valid_input inp ->
    srealizes (run_segments tsegs inp (en_sp en) (en_mmap_base en))
              (init_config (run_segments tsegs inp (en_sp en) (en_mmap_base en)) tpc tph
                           (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
              (canonT (argv_Z (in_argv inp)) (in_fs inp)).

Theorem halts_of_S3r : forall lim, S3r_stmt lim ->
  forall en inp,
    valid_entry (mkImage tsegs tpc tph) en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes (mkImage tsegs tpc tph) lim en inp.
Proof.
  intros lim HS en inp He Hi. pose proof (HS en inp He Hi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in Hr.
  exact (realizes_canonT_halts tsegs tpc tph sp brk mb rnd lim inp _ _ (realizes_of_srealizes _ _ _ Hr)).
Qed.

End TargetSide.
