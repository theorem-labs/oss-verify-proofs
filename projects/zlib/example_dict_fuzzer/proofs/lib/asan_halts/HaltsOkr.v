(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RzMustExit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Prog Canon CanonExit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevelA TopHaltsA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Import ListNotations.
Open Scope Z_scope.

Definition okr_codes (S : list word) : Prop := In (Z_to_bv 64 0) S /\ In (Z_to_bv 64 2) S.

Lemma canonT_exits_in_okr : forall S, okr_codes S -> forall argv fs, exits_in S (canonT argv fs).
Proof.
  intros S [H0 H2] argv fs tr code f (ct & Hct & Hp) Hin.
  destruct (ct_events_cases fs ct _ (is_prefix_In _ _ _ Hp Hin)) as [(f' & b & E) | E]; [discriminate E|].
  injection E as Ec Ef. subst code.
  assert (Hc : ct_code ct = 0 \/ ct_code ct = 2).
  { destruct Hct as [Hct|[Hct|[]]]; subst ct; apply ctrace_of_code. }
  destruct Hc as [Hz|Hz]; rewrite Hz; assumption.
Qed.

Corollary realizes_canonT_halts_okr : forall S, okr_codes S ->
  forall segs pc ph sp brk0 mbase rnd lim inp argv fs,
  realizes (run_segments segs inp sp mbase)
    (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lim inp) (canonT argv fs) ->
  must_exit_in_scfg FOCore.alloc_forced_cfg S (mkImage segs pc ph) lim (mkEntry sp brk0 mbase rnd) inp.
Proof.
  intros S HS segs pc ph sp brk0 mbase rnd lim inp argv fs H.
  exact (realizes_must_exit_in segs S pc ph sp brk0 mbase rnd lim inp _ H
           (canonT_no_kill argv fs) (canonT_exits_in_okr S HS argv fs)).
Qed.

Theorem halts_of_S3r_okr : forall S, okr_codes S ->
  forall (tsegs : list Segment) (tpc : N) (tph : PhdrInfo) (lim : Z),
  S3r_stmt tsegs tpc tph lim ->
  forall en inp,
    valid_entry (mkImage tsegs tpc tph) en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg S (mkImage tsegs tpc tph) lim en inp.
Proof.
  intros S HS tsegs tpc tph lim H3 en inp He Hi. pose proof (H3 en inp He Hi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in Hr.
  exact (realizes_canonT_halts_okr S HS tsegs tpc tph sp brk mb rnd lim inp _ _ (realizes_of_srealizes _ _ _ Hr)).
Qed.
