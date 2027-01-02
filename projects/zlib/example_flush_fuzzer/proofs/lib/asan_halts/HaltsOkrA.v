(* SPDX-License-Identifier: MIT *)
(** * HaltsOkrA: the canonical trace set of the ASan-family halting chain exits only with status 0 or 2.

    [TopHaltsA.halts_of_S3r] reads halting off a realization of the canonical trace set [Canon.canonT], through
    [RzMustExit.realizes_must_exit_in] with the exit set [AnyExit.codes].  Every canonical trace ends with the exit
    status [ct_code] of [Canon.ctrace_of]: 2 on a refused argument, open, read or header, and 0 after the harness
    calls ([Canon.harness_exit] is [None] for this harness, so the third status of [CanonExit.ctrace_of_code] never
    occurs).  So the same realization gives the exit set [Exits.ok_or_refused]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RzMustExit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Prog Canon CanonExit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevelA TopHaltsA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma ctrace_of_code_okr : forall argv fs ok,
  ct_code (ctrace_of argv fs ok) = 0 \/ ct_code (ctrace_of argv fs ok) = 2.
Proof.
  intros argv fs ok. unfold ctrace_of, file_trace, harness_exit. cbv beta iota zeta.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b; cbv beta iota zeta
         | |- context [open_class ?p ?f] => destruct (open_class p f); cbv beta iota zeta
         end; cbn [ct_code mkCT]; auto.
Qed.

Lemma canonT_exits_in_okr : forall argv fs,
  OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.RzMustExit.exits_in
    OSSVerify.Core.Shapes.Exits.ok_or_refused (canonT argv fs).
Proof.
  intros argv fs. unfold OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.RzMustExit.exits_in.
  intros tr code f Htr Hex. unfold canonT in Htr. destruct Htr as [ct [Hin Hp]].
  pose proof (is_prefix_In tr (ct_events fs ct) (ExitEv code f) Hp Hex) as Hev.
  destruct (ct_events_cases fs ct (ExitEv code f) Hev) as [[f' [b Heq]] | Heq]; [discriminate Heq |].
  injection Heq as Hc Hf. subst code.
  assert (Hcode : ct_code ct = 0 \/ ct_code ct = 2).
  { unfold canon_traces in Hin. cbn [In] in Hin.
    destruct Hin as [Hct | [Hct | []]]; subst ct; apply ctrace_of_code_okr. }
  unfold OSSVerify.Core.Shapes.Exits.ok_or_refused.
  destruct Hcode as [Hz | Hz]; rewrite Hz; cbn [In]; [left | right; left]; reflexivity.
Qed.

Corollary realizes_canonT_halts_okr : forall segs pc ph sp brk0 mbase rnd lim inp argv fs,
  realizes (run_segments segs inp sp mbase)
    (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lim inp) (canonT argv fs) ->
  must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused (mkImage segs pc ph) lim
    (mkEntry sp brk0 mbase rnd) inp.
Proof.
  intros segs pc ph sp brk0 mbase rnd lim inp argv fs H.
  exact (realizes_must_exit_in segs OSSVerify.Core.Shapes.Exits.ok_or_refused pc ph sp brk0 mbase rnd lim inp _ H
           (canonT_no_kill argv fs) (canonT_exits_in_okr argv fs)).
Qed.

(** [TopHaltsA.halts_of_S3r] with the exit set [Exits.ok_or_refused]. *)
Theorem halts_of_S3r_okr : forall (tsegs : list Segment) (tpc : N) (tph : PhdrInfo) (lim : Z),
  S3r_stmt tsegs tpc tph lim ->
  forall en inp,
    valid_entry (mkImage tsegs tpc tph) en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused (mkImage tsegs tpc tph) lim en inp.
Proof.
  intros tsegs tpc tph lim HS en inp He Hi. pose proof (HS en inp He Hi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in Hr.
  exact (realizes_canonT_halts_okr tsegs tpc tph sp brk mb rnd lim inp _ _ (realizes_of_srealizes _ _ _ Hr)).
Qed.
