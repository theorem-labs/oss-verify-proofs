(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/ASlot_M0.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 47 of its 64 lines of code are new or changed and 252 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/Spec/CanonExit.v of this fuzz target: the canonical-trace exit lemmas narrowed to statuses 0 and 2 under the no-check-failure premise. *)
(** * HaltsOkr: the halting statements of the ASan-family builds narrowed to the exit statuses 0 and 2

    The halting chain of the ASan-family builds reads halting off a realization of the canonical trace set
    ([CanonExit.realizes_canonT_halts], through [RzMustExit.realizes_must_exit_in] with
    [exits_in AnyExit.codes]).  A canonical trace exits with status 0 or 2, or with the harness's own
    check-failure status 77 when [Canon.harness_exit] holds a message; under
    [TargetSafeR.NoCkFail] the harness never takes that exit, so the same realization gives
    [exits_in Exits.ok_or_refused]: the statements below are the ones of [CanonExit] with that exit set and that
    premise.  The halting theorem over a realization at a budget, [TopHaltsA.halts_of_S3r] with this exit set,
    is in HaltsS3rOkr. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import RzMustExit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Prog Canon CanonExit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require ZHarnessC ZInstC TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
Import ListNotations.
Open Scope Z_scope.

Lemma file_trace_code_nock : TargetSafeR.NoCkFail -> forall data,
  ct_code (file_trace data) = 0 \/ ct_code (file_trace data) = 2.
Proof.
  intros NOCK data. unfold file_trace. cbv zeta.
  destruct (67108864 <=? zlength data); [right; reflexivity|].
  destruct (zlength data <? 6); [right; reflexivity|].
  destruct (zlength data <? 6 + cfg_len data); [right; reflexivity|].
  unfold harness_exit, ZHarnessC.harness_exitC.
  match goal with |- context [ZHarnessC.harness_outC ?z ?d] => destruct (ZHarnessC.harness_outC z d) eqn:E2 end;
    first [ (exfalso; exact (NOCK _ _ E2)) | (left; reflexivity) ].
Qed.

Lemma ctrace_of_code_nock : TargetSafeR.NoCkFail -> forall argv fs ok,
  ct_code (ctrace_of argv fs ok) = 0 \/ ct_code (ctrace_of argv fs ok) = 2.
Proof.
  intros NOCK argv fs ok. unfold ctrace_of. cbv zeta.
  destruct (negb (Z.of_nat (length argv) =? 2)); [right; reflexivity|].
  destruct (if ok then open_class (nth 1 argv []) fs else OCFail) as [| |data];
    [right; reflexivity|right; reflexivity|apply (file_trace_code_nock NOCK)].
Qed.

Lemma canonT_exits_in_okr : TargetSafeR.NoCkFail -> forall argv fs,
  OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.RzMustExit.exits_in OSSVerify.Core.Shapes.Exits.ok_or_refused (canonT argv fs).
Proof.
  intros NOCK argv fs. unfold OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.RzMustExit.exits_in.
  intros tr code f Htr Hex. unfold canonT in Htr. destruct Htr as [ct [Hin Hp]].
  pose proof (is_prefix_In tr (ct_events fs ct) (ExitEv code f) Hp Hex) as Hev.
  destruct (ct_events_cases fs ct (ExitEv code f) Hev) as [[f' [b Heq]] | Heq]; [discriminate Heq |].
  injection Heq as Hc Hf. subst code.
  assert (Hcode : ct_code ct = 0 \/ ct_code ct = 2).
  { unfold canon_traces in Hin. cbn [In] in Hin.
    destruct Hin as [Hct | [Hct | []]]; subst ct; apply (ctrace_of_code_nock NOCK). }
  unfold OSSVerify.Core.Shapes.Exits.ok_or_refused.
  destruct Hcode as [Hz | Hz]; rewrite Hz; cbn [In]; [left | right; left]; reflexivity.
Qed.

Corollary realizes_canonT_halts_okr : TargetSafeR.NoCkFail -> forall segs pc ph sp brk0 mbase rnd lim inp argv fs,
  realizes (run_segments segs inp sp mbase)
    (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lim inp) (canonT argv fs) ->
  must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused (mkImage segs pc ph) lim (mkEntry sp brk0 mbase rnd) inp.
Proof.
  intros NOCK segs pc ph sp brk0 mbase rnd lim inp argv fs H.
  exact (realizes_must_exit_in segs OSSVerify.Core.Shapes.Exits.ok_or_refused pc ph sp brk0 mbase rnd lim inp _ H
           (canonT_no_kill argv fs) (canonT_exits_in_okr NOCK argv fs)).
Qed.
