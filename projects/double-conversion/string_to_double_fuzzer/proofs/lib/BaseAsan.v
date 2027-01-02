(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by gabelogan195, 2026-11: made from this folder's AsanTop.v (the proof of asan_top_abort) and BaseUbsan.v (the proof of ubsan_base) at commit f92feaf8b7: the plain/ASan agreement stated as LPS's strong_universal_error_free_T, at LPS's own budgets and with neither a budget premise nor the abort reading, with the plain build's realization taken at RefLim.SrcLim (16 GiB) where AsanClosed takes SanLim, and shape_strong_equiv_efs in place of shape_strong_equiv_efs_abort; the bound and decidability theorems apply ConstAccept's lemmas to it, as ConstAccept does for the UBSan build. *)
(* Modified by Theorem Labs, 2027-01: ported to LPS c0dd863a as this folder's AsanTop.v (the proof of asan_top_abort) was: the launch's validity hypotheses, the reader, SIGPIPE and kernel facts of the valid input, and both walks lifted to the run's segment list with RomStable. *)
(** The plain and ASan builds agree on every input, judged as the input-set
    statements judge it: at 16 GiB for the plain build and 512 GiB for the
    ASan build, with no budget premise.  The plain build's realization of
    [Spec.spec] holds at every budget of 2 GiB or more, and the ASan build's
    is the one [asan_agrees] uses, so the two sides meet at the budgets these
    statements use.  So no input disagrees ([asan_bound_0]) and the constant
    classifier of [ConstAccept] decides the agreeing inputs
    ([asan_decidable]). *)

From Stdlib Require Import QArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Core Require Import Shapes.
Require OSSVerify.double_conversion.string_to_double_fuzzer.Images.
Require OSSVerify.double_conversion.string_to_double_fuzzer.Statements.
From OSSVerify.Proofs.double_conversion.string_to_double_fuzzer.lib Require Import
  ImgP ImgA ImgSame LibIface LxLib RefLim ShapeAlg SpinAlg Spec ShapeEFS
  LaLibAClosed AsanTop AsanObls AsanCertsAll.
From OSSVerify.Proofs.double_conversion.string_to_double_fuzzer.lib Require RefMainClosed ConstAccept.
From OSSVerify.Proofs.double_conversion.string_to_double_fuzzer.lib Require Import RomStable.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem asan_base : strong_universal_error_free_T image_P image_A.
Proof.
  intros [rsp rbrk rmb rrnd] [asp abrk amb arnd] inp Hens Hent Hvalid.
  pose proof (valid_input_va_size _ Hvalid) as Hsv48.
  pose proof (valid_input_launch _ Hvalid) as Hvl.
  pose proof (valid_input_channel_reader _ Hvalid) as Hcr.
  pose proof (valid_input_sigpipe_terminal _ Hvalid) as Hst.
  pose proof (valid_input_recorded_kernel _ Hvalid) as Hk.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hens. rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hent.
  destruct Hens as (Hrsp & Hrbrk & Hrmb & Hrfit & Hrlau). destruct Hent as (Hasp & Habrk & Hamb & Hafit & Halau).
  destruct Hvalid as (Hargv & Henvp & Hfs & _ & _ & [Huid Hgid] & _ & _ & Hhw & _).
  apply (shape_strong_equiv_efs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (spec (in_argv inp) (in_fs inp))).
  - eapply run_init; [reflexivity|].
    exact (RefMainClosed.ref_realizes_spec_closed (AL:=SrcLim) lib_P rsp rbrk rmb rrnd inp Hrsp Hrbrk Hrfit Hargv Henvp Hfs Hvl Hrlau Hcr).
  - eapply srun_init; [reflexivity|].
    exact (asan_side (asan_obls_of lib_A) asan_certs_all asp abrk amb arnd inp Hasp Habrk Hamb Hafit Hargv Henvp Huid Hhw Hsv48 Hcr Hst Hk Hvl Halau).
Qed.

Lemma asan_base_scfg :
  strong_universal_error_free_T_scfg Env.may_fail
    OSSVerify.double_conversion.string_to_double_fuzzer.Images.plain
    OSSVerify.double_conversion.string_to_double_fuzzer.Images.asan.
Proof. exact (proj2 (strong_universal_error_free_T_scfg_may_fail _ _) asan_base). Qed.

Theorem asan_bound_0 :
  OSSVerify.double_conversion.string_to_double_fuzzer.Statements.asan_disagrees_at_most 0.
Proof. exact (ConstAccept.disagrees_at_most_0 _ _ _ _ _ asan_base_scfg). Qed.

Theorem asan_decidable :
  OSSVerify.double_conversion.string_to_double_fuzzer.Statements.asan_agreement_decidable.
Proof. exact (ConstAccept.agreement_decidable_of_base _ _ _ asan_base_scfg). Qed.
