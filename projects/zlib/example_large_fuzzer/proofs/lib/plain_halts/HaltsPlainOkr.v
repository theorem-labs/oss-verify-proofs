(* SPDX-License-Identifier: MIT *)
(** * HaltsPlainOkr: the plain build halts with status 0 or 2

    [HaltsFO.halts_plain_core] (the node-tree walk) gives halting with any status; [TopLevelA.P_canon] gives the
    plain run's observable traces equal to the canonical trace set, whose every trace exits 0 or 2
    ([CanonExit.ctrace_of_code]).  [MustExitNarrow.must_exit_in_scfg_narrow] puts the two together. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RzMustExit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon CanonExit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require HaltsFO TopLevelA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require Spec.ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.plain_halts Require Import MustExitNarrow.
Import ListNotations.
Open Scope Z_scope.

Lemma canonT_exits_in_okr_p : forall argv fs,
  OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.RzMustExit.exits_in OSSVerify.Core.Shapes.Exits.ok_or_refused (canonT argv fs).
Proof.
  intros argv fs. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.RzMustExit.exits_in.
  intros tr code f Htr Hex. unfold canonT in Htr. destruct Htr as [ct [Hin Hp]].
  pose proof (is_prefix_In tr (ct_events fs ct) (ExitEv code f) Hp Hex) as Hev.
  destruct (ct_events_cases fs ct (ExitEv code f) Hev) as [[f' [b Heq]] | Heq]; [discriminate Heq |].
  injection Heq as Hc Hf. subst code.
  assert (Hcode : ct_code ct = 0 \/ ct_code ct = 2).
  { unfold canon_traces in Hin. cbn [In] in Hin.
    destruct Hin as [Hct | [Hct | []]]; subst ct; apply ctrace_of_code. }
  unfold OSSVerify.Core.Shapes.Exits.ok_or_refused.
  destruct Hcode as [Hz | Hz]; rewrite Hz; cbn [In]; [left | right; left]; reflexivity.
Qed.

Definition img : Image :=
  mkImage Src_zlib_example_large_fuzzer_repro.M.loaded_segments Src_zlib_example_large_fuzzer_repro.M.init_pc
          Src_zlib_example_large_fuzzer_repro.M.phdrs.

Theorem halts_plain_okr_core : halts_core alloc_forced_cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof.
  intros en inp He Hi.
  apply (must_exit_in_scfg_narrow _ AnyExit.codes).
  - exact (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.HaltsFO.halts_plain_core en inp He Hi).
  - intros tr code fs Htr.
    destruct (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.TopLevelA.P_canon
                (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P.Impl_closed.impl_P_of_zlib (fun CE => @OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P.Zlib_closed.zR CE)
                   OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P.Zlib_closed.zlib_closed_all)
                OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.ProgNoEnomem.prog_no_enomem_P en inp He Hi) as [Heq _].
    pose proof (proj1 (Heq (tr ++ [ExitEv code fs])) Htr) as Hc.
    exact (canonT_exits_in_okr_p _ _ (tr ++ [ExitEv code fs]) code fs Hc
             (in_or_app tr [ExitEv code fs] (ExitEv code fs) (or_intror (or_introl eq_refl)))).
Qed.

Theorem halts_plain_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_plain_okr_core).
Qed.
