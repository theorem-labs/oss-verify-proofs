(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimHaltsUp —                   (LimMono route (b) for a HALTS row).  NEW.
    A halts row states MustExit.must_exit_in_scfg, an INDUCTIVE predicate over the step relation
    (must_exit_in_at_cfg: halted with an allowed code, or running, stepping, never to SError, every successor in it).
    It is not a field of [behavior], so LM/LimMonoUp.lim_mono_q_up's behavior_equiv does not carry it from one limit
    to another.  This text carries it DOWN, from the larger limit L2 to the smaller L1, by the same lockstep
    (LM/LimStepQ.step_fwdQ / step_bwdQ) that LM/LimMonoQ.ate_bwdQ uses for all_traces_error_cfg:
    - [must_exit_bwdQ]: must_exit at [lift L2 c] -> must_exit at c, from c never budget-refused and Q at every ecall;
    - [halts_mono_q_up]: the run form, with the premises lim_mono_q_up asks (no budget refusal at L1, no mremap at L2);
    - [halts_row_mono_up]: the row form: HaltsAllowed.halts_allowed_T_scfg_budgets cfg L1 S img from must_exit at L2
      and no-mremap at L2, each under the row's own three premises (valid_entry, valid_input, the L1 budget premise). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStepQ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMonoQ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableQ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMonoUp.
Import ListNotations.
Open Scope Z_scope.

Section HaltsQ.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.
Variable L2 : Z.
Variable Q : SyscallInput -> Model -> Prop.

Hypothesis SF : forall i m o, vm_limit (m_vmmaps m) <= L2 -> alloc_budget_refused_b i m = false ->
  syscall_spec i m o -> syscall_spec i (setlim L2 m) (setlim_o L2 o).
Hypothesis SBQ : forall i m o2, Q i m -> vm_limit (m_vmmaps m) <= L2 -> alloc_budget_refused_b i m = false ->
  syscall_spec i (setlim L2 m) o2 -> exists o1, syscall_spec i m o1 /\ o2 = setlim_o L2 o1.
Hypothesis SP : forall i m x m' evs, syscall_spec i m (Ok x m' evs) ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).

Theorem must_exit_bwdQ : forall S c2, must_exit_in_at_cfg cfg segs S c2 -> forall c, c2 = lift L2 c ->
  nbrq_from segs cfg Q c -> vm_limit (m_vmmaps (cfg_model c)) <= L2 -> must_exit_in_at_cfg cfg segs S c.
Proof using segs cfg L2 Q SF SBQ SP.
  intros S c2 H. induction H as [c2 code Hh Hin Hk | c2 Hh Hex Hne Hsucc IH]; intros c Ec HN HL; subst c2.
  - exact (must_exit_in_at_cfg_halted cfg segs S c code Hh Hin Hk).
  - pose proof (nbrq_here segs cfg Q c HN) as (HNc & HQc).
    apply must_exit_in_at_cfg_running.
    + exact Hh.
    + destruct Hex as (evs & to & S2). destruct c as [ms m]. unfold lift in S2. cbn [cfg_ms cfg_model] in *.
      destruct (step_bwdQ segs cfg L2 Q SF SBQ SP ms m evs to HNc HQc HL S2) as (r1 & S1 & _).
      exists evs, r1. exact S1.
    + intros evs Se. apply (Hne evs).
      exact (step_fwdQ segs cfg L2 Q SF SBQ SP c evs SError HNc HQc HL Se).
    + intros evs c' S'.
      apply (IH evs (lift L2 c') (step_fwdQ segs cfg L2 Q SF SBQ SP c evs (SNext c') HNc HQc HL S')
               c' eq_refl (nbrq_next segs cfg Q c evs c' HN S')).
      rewrite (step_limit segs cfg SP c evs c' S'). exact HL.
Qed.
End HaltsQ.

(** the run form: lim_mono_q_up's premises, for must_exit *)
Theorem halts_mono_q_up : forall cfg S img en inp L1 L2, L1 <= L2 ->
  ~ run_scfg_budget_refused cfg img L1 en inp -> run_no_mremap cfg img L2 en inp ->
  must_exit_in_scfg cfg S img L2 en inp -> must_exit_in_scfg cfg S img L1 en inp.
Proof.
  intros cfg S [segs pc ph] [sp brk0 mbase rnd] inp L1 L2 HL12 HNR HNM HME.
  cbn [run_no_mremap run_scfg_budget_refused must_exit_in_scfg] in *. cbv zeta in *.
  (*         (lps         ): the run steps over run_segments (the image's segments and the vDSO pages) *)
  set (vs := run_segments segs inp sp mbase) in *.
  set (c0 := init_config vs pc ph sp brk0 mbase rnd L1 inp) in *.
  change (init_config vs pc ph sp brk0 mbase rnd L2 inp) with (lift L2 c0) in HME.
  assert (HN0 : forall tr' c', star_cfg vs cfg c0 tr' c' -> ~ budget_refused_at vs c').
  { intros tr' c' St' Hb. apply HNR. exists tr', c'. split; [exact St'| exact Hb]. }
  assert (HQ : forall tr2 c2, star_cfg vs cfg (lift L2 c0) tr2 c2 -> QC vs Q216 c2).
  { (*         (lps         ): QC's vDSO half, a vDSO number is never 216 (LimTableQ.vdso_q216) *)
    intros tr2 c2 St2. split; [intros y Hy; exact (HNM tr2 c2 y St2 Hy)|].
    intros fn n _ Hn. exact (vdso_q216 vs fn n (cfg_ms c2) (cfg_model c2) Hn). }
  assert (HN : nbrq_from vs cfg Q216 c0).
  { intros tr c St. split; [exact (HN0 tr c St)|].
    exact (proj2 (star_fwd_up vs cfg L2 c0 tr c St HN0 HL12 HQ)). }
  exact (must_exit_bwdQ vs cfg L2 Q216 (SF_dispQ L2) (SB_dispQ L2) SP_dispQ S _ HME c0 eq_refl HN HL12).
Qed.

(** the row form: a halts row at L1 from must_exit and no-mremap at L2, each under the row's own premises *)
Theorem halts_row_mono_up : forall cfg S img L1 L2, L1 <= L2 ->
  (forall en inp, valid_entry img en inp -> valid_input inp -> source_within_budget_scfg cfg L1 img en inp ->
     run_no_mremap cfg img L2 en inp) ->
  (forall en inp, valid_entry img en inp -> valid_input inp -> source_within_budget_scfg cfg L1 img en inp ->
     must_exit_in_scfg cfg S img L2 en inp) ->
  halts_allowed_T_scfg_budgets cfg L1 S img.
Proof.
  intros cfg S img L1 L2 HL12 HNM HME en inp Hve Hvi Hsw.
  apply (halts_mono_q_up cfg S img en inp L1 L2 HL12 Hsw (HNM en inp Hve Hvi Hsw) (HME en inp Hve Hvi Hsw)).
Qed.
