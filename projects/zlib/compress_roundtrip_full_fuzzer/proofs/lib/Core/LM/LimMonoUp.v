(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimMonoUp —                   (LimMono route (b): the no-mremap premise at the LARGER limit).  NEW.
    LM/LimTableQ.lim_mono_q asks run_no_mremap at L1, the smaller limit.  The graded ASan row's source limit is
    SanitizerBudgets' 2 GiB, below the plain kit's LIM2, and unit-d's rt_no_mremap holds at every lim >= LIM2.  So:
    - [star_fwd_up]: from a start never budget-refused at L1, every L1-reachable configuration c has its lift reachable
      at L2, and Q216 holds at c, given Q216 at every L2-reachable configuration (Q216 reads only the machine state,
      which the lift keeps; the forward step needs Q216 only at the current configuration);
    - [lim_mono_q_up]: lim_mono_q with run_no_mremap asked at L2 instead of L1. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStepQ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableQ.
Import ListNotations.
Open Scope Z_scope.

Section Up.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.
Variable L2 : Z.

Theorem star_fwd_up : forall c0 tr c, star_cfg segs cfg c0 tr c ->
  (forall tr' c', star_cfg segs cfg c0 tr' c' -> ~ budget_refused_at segs c') ->
  vm_limit (m_vmmaps (cfg_model c0)) <= L2 ->
  (forall tr2 c2, star_cfg segs cfg (lift L2 c0) tr2 c2 -> QC segs Q216 c2) ->
  star_cfg segs cfg (lift L2 c0) tr (lift L2 c) /\ QC segs Q216 c.
Proof.
  intros c0 tr c H. induction H as [cc|c1 evs c2 tr c3 S St IH]; intros HN HL HQ.
  - split; [apply star_cfg_refl|]. exact (HQ [] (lift L2 cc) (star_cfg_refl segs cfg (lift L2 cc))).
  - assert (HQ1 : QC segs Q216 c1) by exact (HQ [] (lift L2 c1) (star_cfg_refl segs cfg (lift L2 c1))).
    pose proof (step_fwdQ segs cfg L2 Q216 (SF_dispQ L2) (SB_dispQ L2) SP_dispQ c1 evs (SNext c2)
                  (HN [] c1 (star_cfg_refl segs cfg c1)) HQ1 HL S) as S2.
    cbn [lift_to] in S2.
    destruct IH as (St2 & HQ3).
    + intros tr' c' St'. exact (HN (evs ++ tr') c' (star_cfg_step segs cfg c1 evs c2 tr' c' S St')).
    + rewrite (step_limit segs cfg SP_dispQ c1 evs c2 S). exact HL.
    + intros tr2 c' St'. exact (HQ (evs ++ tr2) c' (star_cfg_step segs cfg (lift L2 c1) evs (lift L2 c2) tr2 c' S2 St')).
    + split; [exact (star_cfg_step segs cfg (lift L2 c1) evs (lift L2 c2) tr (lift L2 c3) S2 St2) | exact HQ3].
Qed.
End Up.

(** LimMono, route (b), the premise at the larger limit *)
Theorem lim_mono_q_up : forall cfg img en inp L1 L2, L1 <= L2 ->
  ~ run_scfg_budget_refused cfg img L1 en inp -> run_no_mremap cfg img L2 en inp ->
  behavior_equiv (run_scfg cfg img L1 en inp) (run_scfg cfg img L2 en inp).
Proof.
  intros cfg [segs pc ph] [sp brk0 mbase rnd] inp L1 L2 HL12 HNR HNM.
  apply (lim_mono_q cfg (mkImage segs pc ph) (mkEntry sp brk0 mbase rnd) inp L1 L2 HL12 HNR).
  cbn [run_no_mremap run_scfg_budget_refused] in *. cbv zeta in *.
  (*         (lps         ): the run steps over run_segments (the image's segments and the vDSO pages) *)
  set (vs := run_segments segs inp sp mbase) in *.
  set (c0 := init_config vs pc ph sp brk0 mbase rnd L1 inp) in *.
  intros tr c x8 St Hs.
  assert (HN : forall tr' c', star_cfg vs cfg c0 tr' c' -> ~ budget_refused_at vs c').
  { intros tr' c' St' Hb. apply HNR. exists tr', c'. split; [exact St'| exact Hb]. }
  assert (HQ : forall tr2 c2, star_cfg vs cfg (lift L2 c0) tr2 c2 -> QC vs Q216 c2).
  { (*         (lps         ): QC's vDSO half, a vDSO number is never 216 (LimTableQ.vdso_q216) *)
    intros tr2 c2 St2. split; [intros y Hy; exact (HNM tr2 c2 y St2 Hy)|].
    intros fn n _ Hn. exact (vdso_q216 vs fn n (cfg_ms c2) (cfg_model c2) Hn). }
  destruct (star_fwd_up vs cfg L2 c0 tr c St HN HL12 HQ) as (_ & HQc).
  exact (proj1 HQc x8 Hs).
Qed.
