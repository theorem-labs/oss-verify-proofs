(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimMonoQ —                   (LimMono with a GUARDED reverse).  NEW.
    LM/LimMono, with the reverse transport asked only where a predicate [Q] holds at the pending ecall
    (LM/LimStepQ.QC).  The run-level premise grows by one clause: every configuration reachable at L1 satisfies
    [QC] (with the old "never budget-refused" in [nbrq_from]).  [Q] is the route's choice (       note-armok79):
    "the vm_maps ledger is in the address space" (routes a / c) or "the syscall is not mremap" (route b). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStepQ.
Import ListNotations.
Open Scope Z_scope.

Section MonoQ.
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

(** "never budget-refused, and Q at every ecall, from c on" *)
Definition nbrq_from (c : config) : Prop :=
  forall tr c', star_cfg segs cfg c tr c' -> ~ budget_refused_at segs c' /\ QC segs Q c'.

Lemma nbrq_here : forall c, nbrq_from c -> ~ budget_refused_at segs c /\ QC segs Q c.
Proof. intros c H. exact (H [] c (star_cfg_refl segs cfg c)). Qed.

Lemma nbrq_next : forall c evs c', nbrq_from c -> sstep_cfg segs cfg c evs (SNext c') -> nbrq_from c'.
Proof. intros c evs c' H S tr c'' St. exact (H (evs ++ tr) c'' (star_cfg_step segs cfg c evs c' tr c'' S St)). Qed.

Lemma limit_starQ : forall c tr c', star_cfg segs cfg c tr c' ->
  vm_limit (m_vmmaps (cfg_model c')) = vm_limit (m_vmmaps (cfg_model c)).
Proof.
  intros c tr c' H. induction H as [c|c1 evs c2 tr c3 S St IH]; [reflexivity|].
  rewrite IH. exact (step_limit segs cfg SP c1 evs c2 S).
Qed.

Lemma star_cfg_trans_appQ : forall c1 t1 c2 t2 c3,
  star_cfg segs cfg c1 t1 c2 -> star_cfg segs cfg c2 t2 c3 -> star_cfg segs cfg c1 (t1 ++ t2) c3.
Proof.
  intros c1 t1 c2 t2 c3 H. induction H as [c|a evs b tr d S St IH]; intros H2; [exact H2|].
  rewrite <- app_assoc. exact (star_cfg_step segs cfg a evs b (tr ++ t2) c3 S (IH H2)).
Qed.

Lemma nbrq_star : forall c tr c', nbrq_from c -> star_cfg segs cfg c tr c' -> nbrq_from c'.
Proof. intros c tr c' HN St tr' c'' St'. exact (HN (tr ++ tr') c'' (star_cfg_trans_appQ _ _ _ _ _ St St')). Qed.

Theorem star_fwdQ : forall c tr c', star_cfg segs cfg c tr c' -> nbrq_from c -> vm_limit (m_vmmaps (cfg_model c)) <= L2 ->
  star_cfg segs cfg (lift L2 c) tr (lift L2 c').
Proof.
  intros c tr c' H. induction H as [c|c1 evs c2 tr c3 S St IH]; intros HN HL; [apply star_cfg_refl|].
  apply (star_cfg_step segs cfg (lift L2 c1) evs (lift L2 c2) tr (lift L2 c3)).
  - exact (step_fwdQ segs cfg L2 Q SF SBQ SP c1 evs (SNext c2) (proj1 (nbrq_here c1 HN)) (proj2 (nbrq_here c1 HN)) HL S).
  - apply IH; [exact (nbrq_next c1 evs c2 HN S)|]. rewrite (step_limit segs cfg SP c1 evs c2 S). exact HL.
Qed.

Theorem star_bwdQ : forall c2 tr c2', star_cfg segs cfg c2 tr c2' -> forall c, c2 = lift L2 c -> nbrq_from c ->
  vm_limit (m_vmmaps (cfg_model c)) <= L2 -> exists c', star_cfg segs cfg c tr c' /\ c2' = lift L2 c'.
Proof.
  intros c2 tr c2' H. induction H as [c2|a evs b tr d S St IH]; intros c Ec HN HL.
  - exists c. split; [apply star_cfg_refl| exact Ec].
  - subst a. destruct c as [ms m]. unfold lift in S. cbn [cfg_ms cfg_model] in *.
    destruct (step_bwdQ segs cfg L2 Q SF SBQ SP ms m evs (SNext b) (proj1 (nbrq_here _ HN)) (proj2 (nbrq_here _ HN))
                HL S) as ([|] & S1 & E); [|discriminate E].
    cbn [lift_to] in E. injection E as ->.
    destruct (IH c eq_refl (nbrq_next _ evs c HN S1)) as (c' & St' & ->).
    + rewrite (step_limit segs cfg SP _ evs c S1). exact HL.
    + exists c'. split; [exact (star_cfg_step segs cfg _ evs c tr c' S1 St')| reflexivity].
Qed.

(** ** the four behavior fields *)
Theorem traces_iffQ : forall c0 tr, nbrq_from c0 -> vm_limit (m_vmmaps (cfg_model c0)) <= L2 ->
  obs_trace_cfg segs cfg c0 tr <-> obs_trace_cfg segs cfg (lift L2 c0) tr.
Proof.
  intros c0 tr HN HL. split.
  - intros (tr' & c & St & P). exists tr', (lift L2 c). split; [exact (star_fwdQ c0 tr' c St HN HL)| exact P].
  - intros (tr' & c2 & St & P). destruct (star_bwdQ _ _ _ St c0 eq_refl HN HL) as (c & St1 & _).
    exists tr', c. split; [exact St1| exact P].
Qed.

Theorem errors_iffQ : forall c0, nbrq_from c0 -> vm_limit (m_vmmaps (cfg_model c0)) <= L2 ->
  reaches_error_cfg segs cfg c0 <-> reaches_error_cfg segs cfg (lift L2 c0).
Proof.
  intros c0 HN HL. split.
  - intros (tr & c & evs & St & S). exists tr, (lift L2 c), evs. split; [exact (star_fwdQ c0 tr c St HN HL)|].
    pose proof (nbrq_star c0 tr c HN St) as HNc.
    exact (step_fwdQ segs cfg L2 Q SF SBQ SP c evs SError (proj1 (nbrq_here c HNc)) (proj2 (nbrq_here c HNc))
             ltac:(rewrite (limit_starQ _ _ _ St); exact HL) S).
  - intros (tr & c2 & evs & St & S). destruct (star_bwdQ _ _ _ St c0 eq_refl HN HL) as (c & St1 & ->).
    pose proof (nbrq_star c0 tr c HN St1) as HNc.
    destruct c as [ms m]. unfold lift in S. cbn [cfg_ms cfg_model] in S.
    destruct (step_bwdQ segs cfg L2 Q SF SBQ SP ms m evs SError (proj1 (nbrq_here _ HNc)) (proj2 (nbrq_here _ HNc))
                ltac:(change m with (cfg_model (mkCfg ms m)); rewrite (limit_starQ _ _ _ St1); exact HL) S)
      as (r1 & S1 & E).
    destruct r1; [discriminate E|]. exists tr, (mkCfg ms m), evs. split; [exact St1| exact S1].
Qed.

Theorem unmodeled_at_iffQ : forall c, ~ budget_refused_at segs c -> QC segs Q c ->
  vm_limit (m_vmmaps (cfg_model c)) <= L2 ->
  unmodeled_at segs c <-> unmodeled_at segs (lift L2 c).
Proof.
  (*         (lps         ): unmodeled_at has three cases now: an instruction the machine leaves unmodeled at no
     vDSO entry, a vDSO call the model leaves unmodeled (LimStepQ.vcu_fwdQ / vcu_bwdQ, the second half of QC), and a
     pending ecall whose spec answers Unmodeled *)
  intros [ms m] HN HQ HL. unfold unmodeled_at, QC in *. cbn [lift cfg_ms cfg_model] in *.
  destruct HQ as [HQ HQv]. split.
  - intros (Hh & [(Hs & Hu & Hv) | [(Hs & Hu & fn & Hf & Hc) | (x8 & Hs & Hu)]]);
      split; [exact Hh| | exact Hh| | exact Hh|].
    + left. split; [exact Hs|]. split; [exact (proj1 (mias_unmod segs L2 ms m) Hu)| exact Hv].
    + right. left. split; [exact Hs|]. split; [exact (proj1 (mias_unmod segs L2 ms m) Hu)|].
      exists fn. split; [exact Hf|].
      first [exact (vcu_fwdQ segs L2 SF ms m fn HL Hc) | eapply vcu_fwdQ; eauto].
    + right. right. exists x8. split; [exact Hs|]. exact (SF _ _ _ HL (nbr_alloc segs ms m x8 HN Hh Hs) Hu).
  - intros (Hh & [(Hs & Hu & Hv) | [(Hs & Hu & fn & Hf & Hc) | (x8 & Hs & Hu)]]);
      split; [exact Hh| | exact Hh| | exact Hh|].
    + left. split; [exact Hs|]. split; [exact (proj2 (mias_unmod segs L2 ms m) Hu)| exact Hv].
    + right. left. split; [exact Hs|]. split; [exact (proj2 (mias_unmod segs L2 ms m) Hu)|].
      exists fn. split; [exact Hf|].
      first [exact (vcu_bwdQ segs L2 Q SBQ ms m fn (fun n Hn => HQv fn n Hf Hn) HL Hc)
            | eapply vcu_bwdQ; [eassumption | intros n Hn; exact (HQv fn n Hf Hn) | exact HL | exact Hc]
            | eapply vcu_bwdQ; eauto].
    + right. right. exists x8. split; [exact Hs|].
      destruct (SBQ _ _ _ (HQ x8 Hs) HL (nbr_alloc segs ms m x8 HN Hh Hs) Hu) as ([x m1 e1|] & H1 & E);
        [discriminate E| exact H1].
Qed.

Theorem unmodeled_iffQ : forall c0, nbrq_from c0 -> vm_limit (m_vmmaps (cfg_model c0)) <= L2 ->
  reaches_unmodeled_cfg segs cfg c0 <-> reaches_unmodeled_cfg segs cfg (lift L2 c0).
Proof.
  intros c0 HN HL. split.
  - intros (tr & c & St & U). exists tr, (lift L2 c). split; [exact (star_fwdQ c0 tr c St HN HL)|].
    pose proof (nbrq_star c0 tr c HN St) as HNc.
    exact (proj1 (unmodeled_at_iffQ c (proj1 (nbrq_here c HNc)) (proj2 (nbrq_here c HNc))
                    ltac:(rewrite (limit_starQ _ _ _ St); exact HL)) U).
  - intros (tr & c2 & St & U). destruct (star_bwdQ _ _ _ St c0 eq_refl HN HL) as (c & St1 & ->).
    pose proof (nbrq_star c0 tr c HN St1) as HNc.
    exists tr, c. split; [exact St1|].
    exact (proj2 (unmodeled_at_iffQ c (proj1 (nbrq_here c HNc)) (proj2 (nbrq_here c HNc))
                    ltac:(rewrite (limit_starQ _ _ _ St1); exact HL)) U).
Qed.

Theorem ate_fwdQ : forall c, all_traces_error_cfg segs cfg c -> nbrq_from c -> vm_limit (m_vmmaps (cfg_model c)) <= L2 ->
  all_traces_error_cfg segs cfg (lift L2 c).
Proof.
  intros c H. induction H as [c Hex Hsucc IH]. intros HN HL. constructor.
  - destruct Hex as (evs & to & S). exists evs, (lift_to L2 to).
    exact (step_fwdQ segs cfg L2 Q SF SBQ SP c evs to (proj1 (nbrq_here c HN)) (proj2 (nbrq_here c HN)) HL S).
  - intros evs c2 S2. destruct c as [ms m]. unfold lift in S2. cbn [cfg_ms cfg_model] in *.
    destruct (step_bwdQ segs cfg L2 Q SF SBQ SP ms m evs (SNext c2) (proj1 (nbrq_here _ HN)) (proj2 (nbrq_here _ HN))
                HL S2) as ([c1|] & S1 & E); [|discriminate E].
    cbn [lift_to] in E. injection E as ->.
    apply (IH evs c1 S1 (nbrq_next _ evs c1 HN S1)).
    rewrite (step_limit segs cfg SP _ evs c1 S1). exact HL.
Qed.

Theorem ate_bwdQ : forall c2, all_traces_error_cfg segs cfg c2 -> forall c, c2 = lift L2 c -> nbrq_from c ->
  vm_limit (m_vmmaps (cfg_model c)) <= L2 -> all_traces_error_cfg segs cfg c.
Proof.
  intros c2 H. induction H as [c2 Hex Hsucc IH]. intros c Ec HN HL. subst c2. constructor.
  - destruct Hex as (evs & to & S). destruct c as [ms m]. unfold lift in S. cbn [cfg_ms cfg_model] in *.
    destruct (step_bwdQ segs cfg L2 Q SF SBQ SP ms m evs to (proj1 (nbrq_here _ HN)) (proj2 (nbrq_here _ HN)) HL S)
      as (r1 & S1 & _).
    exists evs, r1. exact S1.
  - intros evs c' S'.
    apply (IH evs (lift L2 c')
             (step_fwdQ segs cfg L2 Q SF SBQ SP c evs (SNext c') (proj1 (nbrq_here c HN)) (proj2 (nbrq_here c HN)) HL S')
             c' eq_refl (nbrq_next c evs c' HN S')).
    rewrite (step_limit segs cfg SP c evs c' S'). exact HL.
Qed.

(** ** the run *)
(**                    (lps         ): a run steps over [run_segments segs0 inp sp mbase] (the image's segments and
    the vDSO pages), so the section's [segs] is that list and the image's own segments are [segs0] *)
Theorem lim_mono_segsQ : forall segs0 pc ph sp brk0 mbase rnd L1 inp, segs = run_segments segs0 inp sp mbase ->
  L1 <= L2 ->
  ~ run_scfg_budget_refused cfg (mkImage segs0 pc ph) L1 (mkEntry sp brk0 mbase rnd) inp ->
  (forall tr c, star_cfg segs cfg (init_config segs pc ph sp brk0 mbase rnd L1 inp) tr c -> QC segs Q c) ->
  behavior_equiv (run_scfg cfg (mkImage segs0 pc ph) L1 (mkEntry sp brk0 mbase rnd) inp)
                 (run_scfg cfg (mkImage segs0 pc ph) L2 (mkEntry sp brk0 mbase rnd) inp).
Proof using segs cfg L2 Q SF SBQ SP.
  intros segs0 pc ph sp brk0 mbase rnd L1 inp Eseg HL12 HNR HRQ. cbn [run_scfg run_scfg_budget_refused] in *.
  cbv zeta in *. rewrite <- Eseg in *.
  set (c0 := init_config segs pc ph sp brk0 mbase rnd L1 inp) in *.
  change (init_config segs pc ph sp brk0 mbase rnd L2 inp) with (lift L2 c0).
  assert (HN : nbrq_from c0).
  { intros tr c St. split; [intros Hb; apply HNR; exists tr, c; split; [exact St| exact Hb]| exact (HRQ tr c St)]. }
  assert (HL : vm_limit (m_vmmaps (cfg_model c0)) <= L2) by exact HL12.
  unfold behavior_equiv. cbn [bh_traces bh_errors bh_all_errors bh_unmodeled].
  split; [intros tr; exact (traces_iffQ c0 tr HN HL)|].
  split; [exact (errors_iffQ c0 HN HL)|].
  split; [split; [intros H; exact (ate_fwdQ c0 H HN HL)| intros H; exact (ate_bwdQ _ H c0 eq_refl HN HL)]|].
  exact (unmodeled_iffQ c0 HN HL).
Qed.
End MonoQ.
