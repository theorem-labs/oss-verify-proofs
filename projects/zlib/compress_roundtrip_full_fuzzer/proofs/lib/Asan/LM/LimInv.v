(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimInv —                   (LimMono route (a),           s1).  NEW.
    The invariant [Inv m]: every vm_maps entry of m ends at or below 2^64.  The run starts with no vm_maps entry
    ([inv_init]); an accounted instruction step and the post-syscall materialization leave the whole VmMaps record
    alone ([mias_vmmaps], [mma_vmmaps]); so, given that every syscall arm keeps Inv ([SI], discharged arm by arm in
    the table), Inv holds at every reachable configuration ([inv_star]).  [lim_mono_segs_inv]: LM/LimMonoQ at
    Q := Inv, with no run-level premise beyond lim_mono's own. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStepQ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMonoQ.
(* r2 (                        ): maps_in_space / Inv moved, word for word, to LM/LimInvDefs (lps-only), for unit-d *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Asan.LM.LimInvDefs.
Import ListNotations.
Open Scope Z_scope.

Lemma inv_setlim : forall L m, Inv (setlim L m) <-> Inv m.
Proof. intros L m. split; intro H; exact H. Qed.

Lemma mma_vmmaps : forall m acc m', materialize_model_accesses m acc = Some m' -> m_vmmaps m' = m_vmmaps m.
Proof.
  intros m acc m' H. unfold materialize_model_accesses in H.
  destruct (materialize_accesses _ _ _ _ _); [|discriminate H]. injection H as <-. reflexivity.
Qed.

Lemma mias_vmmaps : forall segs ms m ms' m', mi_account_step segs ms m = MachineOk (ms', m') ->
  m_vmmaps m' = m_vmmaps m.
Proof.
  intros segs ms m ms' m' H. unfold mi_account_step in H.
  destruct (step_accesses segs ms); try discriminate H.
  destruct (materialize_model_accesses m _) eqn:E; [|discriminate H]. injection H as _ <-. exact (mma_vmmaps _ _ _ E).
Qed.

(** the start: no vm_maps entry at all *)
Lemma inv_init : forall segs pc ph sp brk0 mbase rnd L inp,
  Inv (cfg_model (init_config segs pc ph sp brk0 mbase rnd L inp)).
Proof. intros segs pc ph sp brk0 mbase rnd L inp a sz H. exfalso. exact H. Qed.

Section InvRun.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.
Hypothesis SI : forall i m x m' evs, Inv m -> syscall_spec i m (Ok x m' evs) -> Inv m'.

Theorem step_inv : forall c evs c', sstep_cfg segs cfg c evs (SNext c') -> Inv (cfg_model c) -> Inv (cfg_model c').
Proof.
  intros c evs c' H HI. remember (SNext c') as r eqn:Er. destruct H; try discriminate Er; injection Er as <-;
    cbn [cfg_model] in *.
  - unfold Inv in *. rewrite (mias_vmmaps segs ms model ms' model' H1). exact HI.
  - (*         (lps         ): a vDSO call runs its number's spec, materializes, and bumps the call count *)
    pose proof (SI _ _ _ _ _ HI H4) as HI'. change (Inv model''). unfold Inv in *.
    rewrite (mma_vmmaps _ _ _ H7). exact HI'.
  - pose proof (SI _ _ _ _ _ HI H1) as HI'. unfold Inv in *. rewrite (mma_vmmaps _ _ _ H4). exact HI'.
  - exact (SI _ _ _ _ _ HI H1).
  - exact (SI _ _ _ _ _ HI H1).
Qed.

Theorem inv_star : forall c tr c', star_cfg segs cfg c tr c' -> Inv (cfg_model c) -> Inv (cfg_model c').
Proof using segs cfg SI.
  intros c tr c' H. induction H as [c|c1 evs c2 tr c3 S St IH]; intros HI; [exact HI|].
  exact (IH (step_inv c1 evs c2 S HI)).
Qed.
End InvRun.

(** ** LimMono at Q := Inv *)
Section MonoInv.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.
Variable L2 : Z.

Hypothesis SF : forall i m o, vm_limit (m_vmmaps m) <= L2 -> alloc_budget_refused_b i m = false ->
  syscall_spec i m o -> syscall_spec i (setlim L2 m) (setlim_o L2 o).
Hypothesis SBI : forall i m o2, Inv m -> vm_limit (m_vmmaps m) <= L2 -> alloc_budget_refused_b i m = false ->
  syscall_spec i (setlim L2 m) o2 -> exists o1, syscall_spec i m o1 /\ o2 = setlim_o L2 o1.
Hypothesis SP : forall i m x m' evs, syscall_spec i m (Ok x m' evs) ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).
Hypothesis SI : forall i m x m' evs, Inv m -> syscall_spec i m (Ok x m' evs) -> Inv m'.

Theorem lim_mono_segs_inv : forall pc ph sp brk0 mbase rnd L1 inp, L1 <= L2 ->
  ~ run_scfg_budget_refused cfg (mkImage segs pc ph) L1 (mkEntry sp brk0 mbase rnd) inp ->
  behavior_equiv (run_scfg cfg (mkImage segs pc ph) L1 (mkEntry sp brk0 mbase rnd) inp)
                 (run_scfg cfg (mkImage segs pc ph) L2 (mkEntry sp brk0 mbase rnd) inp).
Proof using segs cfg L2 SF SBI SP SI.
  intros pc ph sp brk0 mbase rnd L1 inp HL12 HNR.
  (*         (lps         ): the run steps over run_segments (LimMonoQ.lim_mono_segsQ), and LimStepQ's QC also asks
     Q at a vDSO call's input; Q here reads the model only *)
  apply (lim_mono_segsQ (run_segments segs inp sp mbase) cfg L2 (fun _ m => Inv m) SF SBI SP segs pc ph sp brk0
           mbase rnd L1 inp eq_refl HL12 HNR).
  intros tr c St. split; [intros x8 _| intros fn n _ _];
    exact (inv_star (run_segments segs inp sp mbase) cfg SI _ tr c St
             (inv_init (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd L1 inp)).
Qed.
End MonoInv.
