(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimStepQ —                   (LimMono, the lockstep with a GUARDED reverse).  NEW.
    LM/LimStep's step_fwd / step_bwd, with the reverse transport SB asked only at a syscall input and model that
    satisfy a predicate [Q] (LM/ZzMrCex2: the unguarded SB is false at mremap).  [QC c] says Q holds at c's pending
    ecall.  Everything that does not use SB is LM/LimStep's own lemma, reused.
                       (lps         ): the 7706 step relation has three vDSO arms (a call to a vDSO entry runs the
    syscall spec of its number), so the reverse is also asked at a vDSO call's input: [QC c] now says Q holds there
    too (the second conjunct; a vDSO number is never mremap's 216).  The vDSO cases are LM/LimStep's rc9 forms, with
    SBQ for SB; [vcu_fwdQ] / [vcu_bwdQ] are LimStep's vcu_fwd / vcu_bwd so guarded.  No other statement changes. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStep.
Import ListNotations.
Open Scope Z_scope.

Section StepQ.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.
Variable L : Z.
Variable Q : SyscallInput -> Model -> Prop.

Hypothesis SF : forall i m o, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  syscall_spec i m o -> syscall_spec i (setlim L m) (setlim_o L o).
Hypothesis SBQ : forall i m o2, Q i m -> vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  syscall_spec i (setlim L m) o2 -> exists o1, syscall_spec i m o1 /\ o2 = setlim_o L o1.
Hypothesis SP : forall i m x m' evs, syscall_spec i m (Ok x m' evs) ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).

(** Q at the configuration's pending ecall, if any, and at the syscall input of a vDSO call at its pc *)
Definition QC (c : config) : Prop :=
  (forall x8, ms_svc_pending (cfg_ms c) = Some x8 -> Q (sys_input segs (cfg_ms c) x8) (cfg_model c))
  /\ (forall fn n, vdso_entry_fn segs (ms_pc (cfg_ms c)) = Some fn -> vdso_fn_sysno fn = Some n ->
        Q (sys_input segs (cfg_ms c) (Z_to_bv 64 n)) (cfg_model c)).

Lemma spurious_fwdQ : forall i m eff, Q i m -> vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  ~ spurious_refusal_cfg cfg i m eff -> ~ spurious_refusal_cfg cfg i (setlim L m) eff.
Proof.
  intros i m eff HQ HL HR HN (Hoff & Href & eff' & m' & evs' & Hs & Hnr). apply HN.
  destruct (SBQ i m _ HQ HL HR Hs) as ([x m1 e1|] & H1 & E); [|discriminate E].
  cbn [setlim_o] in E. injection E as -> -> ->.
  split; [exact Hoff|]. split; [rewrite <- (refusal_setlim L); exact Href|].
  exists x, m1, e1. split; [exact H1| rewrite <- (refusal_setlim L); exact Hnr].
Qed.

Lemma vcu_fwdQ : forall ms m fn, vm_limit (m_vmmaps m) <= L ->
  vdso_call_unmodeled segs ms m fn -> vdso_call_unmodeled segs ms (setlim L m) fn.
Proof using segs L SF.
  intros ms m fn HL [H | [(n & Hn & Hs) | (n & eff & m' & evs & Hn & Hs & Hx)]].
  - left. exact H.
  - right. left. exists n. split; [exact Hn|].
    exact (SF _ _ _ HL (abr_vdso segs fn n ms m Hn) Hs).
  - right. right. exists n, eff, (setlim L m'), evs. split; [exact Hn|]. split.
    + exact (SF _ _ _ HL (abr_vdso segs fn n ms m Hn) Hs).
    + exact Hx.
Qed.

Lemma vcu_bwdQ : forall ms m fn, (forall n, vdso_fn_sysno fn = Some n -> Q (sys_input segs ms (Z_to_bv 64 n)) m) ->
  vm_limit (m_vmmaps m) <= L ->
  vdso_call_unmodeled segs ms (setlim L m) fn -> vdso_call_unmodeled segs ms m fn.
Proof using segs L Q SBQ.
  intros ms m fn HQv HL [H | [(n & Hn & Hs) | (n & eff & m' & evs & Hn & Hs & Hx)]].
  - left. exact H.
  - destruct (SBQ _ _ _ (HQv n Hn) HL (abr_vdso segs fn n ms m Hn) Hs) as ([x m1 e1|] & Hs1 & E); [discriminate E|].
    right. left. exists n. split; [exact Hn| exact Hs1].
  - destruct (SBQ _ _ _ (HQv n Hn) HL (abr_vdso segs fn n ms m Hn) Hs) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    right. right. exists n, x, m1, e1. split; [exact Hn|]. split; [exact Hs1|]. exact Hx.
Qed.

Theorem step_fwdQ : forall c evs r, ~ budget_refused_at segs c -> QC c -> vm_limit (m_vmmaps (cfg_model c)) <= L ->
  sstep_cfg segs cfg c evs r -> sstep_cfg segs cfg (lift L c) evs (lift_to L r).
Proof using segs cfg L Q SF SBQ SP.
  intros c evs r HN HQ HL H. destruct H; cbn [lift lift_to cfg_ms cfg_model] in *.
  - apply sstep_cfg_instr; [exact H| exact H0| exact (mias_fwd segs L ms model ms' model' HL H1)].
  - apply sstep_cfg_instr_fault; [exact H| exact H0|].
    exact (mias_fault_fwd segs L ms model HL (nbr_instr segs ms model HN H H0) H1).
  - apply sstep_cfg_instr_unmodeled; [exact H| exact H0| exact (proj1 (mias_unmod segs L ms model) H1)| exact H2].
  - (* vdso call *)
    assert (HL' : vm_limit (m_vmmaps model') <= L) by (rewrite (SP _ _ _ _ _ H4); exact HL).
    exact (sstep_cfg_vdso_call segs cfg ms (setlim L model) fn n eff (setlim L model') (setlim L model'') evs
             H H0 (proj1 (mias_unmod segs L ms model) H1) H2 H3 (SF _ _ _ HL (abr_vdso segs fn n ms model H3) H4)
             H5 H6 (mma_fwd L model' _ model'' HL' H7)).
  - exfalso. exact (nbr_vdso segs ms model fn n HN H H0 H1 H2 H3 eff model' evs H4 H5 H6 H7).
  - exact (sstep_cfg_vdso_unmodeled segs cfg ms (setlim L model) fn H H0 (proj1 (mias_unmod segs L ms model) H1) H2
             (vcu_fwdQ ms model fn HL H3)).
  - pose proof (nbr_alloc segs ms model x8 HN H H0) as HR.
    assert (HL' : vm_limit (m_vmmaps model') <= L) by (rewrite (SP _ _ _ _ _ H1); exact HL).
    apply (sstep_cfg_syscall segs cfg ms (setlim L model) x8 eff (setlim L model') (setlim L model'') evs);
      [exact H| exact H0| exact (SF _ _ _ HL HR H1)| exact (spurious_fwdQ _ _ _ (proj1 HQ x8 H0) HL HR H2)| exact H3|
       exact (mma_fwd L model' _ model'' HL' H4)].
  - exfalso. exact (nbr_mat segs ms model x8 HN H H0 eff model' evs H1 H3 H4).
  - pose proof (nbr_alloc segs ms model x8 HN H H0) as HR.
    change (ExitEv code (m_fs model')) with (ExitEv code (m_fs (setlim L model'))).
    apply (sstep_cfg_exit segs cfg ms (setlim L model) x8 eff (setlim L model') evs code);
      [exact H| exact H0| exact (SF _ _ _ HL HR H1)| exact H2| exact H3].
  - pose proof (nbr_alloc segs ms model x8 HN H H0) as HR.
    change (KillEv sig (m_fs model')) with (KillEv sig (m_fs (setlim L model'))).
    apply (sstep_cfg_killed segs cfg ms (setlim L model) x8 eff (setlim L model') evs sig);
      [exact H| exact H0| exact (SF _ _ _ HL HR H1)| exact H2].
  - pose proof (nbr_alloc segs ms model x8 HN H H0) as HR.
    apply (sstep_cfg_syscall_unmodeled segs cfg ms (setlim L model) x8); [exact H| exact H0| exact (SF _ _ _ HL HR H1)].
Qed.

Theorem step_bwdQ : forall ms m evs r2, ~ budget_refused_at segs (mkCfg ms m) -> QC (mkCfg ms m) ->
  vm_limit (m_vmmaps m) <= L ->
  sstep_cfg segs cfg (mkCfg ms (setlim L m)) evs r2 ->
  exists r1, sstep_cfg segs cfg (mkCfg ms m) evs r1 /\ r2 = lift_to L r1.
Proof using segs cfg L Q SF SBQ SP.
  intros ms0 m evs r2 HN HQ HL H. remember (mkCfg ms0 (setlim L m)) as c2 eqn:Ec.
  unfold QC in HQ; cbn [cfg_ms cfg_model] in HQ. destruct HQ as [HQ HQv].
  destruct H; injection Ec as -> Em; subst model.
  - destruct (mias_bwd segs L ms0 m ms' model' HL (nbr_instr segs ms0 m HN H H0) H1) as (m1 & E1 & ->).
    exists (SNext (mkCfg ms' m1)). split; [apply sstep_cfg_instr; assumption| reflexivity].
  - exists SError. split; [|reflexivity].
    apply sstep_cfg_instr_fault; [exact H| exact H0| exact (mias_fault_bwd segs L ms0 m HL H1)].
  - exists SError. split; [|reflexivity].
    apply sstep_cfg_instr_unmodeled; [exact H| exact H0| exact (proj2 (mias_unmod segs L ms0 m) H1)| exact H2].
  - (* vdso call *)
    pose proof (proj2 (mias_unmod segs L ms0 m) H1) as Hu.
    destruct (SBQ _ _ _ (HQv fn n H2 H3) HL (abr_vdso segs fn n ms0 m H3) H4) as ([x m1 e1|] & Hs1 & E);
      [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    destruct (mma_bwd L m1 _ model'' HL1 (nbr_vdso segs ms0 m fn n HN H H0 Hu H2 H3 x m1 e1 Hs1 H5 H6) H7)
      as (m2 & E2 & ->).
    exists (SNext (mkCfg (vdso_post segs ms0 m (vdso_frame segs) x) (with_vdso_bump m2))). split.
    + exact (sstep_cfg_vdso_call segs cfg ms0 m fn n x m1 m2 e1 H H0 Hu H2 H3 Hs1 H5 H6 E2).
    + reflexivity.
  - pose proof (proj2 (mias_unmod segs L ms0 m) H1) as Hu.
    destruct (SBQ _ _ _ (HQv fn n H2 H3) HL (abr_vdso segs fn n ms0 m H3) H4) as ([x m1 e1|] & Hs1 & E);
      [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    exists SError. split; [|reflexivity].
    exact (sstep_cfg_vdso_materialization_fault segs cfg ms0 m fn n x m1 e1 H H0 Hu H2 H3 Hs1 H5 H6
             (mma_none L m1 _ HL1 H7)).
  - exists SError. split; [|reflexivity].
    exact (sstep_cfg_vdso_unmodeled segs cfg ms0 m fn H H0 (proj2 (mias_unmod segs L ms0 m) H1) H2
             (vcu_bwdQ ms0 m fn (fun n Hn => HQv fn n H2 Hn) HL H3)).
  - pose proof (nbr_alloc segs ms0 m x8 HN H H0) as HR.
    destruct (SBQ _ _ _ (HQ x8 H0) HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    destruct (mma_bwd L m1 _ model'' HL1 (nbr_mat segs ms0 m x8 HN H H0 x m1 e1 Hs1 H3) H4) as (m2 & E2 & ->).
    exists (SNext (mkCfg (advance_past_svc (apply_effect ms0 x)) m2)). split; [|reflexivity].
    exact (sstep_cfg_syscall segs cfg ms0 m x8 x m1 m2 e1 H H0 Hs1 (spurious_bwd cfg L SF _ _ _ HL HR H2) H3 E2).
  - pose proof (nbr_alloc segs ms0 m x8 HN H H0) as HR.
    destruct (SBQ _ _ _ (HQ x8 H0) HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    exists SError. split; [|reflexivity].
    exact (sstep_cfg_syscall_materialization_fault segs cfg ms0 m x8 x m1 e1 H H0 Hs1
             (spurious_bwd cfg L SF _ _ _ HL HR H2) H3 (mma_none L m1 _ HL1 H4)).
  - pose proof (nbr_alloc segs ms0 m x8 HN H H0) as HR.
    destruct (SBQ _ _ _ (HQ x8 H0) HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    exists (SNext (mkCfg ms0 m1)). split; [|reflexivity].
    change (ExitEv code (m_fs (setlim L m1))) with (ExitEv code (m_fs m1)).
    exact (sstep_cfg_exit segs cfg ms0 m x8 x m1 e1 code H H0 Hs1 H2 H3).
  - pose proof (nbr_alloc segs ms0 m x8 HN H H0) as HR.
    destruct (SBQ _ _ _ (HQ x8 H0) HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    exists (SNext (mkCfg ms0 m1)). split; [|reflexivity].
    change (KillEv sig (m_fs (setlim L m1))) with (KillEv sig (m_fs m1)).
    exact (sstep_cfg_killed segs cfg ms0 m x8 x m1 e1 sig H H0 Hs1 H2).
  - pose proof (nbr_alloc segs ms0 m x8 HN H H0) as HR.
    destruct (SBQ _ _ _ (HQ x8 H0) HL HR H1) as ([x m1 e1|] & Hs1 & E); [discriminate E|].
    exists SError. split; [|reflexivity]. exact (sstep_cfg_syscall_unmodeled segs cfg ms0 m x8 H H0 Hs1).
Qed.
End StepQ.
