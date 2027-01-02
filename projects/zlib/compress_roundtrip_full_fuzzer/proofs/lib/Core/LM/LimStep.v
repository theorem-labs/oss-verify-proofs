(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimStep — LimMono (      ,           ): one configured step at two budgets, in lockstep.  NEW.
    See LM/LimRun for the plan.  [lift L c] sets c's model's vm_limit to L.  At a configuration that is not
    budget-refused and whose limit is at most L:
    - [step_fwd]: a configured step at c is, lifted, a configured step at lift L c;
    - [step_bwd]: a configured step at lift L c is a lifted step at c;
    - [step_limit]: a step keeps the model's vm_limit.
    The syscall arms enter as the Section hypotheses SF / SB / SP at the dispatcher.
            (lps #2049 /         ): the configured step relation has three vDSO arms and the instruction-unmodeled
    arm a no-vDSO-entry premise; [budget_refused_at]'s instruction branch is a disjunction (materialization fault,
    or a vDSO call whose materialization faults).  The vDSO arms are carried here by the same SF / SB / SP (a vDSO
    number is never an allocation number, [abr_vdso]) and three conversion facts ([vdso_post_setlim],
    [vdso_bump_setlim], [vdso_bump_limit]). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimRun.
Import ListNotations.
Open Scope Z_scope.

Definition lift (L : Z) (c : config) : config := mkCfg (cfg_ms c) (setlim L (cfg_model c)).
Definition lift_to (L : Z) (r : step_to) : step_to :=
  match r with SNext c => SNext (lift L c) | SError => SError end.

Section Step.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.
Variable L : Z.

Hypothesis SF : forall i m o, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  syscall_spec i m o -> syscall_spec i (setlim L m) (setlim_o L o).
Hypothesis SB : forall i m o2, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  syscall_spec i (setlim L m) o2 -> exists o1, syscall_spec i m o1 /\ o2 = setlim_o L o1.
Hypothesis SP : forall i m x m' evs, syscall_spec i m (Ok x m' evs) ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).

(** refusal_b reads the model only through brk's break and min_brk *)
Lemma refusal_setlim : forall i m r, refusal_b i (setlim L m) r = refusal_b i m r.
Proof. reflexivity. Qed.

(** the vDSO facts: no vDSO number is an allocation number; the vDSO's register / frame post-state reads the model
    only through its draw; the call-count bump commutes with setlim and keeps the limit *)
Lemma abr_vdso : forall fn n ms m, vdso_fn_sysno fn = Some n ->
  alloc_budget_refused_b (sys_input segs ms (Z_to_bv 64 n)) m = false.
Proof.
  intros fn n ms m Hn. destruct fn; cbn in Hn; try discriminate Hn; injection Hn as <-;
    first [reflexivity | vm_compute; reflexivity].
Qed.

Lemma vdso_post_setlim : forall ms m f eff, vdso_post segs ms (setlim L m) f eff = vdso_post segs ms m f eff.
Proof. reflexivity. Qed.

Lemma vdso_bump_setlim : forall m, with_vdso_bump (setlim L m) = setlim L (with_vdso_bump m).
Proof. reflexivity. Qed.

Lemma vdso_bump_limit : forall m, vm_limit (m_vmmaps (with_vdso_bump m)) = vm_limit (m_vmmaps m).
Proof. reflexivity. Qed.

Lemma vcu_fwd : forall ms m fn, vm_limit (m_vmmaps m) <= L ->
  vdso_call_unmodeled segs ms m fn -> vdso_call_unmodeled segs ms (setlim L m) fn.
Proof.
  intros ms m fn HL [H | [(n & Hn & Hs) | (n & eff & m' & evs & Hn & Hs & Hx)]].
  - left. exact H.
  - right. left. exists n. split; [exact Hn|].
    exact (SF _ _ _ HL (abr_vdso fn n ms m Hn) Hs).
  - right. right. exists n, eff, (setlim L m'), evs. split; [exact Hn|]. split.
    + exact (SF _ _ _ HL (abr_vdso fn n ms m Hn) Hs).
    + exact Hx.
Qed.

Lemma vcu_bwd : forall ms m fn, vm_limit (m_vmmaps m) <= L ->
  vdso_call_unmodeled segs ms (setlim L m) fn -> vdso_call_unmodeled segs ms m fn.
Proof.
  intros ms m fn HL [H | [(n & Hn & Hs) | (n & eff & m' & evs & Hn & Hs & Hx)]].
  - left. exact H.
  - destruct (SB _ _ _ HL (abr_vdso fn n ms m Hn) Hs) as ([x m1 e1|] & Hs1 & E); [discriminate E|].
    right. left. exists n. split; [exact Hn| exact Hs1].
  - destruct (SB _ _ _ HL (abr_vdso fn n ms m Hn) Hs) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    right. right. exists n, x, m1, e1. split; [exact Hn|]. split; [exact Hs1|]. exact Hx.
Qed.

Lemma spurious_fwd : forall i m eff, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  ~ spurious_refusal_cfg cfg i m eff -> ~ spurious_refusal_cfg cfg i (setlim L m) eff.
Proof.
  intros i m eff HL HR HN (Hoff & Href & eff' & m' & evs' & Hs & Hnr). apply HN.
  destruct (SB i m _ HL HR Hs) as ([x m1 e1|] & H1 & E); [|discriminate E].
  cbn [setlim_o] in E. injection E as -> -> ->.
  split; [exact Hoff|]. split; [rewrite <- refusal_setlim; exact Href|].
  exists x, m1, e1. split; [exact H1| rewrite <- refusal_setlim; exact Hnr].
Qed.

Lemma spurious_bwd : forall i m eff, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  ~ spurious_refusal_cfg cfg i (setlim L m) eff -> ~ spurious_refusal_cfg cfg i m eff.
Proof using cfg L SF.
  intros i m eff HL HR HN (Hoff & Href & eff' & m' & evs' & Hs & Hnr). apply HN.
  split; [exact Hoff|]. split; [rewrite refusal_setlim; exact Href|].
  exists eff', (setlim L m'), evs'. split; [exact (SF i m _ HL HR Hs)| rewrite refusal_setlim; exact Hnr].
Qed.

(** what "not budget-refused" gives at each kind of configuration *)
Lemma nbr_instr : forall ms m, ~ budget_refused_at segs (mkCfg ms m) -> m_halted m = None -> ms_svc_pending ms = None ->
  forall report, step_accesses segs ms = MachineOk report -> materialize_model_accesses m (@accessed_ranges _ report) <> None.
Proof.
  intros ms m HN Hh Hs report Hr Hm. apply HN. split; [exact Hh|]. left. split; [exact Hs|].
  left. exists report. auto.
Qed.

Lemma nbr_vdso : forall ms m fn n, ~ budget_refused_at segs (mkCfg ms m) -> m_halted m = None ->
  ms_svc_pending ms = None -> mi_account_step segs ms m = MachineUnmodeled ->
  vdso_entry_fn segs (ms_pc ms) = Some fn -> vdso_fn_sysno fn = Some n ->
  forall eff m' evs, syscall_spec (sys_input segs ms (Z_to_bv 64 n)) m (Ok eff m' evs) ->
  eff_ret eff <> errno_ret EFAULT -> m_halted m' = None ->
  materialize_model_accesses m' (syscall_effect_accesses eff) <> None.
Proof.
  intros ms m fn n HN Hh Hs Hu Hf Hn eff m' evs Hsp He Hh' Hm. apply HN. split; [exact Hh|]. left.
  split; [exact Hs|]. right. split; [exact Hu|]. exists fn, n, eff, m', evs.
  split; [exact Hf|]. split; [exact Hn|]. split; [exact Hsp|]. split; [exact He|]. split; [exact Hh'|]. exact Hm.
Qed.

Lemma nbr_alloc : forall ms m x8, ~ budget_refused_at segs (mkCfg ms m) -> m_halted m = None -> ms_svc_pending ms = Some x8 ->
  alloc_budget_refused_b (sys_input segs ms x8) m = false.
Proof.
  intros ms m x8 HN Hh Hs. destruct (alloc_budget_refused_b _ _) eqn:E; [|reflexivity].
  exfalso. apply HN. split; [exact Hh|]. right. exists x8. split; [exact Hs| left; exact E].
Qed.

Lemma nbr_mat : forall ms m x8, ~ budget_refused_at segs (mkCfg ms m) -> m_halted m = None -> ms_svc_pending ms = Some x8 ->
  forall eff m' evs, syscall_spec (sys_input segs ms x8) m (Ok eff m' evs) -> m_halted m' = None ->
  materialize_model_accesses m' (syscall_effect_accesses eff) <> None.
Proof.
  intros ms m x8 HN Hh Hs eff m' evs Hsp Hh' Hm. apply HN. split; [exact Hh|]. right. exists x8. split; [exact Hs|].
  right. exists eff, m', evs. auto.
Qed.

Theorem step_fwd : forall c evs r, ~ budget_refused_at segs c -> vm_limit (m_vmmaps (cfg_model c)) <= L ->
  sstep_cfg segs cfg c evs r -> sstep_cfg segs cfg (lift L c) evs (lift_to L r).
Proof.
  intros c evs r HN HL H. destruct H; cbn [lift lift_to cfg_ms cfg_model] in *.
  - apply sstep_cfg_instr; [exact H| exact H0| exact (mias_fwd segs L ms model ms' model' HL H1)].
  - apply sstep_cfg_instr_fault; [exact H| exact H0|].
    exact (mias_fault_fwd segs L ms model HL (nbr_instr ms model HN H H0) H1).
  - apply sstep_cfg_instr_unmodeled; [exact H| exact H0| exact (proj1 (mias_unmod segs L ms model) H1)| exact H2].
  - (* vdso call *)
    assert (HL' : vm_limit (m_vmmaps model') <= L) by (rewrite (SP _ _ _ _ _ H4); exact HL).
    (* the lifted post-state is the constructor's by conversion (vdso_post_setlim, vdso_bump_setlim) *)
    exact (sstep_cfg_vdso_call segs cfg ms (setlim L model) fn n eff (setlim L model') (setlim L model'') evs
             H H0 (proj1 (mias_unmod segs L ms model) H1) H2 H3 (SF _ _ _ HL (abr_vdso fn n ms model H3) H4)
             H5 H6 (mma_fwd L model' _ model'' HL' H7)).
  - exfalso. exact (nbr_vdso ms model fn n HN H H0 H1 H2 H3 eff model' evs H4 H5 H6 H7).
  - exact (sstep_cfg_vdso_unmodeled segs cfg ms (setlim L model) fn H H0 (proj1 (mias_unmod segs L ms model) H1) H2
             (vcu_fwd ms model fn HL H3)).
  - pose proof (nbr_alloc ms model x8 HN H H0) as HR.
    assert (HL' : vm_limit (m_vmmaps model') <= L) by (rewrite (SP _ _ _ _ _ H1); exact HL).
    apply (sstep_cfg_syscall segs cfg ms (setlim L model) x8 eff (setlim L model') (setlim L model'') evs);
      [exact H| exact H0| exact (SF _ _ _ HL HR H1)| exact (spurious_fwd _ _ _ HL HR H2)| exact H3|
       exact (mma_fwd L model' _ model'' HL' H4)].
  - exfalso. exact (nbr_mat ms model x8 HN H H0 eff model' evs H1 H3 H4).
  - pose proof (nbr_alloc ms model x8 HN H H0) as HR.
    change (ExitEv code (m_fs model')) with (ExitEv code (m_fs (setlim L model'))).
    apply (sstep_cfg_exit segs cfg ms (setlim L model) x8 eff (setlim L model') evs code);
      [exact H| exact H0| exact (SF _ _ _ HL HR H1)| exact H2| exact H3].
  - pose proof (nbr_alloc ms model x8 HN H H0) as HR.
    change (KillEv sig (m_fs model')) with (KillEv sig (m_fs (setlim L model'))).
    apply (sstep_cfg_killed segs cfg ms (setlim L model) x8 eff (setlim L model') evs sig);
      [exact H| exact H0| exact (SF _ _ _ HL HR H1)| exact H2].
  - pose proof (nbr_alloc ms model x8 HN H H0) as HR.
    apply (sstep_cfg_syscall_unmodeled segs cfg ms (setlim L model) x8); [exact H| exact H0| exact (SF _ _ _ HL HR H1)].
Qed.

Theorem step_bwd : forall ms m evs r2, ~ budget_refused_at segs (mkCfg ms m) -> vm_limit (m_vmmaps m) <= L ->
  sstep_cfg segs cfg (mkCfg ms (setlim L m)) evs r2 ->
  exists r1, sstep_cfg segs cfg (mkCfg ms m) evs r1 /\ r2 = lift_to L r1.
Proof.
  intros ms0 m evs r2 HN HL H. remember (mkCfg ms0 (setlim L m)) as c2 eqn:Ec.
  destruct H; injection Ec as -> Em; subst model.
  - destruct (mias_bwd segs L ms0 m ms' model' HL (nbr_instr ms0 m HN H H0) H1) as (m1 & E1 & ->).
    exists (SNext (mkCfg ms' m1)). split; [apply sstep_cfg_instr; assumption| reflexivity].
  - exists SError. split; [|reflexivity].
    apply sstep_cfg_instr_fault; [exact H| exact H0| exact (mias_fault_bwd segs L ms0 m HL H1)].
  - exists SError. split; [|reflexivity].
    apply sstep_cfg_instr_unmodeled; [exact H| exact H0| exact (proj2 (mias_unmod segs L ms0 m) H1)| exact H2].
  - (* vdso call *)
    pose proof (proj2 (mias_unmod segs L ms0 m) H1) as Hu.
    destruct (SB _ _ _ HL (abr_vdso fn n ms0 m H3) H4) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    destruct (mma_bwd L m1 _ model'' HL1 (nbr_vdso ms0 m fn n HN H H0 Hu H2 H3 x m1 e1 Hs1 H5 H6) H7)
      as (m2 & E2 & ->).
    exists (SNext (mkCfg (vdso_post segs ms0 m (vdso_frame segs) x) (with_vdso_bump m2))). split.
    + exact (sstep_cfg_vdso_call segs cfg ms0 m fn n x m1 m2 e1 H H0 Hu H2 H3 Hs1 H5 H6 E2).
    + reflexivity.
  - pose proof (proj2 (mias_unmod segs L ms0 m) H1) as Hu.
    destruct (SB _ _ _ HL (abr_vdso fn n ms0 m H3) H4) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    exists SError. split; [|reflexivity].
    exact (sstep_cfg_vdso_materialization_fault segs cfg ms0 m fn n x m1 e1 H H0 Hu H2 H3 Hs1 H5 H6
             (mma_none L m1 _ HL1 H7)).
  - exists SError. split; [|reflexivity].
    exact (sstep_cfg_vdso_unmodeled segs cfg ms0 m fn H H0 (proj2 (mias_unmod segs L ms0 m) H1) H2
             (vcu_bwd ms0 m fn HL H3)).
  - pose proof (nbr_alloc ms0 m x8 HN H H0) as HR.
    destruct (SB _ _ _ HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    destruct (mma_bwd L m1 _ model'' HL1 (nbr_mat ms0 m x8 HN H H0 x m1 e1 Hs1 H3) H4) as (m2 & E2 & ->).
    exists (SNext (mkCfg (advance_past_svc (apply_effect ms0 x)) m2)). split; [|reflexivity].
    exact (sstep_cfg_syscall segs cfg ms0 m x8 x m1 m2 e1 H H0 Hs1 (spurious_bwd _ _ _ HL HR H2) H3 E2).
  - pose proof (nbr_alloc ms0 m x8 HN H H0) as HR.
    destruct (SB _ _ _ HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    assert (HL1 : vm_limit (m_vmmaps m1) <= L) by (rewrite (SP _ _ _ _ _ Hs1); exact HL).
    exists SError. split; [|reflexivity].
    exact (sstep_cfg_syscall_materialization_fault segs cfg ms0 m x8 x m1 e1 H H0 Hs1
             (spurious_bwd _ _ _ HL HR H2) H3 (mma_none L m1 _ HL1 H4)).
  - pose proof (nbr_alloc ms0 m x8 HN H H0) as HR.
    destruct (SB _ _ _ HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    exists (SNext (mkCfg ms0 m1)). split; [|reflexivity].
    change (ExitEv code (m_fs (setlim L m1))) with (ExitEv code (m_fs m1)).
    exact (sstep_cfg_exit segs cfg ms0 m x8 x m1 e1 code H H0 Hs1 H2 H3).
  - pose proof (nbr_alloc ms0 m x8 HN H H0) as HR.
    destruct (SB _ _ _ HL HR H1) as ([x m1 e1|] & Hs1 & E); [|discriminate E].
    cbn [setlim_o] in E. injection E as -> -> ->.
    exists (SNext (mkCfg ms0 m1)). split; [|reflexivity].
    change (KillEv sig (m_fs (setlim L m1))) with (KillEv sig (m_fs m1)).
    exact (sstep_cfg_killed segs cfg ms0 m x8 x m1 e1 sig H H0 Hs1 H2).
  - pose proof (nbr_alloc ms0 m x8 HN H H0) as HR.
    destruct (SB _ _ _ HL HR H1) as ([x m1 e1|] & Hs1 & E); [discriminate E|].
    exists SError. split; [|reflexivity]. exact (sstep_cfg_syscall_unmodeled segs cfg ms0 m x8 H H0 Hs1).
Qed.

(** a step keeps the model's limit *)
Theorem step_limit : forall c evs c', sstep_cfg segs cfg c evs (SNext c') ->
  vm_limit (m_vmmaps (cfg_model c')) = vm_limit (m_vmmaps (cfg_model c)).
Proof using segs cfg SP.
  intros c evs c' H. remember (SNext c') as r eqn:Er. destruct H; try discriminate Er; injection Er as <-;
    cbn [cfg_model].
  - exact (mias_limit segs ms model ms' model' H1).
  - rewrite vdso_bump_limit, (mma_limit _ _ _ H7). exact (SP _ _ _ _ _ H4).
  - rewrite (mma_limit _ _ _ H4). exact (SP _ _ _ _ _ H1).
  - exact (SP _ _ _ _ _ H1).
  - exact (SP _ _ _ _ _ H1).
Qed.
End Step.
