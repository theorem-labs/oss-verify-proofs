(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimSim — lowering the limit, from three facts about the syscall layer

    Two configurations with the same machine state whose models differ only
    in [vm_limit], [lo] below and [hi] above ([with_lim]), step together:
    every step the [lo] one takes and that is not a budget refusal
    ([Run.budget_refused_at]) is a step of the [hi] one, an error to an
    error and a successor to the successor's [with_lim hi].  Then a halting
    proof at [hi] is one at [lo] on every run that never meets a budget
    refusal ([must_exit_lim_down_scfg]).

    The syscall layer enters through three section hypotheses, discharged
    in [LimFinal.v]:
    - [spec_fwd]: an outcome at a model is an outcome at the same model
      with a larger limit, the limit carried into the outcome;
    - [spec_pres]: no outcome moves the limit;
    - [spec_back]: where the request is not one the budget refuses
      ([Run.alloc_budget_refused_b]), a non-refusal outcome at the larger
      limit gives one at the model's own, under an invariant [Inv] of the
      run's states.  This is what keeps the forced-only filter's verdict on
      a refusal the same at both limits. *)

From Stdlib Require Import ZArith List Lia Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Progress.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase.
Import ListNotations.
Open Scope Z_scope.

(** Copied from [AgentSubmission.FO.FOCore]: the filter's question,
    answered by excluded middle. *)
Lemma refusal_decided_classic : forall cfg i m, refusal_decided cfg i m.
Proof.
  intros cfg i m _.
  destruct (classic (exists eff' m' evs',
                       syscall_spec i m (Ok eff' m' evs') /\ refusal_b i m (eff_ret eff') = false))
    as [Hex | Hno].
  - left. exact Hex.
  - right. intros eff' m' evs' Hspec.
    destruct (refusal_b i m (eff_ret eff')) eqn:E; [reflexivity |].
    exfalso. apply Hno. exists eff', m', evs'. split; [exact Hspec | exact E].
Qed.

(** A running configuration always has a step: [Checks.Progress.receptive]
    gives every syscall an outcome. *)
Lemma sstep_total : forall segs ms m, m_halted m = None ->
  exists evs st, sstep segs (mkCfg ms m) evs st.
Proof.
  intros segs ms m Hh.
  destruct (ms_svc_pending ms) as [x8|] eqn:Hsvc.
  - destruct (receptive_ex (sys_input segs ms x8) m) as [[eff m' evs|] Hs].
    + destruct (m_halted m') as [code|] eqn:Hh'.
      * destruct (m_killed m') as [sig|] eqn:Hk.
        -- eexists _, _. eapply sstep_killed; eassumption.
        -- eexists _, _. eapply sstep_exit; eassumption.
      * destruct (materialize_model_accesses m' (syscall_effect_accesses eff))
          as [m''|] eqn:Hm.
        -- eexists _, _. eapply sstep_syscall; eassumption.
        -- eexists _, _. eapply sstep_syscall_materialization_fault; eassumption.
    + eexists _, _. eapply sstep_syscall_unmodeled; eassumption.
  - destruct (mi_account_step segs ms m) as [[ms' m']| |] eqn:Ha.
    + eexists _, _. eapply sstep_instr; eassumption.
    + eexists _, _. eapply sstep_instr_fault; eassumption.
    + destruct (vdso_entry_fn segs (ms_pc ms)) as [fn|] eqn:Hv.
      * destruct (vdso_fn_sysno fn) as [n|] eqn:Hn.
        -- destruct (receptive_ex (sys_input segs ms (Z_to_bv 64 n)) m)
             as [[eff m' evs|] Hs].
           ++ destruct (classic (eff_ret eff = errno_ret EFAULT)) as [Hf|Hf].
              ** eexists _, _. eapply sstep_vdso_unmodeled; try eassumption.
                 right. right. exists n, eff, m', evs. auto.
              ** destruct (m_halted m') as [code|] eqn:Hh'.
                 { eexists _, _. eapply sstep_vdso_unmodeled; try eassumption.
                   right. right. exists n, eff, m', evs.
                   split; [exact Hn|]. split; [exact Hs|]. right. congruence. }
                 destruct (materialize_model_accesses m' (syscall_effect_accesses eff))
                   as [m''|] eqn:Hm.
                 { eexists _, _. eapply sstep_vdso_call; eassumption. }
                 { eexists _, _. eapply sstep_vdso_materialization_fault; eassumption. }
           ++ eexists _, _. eapply sstep_vdso_unmodeled; try eassumption.
              right. left. exists n. auto.
        -- eexists _, _. eapply sstep_vdso_unmodeled; try eassumption. left. exact Hn.
      * eexists _, _. eapply sstep_instr_unmodeled; eassumption.
Qed.

Lemma refusal_b_with_lim : forall i m L r,
  refusal_b i (with_lim L m) r = refusal_b i m r.
Proof. intros. reflexivity. Qed.

Lemma account_step_ok_lim : forall segs ms m ms' m' L,
  vm_limit (m_vmmaps m) <= L ->
  mi_account_step segs ms m = MachineOk (ms', m') ->
  mi_account_step segs ms (with_lim L m) = MachineOk (ms', with_lim L m').
Proof.
  intros segs ms m ms' m' L HL H. unfold mi_account_step in *.
  destruct (RiscvSemantics.step_accesses segs ms) as [report| |]; [|discriminate|discriminate].
  destruct (materialize_model_accesses m (accessed_ranges _ report)) as [m1|] eqn:E;
    [|discriminate].
  injection H as <- <-.
  rewrite (materialize_lim_mono _ _ _ L HL E). reflexivity.
Qed.

Lemma account_step_unmodeled_lim : forall segs ms m L,
  mi_account_step segs ms m = MachineUnmodeled ->
  mi_account_step segs ms (with_lim L m) = MachineUnmodeled.
Proof.
  intros segs ms m L H. unfold mi_account_step in *.
  destruct (RiscvSemantics.step_accesses segs ms) as [report| |]; [|discriminate|reflexivity].
  destruct (materialize_model_accesses m (accessed_ranges _ report)); discriminate.
Qed.

Section Sim.

Variable Inv : Model -> Prop.

Hypothesis spec_fwd : forall i m o L, vm_limit (m_vmmaps m) <= L ->
  syscall_spec i m o -> syscall_spec i (with_lim L m) (outcome_with_lim L o).

Hypothesis spec_pres : forall i m eff m' evs, syscall_spec i m (Ok eff m' evs) ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).

Hypothesis spec_back : forall i m L eff m' evs,
  Inv m -> vm_limit (m_vmmaps m) <= L ->
  alloc_budget_refused_b i m = false ->
  syscall_spec i (with_lim L m) (Ok eff m' evs) ->
  refusal_b i m (eff_ret eff) = false ->
  exists eff2 m2 evs2,
    syscall_spec i m (Ok eff2 m2 evs2) /\ refusal_b i m (eff_ret eff2) = false.

Hypothesis inv_step : forall segs ms m evs c',
  Inv m -> sstep segs (mkCfg ms m) evs (SNext c') -> Inv (cfg_model c').

Hypothesis inv_init : forall segs pc ph sp brk0 mbase rnd lim inp,
  Inv (cfg_model (init_config segs pc ph sp brk0 mbase rnd lim inp)).

(** THE ONE-STEP SIMULATION. *)
Lemma sim_step : forall segs cfg L ms m evs st,
  Inv m -> vm_limit (m_vmmaps m) <= L ->
  ~ budget_refused_at segs (mkCfg ms m) ->
  sstep_cfg segs cfg (mkCfg ms m) evs st ->
  match st with
  | SError => exists evs', sstep_cfg segs cfg (mkCfg ms (with_lim L m)) evs' SError
  | SNext c' =>
      sstep_cfg segs cfg (mkCfg ms (with_lim L m)) evs
        (SNext (mkCfg (cfg_ms c') (with_lim L (cfg_model c'))))
      /\ vm_limit (m_vmmaps (cfg_model c')) <= L
  end.
Proof.
  intros segs cfg L ms m evs st HI HL Hnb H.
  inversion H; subst; cbn [cfg_ms cfg_model].
  - (* instruction *)
    split.
    + eapply sstep_cfg_instr; try eassumption.
      apply account_step_ok_lim; assumption.
    + cbn [cfg_model].
      match goal with Ha : mi_account_step _ _ _ = MachineOk _ |- _ =>
        destruct (mi_account_step_model_frame _ _ _ _ _ Ha) as (_ & E & _) end.
      rewrite E. exact HL.
  - (* instruction fault: a real one, or a first touch the budget refuses *)
    match goal with Ha : mi_account_step _ _ _ = MachineFault |- _ => rename Ha into Hacc end.
    unfold mi_account_step in Hacc.
    destruct (RiscvSemantics.step_accesses segs ms) as [report| |] eqn:Es; [| |discriminate].
    + destruct (materialize_model_accesses m (accessed_ranges _ report)) eqn:Em; [discriminate|].
      exfalso. apply Hnb. split; [assumption|]. left. split; [assumption|].
      left. exists report. split; assumption.
    + exists []. eapply sstep_cfg_instr_fault; try eassumption.
      unfold mi_account_step. rewrite Es. reflexivity.
  - exists []. eapply sstep_cfg_instr_unmodeled; try eassumption.
    apply account_step_unmodeled_lim; assumption.
  - (* vDSO call *)
    match goal with
    | Hs : syscall_spec _ m (Ok ?eff ?m1 ?evs), Hm : materialize_model_accesses ?m1 _ = Some ?m2 |- _ =>
        pose proof (spec_fwd _ _ _ L HL Hs) as Hs';
        pose proof (spec_pres _ _ _ _ _ Hs) as Hp;
        pose proof (materialize_lim_limit _ _ _ Hm) as Hp2;
        assert (Hm' : materialize_model_accesses (with_lim L m1) (syscall_effect_accesses eff)
                      = Some (with_lim L m2))
          by (apply materialize_lim_mono; [rewrite Hp; exact HL | exact Hm])
    end.
    split.
    + change (sstep_cfg segs cfg (mkCfg ms (with_lim L m)) evs
        (SNext (mkCfg (vdso_post segs ms (with_lim L m) (vdso_frame segs) eff)
                      (with_vdso_bump (with_lim L model''))))).
      eapply sstep_cfg_vdso_call; try eassumption.
      apply account_step_unmodeled_lim; assumption.
    + cbn [cfg_model]. change (vm_limit (m_vmmaps (with_vdso_bump model''))) with
        (vm_limit (m_vmmaps model'')). lia.
  - exfalso. apply Hnb. split; [assumption|]. left. split; [assumption|].
    right. split; [assumption|].
    match goal with Hs : syscall_spec _ m (Ok ?e ?m1 ?v), Hf : vdso_entry_fn _ _ = Some ?f, Hn : vdso_fn_sysno _ = Some ?k |- _ =>
      exists f, k, e, m1, v end. auto 10.
  - (* vDSO decline *)
    exists []. eapply sstep_cfg_vdso_unmodeled; try eassumption.
    + apply account_step_unmodeled_lim; assumption.
    + match goal with Hu : vdso_call_unmodeled _ _ _ _ |- _ => rename Hu into Hun end.
      destruct Hun as [Hn | [(n & Hn & Hs) | (n & eff & m1 & evs1 & Hn & Hs & Hr)]].
      * left. exact Hn.
      * right. left. exists n. split; [exact Hn|]. exact (spec_fwd _ _ _ L HL Hs).
      * right. right. exists n, eff, (with_lim L m1), evs1.
        split; [exact Hn|]. split; [exact (spec_fwd _ _ _ L HL Hs)|]. exact Hr.
  - (* syscall *)
    match goal with
    | Hs : syscall_spec _ m (Ok ?eff ?m1 ?evs), Hm : materialize_model_accesses ?m1 _ = Some ?m2 |- _ =>
        pose proof (spec_fwd _ _ _ L HL Hs) as Hs';
        pose proof (spec_pres _ _ _ _ _ Hs) as Hp;
        pose proof (materialize_lim_limit _ _ _ Hm) as Hp2;
        assert (Hm' : materialize_model_accesses (with_lim L m1) (syscall_effect_accesses eff)
                      = Some (with_lim L m2))
          by (apply materialize_lim_mono; [rewrite Hp; exact HL | exact Hm])
    end.
    split.
    + eapply sstep_cfg_syscall; try eassumption.
      (* the filter's verdict: a refusal spurious at [hi] is spurious at [lo] *)
      intros (Hoff & Hr & (eff2 & m2 & evs2 & Hs2 & Hnr2)).
      rewrite refusal_b_with_lim in Hr, Hnr2.
      assert (Hmark : alloc_budget_refused_b (sys_input segs ms x8) m = false).
      { destruct (alloc_budget_refused_b (sys_input segs ms x8) m) eqn:E; [|reflexivity].
        exfalso. apply Hnb. split; [assumption|]. right. exists x8. split; [assumption|].
        left. exact E. }
      destruct (spec_back _ _ _ _ _ _ HI HL Hmark Hs2 Hnr2) as (eff3 & m3 & evs3 & Hs3 & Hnr3).
      match goal with Hns : ~ spurious_refusal_cfg _ _ _ _ |- _ => apply Hns end.
      split; [exact Hoff|]. split; [exact Hr|]. exists eff3, m3, evs3. split; assumption.
    + cbn [cfg_model]. lia.
  - exfalso. apply Hnb. split; [assumption|]. right. exists x8. split; [assumption|].
    right. match goal with Hs : syscall_spec _ m (Ok ?e ?m1 ?v) |- _ => exists e, m1, v end. auto.
  - (* exit *)
    match goal with Hs : syscall_spec _ m (Ok ?eff ?m1 ?evs) |- _ =>
      pose proof (spec_fwd _ _ _ L HL Hs) as Hs'; pose proof (spec_pres _ _ _ _ _ Hs) as Hp end.
    split.
    + match goal with Hs : syscall_spec _ m (Ok ?e ?m1 ?v), Hc : m_halted ?m1 = Some ?k,
                      Hx : ms_svc_pending ms = Some ?x |- _ =>
        refine (sstep_cfg_exit segs cfg ms (with_lim L m) x e (with_lim L m1) v k _ _ Hs' _ _);
        assumption end.
    + cbn [cfg_model]. lia.
  - match goal with Hs : syscall_spec _ m (Ok ?eff ?m1 ?evs) |- _ =>
      pose proof (spec_fwd _ _ _ L HL Hs) as Hs'; pose proof (spec_pres _ _ _ _ _ Hs) as Hp end.
    split.
    + match goal with Hs : syscall_spec _ m (Ok ?e ?m1 ?v), Hc : m_killed ?m1 = Some ?k,
                      Hx : ms_svc_pending ms = Some ?x |- _ =>
        refine (sstep_cfg_killed segs cfg ms (with_lim L m) x e (with_lim L m1) v k _ _ Hs' _);
        assumption end.
    + cbn [cfg_model]. lia.
  - exists []. eapply sstep_cfg_syscall_unmodeled; try eassumption.
    match goal with Hs : syscall_spec _ m Unmodeled |- _ => exact (spec_fwd _ _ _ L HL Hs) end.
Qed.

Lemma not_reaches_step : forall segs cfg c evs c',
  ~ reaches_budget_refused_cfg segs cfg c ->
  sstep_cfg segs cfg c evs (SNext c') ->
  ~ reaches_budget_refused_cfg segs cfg c'.
Proof.
  intros segs cfg c evs c' Hn Hs (tr & c2 & Hstar & Hb). apply Hn.
  exists (evs ++ tr), c2. split; [eapply star_cfg_step; eassumption | exact Hb].
Qed.

Lemma not_reaches_here : forall segs cfg c,
  ~ reaches_budget_refused_cfg segs cfg c -> ~ budget_refused_at segs c.
Proof.
  intros segs cfg c Hn Hb. apply Hn. exists [], c. split; [apply star_cfg_refl | exact Hb].
Qed.

(** THE INDUCTION, at a configuration. *)
Theorem must_exit_lim_down_at : forall cfg segs S L chi,
  must_exit_in_at_cfg cfg segs S chi ->
  forall ms m, chi = mkCfg ms (with_lim L m) ->
  Inv m -> vm_limit (m_vmmaps m) <= L ->
  ~ reaches_budget_refused_cfg segs cfg (mkCfg ms m) ->
  must_exit_in_at_cfg cfg segs S (mkCfg ms m).
Proof.
  intros cfg segs S L chi H.
  induction H as [c code Hh Hin Hk | c Hnone Hprog Hnoerr Hnext IH];
    intros ms m -> HI HL Hnr.
  - eapply must_exit_in_at_cfg_halted; [exact Hh | exact Hin | exact Hk].
  - pose proof (not_reaches_here _ _ _ Hnr) as Hnb.
    apply must_exit_in_at_cfg_running.
    + exact Hnone.
    + destruct (sstep_total segs ms m Hnone) as (evs & st & Hs).
      apply (sstep_cfg_progress segs cfg ms m evs st); [| exact Hs].
      intros x8 _. apply refusal_decided_classic.
    + intros evs Herr.
      destruct (sim_step segs cfg L ms m evs SError HI HL Hnb Herr) as (evs' & Herr').
      exact (Hnoerr evs' Herr').
    + intros evs [ms' m'] Hs.
      destruct (sim_step segs cfg L ms m evs _ HI HL Hnb Hs) as (Hs' & HL').
      eapply (IH evs _ Hs' ms' m' eq_refl).
      * exact (inv_step segs ms m evs _ HI (sstep_cfg_sub _ _ _ _ _ Hs)).
      * exact HL'.
      * exact (not_reaches_step _ _ _ _ _ Hnr Hs).
Qed.

(** The initial configuration at [hi] is the one at [lo] with the limit raised. *)
Lemma init_config_lim : forall segs pc ph sp brk0 mbase rnd lo hi inp,
  init_config segs pc ph sp brk0 mbase rnd hi inp
  = mkCfg (cfg_ms (init_config segs pc ph sp brk0 mbase rnd lo inp))
          (with_lim hi (cfg_model (init_config segs pc ph sp brk0 mbase rnd lo inp))).
Proof. reflexivity. Qed.

Theorem must_exit_lim_down_scfg : forall cfg (img : Image) (lo hi : Z) (S : list word) en inp,
  lo <= hi ->
  ~ run_scfg_budget_refused cfg img lo en inp ->
  must_exit_in_scfg cfg S img hi en inp ->
  must_exit_in_scfg cfg S img lo en inp.
Proof.
  intros cfg [segs pc ph] lo hi S [sp brk0 mbase rnd] inp Hle Hnr Hme.
  cbn [must_exit_in_scfg run_scfg_budget_refused] in *.
  rewrite init_config_lim with (lo := lo) in Hme.
  destruct (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lo inp)
    as [ms m] eqn:Ei.
  eapply (must_exit_lim_down_at cfg _ S hi _ Hme ms m eq_refl).
  - pose proof (inv_init (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lo inp) as H0.
    rewrite Ei in H0. exact H0.
  - assert (E : vm_limit (m_vmmaps (cfg_model (init_config (run_segments segs inp sp mbase)
                  pc ph sp brk0 mbase rnd lo inp))) = lo) by reflexivity.
    rewrite Ei in E. cbn [cfg_model] in E. lia.
  - exact Hnr.
Qed.

End Sim.
