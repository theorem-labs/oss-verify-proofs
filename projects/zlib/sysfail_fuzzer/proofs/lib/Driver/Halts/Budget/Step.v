(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Specs Run RiscvSemantics Monad Vdso.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Ledger Syscall StepFacts.
Local Open Scope Z_scope.

Theorem lift_step lim hi segs cfg c es r :
  sstep_cfg segs cfg c es r -> ledger_ok lim (cfg_model c) -> lim <= hi ->
  ~ budget_refused_at segs c -> sstep_cfg segs cfg (set_limit hi c) es (limit_step_result hi r).
Proof.
  intros HS. destruct HS; intros HL Hlim Hno; cbn [cfg_model] in HL;
    cbn [limit_step_result set_limit cfg_model cfg_ms].
  - apply sstep_cfg_instr; [assumption|assumption|]. eapply (instruction_with_larger_limit segs ms model ms' model' hi); [|assumption].
    destruct HL as [_ [_ E]]. now rewrite E.
  - apply sstep_cfg_instr_fault; [assumption|assumption|].
    eapply instruction_error_without_budget_refusal; eassumption.
  - apply sstep_cfg_instr_unmodeled; try assumption. now apply instruction_unmodeled_with_limit.
  - eapply (sstep_cfg_vdso_call segs cfg ms (set_model_limit hi model) fn n eff (set_model_limit hi model') (set_model_limit hi model'') evs); try eassumption.
    + apply instruction_unmodeled_with_limit. assumption.
    + eapply outcome_up; [eapply vdso_checks|]; eassumption.
    + eapply low_materializes; eassumption.
  - exfalso. apply Hno. eapply vdso_budget; eassumption.
  - eapply sstep_cfg_vdso_unmodeled; try eassumption.
    + apply instruction_unmodeled_with_limit. assumption.
    + apply vdso_bad_iff. assumption.
  - assert (C : same_checks hi (sys_input segs ms x8) model) by (eapply pending_checks; eassumption).
    eapply (sstep_cfg_syscall segs cfg ms (set_model_limit hi model) x8 eff (set_model_limit hi model') (set_model_limit hi model'') evs); try eassumption.
    + eapply outcome_up; eassumption.
    + intros F. apply (proj2 (spurious_iff _ _ _ _ _ C)) in F. contradiction.
    + eapply low_materializes; eassumption.
  - exfalso. apply Hno. eapply trap_budget; eassumption.
  - eapply (sstep_cfg_exit segs cfg ms (set_model_limit hi model) x8 eff (set_model_limit hi model') evs code); try eassumption.
    eapply outcome_up; [eapply pending_checks|]; eassumption.
  - eapply (sstep_cfg_killed segs cfg ms (set_model_limit hi model) x8 eff (set_model_limit hi model') evs sig); try eassumption.
    eapply outcome_up; [eapply pending_checks|]; eassumption.
  - eapply sstep_cfg_syscall_unmodeled; try eassumption.
    assert (C : same_checks hi (sys_input segs ms x8) model) by (eapply pending_checks; eassumption).
    apply (proj1 (unmodeled_iff _ _ _ C)); assumption.
Qed.

Theorem reflect_progress lim hi segs cfg c ev succ :
  sstep_cfg segs cfg (set_limit hi c) ev (SNext succ) ->
  ledger_ok lim (cfg_model c) -> lim <= hi -> ~ budget_refused_at segs c ->
  exists ev' st, sstep_cfg segs cfg c ev' st.
Proof.
  intros HS HL Hlim Hno. destruct c as [ms m]. cbn [cfg_model] in HL.
  inversion HS; subst.
  - eapply instruction_progress; eassumption.
  - match goal with
    | N : vdso_fn_sysno ?fn = Some ?n, O : syscall_spec _ _ (Ok _ _ _) |- _ =>
      destruct (outcome_down _ _ _ _ _ _ (vdso_checks hi segs ms m fn n N) O) as [sm [Os ->]]
    end.
    eapply vdso_progress; try eassumption. eapply unmodeled_instruction_down; eassumption.
  - match goal with
    | S : ms_svc_pending ms = Some ?x, O : syscall_spec _ _ (Ok _ _ _) |- _ =>
        assert (C : same_checks hi (sys_input segs ms x) m) by (eapply pending_checks; eassumption);
        destruct (outcome_down _ _ _ _ _ _ C O) as [sm [Os ->]]
    end.
    eapply normal_syscall_progress; try eassumption.
    intro F. apply (proj1 (spurious_iff _ _ _ _ _ C)) in F. contradiction.
  - match goal with
    | S : ms_svc_pending ms = Some ?x, O : syscall_spec _ _ (Ok _ _ _) |- _ =>
        assert (C : same_checks hi (sys_input segs ms x) m) by (eapply pending_checks; eassumption);
        destruct (outcome_down _ _ _ _ _ _ C O) as [sm [Os ->]]
    end.
    do 2 eexists. eapply sstep_cfg_exit; eassumption.
  - match goal with
    | S : ms_svc_pending ms = Some ?x, O : syscall_spec _ _ (Ok _ _ _) |- _ =>
        assert (C : same_checks hi (sys_input segs ms x) m) by (eapply pending_checks; eassumption);
        destruct (outcome_down _ _ _ _ _ _ C O) as [sm [Os ->]]
    end.
    do 2 eexists. eapply sstep_cfg_killed; eassumption.
Qed.
