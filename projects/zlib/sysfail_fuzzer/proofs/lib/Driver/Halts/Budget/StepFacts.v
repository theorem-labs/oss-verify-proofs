(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Specs Run Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Table Syscall Ledger.
Local Open Scope Z_scope.

Lemma pending_checks lim hi segs ms m n :
  ledger_ok lim m -> lim <= hi -> m_halted m = None -> ms_svc_pending ms = Some n ->
  ~ budget_refused_at segs (mkCfg ms m) -> same_checks hi (sys_input segs ms n) m.
Proof.
  intros HL Hlim Hrun Hsvc Hno. eapply syscall_commutes; [exact HL|exact Hlim|].
  destruct (alloc_budget_refused_b (sys_input segs ms n) m) eqn:B; [|reflexivity].
  exfalso. apply Hno. split; [exact Hrun|right; exists n; split; [exact Hsvc|now left]].
Qed.

Lemma vdso_checks hi segs ms m fn n : vdso_fn_sysno fn = Some n ->
  same_checks hi (sys_input segs ms (Z_to_bv 64 n)) m.
Proof.
  intros E eff. apply ordinary_check. destruct fn; cbn [vdso_fn_sysno] in E; try discriminate;
    injection E as <-; vm_compute; intuition discriminate.
Qed.

Lemma vdso_bad_iff segs hi ms m fn :
  vdso_call_unmodeled segs ms m fn <-> vdso_call_unmodeled segs ms (set_model_limit hi m) fn.
Proof.
  unfold vdso_call_unmodeled. split; intros [H|[(n & N & U)|(n & eff & m' & es & N & O & Bad)]];
    try (left; exact H); right.
  - left. exists n. split; [exact N|]. exact (proj1 (unmodeled_iff _ _ _ (vdso_checks _ _ _ _ _ _ N)) U).
  - right. exists n, eff, (set_model_limit hi m'), es. split; [exact N|].
    split; [exact (outcome_up _ _ _ _ _ _ (vdso_checks _ _ _ _ _ _ N) O)|exact Bad].
  - left. exists n. split; [exact N|]. exact (proj2 (unmodeled_iff _ _ _ (vdso_checks _ _ _ _ _ _ N)) U).
  - right. destruct (outcome_down _ _ _ _ _ _ (vdso_checks _ _ _ _ _ _ N) O) as [s [Os ->]].
    exists n, eff, s, es. auto.
Qed.

Lemma unmodeled_instruction_down segs hi ms m :
  mi_account_step segs ms (set_model_limit hi m) = MachineUnmodeled ->
  mi_account_step segs ms m = MachineUnmodeled.
Proof.
  unfold mi_account_step. destruct (step_accesses segs ms) as [rep| |]; [|discriminate|reflexivity].
  destruct (materialize_model_accesses (set_model_limit hi m) _); discriminate.
Qed.

Lemma low_materializes lim hi i m eff m' es ms' :
  ledger_ok lim m -> lim <= hi -> syscall_spec i m (Ok eff m' es) ->
  materialize_model_accesses m' (syscall_effect_accesses eff) = Some ms' ->
  materialize_model_accesses (set_model_limit hi m') (syscall_effect_accesses eff) = Some (set_model_limit hi ms').
Proof.
  intros HL Hlim H. apply materialize_with_larger_limit.
  destruct (syscall_ledger _ _ _ _ _ _ H HL) as [_ [_ E]]. now rewrite E.
Qed.

Lemma trap_budget segs ms m n eff m' es :
  m_halted m = None -> ms_svc_pending ms = Some n ->
  syscall_spec (sys_input segs ms n) m (Ok eff m' es) -> m_halted m' = None ->
  materialize_model_accesses m' (syscall_effect_accesses eff) = None ->
  budget_refused_at segs (mkCfg ms m).
Proof. intros. split; [assumption|right; exists n; split; [assumption|right; exists eff, m', es; auto]]. Qed.

Lemma vdso_budget segs ms m fn n eff m' es :
  m_halted m = None -> ms_svc_pending ms = None -> mi_account_step segs ms m = MachineUnmodeled ->
  vdso_entry_fn segs (ms_pc ms) = Some fn -> vdso_fn_sysno fn = Some n ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 n)) m (Ok eff m' es) ->
  eff_ret eff <> errno_ret EFAULT -> m_halted m' = None ->
  materialize_model_accesses m' (syscall_effect_accesses eff) = None -> budget_refused_at segs (mkCfg ms m).
Proof.
  intros. split; [assumption|left; split; [assumption|right; split; [assumption|]]].
  exists fn, n, eff, m', es. auto 7.
Qed.

Lemma normal_syscall_progress segs cfg ms m x8 eff m' es :
  m_halted m = None -> ms_svc_pending ms = Some x8 ->
  syscall_spec (sys_input segs ms x8) m (Ok eff m' es) ->
  ~ spurious_refusal_cfg cfg (sys_input segs ms x8) m eff -> m_halted m' = None ->
  exists ev st, sstep_cfg segs cfg (mkCfg ms m) ev st.
Proof.
  intros. destruct (materialize_model_accesses m' (syscall_effect_accesses eff)) eqn:M;
    do 2 eexists; [eapply sstep_cfg_syscall|eapply sstep_cfg_syscall_materialization_fault]; eassumption.
Qed.

Lemma vdso_progress segs cfg ms m fn n eff m' es :
  m_halted m = None -> ms_svc_pending ms = None -> mi_account_step segs ms m = MachineUnmodeled ->
  vdso_entry_fn segs (ms_pc ms) = Some fn -> vdso_fn_sysno fn = Some n ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 n)) m (Ok eff m' es) ->
  eff_ret eff <> errno_ret EFAULT -> m_halted m' = None ->
  exists ev st, sstep_cfg segs cfg (mkCfg ms m) ev st.
Proof.
  intros. destruct (materialize_model_accesses m' (syscall_effect_accesses eff)) eqn:M;
    do 2 eexists; [eapply sstep_cfg_vdso_call|eapply sstep_cfg_vdso_materialization_fault]; eassumption.
Qed.

Lemma instruction_progress segs cfg hi ms m ms' big :
  m_halted m = None -> ms_svc_pending ms = None ->
  mi_account_step segs ms (set_model_limit hi m) = MachineOk (ms',big) ->
  exists ev st, sstep_cfg segs cfg (mkCfg ms m) ev st.
Proof.
  intros Hr Hsvc H. destruct (mi_account_step segs ms m) as [[s m']| |] eqn:M.
  - do 2 eexists. eapply sstep_cfg_instr; eassumption.
  - do 2 eexists. eapply sstep_cfg_instr_fault; eassumption.
  - rewrite (instruction_unmodeled_with_limit _ _ _ hi M) in H. discriminate.
Qed.
