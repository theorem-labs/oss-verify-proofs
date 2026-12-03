(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Import ListNotations.
Local Open Scope Z_scope.

Definition set_model_limit (lim : Z) (m : Model) : Model :=
  let h := m_vmmaps m in
  with_vmmaps (mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h)
    (vm_start_brk h) (vm_brk h) lim (vm_mmap_base h) (vm_init_sp h)) m.

Definition set_limit lim c := mkCfg (cfg_ms c) (set_model_limit lim (cfg_model c)).

Lemma set_limit_init segs pc ph sp brk mb dr lo hi inp :
  set_limit hi (init_config segs pc ph sp brk mb dr lo inp) =
  init_config segs pc ph sp brk mb dr hi inp.
Proof. reflexivity. Qed.

Lemma materialize_with_larger_limit m accesses m' hi :
  vm_limit (m_vmmaps m) <= hi ->
  materialize_model_accesses m accesses = Some m' ->
  materialize_model_accesses (set_model_limit hi m) accesses = Some (set_model_limit hi m').
Proof.
  intros Hlim. unfold materialize_model_accesses, materialize_accesses.
  change (vm_backing_used (set_model_limit hi m)) with (vm_backing_used m).
  change (m_vm_lazy (set_model_limit hi m)) with (m_vm_lazy m).
  change (m_vm_materialized (set_model_limit hi m)) with (m_vm_materialized m).
  change (vm_limit (m_vmmaps (set_model_limit hi m))) with hi.
  destruct (newly_materialized_pages (m_vm_lazy m) (m_vm_materialized m) accesses) as [|p ps].
  - intros [= <-]. reflexivity.
  - destruct (_ <=? vm_limit (m_vmmaps m)) eqn:E; [|discriminate].
    intros [= <-]. apply Z.leb_le in E.
    rewrite (proj2 (Z.leb_le _ hi) (Z.le_trans _ _ _ E Hlim)). reflexivity.
Qed.

Lemma instruction_with_larger_limit segs ms m ms' m' hi :
  vm_limit (m_vmmaps m) <= hi ->
  mi_account_step segs ms m = MachineOk (ms',m') ->
  mi_account_step segs ms (set_model_limit hi m) = MachineOk (ms',set_model_limit hi m').
Proof.
  intros Hlim. unfold mi_account_step. destruct (step_accesses segs ms) as [report| |]; try discriminate.
  destruct (materialize_model_accesses m (@accessed_ranges _ report)) as [m1|] eqn:E; [|discriminate].
  intros [= <- <-]. rewrite (materialize_with_larger_limit _ _ _ _ Hlim E). reflexivity.
Qed.

Lemma instruction_error_without_budget_refusal segs ms m hi :
  m_halted m = None -> ms_svc_pending ms = None -> ~ budget_refused_at segs (mkCfg ms m) ->
  mi_account_step segs ms m = MachineFault -> mi_account_step segs ms (set_model_limit hi m) = MachineFault.
Proof.
  intros Hrun Hsvc Hno. unfold mi_account_step. destruct (step_accesses segs ms) as [report| |] eqn:E.
  - destruct (materialize_model_accesses m (@accessed_ranges _ report)) eqn:M; [discriminate|].
    exfalso. apply Hno. split; [exact Hrun|]. left. split; [exact Hsvc|].
    left. exists report. split; assumption.
  - reflexivity.
  - discriminate.
Qed.

Lemma instruction_unmodeled_with_limit segs ms m hi :
  mi_account_step segs ms m = MachineUnmodeled ->
  mi_account_step segs ms (set_model_limit hi m) = MachineUnmodeled.
Proof.
  unfold mi_account_step. destruct (step_accesses segs ms) as [report| |]; [|discriminate|reflexivity].
  destruct (materialize_model_accesses m (@accessed_ranges _ report)); discriminate.
Qed.

Definition limit_step_result hi r :=
  match r with SNext c => SNext (set_limit hi c) | SError => SError end.
