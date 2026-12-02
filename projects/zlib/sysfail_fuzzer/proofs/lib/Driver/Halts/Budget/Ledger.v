(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run RiscvSemantics Monad Specs.
From LinuxProcessSemantics.Common Require Import WfInvariant.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import
  DispatchCompute Mm.Mmap Mm.Mremap Mm.Madvise Mm.Mprotect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Frame Table LazyRanges Checker.

Definition backing_at lim (m : Model) := LZ_NZ m /\ vm_limit (m_vmmaps m) = lim.
Definition ledger_ok lim m := WF m /\ backing_at lim m.

Local Lemma forgotten_limit rs m :
  vm_limit (m_vmmaps (forget_vm_ranges rs m)) = vm_limit (m_vmmaps m).
Proof.
  revert m. induction rs as [|[a n] rs IH]; intros m; [reflexivity|].
  cbn [forget_vm_ranges]. rewrite IH. reflexivity.
Qed.

Local Lemma nz_return eff r m es lim :
  backing_at lim m ->
  match check_ret_only eff r m es with CheckOk m' _ => backing_at lim m' | _ => True end.
Proof.
  intros H. destruct eff as [x [|?] [|?] [|?] [|?] [|?]]; try exact I.
  cbn [check_ret_only]. destruct (bv_eqb x r); [exact H|exact I].
Qed.

Local Ltac nz_state :=
  lazymatch goal with
  | |- LZ_NZ (with_mmap_backing _ _ _ _) => apply nonempty_backing; nz_state
  | |- LZ_NZ (with_mmap_replacement _ _ _ _) => unfold with_mmap_replacement; nz_state
  | |- LZ_NZ (with_mmap_destroyed _ _ _ _) => apply nonempty_forget; nz_state
  | |- LZ_NZ (with_brk_next _ _ _) => apply nonempty_forget_many; nz_state
  | |- LZ_NZ (vm_forget_range _ _ _) => apply nonempty_forget; nz_state
  | |- LZ_NZ (mremap_model_next _ _ _ _ _) => now apply nonempty_mremap
  | |- _ => assumption
  end.

Local Ltac limit_state :=
  first [assumption |
    lazymatch goal with
    | |- vm_limit (m_vmmaps (with_mmap_replacement _ _ _ _)) = _ => unfold with_mmap_replacement; limit_state
    | |- vm_limit (m_vmmaps (with_mmap_backing ?f _ _ _)) = _ => unfold with_mmap_backing; destruct (mmap_noreserve_b f); limit_state
    | |- vm_limit (m_vmmaps (with_brk_next _ _ _)) = _ => unfold with_brk_next; rewrite forgotten_limit; limit_state
    end].

Local Ltac nz_result :=
  cbv beta iota zeta;
  lazymatch goal with
  | |- True => exact I
  | |- backing_at _ _ => split; [nz_state|limit_state]
  | |- match check_ret_only _ _ _ _ with _ => _ end => apply nz_return; split; assumption
  | |- match (match ?d with _ => _ end) with _ => _ end => destruct d; nz_result
  | |- match ?c with _ => _ end => let f := calc_head c in unfold f; nz_result
  end.

Local Lemma brk_nz r eff m lim :
  backing_at lim m -> match check_brk r eff m with CheckOk m' _ => backing_at lim m' | _ => True end.
Proof. intros [H Hl]. unfold check_brk. nz_result. Qed.

Local Lemma mmap_nz a n p f fd off eff m lim :
  backing_at lim m -> match check_mmap a n p f fd off eff m with CheckOk m' _ => backing_at lim m' | _ => True end.
Proof. intros [H Hl]. unfold check_mmap. nz_result. Qed.

Local Lemma munmap_nz a n eff m lim :
  backing_at lim m -> match check_munmap a n eff m with CheckOk m' _ => backing_at lim m' | _ => True end.
Proof. intros [H Hl]. unfold check_munmap. nz_result. Qed.

Local Lemma mremap_nz o on nn f eff m lim :
  backing_at lim m -> match check_mremap o on nn f eff m with CheckOk m' _ => backing_at lim m' | _ => True end.
Proof. intros [H Hl]. unfold check_mremap. nz_result. Qed.

Local Lemma mprotect_nz a n p eff m lim :
  backing_at lim m -> match check_mprotect a n p eff m with CheckOk m' _ => backing_at lim m' | _ => True end.
Proof. intros [H Hl]. unfold check_mprotect. nz_result. Qed.

Local Lemma madvise_nz a n adv eff m lim :
  backing_at lim m -> match check_madvise a n adv eff m with CheckOk m' _ => backing_at lim m' | _ => True end.
Proof. intros [H Hl]. unfold check_madvise. nz_result. Qed.


Lemma check_ledger lim i eff m m' es :
  check_syscall i eff m = CheckOk m' es -> ledger_ok lim m -> ledger_ok lim m'.
Proof.
  intros HC [HW HB].
  destruct (in_dec Z.eq_dec (bv_unsigned (in_sysno i)) (214 :: 215 :: 216 :: 222 :: 226 :: 233 :: nil)%Z) as [HN|HN].
  - cbn [In] in HN.
    destruct HN as [HN|[HN|[HN|[HN|[HN|[HN|[]]]]]]]; symmetry in HN.
    + rewrite (check_syscall_brk _ _ _ HN) in HC. split.
      * exact (check_brk_WF _ _ _ _ _ HC HW).
      * pose proof (brk_nz (in_arg i 0) eff m lim HB) as H; rewrite HC in H; exact H.
    + rewrite (check_syscall_munmap _ _ _ HN) in HC. split.
      * exact (check_munmap_WF _ _ _ _ _ _ HC HW).
      * pose proof (munmap_nz (in_arg i 0) (in_arg i 1) eff m lim HB) as H; rewrite HC in H; exact H.
    + rewrite (check_syscall_mremap _ _ _ HN) in HC. split.
      * exact (check_mremap_WF _ _ _ _ _ _ _ _ HC HW).
      * pose proof (mremap_nz (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3) eff m lim HB) as H; rewrite HC in H; exact H.
    + rewrite (check_syscall_mmap _ _ _ HN) in HC. split.
      * exact (check_mmap_WF _ _ _ _ _ _ _ _ _ _ HC HW).
      * pose proof (mmap_nz (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3) (in_arg i 4) (in_arg i 5) eff m lim HB) as H; rewrite HC in H; exact H.
    + rewrite (check_syscall_mprotect _ _ _ HN) in HC. split.
      * exact (check_mprotect_WF _ _ _ _ _ _ _ HC HW).
      * pose proof (mprotect_nz (in_arg i 0) (in_arg i 1) (in_arg i 2) eff m lim HB) as H; rewrite HC in H; exact H.
    + rewrite (check_syscall_madvise _ _ _ HN) in HC. split.
      * exact (check_madvise_WF _ _ _ _ _ _ _ HC HW).
      * pose proof (madvise_nz (in_arg i 0) (in_arg i 1) (int32 (in_arg i 2)) eff m lim HB) as H; rewrite HC in H; exact H.

  - pose proof (ordinary_vm_frame i eff m HN) as F. rewrite HC in F.
    change (m_vm m' = m_vm m) in F. split; [exact (WF_of_vm_eq _ _ F HW)|].
    destruct HB as [NZ HL]. split; [exact (LZ_NZ_of_vm_eq _ _ F NZ)|].
    unfold m_vmmaps. rewrite F. exact HL.
Qed.

Lemma syscall_ledger lim i m eff m' es :
  syscall_spec i m (Ok eff m' es) -> ledger_ok lim m -> ledger_ok lim m'.
Proof. intros H. exact (check_ledger _ _ _ _ _ _ (check_syscall_complete_ok _ _ _ _ _ H)). Qed.

Lemma materialize_ledger lim m acc m' :
  materialize_model_accesses m acc = Some m' -> ledger_ok lim m -> ledger_ok lim m'.
Proof.
  intros H [HW [NZ HL]]. split; [exact (materialize_WF _ _ _ H HW)|].
  destruct (materialize_model_accesses_frame _ _ _ H) as (_ & Hv & Hl & _).
  split; [unfold LZ_NZ; rewrite Hl; exact NZ|now rewrite Hv].
Qed.

Lemma step_ledger lim segs c es c' :
  sstep segs c es (SNext c') -> ledger_ok lim (cfg_model c) -> ledger_ok lim (cfg_model c').
Proof.
  intros Hstep HL. inversion Hstep; subst; cbn [cfg_model] in *.
  - match goal with H : mi_account_step _ _ _ = MachineOk _ |- _ =>
      unfold mi_account_step in H; destruct (step_accesses _ _) as [rep| |]; try discriminate;
      destruct (materialize_model_accesses _ _) eqn:E; [injection H as <- <-|discriminate];
      exact (materialize_ledger _ _ _ _ E HL) end.
  - change (ledger_ok lim model''). eapply materialize_ledger; [eassumption|].
    eapply syscall_ledger; eassumption.
  - eapply materialize_ledger; [eassumption|]. eapply syscall_ledger; eassumption.
  - eapply syscall_ledger; eassumption.
  - eapply syscall_ledger; eassumption.
Qed.

Lemma star_ledger lim segs cfg c tr c' :
  star_cfg segs cfg c tr c' -> ledger_ok lim (cfg_model c) -> ledger_ok lim (cfg_model c').
Proof.
  intros H. apply star_cfg_sub in H. induction H; [auto|].
  intros HL. apply IHstar. eapply step_ledger; eassumption.
Qed.

Lemma init_ledger segs pc ph sp brk mb dr lim inp :
  ledger_ok lim (cfg_model (init_config segs pc ph sp brk mb dr lim inp)).
Proof. split; [apply init_config_WF|split; [apply init_config_LZ_NZ|reflexivity]]. Qed.
