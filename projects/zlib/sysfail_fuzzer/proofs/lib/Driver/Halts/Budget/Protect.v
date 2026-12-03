(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm Require Import Mprotect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker.
Local Open Scope Z_scope.

Local Lemma higher_protection m hi addr len :
  vm_limit (m_vmmaps m) <= hi -> mprotect_budget_ok m addr len = true ->
  mprotect_budget_ok (set_model_limit hi m) addr len = true.
Proof. intros Hlim H. apply Z.leb_le. apply Z.leb_le in H. exact (Z.le_trans _ _ _ H Hlim). Qed.

Lemma protect_check eff addr len prot m hi :
  vm_limit (m_vmmaps m) <= hi -> mprotect_budget_refused_b addr len prot m = false ->
  limit_check hi (check_mprotect addr len prot eff m) =
    check_mprotect addr len prot eff (set_model_limit hi m).
Proof.
  intros Hlim Hno. unfold mprotect_budget_refused_b in Hno. unfold check_mprotect.
  cbv beta iota zeta in Hno |- *.
  destruct (mprotect_grows_conflict_b prot); [apply budget_ret_only|].
  destruct (negb (Z.eqb _ 0)); [apply budget_ret_only|].
  destruct (w_is0 len); [apply budget_ret_only|].
  destruct (two_pow_64 <=? _); [apply budget_ret_only|].
  destruct (mprotect_modeled_b prot); [cbn [negb]|reflexivity].
  set (h := m_vmmaps m) in *.
  change (vdso_top (m_vmmaps (set_model_limit hi m))) with (vdso_top h).
  change (m_kernel (set_model_limit hi m)) with (m_kernel m).
  destruct (negb (region_free _ _ _)); [reflexivity|].
  change (vm_noaccess (m_vmmaps (set_model_limit hi m))) with (vm_noaccess h).
  change (vm_maps (m_vmmaps (set_model_limit hi m))) with (vm_maps h).
  destruct (map_contains _ _ _ && map_contains _ _ _); [|solve [calc_limit]].
  apply negb_false_iff in Hno.
  pose proof (higher_protection _ _ _ _ Hlim Hno) as HB.
  destruct eff as [r [|w ws] zs [|u us] [|c cs] [|a ac]]; try reflexivity.
  rewrite Hno, HB. calc_limit.
Qed.
