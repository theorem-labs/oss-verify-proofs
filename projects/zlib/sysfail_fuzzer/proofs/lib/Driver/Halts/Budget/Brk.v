(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker.
Local Open Scope Z_scope.

Lemma forget_limit hi rs m :
  set_model_limit hi (forget_vm_ranges rs m) = forget_vm_ranges rs (set_model_limit hi m).
Proof.
  revert m. induction rs as [|[a n] rs IH]; intros m; [reflexivity|].
  cbn [forget_vm_ranges]. rewrite IH. reflexivity.
Qed.

Lemma brk_next_limit hi m req r :
  set_model_limit hi (with_brk_next m req r) = with_brk_next (set_model_limit hi m) req r.
Proof. unfold with_brk_next. rewrite forget_limit. reflexivity. Qed.

Lemma higher_brk_ok m hi r :
  vm_limit (m_vmmaps m) <= hi ->
  brk_budget_ok m r = true -> brk_budget_ok (set_model_limit hi m) r = true.
Proof. intros Hlim H. apply Z.leb_le. apply Z.leb_le in H. exact (Z.le_trans _ _ _ H Hlim). Qed.

Lemma brk_resolution m hi req r :
  vm_limit (m_vmmaps m) <= hi -> brk_budget_refused_b m req = false ->
  brk_r_ok m req r = brk_r_ok (set_model_limit hi m) req r.
Proof.
  intros Hlim Hn. unfold brk_budget_refused_b in Hn. unfold brk_r_ok.
  set (h := m_vmmaps m) in *. set (m' := set_model_limit hi m).
  change (vm_brk (m_vmmaps m')) with (vm_brk h).
  change (min_brk (m_vmmaps m')) with (min_brk h).
  destruct (w_is0 req || (bv_unsigned req <? bv_unsigned (min_brk h))) eqn:E; [reflexivity|].
  destruct (bv_unsigned req <? bv_unsigned (vm_brk h)) eqn:L; [reflexivity|].
  destruct (bv_eqb r req) eqn:R.
  - apply bv_eqb_eq in R. subst r. cbn [orb andb]. unfold brk_grow_ok. fold h.
    change (vm_brk (m_vmmaps m')) with (vm_brk h).
    destruct ((0 <? bv_unsigned (vm_brk h)) && (bv_unsigned (vm_brk h) <? bv_unsigned req)) eqn:B;
      [|reflexivity].
    apply andb_true_iff in B as [B0 B1].
    rewrite B0, B1 in Hn. cbn in Hn. apply negb_false_iff in Hn.
    change (brk_budget_ok m' req) with (brk_budget_ok (set_model_limit hi m) req). rewrite Hn, (higher_brk_ok m hi req Hlim Hn). reflexivity.
  - destruct (bv_eqb r (vm_brk h)) eqn:B; [|reflexivity].
    apply bv_eqb_eq in B. subst r. cbn [orb andb]. unfold brk_grow_ok. fold h.
    change (vm_brk (m_vmmaps m')) with (vm_brk h).
    rewrite Z.ltb_irrefl, Bool.andb_false_r. reflexivity.
Qed.

Lemma brk_check i_eff req m hi :
  vm_limit (m_vmmaps m) <= hi -> brk_budget_refused_b m req = false ->
  limit_check hi (check_brk req i_eff m) = check_brk req i_eff (set_model_limit hi m).
Proof.
  intros Hlim Hno. destruct i_eff as [r [|w ws] zs us [|c cs] [|a ac]]; try reflexivity. unfold check_brk.
  rewrite <- (brk_resolution m hi req (r) Hlim Hno).
  destruct (_ && _) eqn:E; [cbn [limit_check]; rewrite brk_next_limit|]; reflexivity.
Qed.
