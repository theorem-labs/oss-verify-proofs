(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import
  Checker Table Brk Map Protect Remap Ledger.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_checks hi i m := forall eff, limit_check hi (check_syscall i eff m) =
  check_syscall i eff (set_model_limit hi m).

Theorem syscall_commutes lim hi i m : ledger_ok lim m -> lim <= hi ->
  alloc_budget_refused_b i m = false -> same_checks hi i m.
Proof.
  intros [HW [HN HL]] Hlim Hb eff.
  assert (LE : vm_limit (m_vmmaps m) <= hi) by now rewrite HL.
  destruct (in_dec Z.eq_dec (bv_unsigned (in_sysno i)) [214;216;222;226]) as [N|N];
    [|exact (ordinary_check i eff m hi N)].
  cbn [In] in N. destruct N as [N|[N|[N|[N|[]]]]]; symmetry in N;
    unfold alloc_budget_refused_b in Hb; cbv zeta in Hb; rewrite N in Hb; cbn [Z.eqb Pos.eqb] in Hb.
  - rewrite !(check_syscall_brk _ _ _ N). exact (brk_check _ _ _ _ LE Hb).
  - rewrite !(check_syscall_mremap _ _ _ N). exact (mremap_check _ _ _ _ _ _ _ HW HN LE Hb).
  - rewrite !(check_syscall_mmap _ _ _ N). exact (mmap_check _ _ _ _ _ _ _ _ _ LE Hb).
  - rewrite !(check_syscall_mprotect _ _ _ N). exact (protect_check _ _ _ _ _ _ LE Hb).
Qed.

Lemma outcome_up hi i m eff m' es : same_checks hi i m -> syscall_spec i m (Ok eff m' es) ->
  syscall_spec i (set_model_limit hi m) (Ok eff (set_model_limit hi m') es).
Proof.
  intros C H. apply check_syscall_sound_ok. rewrite <- C, (check_syscall_complete_ok _ _ _ _ _ H). reflexivity.
Qed.

Lemma outcome_down hi i m eff big es : same_checks hi i m ->
  syscall_spec i (set_model_limit hi m) (Ok eff big es) ->
  exists m', syscall_spec i m (Ok eff m' es) /\ big = set_model_limit hi m'.
Proof.
  intros C H. apply check_syscall_complete_ok in H. rewrite <- C in H.
  destruct (check_syscall i eff m) as [m' es'| |] eqn:E; try discriminate.
  injection H as <- <-. exists m'. split; [now apply check_syscall_sound_ok|reflexivity].
Qed.

Lemma unmodeled_iff hi i m : same_checks hi i m ->
  (syscall_spec i m Unmodeled <-> syscall_spec i (set_model_limit hi m) Unmodeled).
Proof.
  intros C. set (eff := mkEffectU (Z_to_bv 64 0) [] [] [] [] []).
  split; intros H; apply (check_syscall_sound_unmodeled _ eff _).
  - rewrite <- C, (check_syscall_complete_unmodeled _ _ eff H). reflexivity.
  - apply (check_syscall_complete_unmodeled _ _ eff) in H. rewrite <- C in H.
    destruct (check_syscall i eff m); [discriminate|discriminate|reflexivity].
Qed.

Lemma refusal_limit hi i m r : refusal_b i (set_model_limit hi m) r = refusal_b i m r.
Proof. reflexivity. Qed.

Lemma spurious_iff cfg hi i m eff : same_checks hi i m ->
  (spurious_refusal_cfg cfg i m eff <-> spurious_refusal_cfg cfg i (set_model_limit hi m) eff).
Proof.
  intros C. unfold spurious_refusal_cfg. setoid_rewrite refusal_limit.
  split; intros (F & R & ef & st & es & H & NR); split; [exact F| |exact F|]; split; [exact R| |exact R|].
  - exists ef, (set_model_limit hi st), es. split; [exact (outcome_up _ _ _ _ _ _ C H)|exact NR].
  - destruct (outcome_down _ _ _ _ _ _ C H) as [st' [Hs _]]. exists ef, st', es. auto.
Qed.
