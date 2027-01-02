(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Files IO Signals Process Sockets Memory.
Import ListNotations.

Theorem all_calls : Forall handles checked_table.
Proof.
  change (Forall handles (Files.calls ++ IO.calls ++ Signals.calls ++ Process.calls ++ Sockets.calls ++ Memory.calls)).
  rewrite !Forall_app. exact (conj Files.checked (conj IO.checked (conj Signals.checked
    (conj Process.checked (conj Sockets.checked Memory.checked))))).
Qed.

Lemma lookup_handles table n c :
  Forall handles table -> lookup_ca table n = Some c -> uses_budget n \/ check_ignores_budget c.
Proof.
  intros H. induction H as [|a t Ha Ht IH]; [discriminate|].
  cbn [lookup_ca]. destruct (Z.eqb (ca_no a) n) eqn:E.
  - intros [= <-]. apply Z.eqb_eq in E. subst n. exact Ha.
  - exact IH.
Qed.

Theorem ordinary_check i eff m hi :
  ~ uses_budget (bv_unsigned (in_sysno i)) ->
  limit_check hi (check_syscall i eff m) = check_syscall i eff (set_model_limit hi m).
Proof.
  intros Hn. unfold check_syscall.
  destruct (lookup_ca checked_table (bv_unsigned (in_sysno i))) as [c|] eqn:E; [|reflexivity].
  destruct (lookup_handles _ _ _ all_calls E) as [H|H]; [contradiction|exact (H i eff m hi)].
Qed.

Theorem all_frames : Forall arm_frame checked_table.
Proof.
  change (Forall arm_frame (Files.calls ++ IO.calls ++ Signals.calls ++ Process.calls ++ Sockets.calls ++ Memory.calls)).
  rewrite !Forall_app. exact (conj Files.frames (conj IO.frames (conj Signals.frames
    (conj Process.frames (conj Sockets.frames Memory.frames))))).
Qed.

Lemma lookup_frame table n c :
  Forall arm_frame table -> lookup_ca table n = Some c ->
  writes_vm n \/ forall i eff m, unchanged_vm m (ca_check c i eff m).
Proof.
  intros H. induction H as [|a t Ha Ht IH]; [discriminate|].
  cbn [lookup_ca]. destruct (Z.eqb (ca_no a) n) eqn:E.
  - intros [= <-]. apply Z.eqb_eq in E. subst n. exact Ha.
  - exact IH.
Qed.

Theorem ordinary_vm_frame i eff m :
  ~ writes_vm (bv_unsigned (in_sysno i)) -> unchanged_vm m (check_syscall i eff m).
Proof.
  intros Hn. unfold check_syscall.
  destruct (lookup_ca checked_table (bv_unsigned (in_sysno i))) as [c|] eqn:E; [|exact I].
  destruct (lookup_frame _ _ _ all_frames E) as [H|H]; [contradiction|exact (H i eff m)].
Qed.
