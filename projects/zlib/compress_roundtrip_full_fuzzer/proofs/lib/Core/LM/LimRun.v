(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimRun — LimMono (      ,           ): the lockstep of one configured run at two budgets.  NEW.
    [lift c] is c with its model's vm_limit set to L2.  At a configuration the L1 run reaches, which is not
    budget-refused (LimMono's premise) and whose limit is at most L2:
    - [step_fwd]: every configured step at c is, lifted, a configured step at lift c;
    - [step_bwd]: every configured step at lift c is a lifted step at c.
    The syscall arms enter through three Section hypotheses at the dispatcher, discharged arm by arm in LM/LimArm*,
    LM/LimBrk and the other allocation-arm files:
    - [SF]: forward transport at a larger limit, where the grant is not budget-refused;
    - [SB]: reverse transport, under the same two conditions;
    - [SP]: limit preservation.
    The lazy-page materialization is proved here ([mma_*]). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
Import ListNotations.
Open Scope Z_scope.

(** ** the materialization gate *)
Lemma mat_acc_mono : forall lz mt u l1 l2 acc p, l1 <= l2 ->
  materialize_accesses lz mt u l1 acc = Some p -> materialize_accesses lz mt u l2 acc = Some p.
Proof.
  intros lz mt u l1 l2 acc p HL H. unfold materialize_accesses in *. cbv zeta in *.
  destruct (newly_materialized_pages lz mt acc); [exact H|].
  destruct (_ <=? l1) eqn:E1; [|discriminate H]. apply Z.leb_le in E1.
  destruct (_ <=? l2) eqn:E2; [exact H|]. apply Z.leb_gt in E2. lia.
Qed.

Lemma mma_fwd : forall L m acc m', vm_limit (m_vmmaps m) <= L ->
  materialize_model_accesses m acc = Some m' -> materialize_model_accesses (setlim L m) acc = Some (setlim L m').
Proof.
  intros L m acc m' HL H. unfold materialize_model_accesses in *.
  change (m_vm_lazy (setlim L m)) with (m_vm_lazy m).
  change (m_vm_materialized (setlim L m)) with (m_vm_materialized m).
  change (vm_backing_used (setlim L m)) with (vm_backing_used m).
  change (vm_limit (m_vmmaps (setlim L m))) with L.
  destruct (materialize_accesses (m_vm_lazy m) (m_vm_materialized m) (vm_backing_used m) (vm_limit (m_vmmaps m)) acc)
    as [p|] eqn:E; [|discriminate H].
  injection H as <-. rewrite (mat_acc_mono _ _ _ _ _ _ _ HL E). reflexivity.
Qed.

Lemma mma_none : forall L m acc, vm_limit (m_vmmaps m) <= L ->
  materialize_model_accesses (setlim L m) acc = None -> materialize_model_accesses m acc = None.
Proof.
  intros L m acc HL H. destruct (materialize_model_accesses m acc) as [m'|] eqn:E; [|reflexivity].
  rewrite (mma_fwd L m acc m' HL E) in H. discriminate H.
Qed.

Lemma mma_bwd : forall L m acc m2, vm_limit (m_vmmaps m) <= L -> materialize_model_accesses m acc <> None ->
  materialize_model_accesses (setlim L m) acc = Some m2 ->
  exists m1, materialize_model_accesses m acc = Some m1 /\ m2 = setlim L m1.
Proof.
  intros L m acc m2 HL HN H. destruct (materialize_model_accesses m acc) as [m1|] eqn:E; [|congruence].
  exists m1. split; [reflexivity|]. rewrite (mma_fwd L m acc m1 HL E) in H. injection H as <-. reflexivity.
Qed.

Lemma mma_limit : forall m acc m', materialize_model_accesses m acc = Some m' ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).
Proof.
  intros m acc m' H. unfold materialize_model_accesses in H.
  destruct (materialize_accesses _ _ _ _ _); [|discriminate H]. injection H as <-. reflexivity.
Qed.

(** ** the accounted instruction step *)
Lemma mias_fwd : forall segs L ms m ms' m', vm_limit (m_vmmaps m) <= L ->
  mi_account_step segs ms m = MachineOk (ms', m') -> mi_account_step segs ms (setlim L m) = MachineOk (ms', setlim L m').
Proof.
  intros segs L ms m ms' m' HL H. unfold mi_account_step in *.
  destruct (step_accesses segs ms) as [report| |]; try discriminate H.
  destruct (materialize_model_accesses m _) as [m1|] eqn:E; [|discriminate H]. injection H as <- <-.
  rewrite (mma_fwd L m _ m1 HL E). reflexivity.
Qed.

Lemma mias_fault_fwd : forall segs L ms m, vm_limit (m_vmmaps m) <= L ->
  (forall report, step_accesses segs ms = MachineOk report -> materialize_model_accesses m (@accessed_ranges _ report) <> None) ->
  mi_account_step segs ms m = MachineFault -> mi_account_step segs ms (setlim L m) = MachineFault.
Proof.
  intros segs L ms m HL HN H. unfold mi_account_step in *.
  destruct (step_accesses segs ms) as [report| |] eqn:ES; try discriminate H; [|reflexivity].
  destruct (materialize_model_accesses m _) eqn:E; [discriminate H|]. exfalso. exact (HN report eq_refl E).
Qed.

Lemma mias_unmod : forall segs L ms m,
  mi_account_step segs ms m = MachineUnmodeled <-> mi_account_step segs ms (setlim L m) = MachineUnmodeled.
Proof.
  intros segs L ms m. unfold mi_account_step.
  destruct (step_accesses segs ms) as [report| |]; [|split; discriminate|split; reflexivity].
  destruct (materialize_model_accesses m _); destruct (materialize_model_accesses (setlim L m) _); split; discriminate.
Qed.

Lemma mias_bwd : forall segs L ms m ms' m2, vm_limit (m_vmmaps m) <= L ->
  (forall report, step_accesses segs ms = MachineOk report -> materialize_model_accesses m (@accessed_ranges _ report) <> None) ->
  mi_account_step segs ms (setlim L m) = MachineOk (ms', m2) ->
  exists m1, mi_account_step segs ms m = MachineOk (ms', m1) /\ m2 = setlim L m1.
Proof.
  intros segs L ms m ms' m2 HL HN H. unfold mi_account_step in *.
  destruct (step_accesses segs ms) as [report| |] eqn:ES; try discriminate H.
  destruct (materialize_model_accesses (setlim L m) _) as [m2'|] eqn:E2; [|discriminate H]. injection H as <- <-.
  destruct (mma_bwd L m _ m2' HL (HN report eq_refl) E2) as (m1 & E1 & ->).
  exists m1. rewrite E1. split; reflexivity.
Qed.

Lemma mias_fault_bwd : forall segs L ms m, vm_limit (m_vmmaps m) <= L ->
  mi_account_step segs ms (setlim L m) = MachineFault -> mi_account_step segs ms m = MachineFault.
Proof.
  intros segs L ms m HL H. unfold mi_account_step in *.
  destruct (step_accesses segs ms) as [report| |]; try discriminate H; [|reflexivity].
  destruct (materialize_model_accesses (setlim L m) _) eqn:E2; [discriminate H|].
  rewrite (mma_none L m _ HL E2). reflexivity.
Qed.

Lemma mias_limit : forall segs ms m ms' m', mi_account_step segs ms m = MachineOk (ms', m') ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).
Proof.
  intros segs ms m ms' m' H. unfold mi_account_step in H.
  destruct (step_accesses segs ms); try discriminate H.
  destruct (materialize_model_accesses m _) eqn:E; [|discriminate H]. injection H as _ <-. exact (mma_limit _ _ _ E).
Qed.
