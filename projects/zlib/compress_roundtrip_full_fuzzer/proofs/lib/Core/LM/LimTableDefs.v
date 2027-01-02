(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimTableDefs — LimMono (      ,           ): what one arm of lps's spec_table must satisfy, [ArmOK].  NEW.
    For inputs whose syscall number is the arm's:
    - forward: an outcome at m is, setlim'd, an outcome at setlim L m (L >= m's limit, the grant not budget-refused);
    - reverse: an outcome at setlim L m is a setlim'd outcome at m (same two conditions);
    - LimP: every Ok outcome keeps the limit.
    [armok_of_FP]: a non-allocation arm with LimF and LimP is ArmOK (the reverse is LimF at m's own limit applied to the
    lifted model, plus LimP and record eta).  [armok_brk]: the brk arm from LM/LimBrk. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch Syscall Mm.Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimBrk.
Import ListNotations.
Open Scope Z_scope.

Definition dflt_arm : SpecArm := mkSpecArm 0%Z unmodeled.

Definition ArmOK (a : SpecArm) : Prop :=
  (forall L i m o, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false -> bv_unsigned (in_sysno i) = sa_no a ->
     sa_spec a i m o -> sa_spec a i (setlim L m) (setlim_o L o))
  /\ (forall L i m o2, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false -> bv_unsigned (in_sysno i) = sa_no a ->
     sa_spec a i (setlim L m) o2 -> exists o1, sa_spec a i m o1 /\ o2 = setlim_o L o1)
  /\ LimP (sa_spec a).

Lemma rev_of_FP : forall {A} (S : Sys A), LimF S -> LimP S ->
  forall L i m o2, S i (setlim L m) o2 -> exists o1, S i m o1 /\ o2 = setlim_o L o1.
Proof.
  intros A S HF HP L i m o2 H.
  pose proof (HF (vm_limit (m_vmmaps m)) i (setlim L m) o2 H) as H1.
  rewrite setlim_setlim, (setlim_eta (vm_limit (m_vmmaps m)) m eq_refl) in H1.
  exists (setlim_o (vm_limit (m_vmmaps m)) o2). split; [exact H1|].
  destruct o2 as [x m2 evs|]; [|reflexivity]. cbn [setlim_o]. rewrite setlim_setlim.
  rewrite (setlim_eta L m2); [reflexivity|]. rewrite (HP i (setlim L m) x m2 evs H). reflexivity.
Qed.

Lemma armok_of_FP : forall a, LimF (sa_spec a) -> LimP (sa_spec a) -> ArmOK a.
Proof.
  intros a HF HP. split; [|split; [|exact HP]].
  - intros L i m o _ _ _ H. exact (HF L i m o H).
  - intros L i m o2 _ _ _ H. exact (rev_of_FP _ HF HP L i m o2 H).
Qed.

(** brk, index 80 of spec_table (lps           index 77 before its four new arms;                   ) *)
Lemma armok_brk : ArmOK (nth 80 spec_table dflt_arm).
Proof.
  unfold spec_table. cbn [nth]. split; [|split].
  - intros L i m o HL _ _ H. cbn [sa_spec] in *. exact (brk_limFm (in_arg i 0) L i m o HL H).
  - intros L i m o2 HL HR Hno H. cbn [sa_spec sa_no] in *.
    rewrite (proj1 (alloc_mark_sysnos_dispatched i m) Hno) in HR.
    exact (brk_limB (in_arg i 0) L i m o2 HR H).
  - intros i m x m' evs H. cbn [sa_spec] in *. exact (brk_limP (in_arg i 0) i m x m' evs H).
Qed.

(** the dispatcher's lookup *)
Lemma lookup_some : forall t n a, lookup_arm t n = Some a -> In a t /\ sa_no a = n.
Proof.
  induction t as [|b t IH]; intros n a H; [discriminate H|]. cbn [lookup_arm] in H.
  destruct (Z.eqb (sa_no b) n) eqn:E.
  - injection H as <-. apply Z.eqb_eq in E. split; [left; reflexivity| exact E].
  - destruct (IH n a H) as (Hi & Hn). split; [right; exact Hi| exact Hn].
Qed.
