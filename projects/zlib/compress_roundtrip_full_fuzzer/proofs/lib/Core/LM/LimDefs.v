(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimDefs — LimMono (      ,           ): the same model at another backed-memory budget.  NEW.
    lps's run reads its budget [State.vm_limit] only at its gates (the four allocation arms and the lazy-page
    materialization).  LimMono shows that a run never budget-refused at L1 is, at any L2 >= L1, the same run.  This
    file holds the vocabulary:
    - [setlim L m]: m with vm_limit := L, every other field m's;
    - [setlim_o L o]: an outcome with its model so changed;
    - [LimF S]: the forward transport of a syscall arm (an outcome at m is, so changed, an outcome at setlim L m);
    - [LimP S]: limit preservation (every Ok outcome keeps the input's vm_limit);
    - the record facts (the limit read back, idempotence, eta). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad.
Import ListNotations.

Definition setvm (L : Z) (h : VmMaps) : VmMaps :=
  mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h) (vm_start_brk h) (vm_brk h) L (vm_mmap_base h)
    (vm_init_sp h).

Definition setlim (L : Z) (m : Model) : Model := with_vmmaps (setvm L (m_vmmaps m)) m.

Definition setlim_o {A} (L : Z) (o : outcome A) : outcome A :=
  match o with Ok x m evs => Ok x (setlim L m) evs | Unmodeled => Unmodeled end.

(** forward transport of one arm *)
Definition LimF {A} (S : Sys A) : Prop := forall L i m o, S i m o -> S i (setlim L m) (setlim_o L o).

(** limit preservation of one arm *)
Definition LimP {A} (S : Sys A) : Prop :=
  forall i m x m' evs, S i m (Ok x m' evs) -> vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).

Lemma setlim_limit : forall L m, vm_limit (m_vmmaps (setlim L m)) = L.
Proof. reflexivity. Qed.

Lemma setlim_setlim : forall L1 L2 m, setlim L1 (setlim L2 m) = setlim L1 m.
Proof. reflexivity. Qed.

Lemma setlim_eta : forall L m, vm_limit (m_vmmaps m) = L -> setlim L m = m.
Proof.
  intros L m H. destruct m as [fd [h lz mt] io fsys proc lim tm]. destruct h.
  cbn in H. subst. reflexivity.
Qed.

Lemma setlim_o_setlim_o : forall {A} L1 L2 (o : outcome A), setlim_o L1 (setlim_o L2 o) = setlim_o L1 o.
Proof. intros A L1 L2 [x m evs|]; reflexivity. Qed.

(** an Ok outcome whose model is at L is fixed by setlim_o L *)
Lemma setlim_o_eta : forall {A} L (x : A) m evs, vm_limit (m_vmmaps m) = L -> setlim_o L (Ok x m evs) = Ok x m evs.
Proof. intros A L x m evs H. cbn [setlim_o]. rewrite (setlim_eta L m H). reflexivity. Qed.
