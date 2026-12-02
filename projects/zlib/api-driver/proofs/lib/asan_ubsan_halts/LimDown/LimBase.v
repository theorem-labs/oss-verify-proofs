(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimBase — two models that differ only in the backed-memory budget

    [State.vm_limit] is the one field of the model a run's limit is stored
    in: [Run.init_config] passes the limit to [State.init_model], which puts
    it in [VmMaps.vm_limit] and nowhere else.  [with_lim L m] is [m] with
    that field set to [L]; every other field, the lazy and materialized
    ledgers included, is [m]'s. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad.
Import ListNotations.
Open Scope Z_scope.

Definition lim_vm (L : Z) (h : VmMaps) : VmMaps :=
  mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h) (vm_start_brk h)
               (vm_brk h) L (vm_mmap_base h) (vm_init_sp h).

Definition with_lim (L : Z) (m : Model) : Model :=
  with_vmmaps (lim_vm L (m_vmmaps m)) m.

Definition outcome_with_lim {A} (L : Z) (o : outcome A) : outcome A :=
  match o with
  | Ok x m evs => Ok x (with_lim L m) evs
  | Unmodeled => Unmodeled
  end.

(** Records have no definitional eta, so this one needs the destructs. *)
Lemma with_lim_same : forall m, with_lim (vm_limit (m_vmmaps m)) m = m.
Proof. intros [fd [[r mp na sb b l mb isp] lz mt kb vd] io fs pr lm tm]; reflexivity. Qed.

Lemma lim_vm_same : forall h, lim_vm (vm_limit h) h = h.
Proof. intros [r mp na sb b l mb isp]; reflexivity. Qed.

Lemma with_lim_idem : forall L L' m, with_lim L (with_lim L' m) = with_lim L m.
Proof. reflexivity. Qed.

Lemma lim_with_lim : forall L m, vm_limit (m_vmmaps (with_lim L m)) = L.
Proof. reflexivity. Qed.

Lemma outcome_with_lim_idem {A} : forall L L' (o : outcome A),
  outcome_with_lim L (outcome_with_lim L' o) = outcome_with_lim L o.
Proof. intros L L' [x m evs|]; reflexivity. Qed.

(** Back from a raised limit to the model's own. *)
Lemma with_lim_back : forall L m,
  with_lim (vm_limit (m_vmmaps m)) (with_lim L m) = m.
Proof. intros L m. rewrite with_lim_idem. apply with_lim_same. Qed.

(** First-touch accounting reads the limit only as an upper bound. *)
Lemma materialize_lim_mono : forall m acc m'' L,
  vm_limit (m_vmmaps m) <= L ->
  materialize_model_accesses m acc = Some m'' ->
  materialize_model_accesses (with_lim L m) acc = Some (with_lim L m'').
Proof.
  intros m acc m'' L HL H. unfold materialize_model_accesses in *.
  change (m_vm_lazy (with_lim L m)) with (m_vm_lazy m).
  change (m_vm_materialized (with_lim L m)) with (m_vm_materialized m).
  change (vm_backing_used (with_lim L m)) with (vm_backing_used m).
  change (vm_limit (m_vmmaps (with_lim L m))) with L.
  unfold materialize_accesses in *. cbv zeta in *.
  destruct (newly_materialized_pages (m_vm_lazy m) (m_vm_materialized m) acc)
    as [|p ps] eqn:E.
  - injection H as <-. reflexivity.
  - destruct (vm_backing_used m + Z.of_nat (length (p :: ps)) * page_size
              <=? vm_limit (m_vmmaps m)) eqn:Eb; [|discriminate].
    apply Z.leb_le in Eb.
    destruct (vm_backing_used m + Z.of_nat (length (p :: ps)) * page_size <=? L)
      eqn:Eh; [|apply Z.leb_gt in Eh; exfalso; exact (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ (Z.le_trans _ _ _ Eb HL) Eh))].
    injection H as <-. reflexivity.
Qed.

Lemma materialize_lim_limit : forall m acc m'',
  materialize_model_accesses m acc = Some m'' ->
  vm_limit (m_vmmaps m'') = vm_limit (m_vmmaps m).
Proof.
  intros m acc m'' H.
  destruct (materialize_model_accesses_frame m acc m'' H) as (_ & E & _).
  rewrite E. reflexivity.
Qed.
