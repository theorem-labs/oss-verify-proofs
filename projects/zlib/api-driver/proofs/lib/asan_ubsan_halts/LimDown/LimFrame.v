(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimFrame — the limit is a frame of the syscall layer, read only as a bound

    The twin of [LinuxProcessSem.VdsoCommute] for [LimBase.with_lim]: the
    combinators a specification is built from, and the walker over them.
    Two things differ from the vDSO walk.

    - The limit IS read, by the memory arms' budget gates, so those arms are
      not frames.  They are MONOTONE ([lim_mono]): an outcome at a limit is
      an outcome at any larger one.  Their gates are discharged through the
      hook [lim_gate], which [LimMm.v] fills.
    - Every statement carries a projection [P] of the model the outcome
      keeps ([opres]).  The memory arms keep the limit ([P := mlim]); the
      arms that never touch the VM state keep all of it ([P := m_vm]), which
      is what carries [WfInvariant.WF] across them.

    [m_vmmaps] is not a frame of [with_lim] (it carries the limit), so the
    unwrapper turns [m_vmmaps (with_lim L m)] into [lim_vm L (m_vmmaps m)]
    and then unwraps the readers of [VmMaps] one more level down. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Monad.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

Definition mlim (m : Model) : Z := vm_limit (m_vmmaps m).

Lemma mlim_with_lim : forall L m, mlim (with_lim L m) = L.
Proof. reflexivity. Qed.

Section Proj.
Context {T : Type} (P : Model -> T).

(** The outcome keeps the projection [v]. *)
Definition opres {A} (v : T) (o : outcome A) : Prop :=
  match o with
  | Ok _ m _ => P m = v
  | Unmodeled => True
  end.

(** A frame: an outcome at [m] is an outcome at [m] with ANY limit. *)
Definition lim_frame {A} (c : Sys A) : Prop :=
  forall L i m o, c i m o ->
    opres (P m) o /\ c i (with_lim L m) (outcome_with_lim L o).

(** Monotone: the same for a limit at or above [m]'s. *)
Definition lim_mono {A} (c : Sys A) : Prop :=
  forall L i m o, (mlim m <= L)%Z -> c i m o ->
    opres (P m) o /\ c i (with_lim L m) (outcome_with_lim L o).

(** Two programs: [c2] at [with_lim L m] does what [c1] does at [m]. *)
Definition lim2 {A} (L : Z) (v : T) (c1 c2 : Sys A) : Prop :=
  forall i m o, P m = v -> c1 i m o ->
    opres v o /\ c2 i (with_lim L m) (outcome_with_lim L o).

Definition lim_frame_tr {A B} (u : Sys A -> Sys B) : Prop :=
  forall c, lim_frame c -> lim_frame (u c).

(* ---- frames ---- *)

Lemma lc_pure {A} : forall (x : A), lim_frame (pure x).
Proof. intros x L i m o H. unfold pure in *. subst o. split; reflexivity. Qed.

Lemma lc_unmodeled {A} : lim_frame (@unmodeled A).
Proof. intros L i m o H. unfold unmodeled in *. subst o. split; [exact I | reflexivity]. Qed.

Lemma lc_choose {A} : forall (Q : A -> Prop), lim_frame (choose Q).
Proof.
  intros Q L i m o (x & HQ & ->). split; [reflexivity|].
  exists x. split; [exact HQ | reflexivity].
Qed.

Lemma lc_emit : forall evs, lim_frame (emit evs).
Proof. intros evs L i m o H. unfold emit in *. subst o. split; reflexivity. Qed.

Lemma lc_input : lim_frame input.
Proof. intros L i m o H. unfold input in *. subst o. split; reflexivity. Qed.

Lemma lc_sysno : lim_frame sysno.
Proof. intros L i m o H. unfold sysno in *. subst o. split; reflexivity. Qed.

Lemma lc_arg : forall k, lim_frame (arg k).
Proof. intros k L i m o H. unfold arg in *. subst o. split; reflexivity. Qed.

Lemma lc_get_fds : lim_frame get_fds.
Proof. intros L i m o H. unfold get_fds in *. subst o. split; reflexivity. Qed.

Lemma lc_alt {A} : forall (c1 c2 : Sys A),
  lim_frame c1 -> lim_frame c2 -> lim_frame (alt c1 c2).
Proof.
  intros c1 c2 H1 H2 L i m o [H | H].
  - destruct (H1 L i m o H) as [Ho Hc]. split; [exact Ho | left; exact Hc].
  - destruct (H2 L i m o H) as [Ho Hc]. split; [exact Ho | right; exact Hc].
Qed.

Lemma lc_bind {A B} : forall (c : Sys A) (k : A -> Sys B),
  lim_frame c -> (forall x, lim_frame (k x)) -> lim_frame (bind c k).
Proof.
  intros c k Hc Hk L i m o H. destruct o as [y m2 evs|]; cbn in H |- *.
  - destruct H as (x & m1 & evs1 & evs2 & Hc' & Hk' & ->).
    destruct (Hc L i m _ Hc') as [Ho1 Hc1].
    destruct (Hk x L i m1 _ Hk') as [Ho2 Hk2].
    cbn in Ho1, Ho2. split; [congruence|].
    exists x, (with_lim L m1), evs1, evs2.
    split; [exact Hc1|]. split; [exact Hk2 | reflexivity].
  - split; [exact I|].
    destruct H as [H | (x & m1 & evs1 & Hc' & Hk')].
    + left. exact (proj2 (Hc L i m Unmodeled H)).
    + right. exists x, (with_lim L m1), evs1.
      split; [exact (proj2 (Hc L i m _ Hc')) | exact (proj2 (Hk x L i m1 Unmodeled Hk'))].
Qed.

Lemma lc_modify : forall (f : Model -> Model),
  (forall L m, f (with_lim L m) = with_lim L (f m)) ->
  (forall m, P (f m) = P m) ->
  lim_frame (modify f).
Proof.
  intros f Hf Hp L i m o H. unfold modify in *. subst o.
  split; [exact (Hp m) | cbn; rewrite Hf; reflexivity].
Qed.

Lemma lc_bind_get_model {A} : forall (k : Model -> Sys A),
  (forall L m, k (with_lim L m) = k m) ->
  (forall m, lim_frame (k m)) ->
  lim_frame (bind get_model k).
Proof.
  intros k Heq Hk L i m o H.
  apply bind_get_model in H. destruct (Hk m L i m o H) as [Ho Hc].
  split; [exact Ho|]. apply bind_get_model. rewrite Heq. exact Hc.
Qed.

(* ---- two programs ---- *)

Lemma l2_of_frame {A} : forall L v (c : Sys A), lim_frame c -> lim2 L v c c.
Proof.
  intros L v c Hc i m o Hm H. destruct (Hc L i m o H) as [Ho Hc'].
  rewrite Hm in Ho. split; assumption.
Qed.

Lemma l2_pure {A} : forall L v (x : A), lim2 L v (pure x) (pure x).
Proof. intros L v x i m o Hm H. unfold pure in *. subst o. split; [exact Hm | reflexivity]. Qed.

Lemma l2_unmodeled {A} : forall L v, lim2 L v (@unmodeled A) unmodeled.
Proof. intros L v i m o Hm H. unfold unmodeled in *. subst o. split; [exact I | reflexivity]. Qed.

Lemma l2_choose_conv {A} : forall L v (Q R : A -> Prop),
  (forall x, Q x -> R x) -> lim2 L v (choose Q) (choose R).
Proof.
  intros L v Q R HQR i m o Hm (x & HQ & ->). split; [exact Hm|].
  exists x. split; [exact (HQR x HQ) | reflexivity].
Qed.

Lemma l2_choose {A} : forall L v (Q : A -> Prop), lim2 L v (choose Q) (choose Q).
Proof. intros. apply l2_choose_conv. auto. Qed.

Lemma l2_alt {A} : forall L v (c1 c2 d1 d2 : Sys A),
  lim2 L v c1 d1 -> lim2 L v c2 d2 -> lim2 L v (alt c1 c2) (alt d1 d2).
Proof.
  intros L v c1 c2 d1 d2 H1 H2 i m o Hm [H | H].
  - destruct (H1 i m o Hm H) as [Ho Hc]. split; [exact Ho | left; exact Hc].
  - destruct (H2 i m o Hm H) as [Ho Hc]. split; [exact Ho | right; exact Hc].
Qed.

Lemma l2_bind {A B} : forall L v (c d : Sys A) (k l : A -> Sys B),
  lim2 L v c d -> (forall x, lim2 L v (k x) (l x)) ->
  lim2 L v (bind c k) (bind d l).
Proof.
  intros L v c d k l Hc Hk i m o Hm H. destruct o as [y m2 evs|]; cbn in H |- *.
  - destruct H as (x & m1 & evs1 & evs2 & Hc' & Hk' & ->).
    destruct (Hc i m _ Hm Hc') as [Ho1 Hc1].
    destruct (Hk x i m1 _ Ho1 Hk') as [Ho2 Hk2].
    split; [exact Ho2|].
    exists x, (with_lim L m1), evs1, evs2.
    split; [exact Hc1|]. split; [exact Hk2 | reflexivity].
  - split; [exact I|].
    destruct H as [H | (x & m1 & evs1 & Hc' & Hk')].
    + left. exact (proj2 (Hc i m Unmodeled Hm H)).
    + right. destruct (Hc i m _ Hm Hc') as [Ho1 Hc1].
      exists x, (with_lim L m1), evs1.
      split; [exact Hc1 | exact (proj2 (Hk x i m1 Unmodeled Ho1 Hk'))].
Qed.

Lemma l2_modify_const_eq : forall L v (N N2 : Model),
  N2 = with_lim L N -> P N = v ->
  lim2 L v (modify (fun _ => N)) (modify (fun _ => N2)).
Proof.
  intros L v N N2 -> HN i m o Hm H. unfold modify in *. subst o.
  split; [exact HN | reflexivity].
Qed.

Lemma l2_modify2 : forall L v (f1 f2 : Model -> Model),
  (forall m, f2 (with_lim L m) = with_lim L (f1 m)) ->
  (forall m, P m = v -> P (f1 m) = v) ->
  lim2 L v (modify f1) (modify f2).
Proof.
  intros L v f1 f2 Hf Hp i m o Hm H. unfold modify in *. subst o.
  split; [exact (Hp m Hm) | cbn; rewrite Hf; reflexivity].
Qed.

Lemma l2_emit : forall L v evs, lim2 L v (emit evs) (emit evs).
Proof. intros L v evs i m o Hm H. unfold emit in *. subst o. split; [exact Hm | reflexivity]. Qed.

Lemma l2_input : forall L v, lim2 L v input input.
Proof. intros L v i m o Hm H. unfold input in *. subst o. split; [exact Hm | reflexivity]. Qed.

Lemma l2_arg : forall L v k, lim2 L v (arg k) (arg k).
Proof. intros L v k i m o Hm H. unfold arg in *. subst o. split; [exact Hm | reflexivity]. Qed.

Lemma l2_get_fds : forall L v, lim2 L v get_fds get_fds.
Proof. intros L v i m o Hm H. unfold get_fds in *. subst o. split; [exact Hm | reflexivity]. Qed.

Lemma lc_bind_get_model_dep {A} : forall (k : Model -> Sys A),
  (forall L m, lim2 L (P m) (k m) (k (with_lim L m))) ->
  lim_frame (bind get_model k).
Proof.
  intros k Hk L i m o H.
  apply bind_get_model in H. destruct (Hk L m i m o eq_refl H) as [Ho Hc].
  split; [exact Ho|]. apply bind_get_model. exact Hc.
Qed.

Lemma l2_bind_get_model {A} : forall L v (k1 k2 : Model -> Sys A),
  (forall m, P m = v -> lim2 L v (k1 m) (k2 (with_lim L m))) ->
  lim2 L v (bind get_model k1) (bind get_model k2).
Proof.
  intros L v k1 k2 Hk i m o Hm H.
  apply bind_get_model in H. destruct (Hk m Hm i m o Hm H) as [Ho Hc].
  split; [exact Ho|]. apply bind_get_model. exact Hc.
Qed.

Lemma bind_get_vmmaps {A} (k : VmMaps -> Sys A) : forall i m o,
  bind get_vmmaps k i m o <-> k (m_vmmaps m) i m o.
Proof.
  intros i m o. unfold bind, get_vmmaps. destruct o as [x m2 evs|]; split.
  - intros (x0 & m1 & evs1 & evs2 & H1 & H2 & H3).
    injection H1 as -> -> ->. cbn in H3. subst evs. exact H2.
  - intros H. exists (m_vmmaps m), m, [], evs. split; [reflexivity|].
    split; [exact H | reflexivity].
  - intros [H | (x0 & m1 & evs1 & H1 & H2)]; [discriminate|].
    injection H1 as -> -> ->. exact H2.
  - intros H. right. exists (m_vmmaps m), m, []. split; [reflexivity | exact H].
Qed.

Lemma l2_bind_get_vmmaps {A} : forall L v (k1 k2 : VmMaps -> Sys A),
  (forall m, P m = v -> lim2 L v (k1 (m_vmmaps m)) (k2 (lim_vm L (m_vmmaps m)))) ->
  lim2 L v (bind get_vmmaps k1) (bind get_vmmaps k2).
Proof.
  intros L v k1 k2 Hk i m o Hm H.
  apply bind_get_vmmaps in H. destruct (Hk m Hm i m o Hm H) as [Ho Hc].
  split; [exact Ho|]. apply bind_get_vmmaps. exact Hc.
Qed.

Lemma lc_bind_get_vmmaps_dep {A} : forall (k : VmMaps -> Sys A),
  (forall L m, lim2 L (P m) (k (m_vmmaps m)) (k (lim_vm L (m_vmmaps m)))) ->
  lim_frame (bind get_vmmaps k).
Proof.
  intros k Hk L i m o H.
  apply bind_get_vmmaps in H. destruct (Hk L m i m o eq_refl H) as [Ho Hc].
  split; [exact Ho|]. apply bind_get_vmmaps. exact Hc.
Qed.

(* ---- monotone ---- *)

Lemma lm_of_frame {A} : forall (c : Sys A), lim_frame c -> lim_mono c.
Proof. intros c Hc L i m o _ H. exact (Hc L i m o H). Qed.

Lemma lm_alt {A} : forall (c1 c2 : Sys A),
  lim_mono c1 -> lim_mono c2 -> lim_mono (alt c1 c2).
Proof.
  intros c1 c2 H1 H2 L i m o HL [H | H].
  - destruct (H1 L i m o HL H) as [Ho Hc]. split; [exact Ho | left; exact Hc].
  - destruct (H2 L i m o HL H) as [Ho Hc]. split; [exact Ho | right; exact Hc].
Qed.

Lemma lm_bind_get_model_dep {A} : forall (k : Model -> Sys A),
  (forall L m, (mlim m <= L)%Z -> lim2 L (P m) (k m) (k (with_lim L m))) ->
  lim_mono (bind get_model k).
Proof.
  intros k Hk L i m o HL H.
  apply bind_get_model in H. destruct (Hk L m HL i m o eq_refl H) as [Ho Hc].
  split; [exact Ho|]. apply bind_get_model. exact Hc.
Qed.

(* ---- under a condition on the target model ---- *)

(** [lim_mono] generalised: the outcome carries over to [with_lim L m]
    whenever [C L m] holds.  Lowering the limit is this with [C] saying the
    budget does not refuse the request at the lower limit. *)
Definition lim_cond {A} (C : Z -> Model -> Prop) (c : Sys A) : Prop :=
  forall L i m o, C L m -> c i m o ->
    opres (P m) o /\ c i (with_lim L m) (outcome_with_lim L o).

Lemma lcond_of_frame {A} : forall C (c : Sys A), lim_frame c -> lim_cond C c.
Proof. intros C c Hc L i m o _ H. exact (Hc L i m o H). Qed.

Lemma lcond_alt {A} : forall C (c1 c2 : Sys A),
  lim_cond C c1 -> lim_cond C c2 -> lim_cond C (alt c1 c2).
Proof.
  intros C c1 c2 H1 H2 L i m o HL [H | H].
  - destruct (H1 L i m o HL H) as [Ho Hc]. split; [exact Ho | left; exact Hc].
  - destruct (H2 L i m o HL H) as [Ho Hc]. split; [exact Ho | right; exact Hc].
Qed.

Lemma lcond_bind_get_model_dep {A} : forall C (k : Model -> Sys A),
  (forall L m, C L m -> lim2 L (P m) (k m) (k (with_lim L m))) ->
  lim_cond C (bind get_model k).
Proof.
  intros C k Hk L i m o HL H.
  apply bind_get_model in H. destruct (Hk L m HL i m o eq_refl H) as [Ho Hc].
  split; [exact Ho|]. apply bind_get_model. exact Hc.
Qed.

(* ---- the [Sys/Syscall.v] layer ---- *)

Lemma lc_ret_only : forall r, lim_frame (ret_only r).
Proof. intros r. apply lc_pure. Qed.

Lemma lc_err_ret : forall e, lim_frame (err_ret e).
Proof. intros e. apply lc_ret_only. Qed.

Lemma lc_errno_from : forall es, lim_frame (errno_from es).
Proof. intros es. apply lc_choose. Qed.

Lemma lc_record_copyins : forall reads spec,
  lim_frame spec -> lim_frame (record_copyins reads spec).
Proof.
  intros reads spec Hs. unfold record_copyins.
  apply lc_bind; [exact Hs | intros eff; apply lc_pure].
Qed.

End Proj.

(** A frame that keeps the VM state keeps the limit. *)
Lemma lim_frame_vm_lim {A} : forall (c : Sys A), lim_frame m_vm c -> lim_frame mlim c.
Proof.
  intros c H L i m o Hc. destruct (H L i m o Hc) as [Ho Hc']. split; [|exact Hc'].
  destruct o; cbn in *; [unfold mlim, m_vmmaps; rewrite Ho|]; reflexivity.
Qed.

(** And it runs backwards: an outcome at a raised limit is one at the
    model's own. *)
Lemma lim_frame_back {T} (P : Model -> T) {A} : forall (c : Sys A), lim_frame P c ->
  forall L i m x m' evs, c i (with_lim L m) (Ok x m' evs) ->
  c i m (Ok x (with_lim (mlim m) m') evs).
Proof.
  intros c H L i m x m' evs Hc.
  pose proof (proj2 (H (mlim m) i (with_lim L m) _ Hc)) as H'.
  cbn in H'. unfold mlim in H'. rewrite with_lim_back in H'. exact H'.
Qed.

(* =========================================================================
   The walker
   ========================================================================= *)

Ltac lim_extra_eq := fail.
Ltac lim_extra_step := fail.
Ltac lim_gate H := fail.
Ltac lim_pres_rw := fail.

(** [exact] up to syntax only: a failing conversion check between a
    budget gate at two limits is expensive. *)
Ltac exact_syn H :=
  match type of H with ?T => match goal with |- ?G => constr_eq T G; exact H end end.

(** The continuation does not see the limit: after unwrapping the readers
    the two sides are the same term.  Syntactic on purpose: a failing
    conversion between two copies of a large body is expensive. *)
Ltac lim_head c :=
  match c with
  | ?f _ => lim_head f
  | ?f => f
  end.

(** Unwrap only a reader that cannot read the limit: never a partial
    application, never a model transformer, and never a head named by the
    hook [lim_reads_limit] (a failing conversion there is expensive). *)
Ltac lim_reads_limit h := fail.
Ltac lim_codomain T :=
  lazymatch T with
  | forall _ : _, ?R => lim_codomain R
  | ?R => R
  end.
Ltac lim_reader_ok r :=
  let h := lim_head r in
  first [ lim_reads_limit h; fail 1
        | let T := type of r in
          let R := lim_codomain T in
          lazymatch R with
          | Model => fail
          | Sys _ => fail
          | Prop => fail
          | _ => idtac
          end ].

Ltac lim_unwrap :=
  repeat first
    [ progress lim_extra_eq
    | match goal with
      | |- context [mlim (with_lim ?L ?m)] => change (mlim (with_lim L m)) with L
      | |- context [vm_limit (m_vmmaps (with_lim ?L ?m))] =>
          change (vm_limit (m_vmmaps (with_lim L m))) with L
      | |- context [m_vmmaps (with_lim ?L ?m)] =>
          change (m_vmmaps (with_lim L m)) with (lim_vm L (m_vmmaps m))
      | |- context [vm_limit (lim_vm ?L ?h)] => change (vm_limit (lim_vm L h)) with L
      | |- context [?r (lim_vm ?L ?h)] => change (r (lim_vm L h)) with (r h)
      | |- context [?r (with_lim ?L ?m)] =>
          lim_reader_ok r; change (r (with_lim L m)) with (r m)
      end ].

Ltac lim_unwrap_in H :=
  repeat match type of H with
    | context [mlim (with_lim ?L ?m)] => change (mlim (with_lim L m)) with L in H
    | context [vm_limit (m_vmmaps (with_lim ?L ?m))] =>
        change (vm_limit (m_vmmaps (with_lim L m))) with L in H
    | context [m_vmmaps (with_lim ?L ?m)] =>
        change (m_vmmaps (with_lim L m)) with (lim_vm L (m_vmmaps m)) in H
    | context [vm_limit (lim_vm ?L ?h)] => change (vm_limit (lim_vm L h)) with L in H
    | context [?r (lim_vm ?L ?h)] => change (r (lim_vm L h)) with (r h) in H
    | context [?r (with_lim ?L ?m)] =>
        lim_reader_ok r; change (r (with_lim L m)) with (r m) in H
    end.

Ltac lim_same := cbv beta; lim_unwrap;
  lazymatch goal with |- ?a = ?b => constr_eq a b; reflexivity end.

Ltac lim_model_eq :=
  repeat first
    [ reflexivity
    | progress lim_extra_eq
    | progress lim_unwrap
    | match goal with
      | |- ?lhs = _ => let h := lim_head lhs in progress unfold h
      | |- _ = ?rhs => let h := lim_head rhs in progress unfold h
      | |- context [if ?b then _ else _] => destruct b
      | |- context [match ?x with _ => _ end] => destruct x
      end ];
  reflexivity.

(** The projection of a constructed model is that of the model it was built
    from: [reflexivity] for [m_vm] past a setter that leaves it, and the
    [vmm_*] rewrites for [mlim]. *)
(** Unfold the head of the MODEL a projection is applied to, and nothing
    else: unfolding inside the model's arguments makes every later failed
    [reflexivity] expensive. *)
Ltac lim_pres_head e :=
  let h := lim_head e in
  is_const h;
  lazymatch h with
  | m_vm => fail | m_vmmaps => fail | with_lim => fail
  | _ => progress unfold h
  end.

Ltac lim_pres :=
  repeat first
    [ reflexivity
    | progress lim_pres_rw
    | match goal with
      | |- context [if ?b then _ else _] => destruct b
      | |- mlim ?e = _ => lim_pres_head e
      | |- vm_limit (m_vmmaps ?e) = _ => lim_pres_head e
      | |- m_vm ?e = _ => lim_pres_head e
      | |- context [match ?x with _ => _ end] => destruct x
      end ];
  reflexivity.

Ltac lim_setter := apply lc_modify; [intros; lim_model_eq | intros; lim_pres].

Ltac lim_extra_step2 := fail.

Ltac lim_step2 :=
  match goal with
  | |- lim2 _ _ _ _ _ => lim_extra_step2
  | |- lim2 _ _ _ (bind get_model _) (bind get_model _) =>
      apply l2_bind_get_model; let Hm := fresh "Hm" in intros ? Hm
  | |- lim2 _ _ _ (bind get_vmmaps _) (bind get_vmmaps _) =>
      apply l2_bind_get_vmmaps; let Hm := fresh "Hm" in intros ? Hm
  | |- lim2 _ _ _ (bind _ _) _ => apply l2_bind; [| intros]
  | |- lim2 _ _ _ (alt _ _) _ => apply l2_alt
  | |- lim2 _ _ _ (pure _) _ => apply l2_pure
  | |- lim2 _ _ _ (ret_only _) _ => apply l2_pure
  | |- lim2 _ _ _ (err_ret _) _ => apply l2_pure
  | |- lim2 _ _ _ (choose ?Q1) (choose ?Q2) =>
      first [ constr_eq Q1 Q2; apply l2_choose
            | apply l2_choose_conv;
              let H := fresh "HP" in intros ? H;
              first [ exact_syn H | lim_unwrap; exact_syn H | lim_gate H | exact H ] ]
  | |- lim2 _ _ _ (@unmodeled _) _ => apply l2_unmodeled
  | |- lim2 _ _ _ (emit _) _ => apply l2_emit
  | |- lim2 _ _ _ input _ => apply l2_input
  | |- lim2 _ _ _ (arg _) _ => apply l2_arg
  | |- lim2 _ _ _ get_fds _ => apply l2_get_fds
  | |- lim2 _ _ _ (modify (fun _ => _)) _ =>
      apply l2_modify_const_eq; [lim_model_eq | lim_pres]
  | |- lim2 _ _ _ (modify _) (modify _) =>
      apply l2_modify2;
      [ intros; lim_model_eq
      | let Hm := fresh "Hm" in intros ? Hm; first [ lim_pres | rewrite <- Hm; lim_pres ] ]
  | |- lim2 _ _ _ (if ?b then _ else _) _ => destruct b eqn:?
  | |- lim2 _ _ _ (match ?x with _ => _ end) _ => destruct x eqn:?
  | |- lim2 _ _ _ ?c _ => let h := lim_head c in progress unfold h
  end.

Ltac lim_step :=
  match goal with
  | H : lim_frame _ ?c |- lim_frame _ ?c => exact H
  | H : lim_frame_tr _ ?u |- lim_frame _ (?u _) => apply H
  | |- lim_frame _ (bind get_model _) =>
      apply lc_bind_get_model; [intros; lim_same | intros]
  | |- lim_frame _ (bind get_model _) =>
      apply lc_bind_get_model_dep; intros;
      repeat (cbn beta zeta iota; first [ progress lim_unwrap | lim_step2 ])
  | |- lim_frame _ (bind get_vmmaps _) =>
      apply lc_bind_get_vmmaps_dep; intros;
      repeat (cbn beta zeta iota; first [ progress lim_unwrap | lim_step2 ])
  | |- lim_frame _ (bind _ _) => apply lc_bind; [| intros]
  | |- lim_frame _ (alt _ _) => apply lc_alt
  | |- lim_frame _ (record_copyins _ _) => apply lc_record_copyins
  | |- lim_frame _ (pure _) => apply lc_pure
  | |- lim_frame _ (ret_only _) => apply lc_ret_only
  | |- lim_frame _ (err_ret _) => apply lc_err_ret
  | |- lim_frame _ (errno_from _) => apply lc_errno_from
  | |- lim_frame _ (choose _) => apply lc_choose
  | |- lim_frame _ (emit _) => apply lc_emit
  | |- lim_frame _ (@unmodeled _) => apply lc_unmodeled
  | |- lim_frame _ input => apply lc_input
  | |- lim_frame _ sysno => apply lc_sysno
  | |- lim_frame _ (arg _) => apply lc_arg
  | |- lim_frame _ get_fds => apply lc_get_fds
  | |- lim_frame _ (modify _) => lim_setter
  | |- lim_frame _ (set_fds _) => lim_setter
  | |- lim_frame _ (set_pipes _) => lim_setter
  | |- lim_frame _ (add_vm_lazy _ _) => lim_setter
  | |- lim_frame _ (forget_vm_range _ _) => lim_setter
  | |- lim_frame _ (set_stdin _) => lim_setter
  | |- lim_frame _ (set_urandom _) => lim_setter
  | |- lim_frame _ (set_fs _) => lim_setter
  | |- lim_frame _ (set_halted _) => lim_setter
  | |- lim_frame _ (set_tid _) => lim_setter
  | |- lim_frame _ (set_creds _) => lim_setter
  | |- lim_frame _ (set_rlimit_core _) => lim_setter
  | |- lim_frame _ (set_utsname _) => lim_setter
  | |- lim_frame _ set_setsid_succeeded => lim_setter
  | |- lim_frame _ (set_statpin _ _) => lim_setter
  | |- lim_frame _ (set_sigmask _) => lim_setter
  | |- lim_frame _ set_sigaltstack_installed => lim_setter
  | |- lim_frame _ set_sigabrt_pending => lim_setter
  | |- lim_frame _ (set_killed _) => lim_setter
  | |- lim_frame _ (set_clock _) => lim_setter
  | |- lim_frame _ (if ?b then _ else _) => destruct b
  | |- lim_frame _ (match ?x with _ => _ end) => destruct x
  | |- lim_frame _ (let _ := ?x in _) => destruct x
  | |- lim_frame _ ?c => let h := lim_head c in progress unfold h
  end.

Ltac lim_walk :=
  intros;
  repeat (cbn beta zeta iota; first [ lim_extra_step | lim_step ]).
