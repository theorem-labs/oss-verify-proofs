(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * The P-forms of the J-walk cps stretch lemmas JM_cps, JM_cpsV and JM_cpsV2, for a J relation [MR] that the
      donors' model-predicate class does not contain.  NEW.

    The twins carry [MR] across a cps stretch with the model predicate "MR-related to every mm that the entry model is
    MR-related to", which must be in the class.  The P-forms carry the package [mr_pcl] instead:
    - a base relation [MB] that contains [MR] and is closed under the class and under materialization;
    - the ghost law: [MR] at the stretch start, [MB] at its end, ARTM of the runtime ghost at both ends, and every ARTM
      of the start state an ARTM of the end state, give [MR] at the end.
    [mr_pcl_cl] gives the package from the twins' pair of premises (MB := MR).  Each P-form takes ONE premise more than
    its twin, SECOND (after the cps contract, before the continuation): ARTM transfer from the stretch's start state to
    every end state that its post allows.  The other arguments are in the twin's order, with the package in the place
    of the closure premise.  [JM_cps_sameP]: a stretch
    that ends at its start state (no transfer premise). *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Exec
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := RtImageB.rtb_psegs.

(** the package *)
Definition mr_pcl (PMcl : (Model -> Prop) -> Prop) (MR : Model -> Model -> Prop) (RT : rt_sig) : Prop :=
  exists MB : Model -> Model -> Prop,
    (forall mo0, PMcl (fun mo => forall mm, MR mm mo0 -> MB mm mo))
    /\ (forall mm mo mo', MB mm mo -> same_but_materialized mo mo' -> MB mm mo')
    /\ (forall mm mo, MR mm mo -> MB mm mo)
    /\ (forall mm mo mo' (Σ Σ' : rts RT), MR mm mo -> MB mm mo' -> ARTM RT Σ mo -> ARTM RT Σ' mo' ->
          (forall m, ARTM RT Σ m -> ARTM RT Σ' m) -> MR mm mo').

(** the twins' premises give the package *)
Lemma mr_pcl_cl : forall (PMcl : (Model -> Prop) -> Prop) (MR : Model -> Model -> Prop) (RT : rt_sig),
  (forall mo0, PMcl (fun mo => forall mm, MR mm mo0 -> MR mm mo)) ->
  (forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo') -> mr_pcl PMcl MR RT.
Proof.
  intros PMcl MR RT Hcl Hmat. exists MR. split; [exact Hcl|]. split; [exact Hmat|].
  split; [intros mm mo H; exact H|]. intros mm mo mo' Σ Σ' _ H _ _ _. exact H.
Qed.

Lemma astaP_unpack : forall (RT : rt_sig) (Σ : rts RT) PMc (Pm : machine_state -> Prop) c,
  ASTA RT Σ PMc Pm c -> exists ms, Pm ms /\ ASTA RT Σ PMc (eq ms) c.
Proof.
  intros RT Σ PMc Pm [ms mo] (H1 & H2 & H3 & H4). exists (restrict (HID (rt_allow RT Σ) mo) ms). split; [exact H2|].
  split; [exact H1|]. split; [reflexivity|]. split; [exact H3| exact H4].
Qed.

(** ** JM_cps's P-form (any class) *)
Section JMCpsP.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.
Variable PMcl : (Model -> Prop) -> Prop.
Hypothesis MR_P : mr_pcl PMcl MR RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

Lemma JM_cpsP : forall {A} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St
  A) s (Q : A -> St -> rts RT -> machine_state -> Prop) (Σ : rts RT) ms
    (POST : rts RT -> machine_state -> Prop) (R : rts RT -> Prop),
  (forall PMc, PMcl PMc -> mat_stable PMc ->
     cps asegs (ASTA RT Σ PMc (eq ms)) (fun c => exists Σ' : rts RT, ASTA RT Σ' PMc (POST Σ') c /\ R Σ')) ->
  (forall Σ' ms', POST Σ' ms' -> R Σ' -> forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) ->
  (forall Σ' ms', POST Σ' ms' -> R Σ' -> JM step nexit silent MR RT act s Q Σ' ms') ->
  JM step nexit silent MR RT act s Q Σ ms.
Proof using MR_P MR_mat.
  intros A act s Q Σ ms POST R SRC TR Hk c HG.
  pose proof MR_P as (MB & MB_cl & MB_mat & MR_MB & MR_gh).
  pose (PM := fun mo => forall mm, MR mm (cfg_model c) -> MB mm mo).
  assert (HMS : mat_stable PM) by (intros mo mo' Hs H mm Hm; exact (MB_mat mm mo mo' (H mm Hm) Hs)).
  assert (A0 : ARTM RT Σ (cfg_model c)) by (destruct HG as (_ & _ & (H3a & _) & _); exact H3a).
  apply (J_cps asegs step nexit silent MR act s _ (fun c' => exists Σ' : rts RT, ASTA RT Σ' PM (POST Σ') c' /\ R Σ') c).
  - eapply cps_conseq; [exact (SRC PM (MB_cl (cfg_model c)) HMS)| | intros c0 H0; exact H0].
    intros c0 <-. destruct HG as (H1 & H2 & (H3a & _) & H4).
    split; [exact H1|]. split; [exact H2|]. split; [split; [exact H3a| intros mm Hm; exact (MR_MB mm _ Hm)]| exact H4].
  - intros c' (Σ' & HA & HR). destruct (astaP_unpack RT Σ' _ _ c' HA) as (ms' & HP & HA'). split.
    + intros mm Hm. destruct HA as (_ & _ & (HA1 & HPM) & _).
      exact (MR_gh mm (cfg_model c) (cfg_model c') Σ Σ' Hm (HPM mm Hm) A0 HA1 (TR Σ' ms' HP HR)).
    + apply (Hk Σ' ms' HP HR c').
      destruct HA' as (H1 & H2 & (H3a & _) & H4).
      split; [exact H1|]. split; [exact H2|]. split; [split; [exact H3a| exact I]| exact H4].
Qed.

(** a stretch that ends at its own start state *)
Lemma JM_cps_sameP : forall {A} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M
  St A) s (Q : A -> St -> rts RT -> machine_state -> Prop) (Σ : rts RT) ms
    (POST : machine_state -> Prop),
  (forall PMv, PMcl PMv -> mat_stable PMv -> cps asegs (ASTA RT Σ PMv (eq ms)) (ASTA RT Σ PMv POST)) ->
  (forall ms', POST ms' -> JM step nexit silent MR RT act s Q Σ ms') ->
  JM step nexit silent MR RT act s Q Σ ms.
Proof using MR_P MR_mat.
  intros A act s Q Σ ms POST SRC Hk.
  apply (JM_cpsP act s Q Σ ms (fun _ => POST) (fun Σ' => Σ' = Σ)).
  - intros PMc HC HM. eapply cps_conseq; [exact (SRC PMc HC HM)| intros c0 H0; exact H0|].
    intros c Hc. exists Σ. split; [exact Hc| reflexivity].
  - intros Σ' ms' _ -> mo H. exact H.
  - intros Σ' ms' HP ->. exact (Hk ms' HP).
Qed.
End JMCpsP.

(** ** JM_cpsV's and JM_cpsV2's P-forms (the V class) *)
Section C2KitP.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : mr_pcl vmgrow_stable MR RT.

Lemma JM_cpsVP : forall {A} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St
  A) s (Q : A -> St -> rts RT -> machine_state -> Prop) (Σ : rts RT) ms
    (R : rts RT -> machine_state -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc ->
     cps RtImageB.rtb_psegs (ASTA RT Σ PMc (eq ms))
       (fun c => exists (Σ' : rts RT) (ms' : machine_state), ASTA RT Σ' PMc (eq ms') c /\ R Σ' ms')) ->
  (forall Σ' ms', R Σ' ms' -> forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) ->
  (forall Σ' ms', R Σ' ms' -> JM step nexit silent MR RT act s Q Σ' ms') ->
  JM step nexit silent MR RT act s Q Σ ms.
Proof using MR_mat MR_P.
  intros A act s Q Σ ms R Hc TR Hk c HG.
  pose proof MR_P as (MB & MB_cl & MB_mat & MR_MB & MR_gh).
  pose (mo0 := cfg_model c).
  pose (PM' := fun mo => forall mm, MR mm mo0 -> MB mm mo).
  assert (HV : vmgrow_stable PM') by exact (MB_cl mo0).
  assert (HM : mat_stable PM') by (intros mo mo' Hs H mm Hm; exact (MB_mat mm mo mo' (H mm Hm) Hs)).
  assert (A0 : ARTM RT Σ mo0) by (destruct HG as (_ & _ & H3 & _); exact (proj1 H3)).
  apply (J_cps RtImageB.rtb_psegs step nexit silent MR act s _
           (fun c' => exists (Σ' : rts RT) (ms' : machine_state), ASTA RT Σ' PM' (eq ms') c' /\ R Σ' ms') c).
  - eapply cps_conseq; [exact (Hc PM' HV HM)| | intros c0 H0; exact H0].
    intros c0 <-. destruct HG as (H1 & H2 & H3 & H4). split; [exact H1|]. split; [exact H2|].
    split; [split; [exact (proj1 H3)| intros mm Hm; exact (MR_MB mm _ Hm)]| exact H4].
  - intros c' (Σ' & ms' & (H1 & H2 & (H3a & H3b) & H4) & HR). split.
    + intros mm Hm. exact (MR_gh mm mo0 (cfg_model c') Σ Σ' Hm (H3b mm Hm) A0 H3a (TR Σ' ms' HR)).
    + apply (Hk Σ' ms' HR c'). split; [exact H1|]. split; [exact H2|]. split; [split; [exact H3a| exact I]| exact H4].
Qed.

Lemma JM_cpsV2P : forall {A} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St
  A) s (Q : A -> St -> rts RT -> machine_state -> Prop) (Σ : rts RT) ms
    (Rp : rts RT -> (machine_state -> Prop) -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc ->
     cps RtImageB.rtb_psegs (ASTA RT Σ PMc (eq ms))
       (fun c => exists (Σ' : rts RT) (Pm : machine_state -> Prop), ASTA RT Σ' PMc Pm c /\ Rp Σ' Pm)) ->
  (forall Σ' Pm, Rp Σ' Pm -> forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) ->
  (forall Σ' Pm ms', Rp Σ' Pm -> Pm ms' -> JM step nexit silent MR RT act s Q Σ' ms') ->
  JM step nexit silent MR RT act s Q Σ ms.
Proof using MR_mat MR_P.
  intros A act s Q Σ ms Rp Hc TR Hk.
  apply (JM_cpsVP act s Q Σ ms (fun Σ' ms' => exists Pm, Rp Σ' Pm /\ Pm ms')).
  - intros PMc HV HM. eapply cps_conseq; [exact (Hc PMc HV HM)| intros c0 H0; exact H0|].
    intros c (Σ' & Pm & (H1 & H2 & H3 & H4) & HR). exists Σ', (restrict (HID (rt_allow RT Σ') (cfg_model c)) (cfg_ms c)).
    split; [split; [exact H1|]; split; [reflexivity|]; split; [exact H3| exact H4]|].
    exists Pm. split; [exact HR| exact H2].
  - intros Σ' ms' (Pm & HR & _). exact (TR Σ' Pm HR).
  - intros Σ' ms' (Pm & HR & HP). exact (Hk Σ' Pm ms' HR HP).
Qed.
End C2KitP.
