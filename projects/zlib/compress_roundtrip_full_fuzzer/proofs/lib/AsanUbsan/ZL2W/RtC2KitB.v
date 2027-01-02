(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (          s2, the compress2 B J proof): pc-inflate's pipeline carry of ZL2W/RtC2Kit.v (bx/both/c2j4-out, relocated A -> B, md5                                 ) under its B name, with the B names of its carried siblings and the W5BD layer (W5AD -> W5BD). *)
(*               (          ): ZL2W/RtC2KitB.v from ZL2W/RtC2KitB.v, stage md5                                  *)
(** * ZL2W.RtC2KitB — the J-level kit of the compress2 K body (              ,           ;            FUZZJ (B) route
      (a)).  NEW.
    [JM_cpsV]: a V-class CPS contract (a runtime call such as stack_malloc_contractV, or a donor such as
    DAA_Stmt4.deflate_in_cpsG4) as one step of a J walk.  The ghost's model class is the run's MR closure from the
    current config's model; it is vmgrow_stable by MR_clV and mat_stable by MR_mat (as ImplJAProofs.JM_evt builds it). *)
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

Section C2Kit.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_clV : forall mo0, vmgrow_stable (fun mo => forall mm, MR mm mo0 -> MR mm mo).

(** a V-class CPS stretch whose post is an ASTA at some later runtime state and machine state, then the rest of the
    walk from there *)
Lemma JM_cpsV : forall {A} (act : ubsan_halts.Spec.Monad.M St A) s (Q : A -> St -> rts RT -> machine_state -> Prop) (Σ :
  rts RT) ms
    (R : rts RT -> machine_state -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc ->
     cps RtImageB.rtb_psegs (ASTA RT Σ PMc (eq ms))
       (fun c => exists (Σ' : rts RT) (ms' : machine_state), ASTA RT Σ' PMc (eq ms') c /\ R Σ' ms')) ->
  (forall Σ' ms', R Σ' ms' -> JM step nexit silent MR RT act s Q Σ' ms') ->
  JM step nexit silent MR RT act s Q Σ ms.
Proof.
  intros A act s Q Σ ms R Hc Hk c HG.
  set (mo0 := cfg_model c).
  set (PM' := fun mo => forall mm, MR mm mo0 -> MR mm mo).
  assert (HV : vmgrow_stable PM') by exact (MR_clV mo0).
  assert (HM : mat_stable PM') by (intros mo mo' Hs H mm Hm; exact (MR_mat mm mo mo' (H mm Hm) Hs)).
  apply (J_cps RtImageB.rtb_psegs step nexit silent MR act s _
           (fun c' => exists (Σ' : rts RT) (ms' : machine_state), ASTA RT Σ' PM' (eq ms') c' /\ R Σ' ms') c).
  - eapply cps_conseq; [exact (Hc PM' HV HM)| | intros c0 H0; exact H0].
    intros c0 <-. destruct HG as (H1 & H2 & H3 & H4). split; [exact H1|]. split; [exact H2|].
    split; [split; [exact (proj1 H3)| intros mm Hm; exact Hm]| exact H4].
  - intros c' (Σ' & ms' & (H1 & H2 & (H3a & H3b) & H4) & HR). split; [exact H3b|].
    apply (Hk Σ' ms' HR c'). split; [exact H1|]. split; [exact H2|]. split; [split; [exact H3a| exact I]| exact H4].
Qed.

(** the same with the callee's usual post shape: an ASTA over a machine-state predicate, unpacked *)
Lemma JM_cpsV2 : forall {A} (act : ubsan_halts.Spec.Monad.M St A) s (Q : A -> St -> rts RT -> machine_state -> Prop) (Σ
  : rts RT) ms
    (Rp : rts RT -> (machine_state -> Prop) -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc ->
     cps RtImageB.rtb_psegs (ASTA RT Σ PMc (eq ms))
       (fun c => exists (Σ' : rts RT) (Pm : machine_state -> Prop), ASTA RT Σ' PMc Pm c /\ Rp Σ' Pm)) ->
  (forall Σ' Pm ms', Rp Σ' Pm -> Pm ms' -> JM step nexit silent MR RT act s Q Σ' ms') ->
  JM step nexit silent MR RT act s Q Σ ms.
Proof.
  intros A act s Q Σ ms Rp Hc Hk.
  apply (JM_cpsV act s Q Σ ms (fun Σ' ms' => exists Pm, Rp Σ' Pm /\ Pm ms')).
  - intros PMc HV HM. eapply cps_conseq; [exact (Hc PMc HV HM)| intros c0 H0; exact H0|].
    intros c (Σ' & Pm & (H1 & H2 & H3 & H4) & HR). exists Σ', (restrict (HID (rt_allow RT Σ') (cfg_model c)) (cfg_ms c)).
    split; [split; [exact H1|]; split; [reflexivity|]; split; [exact H3| exact H4]|].
    exists Pm. split; [exact HR| exact H2].
  - intros Σ' ms' (Pm & HR & HP). exact (Hk Σ' Pm ms' HR HP).
Qed.
End C2Kit.
