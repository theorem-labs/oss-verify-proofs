(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I3bTKit — the obligation of a trip under flush Z_TREES, at its LEN_ leave (pc-inflate,           ;
             I3b link 2). NEW.

    BridgeW/Infl/IInv.step_ok pairs S5's trip with RT's at flush Z_NO_FLUSH. A dynamic block's first LEN trip runs
    inside the trip from TABLE (TABLE falls through LENLENS, CODELENS, LEN_ and LEN), so its fast call starts at a
    state no trip boundary shows. Under flush Z_TREES the same trip leaves at that LEN_ state, in both models.
    [step_okT sr rr]: when RT's step [rr] leaves at a LEN_ state [q'], S5's trip [sr] leaves at a state [inv]-related
    to it; every other outcome asks nothing. The three lemmas below are what the generated twins of the table chain
    (ZL2/I3bTabT, from               ) use in place of IArmTableKit's [step_ok_bad] / [step_ok_leave] and
    IArmLen's [arm_LEN__ok]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl Core.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv.
Import ListNotations.
Local Open Scope Z_scope.

Definition step_okT (sr : ubsan_halts.ZlibSpec.zmodel.InflateState.ares unit) (rr : Core.Spec.PngModel.Inflate.InfStep)
  : Prop :=
  match rr with
  | Core.Spec.PngModel.Inflate.InfLeave q' => Core.Spec.PngModel.Inflate.q_mode q' = Core.Spec.PngModel.Inflate.M_LEN_
    -> exists w', sr = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave w' /\ inv w' q'
  | _ => True
  end.

Lemma stT_bad : forall sr q', Core.Spec.PngModel.Inflate.q_mode q' = Core.Spec.PngModel.Inflate.M_BAD -> step_okT sr
  (Core.Spec.PngModel.Inflate.InfCont q').
Proof. intros sr q' _. exact I. Qed.

(** A leave at the arm's own mode (the input ran out) is not at LEN_. *)
Lemma stT_leaveM : forall sr q' m, Core.Spec.PngModel.Inflate.q_mode q' = m -> m <> Core.Spec.PngModel.Inflate.M_LEN_ ->
  step_okT sr (Core.Spec.PngModel.Inflate.InfLeave q').
Proof. intros sr q' m E Nm H. exfalso. apply Nm. rewrite <- E. exact H. Qed.

Lemma stT_len_ : forall w q, inv w q -> Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_LEN_ ->
  step_okT (ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave w) (Core.Spec.PngModel.Inflate.InfLeave q).
Proof. intros w q H _ _. exists w. split; [reflexivity | exact H]. Qed.
