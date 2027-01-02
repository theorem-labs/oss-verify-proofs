(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                          (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.IArmTypeL — piece (b4) of IH3 (iii), part 2: TYPE / TYPEDO in lockstep when RT's block-header
    NEEDBITS(3) starves (pc-inflate,           ;       ). BridgeW/Infl/IArmType.arm_TYPEDO_ok discharges RT's
    Z_OK leave as vacuous; here S5 leaves too, at its state with RT's reader. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBitsL.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_TYPEDO_leave : forall c w q b', ctx_rel FL c -> icore w q ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
    UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q) = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 ->
  InflateArmsU.arm_TYPEDO ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c w q b' [Hfl _] H Hl Enb Hv.
  destruct (needbits_sim_leave w (UB.Spec.PngModel.Inflate.q_br q) b' 3 (icore_brel w q H) ltac:(lia) Enb Hv) as (E &
    Hb).
  split; [| exact Hb].
  unfold InflateArmsU.arm_TYPEDO. cbv zeta. s5red.
  rewrite (icore_last_eq w q H), Hl. cbn [negb Z.eqb].
  unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind at 1. rewrite E. reflexivity.
Qed.

Lemma arm_TYPE_leave : forall c w q b', ctx_rel FL c -> icore w q ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
    UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q) = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 ->
  InflateArmsU.arm_TYPE ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c w q b' Hc H Hl Enb Hv.
  unfold InflateArmsU.arm_TYPE. rewrite fl_type_s5.
  exact (arm_TYPEDO_leave c w q b' Hc H Hl Enb Hv).
Qed.

End RtBudS.
