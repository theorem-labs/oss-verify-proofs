(* U twin of                          (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.IArmTypeL — piece (b4) of IH3 (iii), part 2: TYPE / TYPEDO in lockstep when RT's block-header
    NEEDBITS(3) starves (pc-inflate,           ;       ). BridgeW/Infl/IArmType.arm_TYPEDO_ok discharges RT's
    Z_OK leave as vacuous; here S5 leaves too, at its state with RT's reader. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require S5IFields.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IFixed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmTypeKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBitsL.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_TYPEDO_leave : forall c w q b', ctx_rel FL c -> icore w q ->
  RI.h_last (RI.s_hdr (RI.q_st q)) = 0 -> RI.inf_nb 3 (RI.q_br q) = RI.NBLeave b' -> RB.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPEDO IS.ivar_ref FL w = IS.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c w q b' [Hfl _] H Hl Enb Hv.
  destruct (needbits_sim_leave w (RI.q_br q) b' 3 (icore_brel w q H) ltac:(lia) Enb Hv) as (E & Hb).
  split; [| exact Hb].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPEDO. cbv zeta. s5red.
  rewrite (icore_last_eq w q H), Hl. cbn [negb Z.eqb].
  unfold IS.abind at 1. rewrite E. reflexivity.
Qed.

Lemma arm_TYPE_leave : forall c w q b', ctx_rel FL c -> icore w q ->
  RI.h_last (RI.s_hdr (RI.q_st q)) = 0 -> RI.inf_nb 3 (RI.q_br q) = RI.NBLeave b' -> RB.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE IS.ivar_ref FL w = IS.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c w q b' Hc H Hl Enb Hv.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE. rewrite fl_type_s5.
  exact (arm_TYPEDO_leave c w q b' Hc H Hl Enb Hv).
Qed.

End RtBudS.
