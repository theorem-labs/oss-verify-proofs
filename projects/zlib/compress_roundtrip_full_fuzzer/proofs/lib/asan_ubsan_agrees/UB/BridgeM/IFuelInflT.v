(* U twin of                      (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeM.IFuelInflT — fuel sufficiency for zmodel's main inflate loop, the bridge's statement (       ,
                , R2 A; moved out of IFuelInfl, see there).

    The precondition is zmodel's own loop invariant [UB.spec.zmodel.InflateInvC.pinvc NI NO WN TOT0] (       's E9p) at 32-bit
    [NI] / [NO]; its measure [InflateInv.PHI] is below the fuel by [InfcLoop.PHI_fuel] and every continuing trip
    lowers it ([InfcLoop.dispatch_okc]).  Z/'s version read S5's [RefInflateSafeD.WINV].  R2's entry supplies
    [pinvc] (pc-inflate's D). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IFuelInfl.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.Risk.FuelInfl.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma fuel_inf_loop : forall NI NO WN TOT0, 0 <= NI < rt_bud -> 0 <= NO < 2 ^ 64 -> forall flush w n,
  UB.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 w -> 0 <= n ->
  inf_loop_n ivar_ref flush (inf_loop_fuel w + n) w = inf_loop_n ivar_ref flush (inf_loop_fuel w) w.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.Risk.FuelInfl.fuel_inf_loop_r. Qed.

End RtBudS.
