(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * BridgeM.IFuelInflT — fuel sufficiency for zmodel's main inflate loop, the bridge's statement (       ,
                , R2 A; moved out of IFuelInfl, see there).

    The precondition is zmodel's own loop invariant [InflateInvC.pinvc NI NO WN TOT0] (       's E9p) at 32-bit
    [NI] / [NO]; its measure [InflateInv.PHI] is below the fuel by [InfcLoop.PHI_fuel] and every continuing trip
    lowers it ([InfcLoop.dispatch_okc]).  Z/'s version read S5's [RefInflateSafeD.WINV].  R2's entry supplies
    [pinvc] (pc-inflate's D). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface
  ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateInvC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.Risk.FuelInfl.
Local Open Scope Z_scope.

Lemma fuel_inf_loop : forall NI NO WN TOT0, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> forall flush w n,
  InflateInvC.pinvc NI NO WN TOT0 w -> 0 <= n ->
  inf_loop_n ivar_ref flush (inf_loop_fuel w + n) w = inf_loop_n ivar_ref flush (inf_loop_fuel w) w.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.BridgeM.Risk.FuelInfl.fuel_inf_loop_r. Qed.
