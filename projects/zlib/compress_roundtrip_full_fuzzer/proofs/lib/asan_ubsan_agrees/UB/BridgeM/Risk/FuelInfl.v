(* U twin of                         (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeM.Risk.FuelInfl — fuel sufficiency for zmodel's main inflate loop (       ,           , R2 A: the port of
      group R's Bridge.Risk.FuelInfl from Z/ to spec/zmodel).

    Z/'s version read S5's safety invariant [RefInflateSafeD.WINV] and [dispatch_safe].  zmodel carries        's
    [UB.spec.zmodel.InflateInvC.pinvc NI NO WN TOT0] (E9p) instead, with the same measure [UB.spec.zmodel.InflateInv.PHI] (64 per unread input
    byte + 8 per output slot + 8 per buffered bit + a mode rank): [UB.spec.zmodel.InfcLoop.dispatch_okc] says every continuing trip
    keeps [pinvc] and strictly lowers [PHI] ([apostc]), and [UB.spec.zmodel.InfcLoop.PHI_fuel] puts [PHI] below the loop's fuel
    [64 * (avail_in + avail_out + 64)].  So, from any state with [pinvc] (at 32-bit [NI] / [NO]), adding fuel changes
    nothing.

    [inf_loop_n_r] and [inf_loop_fuel_r] are [IFuelInfl.inf_loop_n] / [IFuelInfl.inf_loop_fuel] verbatim. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InfcLoop.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition inf_loop_n_r (iv : ivariant) (flush : Z) (n : Z) (w : iw) : istop * iw :=
  iterZ n
    (fun w => match dispatch iv flush w with
              | ARun _ w' => inl w'
              | ALeave w' => inr (SLeave, w')
              | ARet rc w' => inr (SRet rc, w')
              end)
    (fun w => (SLeave, w)) w.

Definition inf_loop_fuel_r (w : iw) : Z := 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64).

Section Fuel.
  Variables (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < rt_bud.
  Hypothesis NO32 : 0 <= NO < 2 ^ 64.

  Lemma inf_loop_fuel_aux : forall m flush w F n, pinvc NI NO WN TOT0 w -> PHI w < F -> F <= Z.of_nat m -> 0 <= n ->
    inf_loop_n_r ivar_ref flush (F + n) w = inf_loop_n_r ivar_ref flush F w.
  Proof.
    induction m as [|m IH]; intros flush w F n HW HP HF Hn.
    { pose proof (PHI_nonneg NI NO WN TOT0 w HW). cbn [Z.of_nat] in HF. lia. }
    pose proof (PHI_nonneg NI NO WN TOT0 w HW) as H0.
    unfold inf_loop_n_r. rewrite (iterZ_step (F + n)) by lia. rewrite (iterZ_step F) by lia.
    pose proof (dispatch_okc ivar_ref flush NI NO WN TOT0 NI32 NO32 w HW) as [_ D].
    destruct (dispatch ivar_ref flush w) as [u w'|w'|rc w']; [| reflexivity | reflexivity].
    cbn [apostc] in D. destruct D as [HW' HP'].
    replace (F + n - 1) with ((F - 1) + n) by lia.
    exact (IH flush w' (F - 1) n HW' ltac:(lia) ltac:(lia) Hn).
  Qed.

  (** The fuel statement, with zmodel's loop invariant as the precondition ([PHI_fuel] gives the bound). *)
  Theorem fuel_inf_loop_r : forall flush w n, pinvc NI NO WN TOT0 w -> 0 <= n ->
    inf_loop_n_r ivar_ref flush (inf_loop_fuel_r w + n) w = inf_loop_n_r ivar_ref flush (inf_loop_fuel_r w) w.
  Proof.
    intros flush w n HW Hn. pose proof (PHI_nonneg NI NO WN TOT0 w HW).
    pose proof (PHI_fuel NI NO WN TOT0 w HW) as HP.
    apply (inf_loop_fuel_aux (Z.to_nat (inf_loop_fuel_r w))); [exact HW | exact HP | | exact Hn].
    unfold inf_loop_fuel_r in *. lia.
  Qed.
End Fuel.

End RtBudS.
