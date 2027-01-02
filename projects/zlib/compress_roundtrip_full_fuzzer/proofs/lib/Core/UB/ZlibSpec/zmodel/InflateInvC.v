(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*         /        (E9p,           ): the inflate model invariant over a COUNT bound. After inflatePrime, [binv] (in pinv)
   and [binv_saved] (in UI) can fail at a call's entry and exit, so they go; in their place goes [bcnt] over the call's
   input viewed 4 bytes early ([wpad]: 4 zero bytes in front of the input; next_in, next and in shifted by 4). Definitions
   only (      's        text, agreed by               , wpad's in shift              ); the model facts over them are
          's, the machine part (J6U)       's. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInvW.
Import ListNotations.
Local Open Scope Z_scope.

(** the count bound: the bits held never exceed 39, nor the input read so far (in the padded view) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition bcnt (w : iw) : Prop := ir_bits (w_r w) <= 39 /\ ir_bits (w_r w) <= 8 * ir_next (w_r w) + 7.

Section PINVC.
  Variables (NI NO WN TOT0 : Z).
  (** pinv with binv -> bcnt, same tuple shape *)
  Definition pinvc (w : iw) : Prop :=
    (0 <= NI < rt_bud /\ 0 <= NO < 2 ^ 64) /\ LRNGq NI NO WN TOT0 w /\ sinv (w_s w) /\ xinv w /\ bcnt w /\ cinv w /\ WCL (w_s w).
  (** apost with pinv -> pinvc, binv -> bcnt *)
  Definition apostc (w : iw) (a : ares unit) : Prop :=
    match a with
    | ARun _ w' => pinvc w' /\ PHI w' < PHI w
    | ALeave w' => LRNGq NI NO WN TOT0 w' /\ sinv (w_s w') /\ bcnt w' /\ cks (w_s w') /\ WCLX w'
    | ARet _ w' => LRNGq NI NO WN TOT0 w' /\ sinv (w_s w') /\ bcnt w'
                   /\ (is_hold (w_s w') = ir_hold (w_r w') /\ is_bits (w_s w') = ir_bits (w_r w')) /\ cks (w_s w') /\ WCLX w'
    end.
End PINVC.

(** UI without binv_saved *)
Definition UIc (s : inflate_state) : Prop := UR s /\ sinv s /\ is_bits s <= 39 /\ cks s.

(** the same padding on any work record: the input array shifted by 4 (0 below), next_in, next and in shifted by 4
    (in: RINV's [ir_in r = NI]; the loop never reads ir_in, the leave does, on the unpadded record) *)
Definition arr_pad4 (a : arr) : arr := arr_init (arr_len a + 4) (fun i => arr_get a (i - 4)).
Definition wpad (w : iw) : iw :=
  mkW (w_s w) (icset_next_in (icset_input (w_c w) (arr_pad4 (ic_input (w_c w)))) (ic_next_in (w_c w) + 4))
      (irset_in (irset_next (w_r w) (ir_next (w_r w) + 4)) (ir_in (w_r w) + 4)).

End RtBudS.
