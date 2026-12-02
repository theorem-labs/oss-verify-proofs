(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMatchFull — a whole back-reference as one step (pc-inflate,           ; Z1's S2, layer 2)

    DEFINITIONS (r0).  MATCH copies a back-reference in chunks whose size depends on where the history lives
    (window part, wrap point, output buffer).  Layer 2 compares two runs whose histories are laid out differently, so
    it compares whole matches: [mfull] says the MATCH trips from [w] reach [w'] with the LZ77 copy written.
    - [hist w k] ([k >= 1]): the byte [k] back from the output position, from the output buffer for the bytes this
      call wrote ([k <= put]) and from the window before that.
    - [lzb w o i]: byte [i] of the copy of distance [o]: from the history while [i < o], else from the copy itself. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition hist (w : iw) (k : Z) : Z :=
  if k <=? ir_put (w_r w) then arr_get (ic_outbuf (w_c w)) (ir_put (w_r w) - k)
  else winbyte (w_s w) (k - ir_put (w_r w)).

(** Byte [i] of a copy of distance [o] (well founded on [i]: [i - o < i]). *)
Fixpoint lzb_nat (fuel : nat) (w : iw) (o i : Z) : Z :=
  match fuel with
  | O => 0
  | S f => if i <? o then hist w (o - i) else lzb_nat f w o (i - o)
  end.

Definition lzb (w : iw) (o i : Z) : Z := lzb_nat (S (Z.to_nat i)) w o i.

(** The registers a match does not move. *)
Definition RegFr (r r' : iregs) : Prop :=
  ir_next r' = ir_next r /\ ir_have r' = ir_have r /\ ir_hold r' = ir_hold r /\ ir_bits r' = ir_bits r
  /\ ir_in r' = ir_in r /\ ir_out r' = ir_out r /\ ir_ret r' = ir_ret r.

(** The whole match from [w] (at MATCH, length [L], offset [o], room for all of it). *)
Definition mfull (iv : ivariant) (fl : Z) (w w' : iw) : Prop :=
  Steps iv fl w w' /\ is_mode (w_s w') = LEN /\ is_length (w_s w') = 0
  /\ ir_put (w_r w') = ir_put (w_r w) + is_length (w_s w)
  /\ ir_left (w_r w') = ir_left (w_r w) - is_length (w_s w)
  /\ (forall i, 0 <= i < is_length (w_s w) ->
        arr_get (ic_outbuf (w_c w')) (ir_put (w_r w) + i) = lzb w (is_offset (w_s w)) i)
  /\ (forall j, ~ (ir_put (w_r w) <= j < ir_put (w_r w) + is_length (w_s w)) ->
        arr_get (ic_outbuf (w_c w')) j = arr_get (ic_outbuf (w_c w)) j)
  /\ w_s w' = iset_mode (iset_length (w_s w) 0) LEN
  /\ w_c w' = icset_outbuf (w_c w) (ic_outbuf (w_c w'))
  /\ RegFr (w_r w) (w_r w')
  /\ arr_len (ic_outbuf (w_c w')) = arr_len (ic_outbuf (w_c w)).

End RtBudS.
