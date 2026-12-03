(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMatchG — a back-reference as far as the room allows (pc-inflate,           ; Z1's S2, layer 2)

    [mgen]: the MATCH trips from [w] copy [c = min L left] bytes of the LZ77 copy.  When the room suffices they end
    at mode LEN with length 0; otherwise at mode MATCH with the room used up (the next trip leaves).  This drops the
    "the match fits the room" premise of [mfull], which depends on the data at LEN. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchSrc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchSh.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchChunk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchRun.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition mgen (iv : ivariant) (fl : Z) (w w' : iw) : Prop :=
  let L := is_length (w_s w) in let c := Z.min L (ir_left (w_r w)) in
  Steps iv fl w w'
  /\ w_s w' = (if L <=? ir_left (w_r w) then iset_mode (iset_length (w_s w) 0) LEN
               else iset_length (w_s w) (L - c))
  /\ ir_put (w_r w') = ir_put (w_r w) + c
  /\ ir_left (w_r w') = ir_left (w_r w) - c
  /\ (forall i, 0 <= i < c -> arr_get (ic_outbuf (w_c w')) (ir_put (w_r w) + i) = lzb w (is_offset (w_s w)) i)
  /\ (forall j, ~ (ir_put (w_r w) <= j < ir_put (w_r w) + c) ->
        arr_get (ic_outbuf (w_c w')) j = arr_get (ic_outbuf (w_c w)) j)
  /\ w_c w' = icset_outbuf (w_c w) (ic_outbuf (w_c w'))
  /\ RegFr (w_r w) (w_r w')
  /\ arr_len (ic_outbuf (w_c w')) = arr_len (ic_outbuf (w_c w)).

(** [MPre] without "the match fits the room"; the room must hold what is copied. *)
Definition GPre (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  is_mode s = MATCH /\ 1 <= is_offset s <= ir_put r + is_whave s /\ is_offset s < 2 ^ 32
  /\ 1 <= is_length s < 2 ^ 32 /\ 0 <= ir_left r
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + ir_left r <= arr_len (ic_outbuf (w_c w)).

End RtBudS.
