(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn ZBitsOut DeflateSpec
  InflateFast Inflate Deflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  DeclIface ZRepro ZReproL0F.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Q6ZlibFace.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZRepro14 ZRepro14T ZReproL0F14.

Import SymbolIdDeclIface.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Definition ZrZlibCore14 : Prop :=
  forall cap b0 b1 body ad y,
    0 <= cap ->
    cap <= 4294967295 ->
    zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
    zr_inflate14 Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
    dec_stream (bytes_bits body) = Some y.

Theorem zr_zlib_face_from_core14 :
  ZrZlibCore14 -> ZRepro_Inflater_zlib14.
Proof.
  intros CORE.
  unfold ZRepro_Inflater_zlib14, ZR_InflaterConsumes14.
  intros x enc flush cap HX HF HFl Hxcap Hcap Henc HBy [y Hy].
  destruct HF as (b0 & b1 & body & ad & Heq & Hhdr & HB & Htr).
  unfold ZlibFramed in Heq. subst enc.
  assert (HyF : zr_inflate14 Z_FINISH 15 cap
                  ([b0; b1] ++ body ++ be32 ad) = Some y).
  { apply (zr_inflate_to_finish14 flush); [| | exact Hy];
      destruct HFl as [-> | ->];
      unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_TREES; lia. }
  assert (Hcap0 : 0 <= cap) by (unfold zlen in Hxcap; lia).
  pose proof (CORE cap b0 b1 body ad y Hcap0 Hcap Henc HBy HyF) as HD.
  unfold BodyDecodesTo in HB.
  rewrite HB in HD. injection HD as <-.
  exact Hy.
Qed.

