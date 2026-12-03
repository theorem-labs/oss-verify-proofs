(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn ZBitsOut DeflateSpec
  InflateFast Inflate Deflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  DeclIface ZRepro ZReproL0F.
Import SymbolIdDeclIface.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** THE named residue: Z_FINISH soundness of the raw pump.  Whoever
    proves this (the stage-3/4 walk, or its stored+static fragment plus
    the LEN-chain stage-4 result) closes the face below. *)
Definition ZrRawCore : Prop :=
  forall cap enc y,
    0 <= cap ->
    cap <= 4294967295 ->
    zlen enc <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) enc ->
    zr_inflate Z_FINISH (-15) cap enc = Some y ->
    dec_stream (bytes_bits enc) = Some y.

Theorem zr_raw_face_from_core :
  ZrRawCore -> ZRepro_Inflater_raw.
Proof.
  intros CORE.
  unfold ZRepro_Inflater_raw, ZR_InflaterConsumes.
  intros x enc flush cap HX HF HFl Hxcap Hcap Henc HBy [y Hy].
  assert (HyF : zr_inflate Z_FINISH (-15) cap enc = Some y).
  { apply (zr_inflate_to_finish flush); [| | exact Hy];
      destruct HFl as [-> | ->];
      unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_TREES; lia. }
  assert (Hcap0 : 0 <= cap)
    by (pose proof HX as [_ _]; unfold zlen in Hxcap; lia).
  pose proof (CORE cap enc y Hcap0 Hcap Henc HBy HyF) as HD.
  unfold ZR_FramedRaw, BodyDecodesTo in HF.
  rewrite HF in HD. injection HD as <-.
  exact Hy.
Qed.

Print Assumptions zr_raw_face_from_core.
