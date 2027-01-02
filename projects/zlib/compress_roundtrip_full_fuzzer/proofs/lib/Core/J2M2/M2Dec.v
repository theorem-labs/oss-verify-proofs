(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Dec — the flush markers decode to nothing (J2-M2, RT side;             ,           )

    The bits M2Bits says the markers append are, for the decoder ([DeflateSpec.dec_blk]), one non-final block with
    no output:
    - [_tr_align]'s [zwrite 3 2 ++ zwrite 7 0]: BFINAL 0, BTYPE 01, END_BLOCK's fixed code ([dec_blk_align]);
    - the empty stored block's [zwrite 3 0 ++ pad ++ zwrite 16 0 ++ zwrite 16 65535], with [pad] the bits up to the byte
      boundary, in front of a byte-aligned rest ([dec_blk_stored0]).
    So a marker in front of the rest of a stream leaves the decoded stream unchanged ([dec_stream_*_marker]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.BwStream Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec
  Core.Spec.PngModel.EmitSym.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Decapp.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  _tr_align                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma end_fixed_code : code_for fixed_lit_lengths 15%nat 256%nat = Some (zwrite 7 0).
Proof. vm_compute. reflexivity. Qed.

Lemma decode_end_fixed : forall rest,
  decode_symbols fixed_lit_lengths fixed_dist_lengths (zwrite 7 0 ++ rest) = Some ([LzEnd], rest).
Proof.
  intros rest.
  assert (Hend : EmitsTo fixed_lit_lengths fixed_dist_lengths LzEnd (zwrite 7 0))
    by (exists 0%nat, 0%nat; exact end_fixed_code).
  pose proof (emit_decode_seq fixed_lit_lengths fixed_dist_lengths [] [] (zwrite 7 0) rest
                fixed_lit_valid fixed_dist_valid (Forall2_nil _) (Forall_nil _) Hend) as H.
  exact H.
Qed.

Theorem dec_blk_align : forall acc rest,
  dec_blk (zwrite 3 2 ++ zwrite 7 0 ++ rest) acc = Some (false, acc, rest).
Proof.
  intros acc rest. unfold dec_blk.
  assert (R1 : read_bits 1%nat (zwrite 3 2 ++ zwrite 7 0 ++ rest) = Some (0, [true; false] ++ zwrite 7 0 ++ rest))
    by reflexivity.
  rewrite R1.
  assert (R2 : read_bits 2%nat ([true; false] ++ zwrite 7 0 ++ rest) = Some (1, zwrite 7 0 ++ rest))
    by reflexivity.
  rewrite R2.
  change (Z.eqb 1 0) with false. change (Z.eqb 1 1) with true. change (Z.eqb 0 1) with false.
  cbv beta iota zeta.
  rewrite decode_end_fixed. rewrite resolve_lz_end. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The empty stored block                                                *)
(* ------------------------------------------------------------------------- *)

Lemma decode_stored0_bare : forall k, (k < 8)%nat ->
  decode_stored (repeat false k ++ zwrite 16 0 ++ zwrite 16 65535) = Some ([], []).
Proof.
  intros k Hk.
  do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia.
Qed.

Lemma decode_stored0 : forall k rest, (k < 8)%nat -> (length rest mod 8 = 0)%nat ->
  decode_stored (repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest) = Some ([], rest).
Proof.
  intros k rest Hk H8.
  pose proof (decode_stored_app _ rest [] [] H8 (decode_stored0_bare k Hk)) as H.
  rewrite <- !app_assoc in H. exact H.
Qed.

Theorem dec_blk_stored0 : forall acc k rest, (k < 8)%nat -> (length rest mod 8 = 0)%nat ->
  dec_blk (zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest) acc = Some (false, acc, rest).
Proof.
  intros acc k rest Hk H8. unfold dec_blk.
  assert (R1 : read_bits 1%nat (zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest)
               = Some (0, [false; false] ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest))
    by reflexivity.
  rewrite R1.
  assert (R2 : read_bits 2%nat ([false; false] ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest)
               = Some (0, repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest))
    by reflexivity.
  rewrite R2.
  change (Z.eqb 0 0) with true. change (Z.eqb 0 1) with false.
  cbv beta iota zeta.
  rewrite (decode_stored0 k rest Hk H8). rewrite app_nil_r. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  In a stream                                                           *)
(* ------------------------------------------------------------------------- *)

(** A non-final empty block in front of [rest]: one more unit of fuel decodes the same stream. *)
Lemma dec_stream_fuel_skip : forall f m rest acc,
  dec_blk (m ++ rest) acc = Some (false, acc, rest) ->
  dec_stream_fuel (S f) (m ++ rest) acc = dec_stream_fuel f rest acc.
Proof. intros f m rest acc H. cbn [dec_stream_fuel]. rewrite H. reflexivity. Qed.

Theorem dec_stream_from_skip : forall m rest acc X rem,
  dec_blk (m ++ rest) acc = Some (false, acc, rest) ->
  dec_stream_from rest acc = Some (X, rem) ->
  dec_stream_from (m ++ rest) acc = Some (X, rem).
Proof.
  intros m rest acc X rem Hb Hs. unfold dec_stream_from in *.
  pose proof (dec_blk_shorter _ _ _ _ _ Hb) as Hlt.
  rewrite (dec_stream_fuel_skip (length (m ++ rest)) m rest acc Hb).
  apply (dec_stream_fuel_mono (S (length rest)) (length (m ++ rest)) rest acc X rem); [lia | exact Hs].
Qed.

Theorem dec_stream_align_marker : forall rest acc X rem,
  dec_stream_from rest acc = Some (X, rem) ->
  dec_stream_from ((zwrite 3 2 ++ zwrite 7 0) ++ rest) acc = Some (X, rem).
Proof.
  intros rest acc X rem Hs. apply dec_stream_from_skip; [|exact Hs].
  rewrite <- app_assoc. apply dec_blk_align.
Qed.

Theorem dec_stream_stored0_marker : forall k rest acc X rem, (k < 8)%nat -> (length rest mod 8 = 0)%nat ->
  dec_stream_from rest acc = Some (X, rem) ->
  dec_stream_from ((zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535) ++ rest) acc = Some (X, rem).
Proof.
  intros k rest acc X rem Hk H8 Hs. apply dec_stream_from_skip; [|exact Hs].
  rewrite <- !app_assoc. apply (dec_blk_stored0 acc k rest Hk H8).
Qed.
