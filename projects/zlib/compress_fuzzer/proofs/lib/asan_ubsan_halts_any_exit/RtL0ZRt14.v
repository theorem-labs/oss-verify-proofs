(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk ZBitsIn Inflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZRepro ZReproL0C ZReproL0D ZReproL0E.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import RtL0ZRt.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZRepro14 ZReproL0C14 ZReproL0E14.

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** compress_fuzzer's compress2 + uncompress pair at level 0. *)
Theorem zr_l0z_compress_path14 : forall x : list Z,
  ZR_Input x ->
  exists enc,
    zr_deflate 0 15 x = Some enc
    /\ zlen enc <= zlen x + Z.shiftr (zlen x) 12 + Z.shiftr (zlen x) 14
                   + Z.shiftr (zlen x) 25 + 13
    /\ zr_inflate14 Z_NO_FLUSH 15 (zlen x) enc = Some x.
Proof.
  intros x Hx.
  destruct (ZRepro_Emitter_l0_zlib_holds x Hx) as [enc [Henc [Hlen _]]].
  destruct (zr_l0_roundtrip_tight_cap14 x Hx) as [enc' [Henc' Hi]].
  rewrite Henc in Henc'. injection Henc' as <-.
  exists enc. split; [exact Henc|]. split.
  { rewrite <- zr_compress_bound_agrees. exact Hlen. }
  apply zr_inflate_transfer14;
    [ unfold Z_NO_FLUSH, Z_BLOCK; lia
    | unfold Z_NO_FLUSH, Z_TREES; lia
    | exact Hi ].
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Unset Printing All.
