(* SPDX-License-Identifier: MIT *)
(** * RtL7ZRt14 — the (7, 15) zlib-format round trip, at compress_fuzzer's
      call shapes.

    The files of the levels 1 to 9 differ in the level alone; keep them alike.

    compress_fuzzer.c [check_compress_level] at [level = d[0] % 10 = 7]:
      compress2(compr, &comprLen = compressBound(n), data, n, 7);
      uncompress(uncompr, &uncomprLen = n, compr, comprLen);
      assert(n == uncomprLen); assert(memcmp(data, uncompr, n) == 0);
    [zr_l7z_compress_path14] is that call pair in the model:
      * the compressor fact: ONE deflate(Z_FINISH) call at
        avail_out = deflateBound(15) = compressBound(n)
        (ZRepro.zr_compress_bound_agrees) returns Z_STREAM_END (so
        compress2's loop exits after it), and the output fits
        compressBound(n);
      * the decompressor fact: ONE inflate(Z_NO_FLUSH) call at
        avail_in = |enc|, avail_out = n returns Z_STREAM_END (so
        uncompress2's loop exits after it);
      * the decode-back fact: what it produced is the input, byte for
        byte (total_out = n and the memcmp).

    Faces consumed: RtL7ZEmit.ZRepro_Emitter_l7z_holds,
    RtL7ZPump14.ZRepro_Pump_l7z_holds14, and the
    level-independent zlib inflater face,
    Q6FaceFinal14.zr_zlib_face_final14 applied to
    Composite14.zr_huff_dyn_leg_holds14 (as at every level).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk ZBitsIn ZBitsOut InflateFast Inflate Deflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  ZRepro Q6HuffResidue Composite RtL7ZEmit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import Composite14 Q6FaceFinal14 RtL7ZPump14 ZRepro14.

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** compress_fuzzer's compress2 + uncompress pair at level 7. *)
Theorem zr_l7z_compress_path14 : forall x : list Z,
  ZR_Input x ->
  exists enc,
    zr_deflate 7 15 x = Some enc
    /\ zlen enc <= zlen x + Z.shiftr (zlen x) 12 + Z.shiftr (zlen x) 14
                   + Z.shiftr (zlen x) 25 + 13
    /\ zr_inflate14 Z_NO_FLUSH 15 (zlen x) enc = Some x.
Proof.
  intros x Hx.
  pose proof (proj2 Hx) as Hxlen.
  assert (Hxnn : 0 <= zlen x) by (unfold zlen; lia).
  destruct (ZRepro_Emitter_l7z_holds x Hx)
    as [enc [Henc [Hlen [Hbytes Hframe]]]].
  assert (Hcap : zlen x <= 4294967295)
    by (unfold ZR_MAX_INPUT in Hxlen; lia).
  assert (Hin : zlen enc <= 4294967290)
    by (pose proof (zr_bound_small 15 (zlen x) (conj Hxnn Hxlen)); lia).
  exists enc. split; [exact Henc|]. split.
  { rewrite <- zr_compress_bound_agrees. exact Hlen. }
  apply (zr_zlib_face_final14 zr_huff_dyn_leg_holds14
           x enc Z_NO_FLUSH (zlen x) Hx Hframe (or_introl eq_refl)
           ltac:(lia) Hcap Hin Hbytes).
  exact (ZRepro_Pump_l7z_holds14
           x enc Z_NO_FLUSH (zlen x) Hx Henc (or_introl eq_refl)
           ltac:(lia) Hcap).
Qed.


Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Unset Printing All.
