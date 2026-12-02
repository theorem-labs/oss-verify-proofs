(** * ZL2.D5BoundFit28 — D5c: ZReproG6P's parametric bound-fit at RT_INPUT_CAP = 2^28. DRAFT (              ,
              ).

    ZReproG6P.zr_bound_fits_p is generalized over its section hypothesis [Hx : 0 <= zlen x < ZR_MAX_INPUT] (2^26).
    This is its section text verbatim with [Hx : 0 <= zlen x <= 2 ^ 28], so the per-level bound seams can be
    re-discharged at the harness's cap with [D5Cap.zr_room_bound28]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees CbFold Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6I OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6K OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6L.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Section BoundFitP28.

  Variable x : list Z.
  Variable evs : list FlushEv.
  Variable bw0 bwf : BW.
  Variable out0 outf : list Z.
  Variable avo0 avof : Z.
  Variable B hdr troom : Z.

  Hypothesis Hx : 0 <= zlen x <= 2 ^ 28.
  Hypothesis Hhdr : 0 <= hdr.

  Hypothesis Hchain : EvChain evs bw0 out0 avo0 bwf outf avof.
  Variable T : Z.
  Hypothesis HT : 0 <= T <= zlen x.
  Hypothesis Htile : EvTile evs 0 T.
  Hypothesis Hbudget : Forall EvStepBudget evs.
  Hypothesis Hblocks : Z.of_nat (length evs) <= zr_hnblocks (zlen x).

  Hypothesis Hout0 : zlen out0 = hdr.
  Hypothesis Hbw0  : zbits bw0 = 0.
  Hypothesis Havo0 : avo0 = B - hdr.

  Hypothesis Hroom : zlen x + 5 * zr_hnblocks (zlen x) + (hdr + troom) <= B.

  Theorem zr_bound_fits_p28 : troom <= avof.
  Proof using x evs bw0 bwf out0 outf avo0 avof B hdr troom Hx Hchain T HT Htile Hbudget Hblocks Hout0 Hbw0 Havo0 Hroom.
    pose proof (zlen_nonneg x) as Hxn. pose proof Hx as HX0. (* keep Hx a parameter, at ZReproG6P's position *)
    destruct (evchain_ceil8 evs bw0 out0 avo0 bwf outf avof 0 T
                Hchain Htile
                (Forall_impl _ evstep_to_evbudget Hbudget))
      as [_ Hceil].
    destruct (evchain_avo evs bw0 out0 avo0 bwf outf avof Hchain Hbudget)
      as [Havof Hgrow].
    assert (Hstart : cb_tot bw0 out0 = 8 * hdr)
      by (unfold cb_tot; rewrite Hout0, Hbw0; ring).
    rewrite Hstart in Hceil.
    replace (ceil8 (8 * hdr)) with (8 * hdr) in Hceil.
    2:{ symmetry. apply ceil8_aligned.
        replace (8 * hdr) with (hdr * 8) by ring.
        apply Z_mod_mult. }
    pose proof (ceil8_ge (cb_tot bwf outf)) as Hcg.
    pose proof (zbits_nonneg bwf) as Hbf.
    assert (Hcb : 8 * zlen outf <= cb_tot bwf outf)
      by (unfold cb_tot; lia).
    assert (Houtf : zlen outf <= B - troom).
    { assert (Hbnd : 8 * zlen outf
                     <= 8 * hdr + 8 * (T - 0) + 40 * Z.of_nat (length evs))
        by lia.
      assert (Hblk8 : 40 * Z.of_nat (length evs)
                      <= 40 * zr_hnblocks (zlen x)) by lia.
      unfold zr_hnblocks in *. lia. }
    rewrite Havof, Hout0, Havo0. lia.
  Qed.

End BoundFitP28.
