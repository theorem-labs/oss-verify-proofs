(* UB twin of               (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.RtTop —        I3b link 1, r3: RT_DIST_STMT3 (              ,           ). NEW.

    [rt_dist_stmt3]: for every J1 stream (zlib, gzip or raw) at a window J1 allows, every inflate windowBits the
    harness agreement [RtGlueIface.rt_iwb_ok] allows, |enc| <= (rt_bud - 6), and every room n with |X| <= n < 2^64,
    RT's one call at the fresh handle returns (Z_STREAM_END, |enc|, _, _, X), and every state its loop reaches
    satisfies RtDistW2 at 2 ^ j1_weff w. pc-inflate's I3bTop31.RT_DIST_STMT3 text (r2), with the two premise fixes
    of the        confirmation: the harness's window agreement and the enc bound. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro14.                                    

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem rt_dist_stmt3 : forall (f : j1_fmt) (w : Z) (enc X : list Z) (iwb : Z),
  J1Frame f w enc X -> RtGlueIface.rt_iwb_ok f w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  forall n, ZIface.zlength X <= n < 2 ^ 64 ->
    exists s' z', ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n
                  = Some (Z_STREAM_END, ZIface.zlength enc, s', z', X)
      /\ RtEntry.RtDistW2 (2 ^ j1_weff w) (inf_ctx (I3Top.rt_argsW iwb enc n)) (inf_st0 (I3Top.rt_argsW iwb enc n)).
Proof.
  intros f w enc X iwb.
  destruct f;
    first [ exact (RtTopZ.rt_top_zl w enc X iwb)
          | exact (RtTopG.rt_top_gz w enc X iwb)
          | exact (RtTopR.rt_top_raw w enc X iwb) ].
Qed.

End RtBudS.
