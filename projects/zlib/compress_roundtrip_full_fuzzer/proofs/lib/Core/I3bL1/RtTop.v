(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * I3bL1.RtTop —        I3b link 1, r3: RT_DIST_STMT3 (              ,           ). NEW.

    [rt_dist_stmt3]: for every J1 stream (zlib, gzip or raw) at a window J1 allows, every inflate windowBits the
    harness agreement [RtGlueIface.rt_iwb_ok] allows, |enc| <= 4294967290, and every room n with |X| <= n < 2^31,
    RT's one call at the fresh handle returns (Z_STREAM_END, |enc|, _, _, X), and every state its loop reaches
    satisfies RtDistW2 at 2 ^ j1_weff w. pc-inflate's I3bTop31.RT_DIST_STMT3 text (r2), with the two premise fixes
    of the        confirmation: the harness's window agreement and the enc bound. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtGlueIface Core.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.I3bL1.RtEntry Core.I3bL1.RtTopZ
  Core.I3bL1.RtTopG Core.I3bL1.RtTopR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRepro14.
  

Local Open Scope Z_scope.

Theorem rt_dist_stmt3 : forall (f : j1_fmt) (w : Z) (enc X : list Z) (iwb : Z),
  J1Frame f w enc X -> RtGlueIface.rt_iwb_ok f w iwb -> ubsan_halts.Z.ZIface.zlength enc <= 4294967290 ->
  forall n, ubsan_halts.Z.ZIface.zlength X <= n < 2 ^ 31 ->
    exists s' z', ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n
                  = Some (Z_STREAM_END, ubsan_halts.Z.ZIface.zlength enc, s', z', X)
      /\ RtEntry.RtDistW2 (2 ^ j1_weff w) (inf_ctx (I3Top.rt_argsW iwb enc n)) (inf_st0 (I3Top.rt_argsW iwb enc n)).
Proof.
  intros f w enc X iwb.
  destruct f;
    first [ exact (RtTopZ.rt_top_zl w enc X iwb)
          | exact (RtTopG.rt_top_gz w enc X iwb)
          | exact (RtTopR.rt_top_raw w enc X iwb) ].
Qed.
