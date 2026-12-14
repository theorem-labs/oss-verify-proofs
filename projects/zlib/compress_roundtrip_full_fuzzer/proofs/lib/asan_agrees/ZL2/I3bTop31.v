(*                           (round B of the 1.4 top, P3 split,           s1 /               ): rt14 REPLACE over
          's twp3b text; the proof walks zlib 1.4 (ZRepro14.zr_inf_call14, inf_step14 / inf_iter14 / inf_LEN14 and their
   twins ZReproQ6I14, Inflate14Iter, Q6AsmSupport14, RtStall2.len_starve14; RefW's bits < 8).  Edits marked [14]. *)
(** * ZL2.I3bTop31 — I3b's D = 2^w half at the round-trip harness's handle, route (B) (pc-inflate,           ;
             I3b). NEW. DRAFT r2: [RT_DIST_STMT3] is link 1's r3 as                stated it at        (s3): the
      harness's window agreement RtGlueIface.rt_iwb_ok f w iwb (r1's I3bRtW.rt_iwb_ok f iwb is false at zlib below
      the stream's window) and zlength enc <= 4294967290; when its statement file is filed, an adapter or nothing.

    [i3b_top31] / [i3b_top31_raw]: from link 1 at every room below 2^31, the one call at the fresh handle at wbits WB
    is within 2 ^ WB at every room below 2^31 ([I4bS2l31.BaseD31]), for a J1 stream whose window j1_weff w is at most
    WB: I4bZ31.Z1A_closed31's base premise. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZRepro14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr IRelInfl IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeW.Infl Require Import IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2 Require Import ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2.I3Init asan_agrees.ZL2.I3Top plain_halts.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W Require ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.ZL2.I3bRtW asan_agrees.ZL2.I3bComp31 asan_agrees.ZL2.I4bS2l31 plain_halts.ZL2.RtGlueIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.I3bL1 Require RtEntry.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.I3bL1.RtEntry expanded *)
(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n expanded *)

(** Link 1, r3 as asked: RT's one call over a J1 stream succeeds at every room n with |X| <= n < 2^31, with RtDistW2
    at 2 ^ j1_weff w there. *)
Definition RT_DIST_STMT3 : Prop :=
  forall (f : j1_fmt) (w : Z) (enc X : list Z) (iwb : Z),
    J1Frame f w enc X -> RtGlueIface.rt_iwb_ok f w iwb -> zlength enc <= 4294967290 ->
    forall n, zlength X <= n < 2 ^ 31 ->
      exists s' z', ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) enc n = Some (RBa.Z_STREAM_END, zlength enc, s', z', X)
        /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.I3bL1.RtEntry.RtDistW2 (2 ^ j1_weff w) (RI.inf_ctx (rt_argsW iwb enc n)) (RI.inf_st0 (rt_argsW iwb enc n)).

Lemma pow_le : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros a b H. apply Z.pow_le_mono_r; lia. Qed.

Theorem i3b_top31 : RT_DIST_STMT3 ->
  forall (ptr : Type) (p : ptr) (f : j1_fmt) w F x iwb WB,
    0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.TRAV -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.HStart WB (iW [] p iwb) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
    J1Frame f w F x -> RtGlueIface.rt_iwb_ok f w iwb -> zlength F <= 4294967290 -> iwb_zga iwb ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 -> hdr_ok iwb F -> 0 <= j1_weff w <= WB ->
    I4bS2l31.BaseD31 (2 ^ WB) (iW [] p iwb) F x.
Proof.
  intros RT3 ptr p f w F x iwb WB HWB T HS Hdec HJ Hok HF5 Hz Hb HF Hgz Hw.
  apply (I3bComp31.BaseD31_mono ptr (2 ^ j1_weff w)); [exact (pow_le _ _ Hw)|].
  apply (I3bComp31.baseD31_zga ptr p WB iwb F x _ HWB T HS Hdec Hz Hb HF Hgz).
  - apply Z.pow_nonneg. lia.
  - intros n Hn. exact (RT3 f w F x iwb HJ Hok HF5 n Hn).
Qed.

Theorem i3b_top31_raw : RT_DIST_STMT3 ->
  forall (ptr : Type) (p : ptr) (f : j1_fmt) w F x iwb WB,
    0 < WB <= 15 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.TRAV -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.HStart WB (iW [] p iwb) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W.ZS2n.zsdecH (iW [] p iwb) F x ->
    J1Frame f w F x -> RtGlueIface.rt_iwb_ok f w iwb -> zlength F <= 4294967290 -> iwb_raw iwb ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 -> 0 <= j1_weff w <= WB ->
    I4bS2l31.BaseD31 (2 ^ WB) (iW [] p iwb) F x.
Proof.
  intros RT3 ptr p f w F x iwb WB HWB T HS Hdec HJ Hok HF5 Hr Hb HF Hw.
  apply (I3bComp31.BaseD31_mono ptr (2 ^ j1_weff w)); [exact (pow_le _ _ Hw)|].
  apply (I3bComp31.baseD31_raw ptr p WB iwb F x _ HWB T HS Hdec Hr Hb HF).
  - apply Z.pow_nonneg. lia.
  - intros n Hn. exact (RT3 f w F x iwb HJ Hok HF5 n Hn).
Qed.
