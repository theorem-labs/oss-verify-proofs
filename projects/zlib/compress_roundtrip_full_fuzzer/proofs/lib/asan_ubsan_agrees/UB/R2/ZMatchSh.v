(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMatchSh — after a chunk of [c] bytes the copy continues at byte [c] (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchSrc.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma lzb_shift : forall w w1 o c, 1 <= o -> 0 <= c ->
  (forall k, 1 <= k -> hist w1 k = if k <=? c then lzb w o (c - k) else hist w (k - c)) ->
  forall i, 0 <= i -> lzb w1 o i = lzb w o (i + c).
Proof.
  intros w w1 o c Ho Hc Hh.
  assert (G : forall n i, 0 <= i -> (Z.to_nat i < n)%nat -> lzb w1 o i = lzb w o (i + c)).
  { induction n as [|n IH]; intros i Hi Hn; [lia|].
    rewrite (lzb_eq w1 o i), (lzb_eq w o (i + c)) by lia.
    destruct (Z.ltb_spec i o) as [L|L].
    - rewrite Hh by lia. destruct (Z.leb_spec (o - i) c) as [K|K].
      + destruct (Z.ltb_spec (i + c) o); [lia|]. f_equal. lia.
      + destruct (Z.ltb_spec (i + c) o); [|lia]. f_equal. lia.
    - destruct (Z.ltb_spec (i + c) o); [lia|]. rewrite IH by lia. f_equal. lia. }
  intros i Hi. apply (G (S (Z.to_nat i))); lia.
Qed.

(** The history after a chunk: [c] new bytes at the front, then the old history. *)
Lemma hist_after : forall w w1 o c, 0 <= c -> 0 <= ir_put (w_r w) ->
  ir_put (w_r w1) = ir_put (w_r w) + c ->
  WrInv (ic_outbuf (w_c w)) (ic_outbuf (w_c w1)) (ir_put (w_r w)) c (lzb w o) ->
  (forall d, winbyte (w_s w1) d = winbyte (w_s w) d) ->
  forall k, 1 <= k -> hist w1 k = if k <=? c then lzb w o (c - k) else hist w (k - c).
Proof.
  intros w w1 o c Hc Hp Hput (I1 & I2 & I3) Hwin k Hk. unfold hist. rewrite Hput.
  destruct (Z.leb_spec k c) as [K|K].
  - destruct (Z.leb_spec k (ir_put (w_r w) + c)); [|lia].
    replace (ir_put (w_r w) + c - k) with (ir_put (w_r w) + (c - k)) by lia. apply I1. lia.
  - destruct (Z.leb_spec k (ir_put (w_r w) + c)) as [K2|K2].
    + destruct (Z.leb_spec (k - c) (ir_put (w_r w))); [|lia]. rewrite I2 by lia. f_equal. lia.
    + destruct (Z.leb_spec (k - c) (ir_put (w_r w))); [lia|]. rewrite Hwin. f_equal. lia.
Qed.

End RtBudS.
