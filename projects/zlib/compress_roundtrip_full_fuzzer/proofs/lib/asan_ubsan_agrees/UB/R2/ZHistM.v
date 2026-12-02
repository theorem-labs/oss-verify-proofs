(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistM — layer 2: the two runs see the same history, so a whole match writes the same bytes
      (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchSrc.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma hist_rel : forall a b y u, RelH a b y u ->
  forall k, 1 <= k <= ir_put (w_r y) + is_whave (w_s y) -> hist y k = hist u k.
Proof.
  intros a b y u R k Hk.
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  unfold hist. rewrite Rpt in *.
  destruct (Z.leb_spec k (ir_put (w_r u) - b)) as [K1|K1].
  - destruct (Z.leb_spec k (ir_put (w_r u))); [|lia]. rewrite Rob by lia. f_equal. lia.
  - rewrite Rwi by lia. unfold hbyte. destruct (Z.leb_spec (k - (ir_put (w_r u) - b)) b) as [K2|K2].
    + destruct (Z.leb_spec k (ir_put (w_r u))); [|lia]. f_equal. lia.
    + destruct (Z.leb_spec k (ir_put (w_r u))); [lia|]. f_equal. lia.
Qed.

Lemma lzb_rel : forall a b y u o, RelH a b y u -> 1 <= o <= ir_put (w_r y) + is_whave (w_s y) ->
  forall i, 0 <= i -> lzb y o i = lzb u o i.
Proof.
  intros a b y u o R Ho.
  assert (G : forall n i, 0 <= i -> (Z.to_nat i < n)%nat -> lzb y o i = lzb u o i).
  { induction n as [|n IH]; intros i Hi Hn; [lia|].
    rewrite (lzb_eq y o i), (lzb_eq u o i) by lia.
    destruct (Z.ltb_spec i o); [apply (hist_rel a b y u R); lia | apply IH; lia]. }
  intros i Hi. apply (G (S (Z.to_nat i))); lia.
Qed.

End RtBudS.
