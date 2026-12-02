(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMatchSrc — what MATCH reads is the LZ77 byte (pc-inflate,           ; Z1's S2, layer 2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchLz.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma lzb_nat_mono : forall f g w o i, 1 <= o -> 0 <= i -> (Z.to_nat i < f)%nat -> (Z.to_nat i < g)%nat ->
  lzb_nat f w o i = lzb_nat g w o i.
Proof.
  induction f as [|f IH]; intros g w o i Ho Hi Hf Hg; [lia|]. destruct g as [|g]; [lia|].
  cbn [lzb_nat]. destruct (Z.ltb_spec i o); [reflexivity|]. apply IH; lia.
Qed.

Lemma lzb_nat_enough : forall f w o i, 1 <= o -> 0 <= i -> (Z.to_nat i < f)%nat ->
  lzb_nat f w o i = lzb w o i.
Proof. intros f w o i Ho Hi Hf. unfold lzb. apply lzb_nat_mono; lia. Qed.

Lemma lzb_eq : forall w o i, 1 <= o -> 0 <= i -> lzb w o i = if i <? o then hist w (o - i) else lzb w o (i - o).
Proof.
  intros w o i Ho Hi. unfold lzb at 1. cbn [lzb_nat]. destruct (Z.ltb_spec i o); [reflexivity|].
  apply lzb_nat_enough; lia.
Qed.

(** Reading from the output, distance [o <= put]: the byte read is the copy's byte. *)
Lemma src_out : forall win w o k' ob',
  1 <= o <= ir_put (w_r w) -> 0 <= k' ->
  WrInv (ic_outbuf (w_c w)) ob' (ir_put (w_r w)) k' (lzb w o) ->
  mc_read win ob' (from_add (FOut (ir_put (w_r w) - o)) (Z.to_nat k')) = lzb w o k'.
Proof.
  intros win w o k' ob' Ho Hk (I1 & I2 & I3). rewrite from_add_out. unfold mc_read.
  rewrite Z2Nat.id by lia. rewrite (lzb_eq w o k') by lia.
  destruct (Z.ltb_spec k' o) as [L|L].
  - rewrite I2 by lia. unfold hist. destruct (Z.leb_spec (o - k') (ir_put (w_r w))); [|lia].
    f_equal. lia.
  - replace (ir_put (w_r w) - o + k') with (ir_put (w_r w) + (k' - o)) by lia. apply I1. lia.
Qed.

(** Reading from the window, within the window part ([k' < d], [d = o - put]). *)
Lemma src_win_a : forall w o k' ob',
  let d := o - ir_put (w_r w) in
  0 <= ir_put (w_r w) -> 0 < d <= is_wnext (w_s w) -> 0 <= k' < d ->
  mc_read (is_window (w_s w)) ob' (from_add (FWin (is_wnext (w_s w) - d)) (Z.to_nat k')) = lzb w o k'.
Proof.
  intros w o k' ob' d Hp Hd Hk. subst d. rewrite from_add_win. unfold mc_read. rewrite Z2Nat.id by lia.
  rewrite (lzb_eq w o k') by lia. destruct (Z.ltb_spec k' o); [|lia].
  unfold hist. destruct (Z.leb_spec (o - k') (ir_put (w_r w))); [lia|]. unfold winbyte.
  destruct (Z.ltb_spec (is_wnext (w_s w)) (o - k' - ir_put (w_r w))); [lia|]. f_equal. lia.
Qed.

Lemma src_win_b : forall w o k' ob',
  let d := o - ir_put (w_r w) in
  0 <= ir_put (w_r w) -> 0 <= is_wnext (w_s w) < d -> 0 <= k' < d - is_wnext (w_s w) ->
  mc_read (is_window (w_s w)) ob' (from_add (FWin (is_wsize (w_s w) - (d - is_wnext (w_s w)))) (Z.to_nat k'))
  = lzb w o k'.
Proof.
  intros w o k' ob' d Hp Hd Hk. subst d. rewrite from_add_win. unfold mc_read. rewrite Z2Nat.id by lia.
  assert (Ho : 1 <= o) by (lia).
  rewrite (lzb_eq w o k') by lia. destruct (Z.ltb_spec k' o); [|lia].
  unfold hist. destruct (Z.leb_spec (o - k') (ir_put (w_r w))); [lia|]. unfold winbyte.
  destruct (Z.ltb_spec (is_wnext (w_s w)) (o - k' - ir_put (w_r w))); [|lia]. f_equal. lia.
Qed.

End RtBudS.
