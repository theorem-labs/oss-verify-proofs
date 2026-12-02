(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistS — layer 2: "too far back" is decided alike on both runs (pc-inflate,           ; Z1's S2)

    With the history in the window ([y]) or in the output buffer ([u]), [match_fc] answers [None] on one exactly
    when it does on the other, given that the distance fits the window ([o <= wsize], deflate's 32768) or that the
    two windows are the same ([b = 0]). *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma match_fc_none_rel : forall iv a b y u,
  RelH a b y u ->
  let o := is_offset (w_s y) in
  1 <= o < 2 ^ 32 -> 0 <= ir_put (w_r u) < 2 ^ 64 -> 0 <= is_whave (w_s u) ->
  (o <= is_wsize (w_s y) \/ (b = 0 /\ is_whave (w_s u) <= is_wsize (w_s y))) ->
  (match_fc iv (w_s y) (ir_put (w_r y)) (ir_put (w_r y)) = None <->
   match_fc iv (w_s u) (ir_put (w_r u)) (ir_put (w_r u)) = None).
Proof.
  intros iv a b y u R o Ho Hp Hwh Hw.
  pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (Eo : is_offset (w_s u) = o) by (unfold o; rewrite Rs; reflexivity).
  assert (Esn : is_sane (w_s y) = is_sane (w_s u)) by (rewrite Rs; reflexivity).
  unfold match_fc. cbv zeta. rewrite Eo, Esn, Rpt. fold o.
  set (A := if iv_aux iv then negb (is_sane (w_s u) =? 0) else true).
  destruct (Z.ltb_spec (ir_put (w_r u)) o) as [Lu|Lu]; destruct (Z.ltb_spec (ir_put (w_r u) - b) o) as [Ly|Ly];
    try lia; cbv beta iota.
  - (* both read before this call's output *)
    rewrite ?(wrap32_id (o - (ir_put (w_r u) - b))), ?(wrap32_id (o - ir_put (w_r u))) by lia.
    assert (Eq : (is_whave (w_s y) <? o - (ir_put (w_r u) - b)) = (is_whave (w_s u) <? o - ir_put (w_r u))).
    { rewrite Rwh. destruct (Z.ltb_spec (Z.min (is_wsize (w_s y)) (is_whave (w_s u) + b)) (o - (ir_put (w_r u) - b)));
        destruct (Z.ltb_spec (is_whave (w_s u)) (o - ir_put (w_r u))); try reflexivity; exfalso; lia. }
    rewrite Eq. destruct ((is_whave (w_s u) <? o - ir_put (w_r u)) && A); [tauto|].
    split; intros E; [|].
    + destruct (is_wnext (w_s y) <? o - (ir_put (w_r u) - b)); discriminate E.
    + destruct (is_wnext (w_s u) <? o - ir_put (w_r u)); discriminate E.
  - (* y reads the window part that holds call k's output; u reads its output buffer *)
    rewrite ?(wrap32_id (o - (ir_put (w_r u) - b))) by lia.
    assert (Eq : (is_whave (w_s y) <? o - (ir_put (w_r u) - b)) = false).
    { apply Z.ltb_ge. rewrite Rwh. lia. }
    rewrite Eq. cbn [andb]. split; intros E; [|discriminate E].
    destruct (is_wnext (w_s y) <? o - (ir_put (w_r u) - b)); discriminate E.
  - (* both read this call's output *)
    split; intros E; discriminate E.
Qed.

End RtBudS.
