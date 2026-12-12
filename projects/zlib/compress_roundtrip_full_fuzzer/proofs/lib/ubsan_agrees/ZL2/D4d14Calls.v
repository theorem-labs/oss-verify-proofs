(** * ZL2.D4d14Calls —                    (rt14v9c, the M0J junction at 1.4), NEW: g-residue's two whole-call
      facts at RT's deflate, [D4dCall2.call_rank] and [D4dRoom3.call_oi], restated at the 1.4 twin RtDeflate14.deflate.

    The twin is RT off D4d14's one arm ([D4d14Twin.tw14c], through [RtDeflate14.deflate_tw]). On the arm (Z_FINISH,
    a raw stream completing) RT answers [DfRet Z_OK t1] and the twin [DfRet Z_STREAM_END (setD_lastflush lf t1)]:
    [CallOK] admits Z_STREAM_END under Z_FINISH, and the ranks ([D4dCall2.lf_parts]) and [OI] ([D4dRoom3.oi_lf]) do
    not read last_flush. So both facts carry over with the same premises.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Status.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.D4dRoom ubsan_agrees.ZL2.D4dRoom2 ubsan_agrees.ZL2.D4dRoom3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require D4d14 D4d14Twin RtDeflate14.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma call_rank14 : forall f t0 c t1, 0 <= f <= 5 -> rkI t0 -> GW t0 -> rkSt t0 ->
  (d_status t0 = FINISH_STATE -> f = Z_FINISH /\ ls_lookahead (d_ls t0) = 0) ->
  RtDeflate14.deflate f t0 = DfRet c t1 -> CallOK f t0 t1 c.
Proof.
  intros f t0 c t1 Hf Is Gs Hst Hfin E. rewrite RtDeflate14.deflate_tw in E.
  destruct (D4d14Twin.tw14c f t0) as [Eq | (Hff & t1' & lf & E1 & E2 & _)].
  - rewrite Eq in E. exact (call_rank f t0 c t1 Hf Is Gs Hst Hfin E).
  - rewrite E2 in E. injection E as <- <-.
    destruct (call_rank f t0 Z_OK t1' Hf Is Gs Hst Hfin E1) as (I & C & P & T & _).
    destruct (lf_parts lf t1') as (LC & LT & LP & LI).
    unfold CallOK. rewrite LC, LP, LT.
    split; [exact (LI I)|]. split; [exact C|]. split; [exact P|]. split; [exact T|].
    right; right; split; [reflexivity | exact Hff].
Qed.

Lemma call_oi14 : forall f t0 c t1, rkI t0 -> GW t0 -> 0 <= zs_availout (d_strm t0) ->
  RtDeflate14.deflate f t0 = DfRet c t1 -> OI t0 t1.
Proof.
  intros f t0 c t1 Is Gs A E. rewrite RtDeflate14.deflate_tw in E.
  destruct (D4d14Twin.tw14c f t0) as [Eq | (Hff & t1' & lf & E1 & E2 & _)].
  - rewrite Eq in E. exact (call_oi f t0 c t1 Is Gs A E).
  - rewrite E2 in E. injection E as _ <-.
    exact (oi_lf _ _ lf (call_oi f t0 Z_OK t1' Is Gs A E1)).
Qed.
