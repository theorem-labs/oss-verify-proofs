(** * W5H.U.Zg_fast_modelG — the wrap-2 (W5G) twin of W5V.U.Zg_fast_modelG on the UBSan round-trip image: only the items W5G's change reaches (               ); statements AND proofs from live                        (model only; the U statements are the plain ones) (                  ,          ).  NEW. *)

(* U twin (                  ,                   module paths moved to the U side, nothing else) of live                        *)
(** * W5R.P.Zg_fast_modelG — W5P/P/Zg_fast_model's size-pinned facts at every deflateInit2 geometry (mmap-port,
                ; geometry pin, kit for the deflate_fast family; beside W5P/P/Zg_fast_model, which is unchanged)
    [fbody_framegG], [ftail_safeG] / [ftail_safe_SG], [fast_safe_openG], [SCFGgG_tail_st], [OUT_fresG] over
    [SCFGgG] and the model predicates at [WS HS]; [ILIFG] / [ILIF_stepG] with the masks at [HS - 1] / [WS - 1] and the
    window / head ranges at [2 * WS] / [HS].  Everything else of Zg_fast_model carries no geometry and is used as it
    is.  NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fast_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_slow_frameG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fbody_framegG : forall inp WS HS LB X flush, SCFGgG inp WS HS LB X -> trip_ok WS HS X flush ->
  SCFGgG inp WS HS LB (fst (st_body X flush)) /\ (OUT X <= OUT (fst (st_body X flush)))%nat.
Proof.
  intros inp WS HS LB X flush C (_ & FW & _ & HOK). destruct (fill_framegG inp WS HS LB X flush C FW) as [C1 O1]. rewrite st_body_eq2.
  destruct (snd (st_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (st_fill X flush)) in *. clearbody X1.
  destruct HOK as (_ & _ & _ & TOK). unfold st_rest.
  set (X3 := st_match (fst (st_hash X1)) (snd (st_hash X1))) in *.
  assert (E3 : SF X3 = SF X1) by (unfold X3; rewrite SF_st_match; apply SF_st_hash). clearbody X3.
  destruct TOK as (_ & _ & _ & _ & FOK).
  pose proof (SF_st_tally X3) as E7. set (X7 := fst (st_tally X3)) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E3).
  pose proof (SCFGgG_SF _ _ _ _ _ _ E71 C1) as C7. pose proof (OUT_SF _ _ E71) as O7.
  rewrite st_bflush_fst. destruct (snd (st_tally X3)).
  - split; [apply SCFGgG_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Lemma SCFGgG_tail_st : forall inp WS HS LB s, SCFGgG inp WS HS LB s -> SCFGgG inp WS HS LB (tail_st s).
Proof. intros inp WS HS LB s [H1 H2 H3 H6 H7 H8]. constructor; assumption. Qed.

Lemma OUT_fresG : forall inp WS HS LB flush f X, SCFGgG inp WS HS LB X -> loop_ok WS HS f X flush ->
  (OUT X <= OUT (fst (fast_res flush f X)))%nat.
Proof.
  intros inp WS HS LB flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite fast_res_S.
  destruct (fbody_framegG inp WS HS LB X flush C TOK) as [C' O'].
  destruct (snd (st_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_ftailres].
  - exact O'.
Qed.

