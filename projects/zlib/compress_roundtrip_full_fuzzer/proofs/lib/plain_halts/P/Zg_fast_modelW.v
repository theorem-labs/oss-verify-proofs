(*                    (gzio deflate side at 1.4): the SCFGg lemmas of P/Zg_fast_model over the NEW record SCFGgW
   (P/Zg_slow_frameW), for gzio's P/Zg_fast; the shared P/Zg_fast_model stays as it is for        's ClsA3 / ClsB. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_slow_frameW Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz asan_agrees.Z.DeflateBlk asan_agrees.Z.DeflateOverlay asan_agrees.Z.FlushBlockModel asan_agrees.Z.FillWinModel
  asan_agrees.Z.SendModel asan_agrees.Z.RefFlushBlk13 asan_agrees.Z.RefDeflFast1 asan_agrees.Z.RefDeflFastM asan_agrees.Z.RefDeflFast2 asan_agrees.Z.RefDeflFast3 asan_agrees.Z.RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fbody_framegW : forall inp X flush, SCFGgW inp X -> trip_ok 32768 32768 X flush ->
  SCFGgW inp (fst (st_body X flush)) /\ (OUT X <= OUT (fst (st_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & _ & HOK). destruct (fill_framegW inp X flush C FW) as [C1 O1]. rewrite st_body_eq2.
  destruct (snd (st_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (st_fill X flush)) in *. clearbody X1.
  destruct HOK as (_ & _ & _ & TOK). unfold st_rest.
  set (X3 := st_match (fst (st_hash X1)) (snd (st_hash X1))) in *.
  assert (E3 : SF X3 = SF X1) by (unfold X3; rewrite SF_st_match; apply SF_st_hash). clearbody X3.
  destruct TOK as (_ & _ & _ & _ & FOK).
  pose proof (SF_st_tally X3) as E7. set (X7 := fst (st_tally X3)) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E3).
  pose proof (SCFGgW_SF _ _ _ E71 C1) as C7. pose proof (OUT_SF _ _ E71) as O7.
  rewrite st_bflush_fst. destruct (snd (st_tally X3)).
  - split; [apply SCFGgW_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.
Lemma SCFGgW_tail_st : forall inp s, SCFGgW inp s -> SCFGgW inp (tail_st s).
Proof. intros inp s [H1 H2 H3 H4 H9 H6 H7 H8]. constructor; assumption. Qed.
Lemma OUT_fresW : forall inp flush f X, SCFGgW inp X -> loop_ok 32768 32768 f X flush ->
  (OUT X <= OUT (fst (fast_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite fast_res_S.
  destruct (fbody_framegW inp X flush C TOK) as [C' O'].
  destruct (snd (st_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_ftailres].
  - exact O'.
Qed.
