(* SPDX-License-Identifier: MIT *)
(* GzDA/Rl_model's SCFGg lemmas over the NEW record SCFGgW
   (P/Zg_slow_frameW), for gzio's own GzDA/Rl_top and Rl_fill; the shared Rl_model stays as it is for the zlib 1.3.1 copies. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_slow_frameW Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model Hf_model Rl_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rl_fill_framegW : forall inp X flush, SCFGgW inp X -> (ds_lookahead X <= MAX_MATCH -> fw_wf 32768 32768 X) ->
  SCFGgW inp (fst (rl_fill X flush)) /\ OUT (fst (rl_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. unfold rl_fill.
  destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGgW_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ && _); [|destruct (_ =? 0)]; split; assumption.
Qed.

Lemma rbody_framegW : forall inp X flush, SCFGgW inp X -> rle_trip_ok 32768 32768 X flush ->
  SCFGgW inp (fst (deflate_rle_body X flush)) /\ (OUT X <= OUT (fst (deflate_rle_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & _ & HOK). destruct (rl_fill_framegW inp X flush C FW) as [C1 O1]. rewrite rle_body_eq.
  destruct (snd (rl_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (rl_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & _ & _ & _ & FOK).
  pose proof (SF_rl_scan X1) as E2. pose proof (SF_rl_tally (rl_scan X1)) as E7.
  set (X7 := fst (rl_tally (rl_scan X1))) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E2).
  pose proof (SCFGgW_SF _ _ _ E71 C1) as C7. pose proof (OUT_SF _ _ E71) as O7.
  rewrite st_bflush_fst. destruct (snd (rl_tally (rl_scan X1))).
  - split; [apply SCFGgW_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Lemma OUT_rresW : forall inp flush f X, SCFGgW inp X -> rle_loop_ok 32768 32768 f X flush ->
  (OUT X <= OUT (fst (rle_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rle_res_S.
  destruct (rbody_framegW inp X flush C TOK) as [C' O'].
  destruct (snd (deflate_rle_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.
