(* SPDX-License-Identifier: MIT *)
(* GzDA/Hf_model's SCFGg lemmas over the NEW record SCFGgW
   (P/Zg_slow_frameW: wrap <> 0 and its range, which 1.4's finish test reads), for gzio's own GzDA/Hf_top; the shared
   Hf_model stays as it is for the zlib 1.3.1 copies. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_slow_frameW Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model Hf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma SCFGgW_set_insert : forall inp s v, SCFGgW inp s -> SCFGgW inp (set_insert s v).
Proof. intros inp s v [H1 H2 H3 H4 H9 H6 H7 H8]. constructor; assumption. Qed.

Lemma SCFGgW_set_ml : forall inp s v, SCFGgW inp s -> SCFGgW inp (set_match_length s v).
Proof. intros inp s v [H1 H2 H3 H4 H9 H6 H7 H8]. constructor; assumption. Qed.
Lemma hu_fill_framegW : forall inp X flush, SCFGgW inp X -> (ds_lookahead X = 0 -> fw_wf 32768 32768 X) ->
  SCFGgW inp (fst (hu_fill X flush)) /\ OUT (fst (hu_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. unfold hu_fill.
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGgW_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ =? 0); [destruct (_ =? _)|]; split; assumption.
Qed.

Lemma hbody_framegW : forall inp X flush, SCFGgW inp X -> huff_trip_ok 32768 32768 X flush ->
  SCFGgW inp (fst (deflate_huff_body X flush)) /\ (OUT X <= OUT (fst (deflate_huff_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & _ & HOK). destruct (hu_fill_framegW inp X flush C FW) as [C1 O1]. rewrite huff_body_eq.
  destruct (snd (hu_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (hu_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & FOK).
  pose proof (SCFGgW_set_ml inp X1 0 C1) as C2. pose proof (OUT_set_ml X1 0) as O2.
  pose proof (SF_st_lit (set_match_length X1 0)) as E7.
  set (X7 := fst (st_lit (set_match_length X1 0))) in *. clearbody X7.
  pose proof (SCFGgW_SF _ _ _ E7 C2) as C7. pose proof (OUT_SF _ _ E7) as O7.
  rewrite st_bflush_fst. destruct (snd (st_lit (set_match_length X1 0))).
  - split; [apply SCFGgW_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O2, <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7, O2; apply le_n].
Qed.
Lemma OUT_hresW : forall inp flush f X, SCFGgW inp X -> huff_loop_ok 32768 32768 f X flush ->
  (OUT X <= OUT (fst (huff_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite huff_res_S.
  destruct (hbody_framegW inp X flush C TOK) as [C' O'].
  destruct (snd (deflate_huff_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.