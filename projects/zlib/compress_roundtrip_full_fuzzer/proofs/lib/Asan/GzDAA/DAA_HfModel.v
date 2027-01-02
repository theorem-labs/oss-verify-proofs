(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDAA.DAA_HfModel: deflate_huff's model, unrolled the way the machine runs it, for gzio's ASan proofs (gzio P2a)

    The ASan twin of the plain [GzDA.Hf_model], over [DAA_Model]: the loop's result [huff_res] with the tail
    [huff_tailres] (insert = 0, then [deflate_tail]), the body split at the fill test ([huff_body_eq]), and the
    frame facts along the loop over the ASan tree's [P.Zg_slow_frame.SCFGg].
    [SNE_hu_fill]: the fill keeps sym_next and sym_end, for the runtime ledger. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model
  ubsan_halts.W5U.U.Z_slow_frame Core.P.Zg_slow_frame Core.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** pair projections as rewrites: [cbn [fst snd]] leaves the kernel to compare [fst (a, b)] with [a], and it may
    unfold [a] (a symbolic flush_block_only, say) first *)
Lemma hf_fst : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma hf_snd : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma hf_bflush_true : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

(* 1.4 (                       ): the 1.4 model's FLUSH_BLOCK (Z/DeflateBlk,                11-06) answers
   finish_started for a last block with no room only when output is pending or a wrapper follows; the statement and
   proof are ZL2D6/Hf_top's 1.4 hf_tail_finish_eq (       , round B), verbatim. *)
Lemma hf_tail_finish_eq : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1,
    if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0
    then (if negb (ds_pending (flush_block_only t 1) =? 0) || negb (ds_wrap (flush_block_only t 1) =? 0) then finish_started else finish_done)
    else finish_done).
Proof.
  intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta.
  destruct (cs_avail_out (ds_strm (flush_block_only t 1)) =? 0), (ds_pending (flush_block_only t 1) =? 0),
    (ds_wrap (flush_block_only t 1) =? 0); reflexivity.
Qed.

Definition huff_tailres (s : deflate_state) (flush : Z) : deflate_state * block_state :=
  deflate_tail (set_insert s 0) flush.

Definition huff_res (flush : Z) (f : nat) (X : deflate_state) : deflate_state * block_state :=
  match snd (deflate_huff_loop f X flush) with
  | Some bs => (fst (deflate_huff_loop f X flush), bs)
  | None => huff_tailres (fst (deflate_huff_loop f X flush)) flush
  end.

Lemma deflate_huff_res : forall s flush, deflate_huff s flush = huff_res flush (lz_fuel s) s.
Proof.
  intros s flush. unfold deflate_huff, huff_res, huff_tailres.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s' [bs|]]; reflexivity.
Qed.

Lemma hf_loop_step : forall f s flush,
  deflate_huff_loop (S f) s flush
  = match snd (deflate_huff_body s flush) with
    | LCont => deflate_huff_loop f (fst (deflate_huff_body s flush)) flush
    | LBreak => (fst (deflate_huff_body s flush), None)
    | LRet bs => (fst (deflate_huff_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_huff_loop].
  destruct (deflate_huff_body s flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Lemma huff_res_S : forall flush f X,
  huff_res flush (S f) X = match snd (deflate_huff_body X flush) with
                           | LCont => huff_res flush f (fst (deflate_huff_body X flush))
                           | LBreak => huff_tailres (fst (deflate_huff_body X flush)) flush
                           | LRet bs => (fst (deflate_huff_body X flush), bs)
                           end.
Proof. intros flush f X. unfold huff_res. rewrite hf_loop_step. destruct (snd (deflate_huff_body X flush)); reflexivity. Qed.

Definition htail_safe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => hr_tail_ok 32768 (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_safe_S : forall flush f X,
  htail_safe flush (S f) X = match snd (deflate_huff_body X flush) with
                             | LCont => htail_safe flush f (fst (deflate_huff_body X flush))
                             | LBreak => hr_tail_ok 32768 (fst (deflate_huff_body X flush)) flush
                             | LRet bs => True
                             end.
Proof. intros flush f X. unfold htail_safe. rewrite hf_loop_step. destruct (snd (deflate_huff_body X flush)); reflexivity. Qed.

Lemma huff_loop_ok_S : forall ws hs f s flush,
  huff_loop_ok ws hs (S f) s flush
  = (huff_trip_ok ws hs s flush /\ match snd (deflate_huff_body s flush) with LCont => huff_loop_ok ws hs f (fst (deflate_huff_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Lemma huff_safe_open : forall d flush, huff_safe d flush -> ds_w_size d = 32768 -> ds_hash_size d = 32768 ->
  RefDeflFast1.DWF d /\ huff_loop_ok 32768 32768 (lz_fuel d) d flush /\ htail_safe flush (lz_fuel d) d.
Proof. intros d flush (W & LK & T) E1 E2. rewrite E1, E2 in LK. rewrite E1 in T. split; [exact W|]. split; [exact LK| exact T]. Qed.

(** the body, split at the fill test as the machine runs it *)
Lemma huff_body_eq : forall s flush,
  deflate_huff_body s flush =
  match snd (hu_fill s flush) with
  | Some o => (fst (hu_fill s flush), o)
  | None => st_bflush (fst (st_lit (set_match_length (fst (hu_fill s flush)) 0)))
                      (snd (st_lit (set_match_length (fst (hu_fill s flush)) 0)))
  end.
Proof.
  intros s flush. unfold deflate_huff_body, hu_fill, st_lit, st_bflush. cbv zeta.
  destruct (ds_lookahead s =? 0).
  - destruct (ds_lookahead (fill_window s) =? 0); [destruct (flush =? Z_NO_FLUSH); reflexivity|].
    cbn [fst snd]. destruct (tr_tally_lit _ _) as [s2 b]. reflexivity.
  - cbn [fst snd]. destruct (tr_tally_lit _ _) as [s2 b]. reflexivity.
Qed.

Lemma SNE_hu_fill : forall X fl, ds_sym_next (fst (hu_fill X fl)) = ds_sym_next X /\ ds_sym_end (fst (hu_fill X fl)) = ds_sym_end X.
Proof.
  intros X fl. unfold hu_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ =? 0); [| split; reflexivity].
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; decompose [and] K; split; assumption.
Qed.

Lemma SCFGg_set_insert : forall inp s v, SCFGg inp s -> SCFGg inp (set_insert s v).
Proof. intros inp s v [H1 H2 H3 H6 H7 H8]. constructor; assumption. Qed.

Lemma SCFGg_set_ml : forall inp s v, SCFGg inp s -> SCFGg inp (set_match_length s v).
Proof. intros inp s v [H1 H2 H3 H6 H7 H8]. constructor; assumption. Qed.

Lemma OUT_set_insert : forall s v, OUT (set_insert s v) = OUT s. Proof. reflexivity. Qed.
Lemma OUT_set_ml : forall s v, OUT (set_match_length s v) = OUT s. Proof. reflexivity. Qed.

Lemma hu_fill_frameg : forall inp X flush, SCFGg inp X -> (ds_lookahead X = 0 -> fw_wf 32768 32768 X) ->
  SCFGg inp (fst (hu_fill X flush)) /\ OUT (fst (hu_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. unfold hu_fill.
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGg_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ =? 0); [destruct (_ =? _)|]; split; assumption.
Qed.

Lemma hbody_frameg : forall inp X flush, SCFGg inp X -> huff_trip_ok 32768 32768 X flush ->
  SCFGg inp (fst (deflate_huff_body X flush)) /\ (OUT X <= OUT (fst (deflate_huff_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & _ & HOK). destruct (hu_fill_frameg inp X flush C FW) as [C1 O1]. rewrite huff_body_eq.
  destruct (snd (hu_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (hu_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & FOK).
  pose proof (SCFGg_set_ml inp X1 0 C1) as C2. pose proof (OUT_set_ml X1 0) as O2.
  pose proof (SF_st_lit (set_match_length X1 0)) as E7.
  set (X7 := fst (st_lit (set_match_length X1 0))) in *. clearbody X7.
  pose proof (SCFGg_SF _ _ _ E7 C2) as C7. pose proof (OUT_SF _ _ E7) as O7.
  rewrite st_bflush_fst. destruct (snd (st_lit (set_match_length X1 0))).
  - split; [apply SCFGg_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O2, <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7, O2; apply le_n].
Qed.

Lemma OUT_htailres : forall s1 flush, (OUT s1 <= OUT (fst (huff_tailres s1 flush)))%nat.
Proof.
  intros s1 flush. unfold huff_tailres. rewrite <- (OUT_set_insert s1 0). generalize (set_insert s1 0). intros t. unfold deflate_tail.
  destruct (flush =? Z_FINISH).
  - pose proof (fbo_out_mono t 1) as M. rewrite <- flush_block_fst' in M. destruct (flush_block t 1) as [s' [bs|]]; exact M.
  - destruct (negb (ds_sym_next t =? 0)); [|apply le_n].
    pose proof (fbo_out_mono t 0) as M. rewrite <- flush_block_fst' in M. destruct (flush_block t 0) as [s' [bs|]]; exact M.
Qed.

Lemma OUT_hres : forall inp flush f X, SCFGg inp X -> huff_loop_ok 32768 32768 f X flush ->
  (OUT X <= OUT (fst (huff_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite huff_res_S.
  destruct (hbody_frameg inp X flush C TOK) as [C' O'].
  destruct (snd (deflate_huff_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.
