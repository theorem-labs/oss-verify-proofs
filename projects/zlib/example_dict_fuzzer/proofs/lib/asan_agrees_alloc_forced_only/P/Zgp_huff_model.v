(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model Zp_slow_frame Zgp_slow_frame Zgp_fast_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hf_tally_st_lit : forall s, hf_tally s = st_lit (set_match_length s 0).
Proof. reflexivity. Qed.

Lemma hf_tally_eq : forall s, hf_tally s = (tlit1 (set_match_length s 0), Z.eqb (ds_sym_next s + 3) (ds_sym_end s)).
Proof. intros s. rewrite hf_tally_st_lit, tally_lit_eq. reflexivity. Qed.

Lemma hf_body_eq2 : forall s flush,
  hf_body s flush = match snd (hf_fill s flush) with
                    | Some o => (fst (hf_fill s flush), o)
                    | None => st_bflush (fst (hf_tally (fst (hf_fill s flush)))) (snd (hf_tally (fst (hf_fill s flush))))
                    end.
Proof.
  intros s flush. unfold hf_body. destruct (hf_fill s flush) as [s1 e]. cbn [fst snd].
  destruct e as [o|]; [reflexivity|]. destruct (hf_tally s1) as [s2 b]. reflexivity.
Qed.

Lemma SF_hf_tally : forall s, SF (fst (hf_tally s)) = SF s.
Proof. intros s. rewrite hf_tally_eq. reflexivity. Qed.

Lemma hf_fill_fst : forall s flush, fst (hf_fill s flush) = if ds_lookahead s =? 0 then fill_window s else s.
Proof.
  intros s flush. unfold hf_fill. destruct (ds_lookahead s =? 0); [|reflexivity].
  destruct (ds_lookahead (fill_window s) =? 0); [|reflexivity]. destruct (flush =? Z_NO_FLUSH); reflexivity.
Qed.

Lemma fblk_ok_flush_ok : forall s last, fblk_ok fb_safe s last -> flush_ok s last.
Proof.
  intros s last H. unfold fblk_ok in H. cbv zeta in H. unfold flush_ok. cbv zeta.
  destruct H as (A & B & C & D & E & F & G & H1 & I & J & K & L & M & _ & _).
  repeat (split; [assumption|]). exact M.
Qed.

Definition htail_safe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => tail0_ok fb_safe (fst (deflate_huff_loop f X flush)) flush end.

Definition huff_safe (d : deflate_state) (flush : Z) : Prop := DWF d /\ huff_ok fb_safe d flush.

Lemma huff_safe_open : forall d flush, huff_safe d flush ->
  DWF d /\ hf_loop_ok fb_safe (lz_fuel d) d flush /\ htail_safe flush (lz_fuel d) d
  /\ lz_keeps d (fst (deflate_huff d flush)) /\ DOK (fst (deflate_huff d flush)).
Proof. intros d flush (W & LK & T & K & D). unfold htail_safe. split; [exact W|]. split; [exact LK|]. split; [exact T|]. split; [exact K| exact D]. Qed.

Section CFGPH2.
Context {ws hs lb : Z}.
Local Notation SCFGg := (SCFGg ws hs lb).

Lemma hfill_frameg : forall inp X flush, SCFGg inp X -> (ds_lookahead X = 0 -> fw_wf (ds_w_size X) (ds_hash_size X) X) ->
  SCFGg inp (fst (hf_fill X flush)) /\ OUT (fst (hf_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. rewrite hf_fill_fst. destruct (Z.eqb_spec (ds_lookahead X) 0) as [E|NE]; [|split; [exact C| reflexivity]].
  exact (SCFGg_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))).
Qed.

Lemma hbody_frameg : forall inp X flush, SCFGg inp X -> hf_trip_ok fb_safe X flush ->
  SCFGg inp (fst (hf_body X flush)) /\ (OUT X <= OUT (fst (hf_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & HOK). destruct (hfill_frameg inp X flush C (fun E => proj1 (FW E))) as [C1 O1]. rewrite hf_body_eq2.
  destruct (snd (hf_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (hf_fill X flush)) in *. clearbody X1.
  destruct HOK as (_ & _ & _ & _ & _ & _ & _ & _ & FOK).
  pose proof (SF_hf_tally X1) as E7. set (X7 := fst (hf_tally X1)) in *. clearbody X7.
  pose proof (SCFGg_SF _ _ _ E7 C1) as C7. pose proof (OUT_SF _ _ E7) as O7.
  rewrite st_bflush_fst. destruct (snd (hf_tally X1)).
  - split; [apply SCFGg_fbo; [exact C7| exact (fblk_ok_flush_ok _ _ (FOK eq_refl))]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Definition huff_tailres (s1 : deflate_state) (flush : Z) : deflate_state * block_state :=
  deflate_tail (set_insert s1 0) flush.

Definition huff_res (flush : Z) (f : nat) (X : deflate_state) : deflate_state * block_state :=
  match snd (deflate_huff_loop f X flush) with
  | Some bs => (fst (deflate_huff_loop f X flush), bs)
  | None => huff_tailres (fst (deflate_huff_loop f X flush)) flush
  end.

Lemma deflate_huff_res : forall s flush, deflate_huff s flush = huff_res flush (lz_fuel s) s.
Proof.
  intros s flush. unfold deflate_huff, huff_res, huff_tailres.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s' r]. cbn [fst snd]. destruct r; reflexivity.
Qed.

Lemma hloop_step' : forall f s flush,
  deflate_huff_loop (S f) s flush
  = match snd (hf_body s flush) with
    | LCont => deflate_huff_loop f (fst (hf_body s flush)) flush
    | LBreak => (fst (hf_body s flush), None)
    | LRet bs => (fst (hf_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_huff_loop]. rewrite hf_body_eq.
  destruct (hf_body s flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Lemma huff_res_S : forall flush f X,
  huff_res flush (S f) X = match snd (hf_body X flush) with
                           | LCont => huff_res flush f (fst (hf_body X flush))
                           | LBreak => huff_tailres (fst (hf_body X flush)) flush
                           | LRet bs => (fst (hf_body X flush), bs)
                           end.
Proof. intros flush f X. unfold huff_res. rewrite hloop_step'. destruct (snd (hf_body X flush)); reflexivity. Qed.

Lemma htail_safe_S : forall flush f X,
  htail_safe flush (S f) X = match snd (hf_body X flush) with
                             | LCont => htail_safe flush f (fst (hf_body X flush))
                             | LBreak => tail0_ok fb_safe (fst (hf_body X flush)) flush
                             | LRet bs => True
                             end.
Proof. intros flush f X. unfold htail_safe. rewrite hloop_step'. destruct (snd (hf_body X flush)); reflexivity. Qed.

Lemma OUT_set_insert : forall s v, OUT (set_insert s v) = OUT s. Proof. reflexivity. Qed.

Lemma SCFGg_set_insert : forall inp s v, SCFGg inp s -> SCFGg inp (set_insert s v).
Proof. intros inp s v [H1 H2 H3 H5 H6 H7 H8]. constructor; assumption. Qed.

Lemma OUT_htailres : forall s1 flush, (OUT s1 <= OUT (fst (huff_tailres s1 flush)))%nat.
Proof.
  intros s1 flush. unfold huff_tailres. rewrite <- (OUT_set_insert s1 0). generalize (set_insert s1 0). intros t. unfold deflate_tail.
  destruct (flush =? Z_FINISH).
  - pose proof (fbo_out_mono t 1) as M. rewrite <- flush_block_fst' in M. destruct (flush_block t 1) as [s' [bs|]]; exact M.
  - destruct (negb (ds_sym_next t =? 0)); [|apply le_n].
    pose proof (fbo_out_mono t 0) as M. rewrite <- flush_block_fst' in M. destruct (flush_block t 0) as [s' [bs|]]; exact M.
Qed.

Lemma OUT_hres : forall inp flush f X, SCFGg inp X -> hf_loop_ok fb_safe f X flush ->
  (OUT X <= OUT (fst (huff_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite hf_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite huff_res_S.
  destruct (hbody_frameg inp X flush C TOK) as [C' O'].
  destruct (snd (hf_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.

End CFGPH2.
