(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallM5R — J2-M5: RT facts for the flush markers (            ,           ; WIP)

    At Z_PARTIAL_FLUSH / Z_SYNC_FLUSH / Z_FULL_FLUSH / Z_BLOCK (flush 1, 2, 3, 5) RT's fast / slow dispatch returns
    need_more or block_done only, and a block_done leaves no symbol and some room ([rt_dispatch_mk]): the loop keeps
    room (a flush that fills it returns need_more), the fill never touches it, and the tail's flush_block 0 falls
    through only with room.  That is what the marker arm after it (tr_align / the empty stored block) needs. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallE Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallH Core.Bridge.IRelCallF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallB Core.Bridge.IRelCallD Core.Bridge.IRelCallRH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDispatch Core.Bridge.DEmit.BrDFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  Room: the fill and the steps                                          *)
(* ------------------------------------------------------------------------- *)

Lemma rt_read_buf_avail : forall w n st, RtDeflate14.zs_availout (snd (RtDeflate14.read_buf w n st)) =
  RtDeflate14.zs_availout st.
Proof. intros w n st. unfold RtDeflate14.read_buf. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma rt_fw_step_avail : forall g w l st b l' st', RtDeflate14.fw_step g w l st = (b, l', st') ->
  RtDeflate14.zs_availout st' = RtDeflate14.zs_availout st.
Proof.
  intros g w l st b l' st' H. unfold RtDeflate14.fw_step in H. cbv zeta in H.
  revert H. destruct (Z.eqb (Chunk.zlen (RtDeflate14.zs_in st)) 0); intros H; injection H as _ _ <-;
    [reflexivity | apply rt_read_buf_avail].
Qed.

Lemma rt_fw_loop_avail : forall n g w l st, RtDeflate14.zs_availout (snd (RtDeflate14.fw_loop n g w l st)) =
  RtDeflate14.zs_availout st.
Proof.
  induction n as [|n IH]; intros g w l st; cbn [RtDeflate14.fw_loop]; [reflexivity|].
  destruct (RtDeflate14.fw_step g w l st) as [[b l'] st'] eqn:E.
  pose proof (rt_fw_step_avail _ _ _ _ _ _ _ E) as A.
  destruct b; cbv beta iota; [exact A|].
  match goal with |- context [if ?c then _ else _] => destruct c end; [rewrite IH; exact A | exact A].
Qed.

Lemma rt_fill_avail : forall t, RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.ds_fill t)) =
  RtDeflate14.zs_availout (RtDeflate14.d_strm t).
Proof.
  intros t. unfold RtDeflate14.ds_fill, RtDeflate14.fill_if. destruct (RtDeflate14.ds_need t); [|reflexivity].
  unfold RtDeflate14.fill_window. cbv zeta. cbn [RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.setD_ls snd].
    apply rt_fw_loop_avail.
Qed.

Lemma rt_flush_block_snd : forall last t, snd (RtDeflate14.flush_block last t) = RtDeflate14.flush_block_only last t.
Proof.
  intros last t. unfold RtDeflate14.flush_block. cbv zeta.   (* [fb14] every arm of the twin's FLUSH_BLOCK *)
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(* [fb14] RT's own FLUSH_BLOCK (RT's loop bodies call it); false at the 1.4 twin's last block (its new arm) *)
Lemma rt_flush_block_none_avail : forall last t t',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block last t = (None, t') ->
  RtDeflate14.zs_availout (RtDeflate14.d_strm t') <> 0.
Proof.
  intros last t t' H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block in H. cbv zeta in H.
  revert H. destruct (Z.eqb_spec (RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.flush_block_only last t))) 0)
    as [E|E]; intros H;
    [discriminate H|]. injection H as <-. exact E.
Qed.

(** Every case of a body, with the [if]s' equations kept. *)
(** Room, or nothing written yet: a dispatch state either has room, or its bit writer is still the one it started
    with ([B0]).  A flush that leaves no room returns need_more; every other step keeps the room and the writer. *)
Definition room_or_bw (B0 : ZBitsOut.BW) (t : RtDeflate14.DSt) : Prop :=
  RtDeflate14.zs_availout (RtDeflate14.d_strm t) <> 0 \/ PngModel.Trees.ts_bw (RtDeflate14.d_ts t) = B0.

Lemma rt_fill_ts : forall t, RtDeflate14.d_ts (RtDeflate14.ds_fill t) = RtDeflate14.d_ts t.
Proof. intros t. unfold RtDeflate14.ds_fill, RtDeflate14.fill_if. destruct (RtDeflate14.ds_need t); reflexivity. Qed.

Lemma rt_fill_rb : forall B0 t, room_or_bw B0 t -> room_or_bw B0 (RtDeflate14.ds_fill t).
Proof. intros B0 t [H|H]; [left; rewrite rt_fill_avail; exact H | right; rewrite rt_fill_ts; exact H]. Qed.

(** Every case of a body, with the [if]s' equations kept. *)
Ltac rt_body_cases_eq H :=
  repeat match type of H with
  | context [match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 ?x
    with _ => _ end] =>   (* [fb14] RT's *)
      let E := fresh "E" in destruct
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 x) as [[?b|]
        ?s4] eqn:E
  | context [if ?c then _ else _] => let C := fresh "C" in destruct c eqn:C
  end.

(* No cbn over the state term: unfolding every nested setD_* record update blows the term up.  Each case is closed by
   [exact] up to (lazy, head-only) conversion. *)
Ltac rt_cont_close Hp :=
  first [ match goal with E :
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 _ = (None, _) |- _
    => left; exact (rt_flush_block_none_avail _ _ _ E) end
        | match goal with C : (Z.eqb (RtDeflate14.zs_availout _) 0) = false |- _ => left; exact (proj1 (Z.eqb_neq _ _)
          C) end
        | destruct Hp as [Hx|Hx]; [left | right]; exact Hx ].

(** A body keeps [room_or_bw], one let at a time ([LetStep.keep_lets]): each state keeps it, a tally keeps the bit
    writer, every other value is forgotten.  The state after deflate_slow's flush has room by the body's own test. *)
Local Definition rb_step (B0 : ZBitsOut.BW) (r : RtDeflate14.DsStep) : Prop :=
  match r with RtDeflate14.DsCont t => room_or_bw B0 t | _ => True end.
Ltac rb_lets B0 leaf :=
  LetStep.keep_lets
    ltac:(fun v => lazymatch v with
      | PngModel.Trees.tr_tally_dist _ _ _ ?t => constr:(fun y : bool * _ => PngModel.Trees.ts_bw (snd y) =
        PngModel.Trees.ts_bw t)
      | PngModel.Trees.tr_tally_lit _ _ ?t => constr:(fun y : bool * _ => PngModel.Trees.ts_bw (snd y) =
        PngModel.Trees.ts_bw t)
      | (if _ then RtDeflate14.flush_block_only _ _ else _) => constr:(True)
      | RtDeflate14.setD_ls (RtDeflate14.setL_lookahead _ (RtDeflate14.setL_strstart _ (RtDeflate14.d_ls ?x))) ?x =>
        constr:(True)
      | _ => lazymatch type of v with RtDeflate14.DSt => constr:(room_or_bw B0) | _ => constr:(True) end
      end)
    ltac:(first
      [ leaf
      | reflexivity
      | match goal with K : room_or_bw B0 _ |- _ => exact K end
      | match goal with Kt : PngModel.Trees.ts_bw (snd _) = _, K : room_or_bw B0 _ |- _ =>
          destruct K as [K|K]; [left; exact K | right; exact (eq_trans Kt K)] end ]).
Ltac rb_leaf :=
  idtac; lazymatch goal with
  | |- rb_step _ (match
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 ?x
           with _ => _ end) =>   (* [fb14] RT's *)
      let E := fresh "E" in destruct
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 x)
        as [[?|] ?] eqn:E;
      [exact I | left; exact (rt_flush_block_none_avail _ _ _ E)]
  | |- rb_step _ (RtDeflate14.DsRet _ _) => exact I
  | C : (Z.eqb (RtDeflate14.zs_availout (RtDeflate14.d_strm ?x)) 0) = false |- rb_step _ (RtDeflate14.DsCont ?x) =>
      left; exact (proj1 (Z.eqb_neq _ _) C)
  end.

Lemma rt_df_body_rb : forall B0 f p, room_or_bw B0 p -> rb_step B0 (RtDeflate14.df_body f p).
Proof. intros B0 f p Hp. cbv beta delta [RtDeflate14.df_body]. rb_lets B0 rb_leaf. Qed.
Lemma rt_df_body_cont : forall B0 f p t', RtDeflate14.df_body f p = RtDeflate14.DsCont t' -> room_or_bw B0 p ->
  room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. pose proof (rt_df_body_rb B0 f p Hp) as K. rewrite H in K. exact K.
Qed.

Lemma rt_ds_body_rb : forall B0 f p, room_or_bw B0 p -> rb_step B0 (RtDeflate14.ds_body f p).
Proof. intros B0 f p Hp. cbv beta delta [RtDeflate14.ds_body]. rb_lets B0 rb_leaf. Qed.
Lemma rt_ds_body_cont : forall B0 f p t', RtDeflate14.ds_body f p = RtDeflate14.DsCont t' -> room_or_bw B0 p ->
  room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. pose proof (rt_ds_body_rb B0 f p Hp) as K. rewrite H in K. exact K.
Qed.

Lemma rt_df_step_cont : forall B0 f t t', RtDeflate14.df_step f t = RtDeflate14.DsCont t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.df_step in H.
  destruct (RtDeflate14.ds_need t && RtDeflate14.ds_need (RtDeflate14.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH);
    [discriminate H|].
  destruct (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0);
    [discriminate H|].
  exact (rt_df_body_cont _ _ _ _ H (rt_fill_rb _ _ Hp)).
Qed.

Lemma rt_ds_step_cont : forall B0 f t t', RtDeflate14.ds_step f t = RtDeflate14.DsCont t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.ds_step in H.
  destruct (RtDeflate14.ds_need t && RtDeflate14.ds_need (RtDeflate14.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH);
    [discriminate H|].
  destruct (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0);
    [discriminate H|].
  exact (rt_ds_body_cont _ _ _ _ H (rt_fill_rb _ _ Hp)).
Qed.

Lemma rt_df_step_break_rb : forall B0 f t t', RtDeflate14.df_step f t = RtDeflate14.DsBreak t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.df_step in H.
  destruct (RtDeflate14.ds_need t && RtDeflate14.ds_need (RtDeflate14.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH);
    [discriminate H|].
  destruct (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0).
  - injection H as <-. exact (rt_fill_rb _ _ Hp).
  - exfalso. exact (rt_df_body_nobreak _ _ _ H).
Qed.

Lemma rt_ds_step_break_rb : forall B0 f t t', RtDeflate14.ds_step f t = RtDeflate14.DsBreak t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.ds_step in H.
  destruct (RtDeflate14.ds_need t && RtDeflate14.ds_need (RtDeflate14.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH);
    [discriminate H|].
  destruct (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0).
  - injection H as <-. exact (rt_fill_rb _ _ Hp).
  - exfalso. exact (rt_ds_body_nobreak _ _ _ H).
Qed.

Lemma rt_df_loop_none_rb : forall B0 n f t t', RtDeflate14.df_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw
  B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RtDeflate14.df_loop] in H; [discriminate H|].
  revert H. destruct (RtDeflate14.df_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_df_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_df_step_break_rb _ _ _ _ E Hp).
Qed.

Lemma rt_ds_loop_none_rb : forall B0 n f t t', RtDeflate14.ds_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw
  B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RtDeflate14.ds_loop] in H; [discriminate H|].
  revert H. destruct (RtDeflate14.ds_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_ds_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_ds_step_break_rb _ _ _ _ E Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  No symbol after a block flush                                         *)
(* ------------------------------------------------------------------------- *)

Lemma rt_ib_tail_symnext : forall last s4,
  PngModel.Trees.ts_symnext (if Z.eqb last 0 then PngModel.Trees.init_block s4
                 else PngModel.Trees.set_bw (ZBitsOut.bw_windup (PngModel.Trees.ts_bw (PngModel.Trees.init_block s4)))
                   (PngModel.Trees.init_block s4)) = 0.
Proof. intros last s4. destruct (Z.eqb last 0); reflexivity. Qed.

Lemma rt_trfb_symnext : forall buf len last lvl strat dt ts,
  PngModel.Trees.ts_symnext (snd (PngModel.Trees.tr_flush_block buf len last lvl strat dt ts)) = 0.
Proof.
  intros buf len last lvl strat dt ts. unfold PngModel.Trees.tr_flush_block. cbv zeta.
  destruct (Z.ltb 0 lvl); cbn [snd]; apply rt_ib_tail_symnext.
Qed.

(** [fb14] the 1.4 twin's FLUSH_BLOCK at 0 (ds_tail's non-finish call): nothing back means room *)
Lemma rt_flush_block_none_avail0 : forall t t', RtDeflate14.flush_block 0 t = (None, t') -> RtDeflate14.zs_availout
  (RtDeflate14.d_strm t') <> 0.
Proof.
  intros t t' H. unfold RtDeflate14.flush_block in H. cbv zeta in H. change (Z.eqb 0 0) with true in H. cbv iota in H.
  revert H. destruct (Z.eqb_spec (RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.flush_block_only 0 t))) 0) as
    [E|E]; intros H;
    [discriminate H|]. injection H as <-. exact E.
Qed.

Lemma rt_fbo_symnext : forall last y, PngModel.Trees.ts_symnext (RtDeflate14.d_ts (RtDeflate14.flush_block_only last y))
  = 0.
Proof.
  intros last y. unfold RtDeflate14.flush_block_only. cbv zeta.
  match goal with |- context [RtDeflate14.flush_pending ?z] =>
    destruct (rt_flush_pending_frame z) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                            & F19 & _) end.
  rewrite F19. cbn [RtDeflate14.d_ts RtDeflate14.setD_ls RtDeflate14.setD_ts RtDeflate14.setD_strm]. apply
    rt_trfb_symnext.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The tail and the dispatch at a marker flush                           *)
(* ------------------------------------------------------------------------- *)

Definition mk_flush (f : Z) : Prop := f = 1 \/ f = 2 \/ f = 3 \/ f = 5.

(** what [rt_tail_mk] says of the tail's result *)
Local Definition rb_tail (B0 : ZBitsOut.BW) (r : RtDeflate14.BlockState * RtDeflate14.DSt) : Prop :=
  (fst r = RtDeflate14.NeedMore \/ fst r = RtDeflate14.BlockDone)
  /\ (fst r = RtDeflate14.BlockDone -> PngModel.Trees.ts_symnext (RtDeflate14.d_ts (snd r)) = 0 /\ room_or_bw B0 (snd
    r)).

Lemma rt_tail_mk : forall B0 f e i t t' bs, f <> 4 -> RtDeflate14.ds_tail f e i t = (bs, t') ->
  room_or_bw B0 t ->
  (bs = RtDeflate14.NeedMore \/ bs = RtDeflate14.BlockDone)
  /\ (bs = RtDeflate14.BlockDone -> PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = 0 /\ room_or_bw B0 t').
Proof.
  intros B0 f e i t t' bs Hf H Ha. enough (K : rb_tail B0 (RtDeflate14.ds_tail f e i t)) by (rewrite H in K; exact K).
  cbv beta delta [RtDeflate14.ds_tail].
  replace (Z.eqb f Base.Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact Hf). cbv iota.
  rb_lets B0 ltac:(idtac; lazymatch goal with
    | |- rb_tail _ (match RtDeflate14.flush_block 0 ?x with _ => _ end) =>   (* the tail's flush_block 0 *)
        let E := fresh "E" in destruct (RtDeflate14.flush_block 0 x) as [[b|] s3] eqn:E;
        [ rewrite (rt_flush_block0_some14 _ _ _ E); split; [left; reflexivity | intros F; discriminate F]
        | split; [right; reflexivity|]; intros _; pose proof (rt_flush_block_snd 0 x) as Es; rewrite E in Es;
          cbn [fst snd] in Es |- *; split;
          [rewrite Es; apply rt_fbo_symnext | left; exact (rt_flush_block_none_avail0 _ _ E)] ]
    | C : negb (Z.eqb (PngModel.Trees.ts_symnext (RtDeflate14.d_ts ?x)) 0) = false, K : room_or_bw B0 ?x |- rb_tail _
      (_, ?x) =>
        (* no symbol: block_done at once *)
        split; [right; reflexivity|]; intros _; split; [apply Z.eqb_eq, negb_false_iff; exact C | exact K]
    end).
Qed.

(** Z_HUFFMAN_ONLY / Z_RLE (D16): the same room facts through deflate_huff's and deflate_rle's trips. *)
Lemma rt_fill_if_rb : forall B0 b t, room_or_bw B0 t -> room_or_bw B0 (RtDeflate14.fill_if b t).
Proof.
  intros B0 b t Hp. unfold RtDeflate14.fill_if. destruct b; [|exact Hp].
  destruct Hp as [H|H]; [left | right].
  - unfold RtDeflate14.fill_window. cbv zeta. cbn [RtDeflate14.d_strm RtDeflate14.setD_strm RtDeflate14.setD_ls snd].
    rewrite rt_fw_loop_avail. exact H.
  - exact H.
Qed.

Lemma rt_dh_body_cont : forall B0 f p t', RtDeflate14.dh_body f p = RtDeflate14.DsCont t' -> room_or_bw B0 p ->
  room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. unfold RtDeflate14.dh_body in H. cbv zeta in H. rt_body_cases_eq H.
  all: try discriminate H.
  all: injection H as <-; rt_cont_close Hp.
Qed.

Lemma rt_dr_body_rb : forall B0 f p, room_or_bw B0 p -> rb_step B0 (RtDeflate14.dr_body f p).
Proof. intros B0 f p Hp. cbv beta delta [RtDeflate14.dr_body]. rb_lets B0 rb_leaf. Qed.
Lemma rt_dr_body_cont : forall B0 f p t', RtDeflate14.dr_body f p = RtDeflate14.DsCont t' -> room_or_bw B0 p ->
  room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. pose proof (rt_dr_body_rb B0 f p Hp) as K. rewrite H in K. exact K.
Qed.

Lemma rt_dh_step_cont : forall B0 f t t', RtDeflate14.dh_step f t = RtDeflate14.DsCont t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.dh_step in H.
  destruct (RtDeflate14.dh_need t && RtDeflate14.dh_need (RtDeflate14.dh_fill t)); [destruct (Z.eqb f Base.Z_NO_FLUSH);
    discriminate H|].
  exact (rt_dh_body_cont _ _ _ _ H (rt_fill_if_rb _ _ _ Hp)).
Qed.

Lemma rt_dr_step_cont : forall B0 f t t', RtDeflate14.dr_step f t = RtDeflate14.DsCont t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.dr_step in H.
  destruct (RtDeflate14.dr_need t && RtDeflate14.dr_need (RtDeflate14.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH);
    [discriminate H|].
  destruct (RtDeflate14.dr_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.dr_fill t))) 0);
    [discriminate H|].
  exact (rt_dr_body_cont _ _ _ _ H (rt_fill_if_rb _ _ _ Hp)).
Qed.

Lemma rt_dh_step_break_rb : forall B0 f t t', RtDeflate14.dh_step f t = RtDeflate14.DsBreak t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.dh_step in H.
  destruct (RtDeflate14.dh_need t && RtDeflate14.dh_need (RtDeflate14.dh_fill t)).
  - destruct (Z.eqb f Base.Z_NO_FLUSH); [discriminate H|]. injection H as <-. exact (rt_fill_if_rb _ _ _ Hp).
  - exfalso. exact (rt_dh_body_nobreak _ _ _ H).
Qed.

Lemma rt_dr_step_break_rb : forall B0 f t t', RtDeflate14.dr_step f t = RtDeflate14.DsBreak t' -> room_or_bw B0 t ->
  room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RtDeflate14.dr_step in H.
  destruct (RtDeflate14.dr_need t && RtDeflate14.dr_need (RtDeflate14.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH);
    [discriminate H|].
  destruct (RtDeflate14.dr_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.dr_fill t))) 0).
  - injection H as <-. exact (rt_fill_if_rb _ _ _ Hp).
  - exfalso. exact (rt_dr_body_nobreak _ _ _ H).
Qed.

Lemma rt_dh_loop_none_rb : forall B0 n f t t', RtDeflate14.dh_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw
  B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RtDeflate14.dh_loop] in H; [discriminate H|].
  revert H. destruct (RtDeflate14.dh_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_dh_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_dh_step_break_rb _ _ _ _ E Hp).
Qed.

Lemma rt_dr_loop_none_rb : forall B0 n f t t', RtDeflate14.dr_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw
  B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RtDeflate14.dr_loop] in H; [discriminate H|].
  revert H. destruct (RtDeflate14.dr_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_dr_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_dr_step_break_rb _ _ _ _ E Hp).
Qed.

Lemma rt_dispatch_mk_g : forall gw gm t f bs t', mt_inv_g gw gm t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  mk_flush f ->
  RtDeflate14.dispatch f t = (bs, t') ->
  (bs = RtDeflate14.NeedMore \/ bs = RtDeflate14.BlockDone)
  /\ (bs = RtDeflate14.BlockDone -> PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = 0 /\ room_or_bw
    (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) t').
Proof.
  intros gw gm t f bs t' Hmt Hl1 Hf H. pose proof ((mtg_level _ _) _ Hmt) as HL.
  assert (Ha : room_or_bw (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) t) by (right; reflexivity).
  assert (Hf4 : f <> 4) by (destruct Hf as [->|[->|[->| ->]]]; discriminate).
  unfold RtDeflate14.dispatch, Chunk.cfg_func in H.
  replace (Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  revert H.
  destruct ((strat5_g gw gm) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota; intros H.
  1-3: revert H; destruct (Z.leb (Chunk.dg_level (RtDeflate14.d_cfg t)) 3); intros H;
    [ unfold RtDeflate14.deflate_fast in H; revert H;
      destruct (RtDeflate14.df_loop (RtDeflate14.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H;
      [ injection H as <- <-; pose proof (rt_df_loop_bs (RtDeflate14.ds_fuel t) f t) as L; rewrite E in L; cbn [fst] in
        L;
        destruct L as [L|L]; [injection L as ->|discriminate L];
        split; [left; reflexivity | intros F; discriminate F]
      | exact (rt_tail_mk _ _ _ _ _ _ _ Hf4 H (rt_df_loop_none_rb _ _ _ _ _ E Ha)) ]
    | unfold RtDeflate14.deflate_slow in H; revert H;
      destruct (RtDeflate14.ds_loop (RtDeflate14.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H;
      [ injection H as <- <-; pose proof (rt_ds_loop_bs (RtDeflate14.ds_fuel t) f t) as L; rewrite E in L; cbn [fst] in
        L;
        destruct L as [L|L]; [injection L as ->|discriminate L];
        split; [left; reflexivity | intros F; discriminate F]
      | exact (rt_tail_mk _ _ _ _ _ _ _ Hf4 H (rt_ds_loop_none_rb _ _ _ _ _ E Ha)) ] ].
  - unfold RtDeflate14.deflate_huff in H. revert H.
    destruct (RtDeflate14.dh_loop (RtDeflate14.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H.
    + injection H as <- <-. pose proof (rt_dh_loop_bs (RtDeflate14.ds_fuel t) f t) as L. rewrite E in L. cbn [fst] in L.
      destruct L as [L|L]; [injection L as ->|discriminate L].
      split; [left; reflexivity | intros F; discriminate F].
    + exact (rt_tail_mk _ _ _ _ _ _ _ Hf4 H (rt_dh_loop_none_rb _ _ _ _ _ E Ha)).
  - unfold RtDeflate14.deflate_rle in H. revert H.
    destruct (RtDeflate14.dr_loop (RtDeflate14.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H.
    + injection H as <- <-. pose proof (rt_dr_loop_bs (RtDeflate14.ds_fuel t) f t) as L. rewrite E in L. cbn [fst] in L.
      destruct L as [L|L]; [injection L as ->|discriminate L].
      split; [left; reflexivity | intros F; discriminate F].
    + exact (rt_tail_mk _ _ _ _ _ _ _ Hf4 H (rt_dr_loop_none_rb _ _ _ _ _ E Ha)).
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_dispatch_mk : forall t f bs t', mt_inv t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> mk_flush f ->
  RtDeflate14.dispatch f t = (bs, t') ->
  (bs = RtDeflate14.NeedMore \/ bs = RtDeflate14.BlockDone)
  /\ (bs = RtDeflate14.BlockDone -> PngModel.Trees.ts_symnext (RtDeflate14.d_ts t') = 0 /\ room_or_bw
    (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) t').
Proof.
  intros. first [ eapply (rt_dispatch_mk_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_dispatch_mk_g 15 8); via_g_close ].
Qed.
