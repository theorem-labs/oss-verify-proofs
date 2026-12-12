(** * Bridge.IRelCallM5R — J2-M5: RT facts for the flush markers (            ,           ; WIP)

    At Z_PARTIAL_FLUSH / Z_SYNC_FLUSH / Z_FULL_FLUSH / Z_BLOCK (flush 1, 2, 3, 5) RT's fast / slow dispatch returns
    need_more or block_done only, and a block_done leaves no symbol and some room ([rt_dispatch_mk]): the loop keeps
    room (a flush that fills it returns need_more), the fill never touches it, and the tail's flush_block 0 falls
    through only with room.  That is what the marker arm after it (tr_align / the empty stored block) needs. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import MLz DMatchDefsG MChainW MFill1 MFill2 MFill3 MFill4 MLm2 MLm3 MFast1 MFast2 MFast3 MFast4 MFast5 MFast6 MFast7 MLazy1 MLazy2 MLazy3 MLazy4 MLazy5 MLazy6 MHuff MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallCF IRelCallE IRelCallCH IRelCallCS IRelCallH IRelCallF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallB asan_agrees.Bridge.IRelCallD asan_agrees.Bridge.IRelCallRH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrDispatch BrDFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs DMatchIface.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  Room: the fill and the steps                                          *)
(* ------------------------------------------------------------------------- *)

Lemma rt_read_buf_avail : forall w n st, RD.zs_availout (snd (RD.read_buf w n st)) = RD.zs_availout st.
Proof. intros w n st. unfold RD.read_buf. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma rt_fw_step_avail : forall g w l st b l' st', RD.fw_step g w l st = (b, l', st') ->
  RD.zs_availout st' = RD.zs_availout st.
Proof.
  intros g w l st b l' st' H. unfold RD.fw_step in H. cbv zeta in H.
  revert H. destruct (Z.eqb (Chunk.zlen (RD.zs_in st)) 0); intros H; injection H as _ _ <-;
    [reflexivity | apply rt_read_buf_avail].
Qed.

Lemma rt_fw_loop_avail : forall n g w l st, RD.zs_availout (snd (RD.fw_loop n g w l st)) = RD.zs_availout st.
Proof.
  induction n as [|n IH]; intros g w l st; cbn [RD.fw_loop]; [reflexivity|].
  destruct (RD.fw_step g w l st) as [[b l'] st'] eqn:E.
  pose proof (rt_fw_step_avail _ _ _ _ _ _ _ E) as A.
  destruct b; cbv beta iota; [exact A|].
  match goal with |- context [if ?c then _ else _] => destruct c end; [rewrite IH; exact A | exact A].
Qed.

Lemma rt_fill_avail : forall t, RD.zs_availout (RD.d_strm (RD.ds_fill t)) = RD.zs_availout (RD.d_strm t).
Proof.
  intros t. unfold RD.ds_fill, RD.fill_if. destruct (RD.ds_need t); [|reflexivity].
  unfold RD.fill_window. cbv zeta. cbn [RD.d_strm RD.setD_strm RD.setD_ls snd]. apply rt_fw_loop_avail.
Qed.

Lemma rt_flush_block_snd : forall last t, snd (RD.flush_block last t) = RD.flush_block_only last t.
Proof.
  intros last t. unfold RD.flush_block. cbv zeta.   (* [fb14] every arm of the twin's FLUSH_BLOCK *)
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(* [fb14] RT's own FLUSH_BLOCK (RT's loop bodies call it); false at the 1.4 twin's last block (its new arm) *)
Lemma rt_flush_block_none_avail : forall last t t',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block last t = (None, t') ->
  RD.zs_availout (RD.d_strm t') <> 0.
Proof.
  intros last t t' H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block in H. cbv zeta in H.
  revert H. destruct (Z.eqb_spec (RD.zs_availout (RD.d_strm (RD.flush_block_only last t))) 0) as [E|E]; intros H;
    [discriminate H|]. injection H as <-. exact E.
Qed.

(** Every case of a body, with the [if]s' equations kept. *)
(** Room, or nothing written yet: a dispatch state either has room, or its bit writer is still the one it started
    with ([B0]).  A flush that leaves no room returns need_more; every other step keeps the room and the writer. *)
Definition room_or_bw (B0 : ZBitsOut.BW) (t : RD.DSt) : Prop :=
  RD.zs_availout (RD.d_strm t) <> 0 \/ RT.ts_bw (RD.d_ts t) = B0.

Lemma rt_fill_ts : forall t, RD.d_ts (RD.ds_fill t) = RD.d_ts t.
Proof. intros t. unfold RD.ds_fill, RD.fill_if. destruct (RD.ds_need t); reflexivity. Qed.

Lemma rt_fill_rb : forall B0 t, room_or_bw B0 t -> room_or_bw B0 (RD.ds_fill t).
Proof. intros B0 t [H|H]; [left; rewrite rt_fill_avail; exact H | right; rewrite rt_fill_ts; exact H]. Qed.

(** Every case of a body, with the [if]s' equations kept. *)
Ltac rt_body_cases_eq H :=
  repeat match type of H with
  | context [match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 ?x with _ => _ end] =>   (* [fb14] RT's *)
      let E := fresh "E" in destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 x) as [[?b|] ?s4] eqn:E
  | context [if ?c then _ else _] => let C := fresh "C" in destruct c eqn:C
  end.

(* No cbn over the state term: unfolding every nested setD_* record update blows the term up.  Each case is closed by
   [exact] up to (lazy, head-only) conversion. *)
Ltac rt_cont_close Hp :=
  first [ match goal with E : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 _ = (None, _) |- _ => left; exact (rt_flush_block_none_avail _ _ _ E) end
        | match goal with C : (Z.eqb (RD.zs_availout _) 0) = false |- _ => left; exact (proj1 (Z.eqb_neq _ _) C) end
        | destruct Hp as [Hx|Hx]; [left | right]; exact Hx ].

Lemma rt_df_body_cont : forall B0 f p t', RD.df_body f p = RD.DsCont t' -> room_or_bw B0 p -> room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. unfold RD.df_body in H. cbv zeta in H. rt_body_cases_eq H.
  all: try discriminate H.
  all: injection H as <-; rt_cont_close Hp.
Qed.

Lemma rt_ds_body_cont : forall B0 f p t', RD.ds_body f p = RD.DsCont t' -> room_or_bw B0 p -> room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. unfold RD.ds_body in H. cbv zeta in H. rt_body_cases_eq H.
  all: try discriminate H.
  all: injection H as <-; rt_cont_close Hp.
Qed.

Lemma rt_df_step_cont : forall B0 f t t', RD.df_step f t = RD.DsCont t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.df_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0); [discriminate H|].
  exact (rt_df_body_cont _ _ _ _ H (rt_fill_rb _ _ Hp)).
Qed.

Lemma rt_ds_step_cont : forall B0 f t t', RD.ds_step f t = RD.DsCont t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.ds_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0); [discriminate H|].
  exact (rt_ds_body_cont _ _ _ _ H (rt_fill_rb _ _ Hp)).
Qed.

Lemma rt_df_step_break_rb : forall B0 f t t', RD.df_step f t = RD.DsBreak t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.df_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0).
  - injection H as <-. exact (rt_fill_rb _ _ Hp).
  - exfalso. exact (rt_df_body_nobreak _ _ _ H).
Qed.

Lemma rt_ds_step_break_rb : forall B0 f t t', RD.ds_step f t = RD.DsBreak t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.ds_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0).
  - injection H as <-. exact (rt_fill_rb _ _ Hp).
  - exfalso. exact (rt_ds_body_nobreak _ _ _ H).
Qed.

Lemma rt_df_loop_none_rb : forall B0 n f t t', RD.df_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RD.df_loop] in H; [discriminate H|].
  revert H. destruct (RD.df_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_df_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_df_step_break_rb _ _ _ _ E Hp).
Qed.

Lemma rt_ds_loop_none_rb : forall B0 n f t t', RD.ds_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RD.ds_loop] in H; [discriminate H|].
  revert H. destruct (RD.ds_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_ds_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_ds_step_break_rb _ _ _ _ E Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  No symbol after a block flush                                         *)
(* ------------------------------------------------------------------------- *)

Lemma rt_ib_tail_symnext : forall last s4,
  RT.ts_symnext (if Z.eqb last 0 then RT.init_block s4
                 else RT.set_bw (ZBitsOut.bw_windup (RT.ts_bw (RT.init_block s4))) (RT.init_block s4)) = 0.
Proof. intros last s4. destruct (Z.eqb last 0); reflexivity. Qed.

Lemma rt_trfb_symnext : forall buf len last lvl strat dt ts,
  RT.ts_symnext (snd (RT.tr_flush_block buf len last lvl strat dt ts)) = 0.
Proof.
  intros buf len last lvl strat dt ts. unfold RT.tr_flush_block. cbv zeta.
  destruct (Z.ltb 0 lvl); cbn [snd]; apply rt_ib_tail_symnext.
Qed.

(** [fb14] the 1.4 twin's FLUSH_BLOCK at 0 (ds_tail's non-finish call): nothing back means room *)
Lemma rt_flush_block_none_avail0 : forall t t', RD.flush_block 0 t = (None, t') -> RD.zs_availout (RD.d_strm t') <> 0.
Proof.
  intros t t' H. unfold RD.flush_block in H. cbv zeta in H. change (Z.eqb 0 0) with true in H. cbv iota in H.
  revert H. destruct (Z.eqb_spec (RD.zs_availout (RD.d_strm (RD.flush_block_only 0 t))) 0) as [E|E]; intros H;
    [discriminate H|]. injection H as <-. exact E.
Qed.

Lemma rt_fbo_symnext : forall last y, RT.ts_symnext (RD.d_ts (RD.flush_block_only last y)) = 0.
Proof.
  intros last y. unfold RD.flush_block_only. cbv zeta.
  match goal with |- context [RD.flush_pending ?z] =>
    destruct (rt_flush_pending_frame z) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                            & F19 & _) end.
  rewrite F19. cbn [RD.d_ts RD.setD_ls RD.setD_ts RD.setD_strm]. apply rt_trfb_symnext.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The tail and the dispatch at a marker flush                           *)
(* ------------------------------------------------------------------------- *)

Definition mk_flush (f : Z) : Prop := f = 1 \/ f = 2 \/ f = 3 \/ f = 5.

Lemma rt_tail_mk : forall B0 f e i t t' bs, f <> 4 -> RD.ds_tail f e i t = (bs, t') ->
  room_or_bw B0 t ->
  (bs = RD.NeedMore \/ bs = RD.BlockDone)
  /\ (bs = RD.BlockDone -> RT.ts_symnext (RD.d_ts t') = 0 /\ room_or_bw B0 t').
Proof.
  intros B0 f e i t t' bs Hf H Ha. unfold RD.ds_tail in H. cbv zeta in H.
  replace (Z.eqb f Base.Z_FINISH) with false in H by (symmetry; apply Z.eqb_neq; exact Hf).
  cbv iota in H.
  revert H. destruct (e && negb (RD.ls_matchavail (RD.d_ls t) =? 0)); intros H.
  all: revert H;
       match goal with |- context [if negb (RT.ts_symnext ?x =? 0) then _ else _] =>
         destruct (RT.ts_symnext x =? 0) eqn:Esn end; intros H; cbv beta iota delta [negb] in H.
  all: first
    [ (* no symbol: block_done at once *)
      injection H as <- <-; split; [right; reflexivity|]; intros _;
      split; [apply Z.eqb_eq; exact Esn | destruct Ha as [Hx|Hx]; [left | right]; exact Hx]
    | (* the tail's flush_block 0 *)
      match type of H with context [RD.flush_block 0 ?x] =>
        revert H; destruct (RD.flush_block 0 x) as [[b|] s3] eqn:E; intros H; cbv beta iota in H;
        [ injection H as <- <-; pose proof (rt_flush_block0_some14 _ _ _ E) as Eb; subst b;
          split; [left; reflexivity | intros F; discriminate F]
        | injection H as <- <-; split; [right; reflexivity|]; intros _;
          pose proof (rt_flush_block_snd 0 x) as Es; rewrite E in Es; cbn [snd] in Es; rewrite Es;
          split; [apply rt_fbo_symnext | rewrite <- Es; left; exact (rt_flush_block_none_avail0 _ _ E)] ]
      end ].
Qed.

(** Z_HUFFMAN_ONLY / Z_RLE (D16): the same room facts through deflate_huff's and deflate_rle's trips. *)
Lemma rt_fill_if_rb : forall B0 b t, room_or_bw B0 t -> room_or_bw B0 (RD.fill_if b t).
Proof.
  intros B0 b t Hp. unfold RD.fill_if. destruct b; [|exact Hp].
  destruct Hp as [H|H]; [left | right].
  - unfold RD.fill_window. cbv zeta. cbn [RD.d_strm RD.setD_strm RD.setD_ls snd]. rewrite rt_fw_loop_avail. exact H.
  - exact H.
Qed.

Lemma rt_dh_body_cont : forall B0 f p t', RD.dh_body f p = RD.DsCont t' -> room_or_bw B0 p -> room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. unfold RD.dh_body in H. cbv zeta in H. rt_body_cases_eq H.
  all: try discriminate H.
  all: injection H as <-; rt_cont_close Hp.
Qed.

Lemma rt_dr_body_cont : forall B0 f p t', RD.dr_body f p = RD.DsCont t' -> room_or_bw B0 p -> room_or_bw B0 t'.
Proof.
  intros B0 f p t' H Hp. unfold RD.dr_body in H. cbv zeta in H. rt_body_cases_eq H.
  all: try discriminate H.
  all: injection H as <-; rt_cont_close Hp.
Qed.

Lemma rt_dh_step_cont : forall B0 f t t', RD.dh_step f t = RD.DsCont t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.dh_step in H.
  destruct (RD.dh_need t && RD.dh_need (RD.dh_fill t)); [destruct (Z.eqb f Base.Z_NO_FLUSH); discriminate H|].
  exact (rt_dh_body_cont _ _ _ _ H (rt_fill_if_rb _ _ _ Hp)).
Qed.

Lemma rt_dr_step_cont : forall B0 f t t', RD.dr_step f t = RD.DsCont t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.dr_step in H.
  destruct (RD.dr_need t && RD.dr_need (RD.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.dr_fill t))) 0); [discriminate H|].
  exact (rt_dr_body_cont _ _ _ _ H (rt_fill_if_rb _ _ _ Hp)).
Qed.

Lemma rt_dh_step_break_rb : forall B0 f t t', RD.dh_step f t = RD.DsBreak t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.dh_step in H.
  destruct (RD.dh_need t && RD.dh_need (RD.dh_fill t)).
  - destruct (Z.eqb f Base.Z_NO_FLUSH); [discriminate H|]. injection H as <-. exact (rt_fill_if_rb _ _ _ Hp).
  - exfalso. exact (rt_dh_body_nobreak _ _ _ H).
Qed.

Lemma rt_dr_step_break_rb : forall B0 f t t', RD.dr_step f t = RD.DsBreak t' -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0 f t t' H Hp. unfold RD.dr_step in H.
  destruct (RD.dr_need t && RD.dr_need (RD.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.dr_fill t))) 0).
  - injection H as <-. exact (rt_fill_if_rb _ _ _ Hp).
  - exfalso. exact (rt_dr_body_nobreak _ _ _ H).
Qed.

Lemma rt_dh_loop_none_rb : forall B0 n f t t', RD.dh_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RD.dh_loop] in H; [discriminate H|].
  revert H. destruct (RD.dh_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_dh_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_dh_step_break_rb _ _ _ _ E Hp).
Qed.

Lemma rt_dr_loop_none_rb : forall B0 n f t t', RD.dr_loop n f t = (None, t') -> room_or_bw B0 t -> room_or_bw B0 t'.
Proof.
  intros B0. induction n as [|n IH]; intros f t t' H Hp; cbn [RD.dr_loop] in H; [discriminate H|].
  revert H. destruct (RD.dr_step f t) as [t1|bs t1|t1] eqn:E; intros H.
  - exact (IH _ _ _ H (rt_dr_step_cont _ _ _ _ E Hp)).
  - discriminate H.
  - injection H as <-. exact (rt_dr_step_break_rb _ _ _ _ E Hp).
Qed.

Lemma rt_dispatch_mk_g : forall gw gm t f bs t', mt_inv_g gw gm t -> 1 <= RC.dg_level (RD.d_cfg t) -> mk_flush f ->
  RD.dispatch f t = (bs, t') ->
  (bs = RD.NeedMore \/ bs = RD.BlockDone)
  /\ (bs = RD.BlockDone -> RT.ts_symnext (RD.d_ts t') = 0 /\ room_or_bw (RT.ts_bw (RD.d_ts t)) t').
Proof.
  intros gw gm t f bs t' Hmt Hl1 Hf H. pose proof ((mtg_level _ _) _ Hmt) as HL.
  assert (Ha : room_or_bw (RT.ts_bw (RD.d_ts t)) t) by (right; reflexivity).
  assert (Hf4 : f <> 4) by (destruct Hf as [->|[->|[->| ->]]]; discriminate).
  unfold RD.dispatch, RC.cfg_func in H.
  replace (Z.eqb (RC.dg_level (RD.d_cfg t)) 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  revert H.
  destruct ((strat5_g gw gm) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota; intros H.
  1-3: revert H; destruct (Z.leb (RC.dg_level (RD.d_cfg t)) 3); intros H;
    [ unfold RD.deflate_fast in H; revert H;
      destruct (RD.df_loop (RD.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H;
      [ injection H as <- <-; pose proof (rt_df_loop_bs (RD.ds_fuel t) f t) as L; rewrite E in L; cbn [fst] in L;
        destruct L as [L|L]; [injection L as ->|discriminate L];
        split; [left; reflexivity | intros F; discriminate F]
      | exact (rt_tail_mk _ _ _ _ _ _ _ Hf4 H (rt_df_loop_none_rb _ _ _ _ _ E Ha)) ]
    | unfold RD.deflate_slow in H; revert H;
      destruct (RD.ds_loop (RD.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H;
      [ injection H as <- <-; pose proof (rt_ds_loop_bs (RD.ds_fuel t) f t) as L; rewrite E in L; cbn [fst] in L;
        destruct L as [L|L]; [injection L as ->|discriminate L];
        split; [left; reflexivity | intros F; discriminate F]
      | exact (rt_tail_mk _ _ _ _ _ _ _ Hf4 H (rt_ds_loop_none_rb _ _ _ _ _ E Ha)) ] ].
  - unfold RD.deflate_huff in H. revert H.
    destruct (RD.dh_loop (RD.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H.
    + injection H as <- <-. pose proof (rt_dh_loop_bs (RD.ds_fuel t) f t) as L. rewrite E in L. cbn [fst] in L.
      destruct L as [L|L]; [injection L as ->|discriminate L].
      split; [left; reflexivity | intros F; discriminate F].
    + exact (rt_tail_mk _ _ _ _ _ _ _ Hf4 H (rt_dh_loop_none_rb _ _ _ _ _ E Ha)).
  - unfold RD.deflate_rle in H. revert H.
    destruct (RD.dr_loop (RD.ds_fuel t) f t) as [[b|] s'] eqn:E; intros H; cbv beta iota in H.
    + injection H as <- <-. pose proof (rt_dr_loop_bs (RD.ds_fuel t) f t) as L. rewrite E in L. cbn [fst] in L.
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

Lemma rt_dispatch_mk : forall t f bs t', mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) -> mk_flush f ->
  RD.dispatch f t = (bs, t') ->
  (bs = RD.NeedMore \/ bs = RD.BlockDone)
  /\ (bs = RD.BlockDone -> RT.ts_symnext (RD.d_ts t') = 0 /\ room_or_bw (RT.ts_bw (RD.d_ts t)) t').
Proof.
  intros. first [ eapply (rt_dispatch_mk_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_dispatch_mk_g 15 8); via_g_close ].
Qed.
