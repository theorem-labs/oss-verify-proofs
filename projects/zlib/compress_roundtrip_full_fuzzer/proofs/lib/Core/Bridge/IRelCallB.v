(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallB — J2-M4 (b): deflate()'s top function between calls (            ,           ; WIP)

    First piece: [br_dispatch_g], [BrDispatch.br_dispatch] at levels 1-9 and ANY flush, keeping the whole relation
    ([dst_rel] and [mt_inv]) and [em_inv] when the call leaves room.  The level-0 (stored) arm is not here:
    [DStored.br_deflate_stored] is Z_FINISH-only (                   ). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallCF Core.Bridge.IRelCallCS Core.Bridge.IRelCallE
  Core.Bridge.IRelCallCH Core.Bridge.IRelCallRH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDispatch Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Local Open Scope Z_scope.

(** The five strategies (J2-S1 / D16's mt_inv): the default, Z_FILTERED and Z_FIXED take the level's block function,
    Z_HUFFMAN_ONLY and Z_RLE their own. *)
(** The five strategies (J2-S1 / D16's mt_inv_g w m): the default, Z_FILTERED and Z_FIXED take the level's block function,
    Z_HUFFMAN_ONLY and Z_RLE their own. *)
Lemma strat5_g : forall w m t, mt_inv_g w m t ->
  Chunk.dg_strategy (RtDeflate14.d_cfg t) = 0 \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 1 \/ Chunk.dg_strategy
    (RtDeflate14.d_cfg t) = 4
  \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 2 \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 3.
Proof. intros w m t Hmt. pose proof ((mtg_strat _ _) _ Hmt) as Hs1. unfold cf_strat, PngModel.Trees.Z_FIXED in Hs1. lia.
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

Lemma strat5 : forall t, mt_inv t ->
  Chunk.dg_strategy (RtDeflate14.d_cfg t) = 0 \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 1 \/ Chunk.dg_strategy
    (RtDeflate14.d_cfg t) = 4
  \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 2 \/ Chunk.dg_strategy (RtDeflate14.d_cfg t) = 3.
Proof.
  intros. first [ eapply (strat5_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (strat5_g 15 8); via_g_close ].
Qed.

(** The strategy tests at a numeral strategy. *)
Ltac eval_strat_tests :=
  repeat match goal with
  | |- context [Z.eqb ?n ?c] =>
      lazymatch n with Zpos _ => idtac | Z0 => idtac end;
      lazymatch c with
      | Z_HUFFMAN_ONLY => idtac | Z_RLE => idtac | RtDeflate14.Z_HUFFMAN_ONLY => idtac | RtDeflate14.Z_RLE => idtac
      end;
      let v := eval vm_compute in (Z.eqb n c) in change (Z.eqb n c) with v
  end.

Theorem br_dispatch_g_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  bs_of (snd (ubsan_halts.Z.Deflate.run_compress_func s flush)) = fst (RtDeflate14.dispatch flush t)
  /\ dst_rel (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)) (snd (RtDeflate14.dispatch flush t)) pre_out pre_in
  /\ mt_inv_g w m (snd (RtDeflate14.dispatch flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.Deflate.run_compress_func s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.Deflate.run_compress_func s flush))).
Proof.
  intros w m EP s t pre_out pre_in flush Hrel Hmt Hem Hl1.
  pose proof Hrel as (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Hlev & Hstr & _).
  pose proof ((mtg_level _ _) _ Hmt) as HL.
  unfold ubsan_halts.Z.Deflate.run_compress_func, RtDeflate14.dispatch, Chunk.cfg_func.
  rewrite Hlev, Hstr.
  replace (Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct ((strat5_g w m) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb_spec (Chunk.dg_level (RtDeflate14.d_cfg t)) 3) as [L3|L3];
    [ exact ((dm_deflate_fast_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia))
    | exact ((dm_deflate_slow_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia)) ].
  - exact ((dm_deflate_huff_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
  - exact ((dm_deflate_rle_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
Qed.
Theorem br_dispatch_g : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  bs_of (snd (ubsan_halts.Z.Deflate.run_compress_func s flush)) = fst (RtDeflate14.dispatch flush t)
  /\ dst_rel (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)) (snd (RtDeflate14.dispatch flush t)) pre_out pre_in
  /\ mt_inv (snd (RtDeflate14.dispatch flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.Deflate.run_compress_func s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.Deflate.run_compress_func s flush))).
Proof.
  intros s t pre_out pre_in flush Hrel Hmt Hem Hl1.
  pose proof Hrel as (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Hlev & Hstr & _).
  pose proof (mt_level _ Hmt) as HL.
  unfold ubsan_halts.Z.Deflate.run_compress_func, RtDeflate14.dispatch, Chunk.cfg_func.
  rewrite Hlev, Hstr.
  replace (Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (strat5 t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb_spec (Chunk.dg_level (RtDeflate14.d_cfg t)) 3) as [L3|L3];
    [ exact (dm_deflate_fast s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia))
    | exact (dm_deflate_slow s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia)) ].
  - exact (dm_deflate_huff s t pre_out pre_in flush Hrel Hmt Hem).
  - exact (dm_deflate_rle s t pre_out pre_in flush Hrel Hmt Hem).
Qed.

(** The dispatch's state is in [em_core_b], whatever room it leaves (IRelCallCF / IRelCallCS / IRelCallCH). *)
(** The dispatch's state is in [em_core_b_w], whatever room it leaves (IRelCallCF / IRelCallCS / IRelCallCH). *)
Theorem br_dispatch_g_b_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  em_core_b_w (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)).
Proof.
  intros w m EP s t pre_out pre_in flush Hrel Hmt Hem Hl1.
  pose proof Hrel as (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Hlev & Hstr & _).
  pose proof ((mtg_level _ _) _ Hmt) as HL.
  unfold ubsan_halts.Z.Deflate.run_compress_func.
  rewrite Hlev, Hstr.
  replace (Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct ((strat5_g w m) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb_spec (Chunk.dg_level (RtDeflate14.d_cfg t)) 3) as [L3|L3];
    [ exact ((m_deflate_fast_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia))
    | exact ((m_deflate_slow_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia)) ].
  - exact ((m_deflate_huff_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
  - exact ((m_deflate_rle_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
Qed.
(* Corollary of the general lemma above. *)
Theorem br_dispatch_g_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  em_core_b (fst (ubsan_halts.Z.Deflate.run_compress_func s flush)).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hl.
  destruct (br_dispatch_g s t pre_out pre_in flush Hd Hm He Hl) as (_ & D & M & _).
  apply em_core_b_of_w.
  - destruct D as (Gm & _). destruct Gm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, (cf_lit_bufsize _ (m_cfg_facts _ M)). lia.
  - exact (br_dispatch_g_b_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
             (em_inv_w_of s He) Hl).
Qed.

(** RT: which block states the fast and slow paths return.  Every early return inside a loop body is need_more (a
    flush_block 0 that ran out of room, or the look-ahead check); a loop at Z_NO_FLUSH never breaks; so at Z_NO_FLUSH
    the dispatch returns need_more, and at Z_FINISH never block_done. *)
(* [fb14] RT's own loop bodies (RtDeflate14.df_body / RtDeflate14.ds_body are RT's) call RT's FLUSH_BLOCK at 0, not the
  1.4 twin's *)
Lemma rt_flush_block0_some : forall t bs t',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 t = (Some bs, t') ->
    bs = RtDeflate14.NeedMore.
Proof.
  intros t bs t' H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block in H. cbv zeta in H.
  destruct (Z.eqb _ 0); inversion H; reflexivity.
Qed.

(** A body never breaks, and what it returns early is need_more; one let at a time ([LetStep.keep_lets]), and no
    value is read but the last flush. *)
Local Definition rt_body_ok (r : RtDeflate14.DsStep) : Prop :=
  match r with RtDeflate14.DsCont _ => True | RtDeflate14.DsRet bs _ => bs = RtDeflate14.NeedMore | RtDeflate14.DsBreak
    _ => False end.
Local Ltac body_ok :=
  LetStep.keep_lets ltac:(fun v => constr:(True))
    ltac:(idtac; lazymatch goal with
      | |- rt_body_ok (match
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 ?x
             with _ => _ end) =>   (* [fb14] RT's *)
          let E := fresh "E" in destruct
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.flush_block 0 x)
            as [[b|] s4] eqn:E;
          [exact (rt_flush_block0_some _ _ _ E) | exact I]
      | |- _ => first [exact I | reflexivity]
      end).

Local Lemma rt_df_body_ok : forall f p, rt_body_ok (RtDeflate14.df_body f p).
Proof. intros f p. cbv beta delta [RtDeflate14.df_body]. body_ok. Qed.
Local Lemma rt_ds_body_ok : forall f p, rt_body_ok (RtDeflate14.ds_body f p).
Proof. intros f p. cbv beta delta [RtDeflate14.ds_body]. body_ok. Qed.

Lemma rt_df_body_ret : forall f p t' bs, RtDeflate14.df_body f p = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof. intros f p t' bs H. pose proof (rt_df_body_ok f p) as K. rewrite H in K. exact K. Qed.

Lemma rt_ds_body_ret : forall f p t' bs, RtDeflate14.ds_body f p = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof. intros f p t' bs H. pose proof (rt_ds_body_ok f p) as K. rewrite H in K. exact K. Qed.

Lemma rt_df_body_nobreak : forall f p t', RtDeflate14.df_body f p <> RtDeflate14.DsBreak t'.
Proof. intros f p t' H. pose proof (rt_df_body_ok f p) as K. rewrite H in K. exact K. Qed.

Lemma rt_ds_body_nobreak : forall f p t', RtDeflate14.ds_body f p <> RtDeflate14.DsBreak t'.
Proof. intros f p t' H. pose proof (rt_ds_body_ok f p) as K. rewrite H in K. exact K. Qed.

Lemma rt_need_fill0 : forall t, RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 -> RtDeflate14.ds_need t = true.
Proof. intros t E. unfold RtDeflate14.ds_need. rewrite E. reflexivity. Qed.

Lemma rt_df_step_ret : forall f t t' bs, RtDeflate14.df_step f t = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof.
  intros f t t' bs H. unfold RtDeflate14.df_step in H.
  destruct (RtDeflate14.ds_need t && RtDeflate14.ds_need (RtDeflate14.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH).
  - injection H as <- _. reflexivity.
  - destruct (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0);
    [discriminate H|].
    exact (rt_df_body_ret _ _ _ _ H).
Qed.

Lemma rt_ds_step_ret : forall f t t' bs, RtDeflate14.ds_step f t = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof.
  intros f t t' bs H. unfold RtDeflate14.ds_step in H.
  destruct (RtDeflate14.ds_need t && RtDeflate14.ds_need (RtDeflate14.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH).
  - injection H as <- _. reflexivity.
  - destruct (RtDeflate14.ds_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0);
    [discriminate H|].
    exact (rt_ds_body_ret _ _ _ _ H).
Qed.

Lemma rt_df_step_nobreak0 : forall t t', RtDeflate14.df_step Base.Z_NO_FLUSH t <> RtDeflate14.DsBreak t'.
Proof.
  intros t t' H. unfold RtDeflate14.df_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RtDeflate14.ds_need t) eqn:N; cbn [andb] in H.
  - destruct (RtDeflate14.ds_need (RtDeflate14.ds_fill t)) eqn:N2; [discriminate H|].
    destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0) as [E|E]; [|exact
      (rt_df_body_nobreak _ _ _ H)].
    rewrite (rt_need_fill0 _ E) in N2. discriminate N2.
  - exact (rt_df_body_nobreak _ _ _ H).
Qed.

Lemma rt_ds_step_nobreak0 : forall t t', RtDeflate14.ds_step Base.Z_NO_FLUSH t <> RtDeflate14.DsBreak t'.
Proof.
  intros t t' H. unfold RtDeflate14.ds_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RtDeflate14.ds_need t) eqn:N; cbn [andb] in H.
  - destruct (RtDeflate14.ds_need (RtDeflate14.ds_fill t)) eqn:N2; [discriminate H|].
    destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.ds_fill t))) 0) as [E|E]; [|exact
      (rt_ds_body_nobreak _ _ _ H)].
    rewrite (rt_need_fill0 _ E) in N2. discriminate N2.
  - exact (rt_ds_body_nobreak _ _ _ H).
Qed.

Lemma rt_df_loop_bs : forall n f t, fst (RtDeflate14.df_loop n f t) = Some RtDeflate14.NeedMore \/ fst
  (RtDeflate14.df_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RtDeflate14.df_loop]; [left; reflexivity|].
  destruct (RtDeflate14.df_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_df_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_ds_loop_bs : forall n f t, fst (RtDeflate14.ds_loop n f t) = Some RtDeflate14.NeedMore \/ fst
  (RtDeflate14.ds_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RtDeflate14.ds_loop]; [left; reflexivity|].
  destruct (RtDeflate14.ds_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_ds_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_df_loop0 : forall n t, fst (RtDeflate14.df_loop n Base.Z_NO_FLUSH t) = Some RtDeflate14.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RtDeflate14.df_loop]; [reflexivity|].
  destruct (RtDeflate14.df_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E; [apply IH | | exfalso; exact
    (rt_df_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_df_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_ds_loop0 : forall n t, fst (RtDeflate14.ds_loop n Base.Z_NO_FLUSH t) = Some RtDeflate14.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RtDeflate14.ds_loop]; [reflexivity|].
  destruct (RtDeflate14.ds_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E; [apply IH | | exfalso; exact
    (rt_ds_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_ds_step_ret _ _ _ _ E). reflexivity.
Qed.

(** [fb14] the same at the 1.4 twin's FLUSH_BLOCK at 0 (ds_tail's non-finish call) *)
Lemma rt_flush_block0_some14 : forall t bs t', RtDeflate14.flush_block 0 t = (Some bs, t') -> bs = RtDeflate14.NeedMore.
Proof.
  intros t bs t' H. unfold RtDeflate14.flush_block in H. cbv zeta in H. change (Z.eqb 0 0) with true in H. cbv iota in
    H.
  destruct (Z.eqb _ 0); inversion H; reflexivity.
Qed.

Lemma rt_flush_block1_some : forall t bs t', RtDeflate14.flush_block 1 t = (Some bs, t') -> bs =
  RtDeflate14.FinishStarted.
Proof.
  intros t bs t' H. unfold RtDeflate14.flush_block in H. cbv zeta in H.
  (* [fb14] the twin at a last block: finish_started or nothing *)
  change (Z.eqb 1 0) with false in H. cbv iota in H.
  repeat match type of H with context [if ?c then _ else _] => destruct c end; inversion H; reflexivity.
Qed.

Lemma rt_tail_finish : forall e i t, fst (RtDeflate14.ds_tail 4 e i t) <> RtDeflate14.BlockDone.
Proof.
  intros e i t. unfold RtDeflate14.ds_tail. cbv zeta. change (Z.eqb 4 Base.Z_FINISH) with true. cbv iota.
  match goal with |- context [RtDeflate14.flush_block 1 ?x] => destruct (RtDeflate14.flush_block 1 x) as [[b|] s3] eqn:E
    end;
    cbn [fst]; [rewrite (rt_flush_block1_some _ _ _ E)|]; discriminate.
Qed.

Lemma rt_dispatch_bs_g : forall w m t, mt_inv_g w m t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  fst (RtDeflate14.dispatch Base.Z_NO_FLUSH t) = RtDeflate14.NeedMore /\ fst (RtDeflate14.dispatch 4 t) <>
    RtDeflate14.BlockDone.
Proof.
  intros w m t Hmt Hl1. pose proof ((mtg_level _ _) _ Hmt) as HL.
  unfold RtDeflate14.dispatch, Chunk.cfg_func.
  replace (Z.eqb (Chunk.dg_level (RtDeflate14.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct ((strat5_g w m) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb (Chunk.dg_level (RtDeflate14.d_cfg t)) 3);
    [ unfold RtDeflate14.deflate_fast; split;
      [ pose proof (rt_df_loop0 (RtDeflate14.ds_fuel t) t) as L;
        destruct (RtDeflate14.df_loop (RtDeflate14.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L]
      | pose proof (rt_df_loop_bs (RtDeflate14.ds_fuel t) 4 t) as L;
        destruct (RtDeflate14.df_loop (RtDeflate14.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *;
        [ destruct L as [L|L]; [injection L as ->|discriminate L]; discriminate | apply rt_tail_finish ] ]
    | unfold RtDeflate14.deflate_slow; split;
      [ pose proof (rt_ds_loop0 (RtDeflate14.ds_fuel t) t) as L;
        destruct (RtDeflate14.ds_loop (RtDeflate14.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L]
      | pose proof (rt_ds_loop_bs (RtDeflate14.ds_fuel t) 4 t) as L;
        destruct (RtDeflate14.ds_loop (RtDeflate14.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *;
        [ destruct L as [L|L]; [injection L as ->|discriminate L]; discriminate | apply rt_tail_finish ] ] ].
  - unfold RtDeflate14.deflate_huff. split.
    + pose proof (rt_dh_loop0 (RtDeflate14.ds_fuel t) t) as L.
      destruct (RtDeflate14.dh_loop (RtDeflate14.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L].
    + pose proof (rt_dh_loop_bs (RtDeflate14.ds_fuel t) 4 t) as L.
      destruct (RtDeflate14.dh_loop (RtDeflate14.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *.
      * destruct L as [L|L]; [injection L as ->|discriminate L]. discriminate.
      * apply rt_tail_finish.
  - unfold RtDeflate14.deflate_rle. split.
    + pose proof (rt_dr_loop0 (RtDeflate14.ds_fuel t) t) as L.
      destruct (RtDeflate14.dr_loop (RtDeflate14.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L].
    + pose proof (rt_dr_loop_bs (RtDeflate14.ds_fuel t) 4 t) as L.
      destruct (RtDeflate14.dr_loop (RtDeflate14.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *.
      * destruct L as [L|L]; [injection L as ->|discriminate L]. discriminate.
      * apply rt_tail_finish.
Qed.
Lemma rt_dispatch_bs : forall t, mt_inv t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  fst (RtDeflate14.dispatch Base.Z_NO_FLUSH t) = RtDeflate14.NeedMore /\ fst (RtDeflate14.dispatch 4 t) <>
    RtDeflate14.BlockDone.
Proof.
  intros. first [ eapply (rt_dispatch_bs_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_dispatch_bs_g 15 8); via_g_close ].
Qed.

(** A last_flush store keeps [em_core_b] (em_core does not read last_flush). *)
(* em_core_b_set_last_flush / em_core_b_set_status: moved to IRelCallE. *)

(** What deflate() runs after the header states (the driver itself, [br_blocks_g], is in IRelCallD). *)
Definition s5_tail (s : ubsan_halts.Z.DeflateState.deflate_state) (flush : Z) : ubsan_halts.Z.DeflateState.deflate_state
  * Z :=
  let '(s, r) := ubsan_halts.Z.Deflate.deflate_blocks s flush in
  match r with Some rc => (s, rc) | None =>
  if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
  else if Z.leb (ubsan_halts.Z.DeflateState.ds_wrap s) 0 then (s, Z_STREAM_END)
  else ubsan_halts.Z.Deflate.deflate_trailer s
  end.

(* br_blocks_g (the blocks driver between calls) moved to IRelCallD, with the trailer arms (          ). *)
