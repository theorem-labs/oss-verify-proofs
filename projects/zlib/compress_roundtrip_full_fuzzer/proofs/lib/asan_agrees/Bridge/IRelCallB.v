(** * Bridge.IRelCallB — J2-M4 (b): deflate()'s top function between calls (            ,           ; WIP)

    First piece: [br_dispatch_g], [BrDispatch.br_dispatch] at levels 1-9 and ANY flush, keeping the whole relation
    ([dst_rel] and [mt_inv]) and [em_inv] when the call leaves room.  The level-0 (stored) arm is not here:
    [DStored.br_deflate_stored] is Z_FINISH-only (                   ). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import MLz DMatchDefsG MChainW MFill1 MFill2 MFill3 MFill4 MLm2 MLm3 MFast1 MFast2 MFast3 MFast4 MFast5 MFast6 MFast7 MLazy1 MLazy2 MLazy3 MLazy4 MLazy5 MLazy6 MHuff MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallCF asan_agrees.Bridge.IRelCallCS asan_agrees.Bridge.IRelCallE asan_agrees.Bridge.IRelCallCH asan_agrees.Bridge.IRelCallRH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrDispatch BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs DMatchIface.
Import ListNotations.
Local Open Scope Z_scope.

(** The five strategies (J2-S1 / D16's mt_inv): the default, Z_FILTERED and Z_FIXED take the level's block function,
    Z_HUFFMAN_ONLY and Z_RLE their own. *)
(** The five strategies (J2-S1 / D16's mt_inv_g w m): the default, Z_FILTERED and Z_FIXED take the level's block function,
    Z_HUFFMAN_ONLY and Z_RLE their own. *)
Lemma strat5_g : forall w m t, mt_inv_g w m t ->
  RC.dg_strategy (RD.d_cfg t) = 0 \/ RC.dg_strategy (RD.d_cfg t) = 1 \/ RC.dg_strategy (RD.d_cfg t) = 4
  \/ RC.dg_strategy (RD.d_cfg t) = 2 \/ RC.dg_strategy (RD.d_cfg t) = 3.
Proof. intros w m t Hmt. pose proof ((mtg_strat _ _) _ Hmt) as Hs1. unfold cf_strat, RT.Z_FIXED in Hs1. lia. Qed.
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
  RC.dg_strategy (RD.d_cfg t) = 0 \/ RC.dg_strategy (RD.d_cfg t) = 1 \/ RC.dg_strategy (RD.d_cfg t) = 4
  \/ RC.dg_strategy (RD.d_cfg t) = 2 \/ RC.dg_strategy (RD.d_cfg t) = 3.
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
      | Z_HUFFMAN_ONLY => idtac | Z_RLE => idtac | RD.Z_HUFFMAN_ONLY => idtac | RD.Z_RLE => idtac
      end;
      let v := eval vm_compute in (Z.eqb n c) in change (Z.eqb n c) with v
  end.

Theorem br_dispatch_g_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s -> 1 <= RC.dg_level (RD.d_cfg t) ->
  bs_of (snd (SDfl.run_compress_func s flush)) = fst (RD.dispatch flush t)
  /\ dst_rel (fst (SDfl.run_compress_func s flush)) (snd (RD.dispatch flush t)) pre_out pre_in
  /\ mt_inv_g w m (snd (RD.dispatch flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SDfl.run_compress_func s flush))) <> 0 ->
      em_inv_w (fst (SDfl.run_compress_func s flush))).
Proof.
  intros w m EP s t pre_out pre_in flush Hrel Hmt Hem Hl1.
  pose proof Hrel as (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Hlev & Hstr & _).
  pose proof ((mtg_level _ _) _ Hmt) as HL.
  unfold SDfl.run_compress_func, RD.dispatch, RC.cfg_func.
  rewrite Hlev, Hstr.
  replace (Z.eqb (RC.dg_level (RD.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct ((strat5_g w m) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb_spec (RC.dg_level (RD.d_cfg t)) 3) as [L3|L3];
    [ exact ((dm_deflate_fast_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia))
    | exact ((dm_deflate_slow_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia)) ].
  - exact ((dm_deflate_huff_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
  - exact ((dm_deflate_rle_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
Qed.
Theorem br_dispatch_g : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> 1 <= RC.dg_level (RD.d_cfg t) ->
  bs_of (snd (SDfl.run_compress_func s flush)) = fst (RD.dispatch flush t)
  /\ dst_rel (fst (SDfl.run_compress_func s flush)) (snd (RD.dispatch flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.dispatch flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SDfl.run_compress_func s flush))) <> 0 ->
      em_inv (fst (SDfl.run_compress_func s flush))).
Proof.
  intros s t pre_out pre_in flush Hrel Hmt Hem Hl1.
  pose proof Hrel as (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Hlev & Hstr & _).
  pose proof (mt_level _ Hmt) as HL.
  unfold SDfl.run_compress_func, RD.dispatch, RC.cfg_func.
  rewrite Hlev, Hstr.
  replace (Z.eqb (RC.dg_level (RD.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (strat5 t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb_spec (RC.dg_level (RD.d_cfg t)) 3) as [L3|L3];
    [ exact (dm_deflate_fast s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia))
    | exact (dm_deflate_slow s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia)) ].
  - exact (dm_deflate_huff s t pre_out pre_in flush Hrel Hmt Hem).
  - exact (dm_deflate_rle s t pre_out pre_in flush Hrel Hmt Hem).
Qed.

(** The dispatch's state is in [em_core_b], whatever room it leaves (IRelCallCF / IRelCallCS / IRelCallCH). *)
(** The dispatch's state is in [em_core_b_w], whatever room it leaves (IRelCallCF / IRelCallCS / IRelCallCH). *)
Theorem br_dispatch_g_b_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s -> 1 <= RC.dg_level (RD.d_cfg t) ->
  em_core_b_w (fst (SDfl.run_compress_func s flush)).
Proof.
  intros w m EP s t pre_out pre_in flush Hrel Hmt Hem Hl1.
  pose proof Hrel as (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Hlev & Hstr & _).
  pose proof ((mtg_level _ _) _ Hmt) as HL.
  unfold SDfl.run_compress_func.
  rewrite Hlev, Hstr.
  replace (Z.eqb (RC.dg_level (RD.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct ((strat5_g w m) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb_spec (RC.dg_level (RD.d_cfg t)) 3) as [L3|L3];
    [ exact ((m_deflate_fast_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia))
    | exact ((m_deflate_slow_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem ltac:(lia)) ].
  - exact ((m_deflate_huff_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
  - exact ((m_deflate_rle_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem).
Qed.
(* Corollary of the general lemma above. *)
Theorem br_dispatch_g_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> 1 <= RC.dg_level (RD.d_cfg t) ->
  em_core_b (fst (SDfl.run_compress_func s flush)).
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
(* [fb14] RT's own loop bodies (RD.df_body / RD.ds_body are RT's) call RT's FLUSH_BLOCK at 0, not the 1.4 twin's *)
Lemma rt_flush_block0_some : forall t bs t',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 t = (Some bs, t') -> bs = RD.NeedMore.
Proof.
  intros t bs t' H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block in H. cbv zeta in H.
  destruct (Z.eqb _ 0); inversion H; reflexivity.
Qed.

Ltac rt_body_cases H :=
  repeat match type of H with
  | context [match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 ?x with _ => _ end] =>   (* [fb14] RT's *)
      let E := fresh "E" in destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 x) as [[?b|] ?s4] eqn:E
  | context [if ?c then _ else _] => destruct c
  end.

Lemma rt_df_body_ret : forall f p t' bs, RD.df_body f p = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f p t' bs H. unfold RD.df_body in H. cbv zeta in H. rt_body_cases H.
  all: try discriminate H.
  all: injection H as <- _; first [ reflexivity | eapply rt_flush_block0_some; eassumption ].
Qed.

Lemma rt_ds_body_ret : forall f p t' bs, RD.ds_body f p = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f p t' bs H. unfold RD.ds_body in H. cbv zeta in H. rt_body_cases H.
  all: try discriminate H.
  all: injection H as <- _; first [ reflexivity | eapply rt_flush_block0_some; eassumption ].
Qed.

Lemma rt_df_body_nobreak : forall f p t', RD.df_body f p <> RD.DsBreak t'.
Proof.
  intros f p t' H. unfold RD.df_body in H. cbv zeta in H. rt_body_cases H. all: discriminate H.
Qed.

Lemma rt_ds_body_nobreak : forall f p t', RD.ds_body f p <> RD.DsBreak t'.
Proof.
  intros f p t' H. unfold RD.ds_body in H. cbv zeta in H. rt_body_cases H. all: discriminate H.
Qed.

Lemma rt_need_fill0 : forall t, RD.ls_lookahead (RD.d_ls t) = 0 -> RD.ds_need t = true.
Proof. intros t E. unfold RD.ds_need. rewrite E. reflexivity. Qed.

Lemma rt_df_step_ret : forall f t t' bs, RD.df_step f t = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f t t' bs H. unfold RD.df_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH).
  - injection H as <- _. reflexivity.
  - destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0); [discriminate H|].
    exact (rt_df_body_ret _ _ _ _ H).
Qed.

Lemma rt_ds_step_ret : forall f t t' bs, RD.ds_step f t = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f t t' bs H. unfold RD.ds_step in H.
  destruct (RD.ds_need t && RD.ds_need (RD.ds_fill t) && Z.eqb f Base.Z_NO_FLUSH).
  - injection H as <- _. reflexivity.
  - destruct (RD.ds_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0); [discriminate H|].
    exact (rt_ds_body_ret _ _ _ _ H).
Qed.

Lemma rt_df_step_nobreak0 : forall t t', RD.df_step Base.Z_NO_FLUSH t <> RD.DsBreak t'.
Proof.
  intros t t' H. unfold RD.df_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RD.ds_need t) eqn:N; cbn [andb] in H.
  - destruct (RD.ds_need (RD.ds_fill t)) eqn:N2; [discriminate H|].
    destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0) as [E|E]; [|exact (rt_df_body_nobreak _ _ _ H)].
    rewrite (rt_need_fill0 _ E) in N2. discriminate N2.
  - exact (rt_df_body_nobreak _ _ _ H).
Qed.

Lemma rt_ds_step_nobreak0 : forall t t', RD.ds_step Base.Z_NO_FLUSH t <> RD.DsBreak t'.
Proof.
  intros t t' H. unfold RD.ds_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RD.ds_need t) eqn:N; cbn [andb] in H.
  - destruct (RD.ds_need (RD.ds_fill t)) eqn:N2; [discriminate H|].
    destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.ds_fill t))) 0) as [E|E]; [|exact (rt_ds_body_nobreak _ _ _ H)].
    rewrite (rt_need_fill0 _ E) in N2. discriminate N2.
  - exact (rt_ds_body_nobreak _ _ _ H).
Qed.

Lemma rt_df_loop_bs : forall n f t, fst (RD.df_loop n f t) = Some RD.NeedMore \/ fst (RD.df_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RD.df_loop]; [left; reflexivity|].
  destruct (RD.df_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_df_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_ds_loop_bs : forall n f t, fst (RD.ds_loop n f t) = Some RD.NeedMore \/ fst (RD.ds_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RD.ds_loop]; [left; reflexivity|].
  destruct (RD.ds_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_ds_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_df_loop0 : forall n t, fst (RD.df_loop n Base.Z_NO_FLUSH t) = Some RD.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RD.df_loop]; [reflexivity|].
  destruct (RD.df_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E; [apply IH | | exfalso; exact (rt_df_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_df_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_ds_loop0 : forall n t, fst (RD.ds_loop n Base.Z_NO_FLUSH t) = Some RD.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RD.ds_loop]; [reflexivity|].
  destruct (RD.ds_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E; [apply IH | | exfalso; exact (rt_ds_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_ds_step_ret _ _ _ _ E). reflexivity.
Qed.

(** [fb14] the same at the 1.4 twin's FLUSH_BLOCK at 0 (ds_tail's non-finish call) *)
Lemma rt_flush_block0_some14 : forall t bs t', RD.flush_block 0 t = (Some bs, t') -> bs = RD.NeedMore.
Proof.
  intros t bs t' H. unfold RD.flush_block in H. cbv zeta in H. change (Z.eqb 0 0) with true in H. cbv iota in H.
  destruct (Z.eqb _ 0); inversion H; reflexivity.
Qed.

Lemma rt_flush_block1_some : forall t bs t', RD.flush_block 1 t = (Some bs, t') -> bs = RD.FinishStarted.
Proof.
  intros t bs t' H. unfold RD.flush_block in H. cbv zeta in H.
  (* [fb14] the twin at a last block: finish_started or nothing *)
  change (Z.eqb 1 0) with false in H. cbv iota in H.
  repeat match type of H with context [if ?c then _ else _] => destruct c end; inversion H; reflexivity.
Qed.

Lemma rt_tail_finish : forall e i t, fst (RD.ds_tail 4 e i t) <> RD.BlockDone.
Proof.
  intros e i t. unfold RD.ds_tail. cbv zeta. change (Z.eqb 4 Base.Z_FINISH) with true. cbv iota.
  match goal with |- context [RD.flush_block 1 ?x] => destruct (RD.flush_block 1 x) as [[b|] s3] eqn:E end;
    cbn [fst]; [rewrite (rt_flush_block1_some _ _ _ E)|]; discriminate.
Qed.

Lemma rt_dispatch_bs_g : forall w m t, mt_inv_g w m t -> 1 <= RC.dg_level (RD.d_cfg t) ->
  fst (RD.dispatch Base.Z_NO_FLUSH t) = RD.NeedMore /\ fst (RD.dispatch 4 t) <> RD.BlockDone.
Proof.
  intros w m t Hmt Hl1. pose proof ((mtg_level _ _) _ Hmt) as HL.
  unfold RD.dispatch, RC.cfg_func.
  replace (Z.eqb (RC.dg_level (RD.d_cfg t)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct ((strat5_g w m) t Hmt) as [Hs0|[Hs0|[Hs0|[Hs0|Hs0]]]]; rewrite Hs0; eval_strat_tests; cbv iota.
  1-3: destruct (Z.leb (RC.dg_level (RD.d_cfg t)) 3);
    [ unfold RD.deflate_fast; split;
      [ pose proof (rt_df_loop0 (RD.ds_fuel t) t) as L;
        destruct (RD.df_loop (RD.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L]
      | pose proof (rt_df_loop_bs (RD.ds_fuel t) 4 t) as L;
        destruct (RD.df_loop (RD.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *;
        [ destruct L as [L|L]; [injection L as ->|discriminate L]; discriminate | apply rt_tail_finish ] ]
    | unfold RD.deflate_slow; split;
      [ pose proof (rt_ds_loop0 (RD.ds_fuel t) t) as L;
        destruct (RD.ds_loop (RD.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L]
      | pose proof (rt_ds_loop_bs (RD.ds_fuel t) 4 t) as L;
        destruct (RD.ds_loop (RD.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *;
        [ destruct L as [L|L]; [injection L as ->|discriminate L]; discriminate | apply rt_tail_finish ] ] ].
  - unfold RD.deflate_huff. split.
    + pose proof (rt_dh_loop0 (RD.ds_fuel t) t) as L.
      destruct (RD.dh_loop (RD.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L].
    + pose proof (rt_dh_loop_bs (RD.ds_fuel t) 4 t) as L.
      destruct (RD.dh_loop (RD.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *.
      * destruct L as [L|L]; [injection L as ->|discriminate L]. discriminate.
      * apply rt_tail_finish.
  - unfold RD.deflate_rle. split.
    + pose proof (rt_dr_loop0 (RD.ds_fuel t) t) as L.
      destruct (RD.dr_loop (RD.ds_fuel t) Base.Z_NO_FLUSH t) as [[b|] s'];
        cbn [fst] in L |- *; [injection L as ->; reflexivity | discriminate L].
    + pose proof (rt_dr_loop_bs (RD.ds_fuel t) 4 t) as L.
      destruct (RD.dr_loop (RD.ds_fuel t) 4 t) as [[b|] s']; cbn [fst] in L |- *.
      * destruct L as [L|L]; [injection L as ->|discriminate L]. discriminate.
      * apply rt_tail_finish.
Qed.
Lemma rt_dispatch_bs : forall t, mt_inv t -> 1 <= RC.dg_level (RD.d_cfg t) ->
  fst (RD.dispatch Base.Z_NO_FLUSH t) = RD.NeedMore /\ fst (RD.dispatch 4 t) <> RD.BlockDone.
Proof.
  intros. first [ eapply (rt_dispatch_bs_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_dispatch_bs_g 15 8); via_g_close ].
Qed.

(** A last_flush store keeps [em_core_b] (em_core does not read last_flush). *)
(* em_core_b_set_last_flush / em_core_b_set_status: moved to IRelCallE. *)

(** What deflate() runs after the header states (the driver itself, [br_blocks_g], is in IRelCallD). *)
Definition s5_tail (s : DS.deflate_state) (flush : Z) : DS.deflate_state * Z :=
  let '(s, r) := SDfl.deflate_blocks s flush in
  match r with Some rc => (s, rc) | None =>
  if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
  else if Z.leb (DS.ds_wrap s) 0 then (s, Z_STREAM_END)
  else SDfl.deflate_trailer s
  end.

(* br_blocks_g (the blocks driver between calls) moved to IRelCallD, with the trailer arms (          ). *)
