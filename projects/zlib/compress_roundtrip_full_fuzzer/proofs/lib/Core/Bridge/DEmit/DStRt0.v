(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStRt0 — J2-M4 at level 0, L5 (RT side): what RT's deflate_stored keeps besides [DStKit.sti].

    RT-only facts about the pieces of [RtDeflate14.deflate_stored] (the loop's trip [dst_step], [dst_win_update],
    [dst_highwater], and DStTail's seams [rt_t_slide] / [rt_t_fill] / DStTailG's [rt_tail_final_g]):
    - [fr t t']: the fields a level-0 call never writes (cfg, wrap, head, prev, lookahead, window_size);
    - [rp t]: the progress facts [mt0_inv] needs and [sti] does not give: [chain_m] (the chains against strstart, by
      [matches]), [0 <= insert <= strstart], [0 <= high_water <= window_size], [strstart <= window_size].
    The trip, the loop and the last block keep strstart, insert, high_water and matches ([same_p]); the window update,
    high_water, the tail's slide and refill keep [rp] under the side conditions the S5/RT pair already has.

    pc-inflate,            (J2-M4 level 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG Core.Bridge.DEmit.DStKit Core.Bridge.DEmit.DStTrip
  Core.Bridge.DEmit.DStWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.BrDFlush
  Core.Bridge.DEmit.DStTail Core.Bridge.DEmit.DStTailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The two views                                                         *)
(* ------------------------------------------------------------------------- *)

(* J2-M6 r4 (2): also match_available, match_length and prev_length, which deflate_stored never writes *)
Definition fr (t t' : RtDeflate14.DSt) : Prop :=
  RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t /\ RtDeflate14.d_wrap t' = RtDeflate14.d_wrap t
  /\ RtDeflate14.ls_head (RtDeflate14.d_ls t') = RtDeflate14.ls_head (RtDeflate14.d_ls t) /\ RtDeflate14.ls_prev
    (RtDeflate14.d_ls t') = RtDeflate14.ls_prev (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_lookahead (RtDeflate14.d_ls t') = RtDeflate14.ls_lookahead (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_windowsize (RtDeflate14.d_ls t') = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = RtDeflate14.ls_matchavail (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') = RtDeflate14.ls_matchlen (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_prevlen (RtDeflate14.d_ls t') = RtDeflate14.ls_prevlen (RtDeflate14.d_ls t).

Lemma fr_refl : forall t, fr t t.
Proof. intros t. unfold fr. repeat split. Qed.

Lemma fr_trans : forall a b c, fr a b -> fr b c -> fr a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  unfold fr. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9. repeat split; assumption.
Qed.

Definition rp (t : RtDeflate14.DSt) : Prop :=
  chain_m t /\ 0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ 0 <= RtDeflate14.ls_highwater (RtDeflate14.d_ls t) <= RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_windowsize (RtDeflate14.d_ls t).

Definition same_p (t t' : RtDeflate14.DSt) : Prop :=
  fr t t' /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t') = RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_insert (RtDeflate14.d_ls t') = RtDeflate14.ls_insert (RtDeflate14.d_ls t)
  /\ RtDeflate14.ls_highwater (RtDeflate14.d_ls t') = RtDeflate14.ls_highwater (RtDeflate14.d_ls t)
  /\ PngModel.Trees.ts_matches (RtDeflate14.d_ts t') = PngModel.Trees.ts_matches (RtDeflate14.d_ts t).

Lemma same_refl : forall t, same_p t t.
Proof. intros t. split; [apply fr_refl|]. repeat split. Qed.

Lemma same_trans : forall a b c, same_p a b -> same_p b c -> same_p a c.
Proof.
  intros a b c (F1 & A1 & A2 & A3 & A4) (F2 & B1 & B2 & B3 & B4).
  split; [exact (fr_trans _ _ _ F1 F2)|]. rewrite B1, B2, B3, B4. repeat split; assumption.
Qed.

Lemma same_fr : forall t t', same_p t t' -> fr t t'.
Proof. intros t t' [F _]. exact F. Qed.

(** The chains against a moving strstart (option A's form: the prev half over the reachable slots [WS]). *)
Lemma prev_cl_mono : forall g l l' b b' WS, MsDefs.ms_prev_cl g l b WS ->
  RtDeflate14.ls_head l' = RtDeflate14.ls_head l -> RtDeflate14.ls_prev l' = RtDeflate14.ls_prev l -> b <= b' ->
    MsDefs.ms_prev_cl g l' b' WS.
Proof.
  intros g l l' b b' WS [H1 H2] Eh Ep Le. split.
  - intros i Hi. rewrite Eh. exact (H1 i Hi).
  - intros q Hq. rewrite Ep. destruct (H2 q Hq) as (A & B & [C|[C D]]).
    + split; [exact A|]. split; [exact B | left; exact C].
    + split; [exact A|]. split; [exact B | right; split; [lia | exact D]].
Qed.

Lemma chain_ok_ext : forall g l l', MsDefs.ms_chain_ok g l ->
  RtDeflate14.ls_head l' = RtDeflate14.ls_head l -> RtDeflate14.ls_prev l' = RtDeflate14.ls_prev l ->
    RtDeflate14.ls_strstart l <= RtDeflate14.ls_strstart l' ->
  MsDefs.ms_chain_ok g l'.
Proof.
  intros g l l' [H1 [WS H2]] Eh Ep Le. split.
  - intros i Hi. rewrite Eh. destruct (H1 i Hi) as [A [B|B]].
    + split; [exact A | left; exact B].
    + split; [exact A | right; lia].
  - exists WS. exact (prev_cl_mono g l l' _ _ WS H2 Eh Ep Le).
Qed.

Lemma same_rp : forall t t', same_p t t' -> rp t -> rp t'.
Proof.
  intros t t' ((C & W & Hh & Hp & La & Ws & _ & _ & _) & Ss & In & Hw & M) (Ch & I & H & S).
  destruct Ch as (Cm & C0 & C1).
  unfold rp, chain_m. cbv zeta. rewrite C, M, Ss, In, Hw, Ws.
  split; [|split; [exact I|split; [exact H|exact S]]].
  split; [exact Cm|]. split.
  - intros E. apply (chain_ok_ext _ (RtDeflate14.d_ls t)); [exact (C0 E) | exact Hh | exact Hp | lia].
  - intros E. apply (chain_ok_ext _ (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) +
    Chunk.dg_w_size (RtDeflate14.d_cfg t))
                                       (RtDeflate14.d_ls t))); [exact (C1 E) | exact Hh | exact Hp | cbn; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The trip, the loop, the last block: same_p                            *)
(* ------------------------------------------------------------------------- *)

Lemma same_strm : forall t t' z, same_p t t' -> same_p t (RtDeflate14.setD_strm z t').
Proof. intros t t' z H. exact H. Qed.

Lemma same_ts : forall t t' ts, PngModel.Trees.ts_matches ts = PngModel.Trees.ts_matches (RtDeflate14.d_ts t') -> same_p
  t t' ->
  same_p t (RtDeflate14.setD_ts ts t').
Proof.
  intros t t' ts E (F & A1 & A2 & A3 & A4). split; [exact F|]. cbn [RtDeflate14.d_ls RtDeflate14.d_ts
    RtDeflate14.setD_ts].
  rewrite E. repeat split; assumption.
Qed.

Lemma same_ls : forall t t' l, same_p t t' ->
  RtDeflate14.ls_head l = RtDeflate14.ls_head (RtDeflate14.d_ls t') -> RtDeflate14.ls_prev l = RtDeflate14.ls_prev
    (RtDeflate14.d_ls t') ->
  RtDeflate14.ls_lookahead l = RtDeflate14.ls_lookahead (RtDeflate14.d_ls t') -> RtDeflate14.ls_windowsize l =
    RtDeflate14.ls_windowsize (RtDeflate14.d_ls t') ->
  RtDeflate14.ls_strstart l = RtDeflate14.ls_strstart (RtDeflate14.d_ls t') -> RtDeflate14.ls_insert l =
    RtDeflate14.ls_insert (RtDeflate14.d_ls t') ->
  RtDeflate14.ls_highwater l = RtDeflate14.ls_highwater (RtDeflate14.d_ls t') ->
  RtDeflate14.ls_matchavail l = RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') -> RtDeflate14.ls_matchlen l =
    RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') ->
  RtDeflate14.ls_prevlen l = RtDeflate14.ls_prevlen (RtDeflate14.d_ls t') -> same_p t (RtDeflate14.setD_ls l t').
Proof.
  intros t t' l ((C & W & Hh & Hp & La & Ws & Ma & Ml & Pl) & A1 & A2 & A3 & A4) E1 E2 E3 E4 E5 E6 E7 E8 E9 E10.
  unfold same_p, fr. cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls].
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10. repeat split; assumption.
Qed.

Lemma same_fp : forall t t', same_p t t' -> same_p t (RtDeflate14.flush_pending t').
Proof.
  intros t t' H.
  destruct (rt_flush_pending_frame t') as (F1 & _ & _ & F4 & F5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                           & _ & _ & _ & F22).
  destruct H as ((C & W & Hh & Hp & La & Ws & Ma & Ml & Pl) & A1 & A2 & A3 & A4).
  unfold same_p, fr. rewrite F1, F4, F5, F22. repeat split; assumption.
Qed.

Ltac same_close :=
  repeat first
    [ apply same_refl
    | apply same_strm
    | apply same_fp
    | (apply same_ts; [reflexivity|])
    | (eapply same_ls; [| reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                        | reflexivity | reflexivity | reflexivity | reflexivity]) ].

Lemma rt_step_same : forall f mb t, same_p t (snd (RtDeflate14.dst_step f mb t)).
Proof.
  intros f mb t. unfold RtDeflate14.dst_step. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst snd]; same_close.
Qed.

Lemma rt_loop_same : forall n f mb t, same_p t (snd (RtDeflate14.dst_loop n f mb t)).
Proof.
  induction n as [|n IH]; intros f mb t; cbn [RtDeflate14.dst_loop].
  - apply same_refl.
  - pose proof (rt_step_same f mb t) as S.
    destruct (RtDeflate14.dst_step f mb t) as [[b last] t1]. cbn [snd] in S.
    destruct b; [exact S|].
    destruct (Z.eqb last 0); [exact (same_trans _ _ _ S (IH f mb t1)) | exact S].
Qed.

Lemma rt_final_same : forall g flush t, same_p t (snd (rt_tail_final_g g flush t)).
Proof.
  intros g flush t. unfold rt_tail_final_g. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst snd]; same_close.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The window update, high_water, the tail's slide and refill: rp        *)
(* ------------------------------------------------------------------------- *)

Ltac rt_cbn :=
  cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.d_strm RtDeflate14.setD_ts
    RtDeflate14.setD_ls RtDeflate14.setD_strm RtDeflate14.setL_blockstart
       RtDeflate14.setL_insert RtDeflate14.setL_strstart RtDeflate14.setL_window RtDeflate14.setL_highwater
         RtDeflate14.ls_head RtDeflate14.ls_prev RtDeflate14.ls_lookahead
       RtDeflate14.ls_windowsize RtDeflate14.ls_insert RtDeflate14.ls_strstart RtDeflate14.ls_highwater
         RtDeflate14.ls_blockstart PngModel.Trees.ts_matches
       PngModel.Trees.set_matches fst snd andb].

Ltac chain_goal_w w C0 C1 t :=
  intros ?E;
  first [ lia
        | (apply (chain_ok_ext _ (RtDeflate14.d_ls t)); [apply C0; lia | reflexivity | reflexivity | rt_cbn; lia])
        | (apply (chain_ok_ext _ (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + (2 ^ w))
          (RtDeflate14.d_ls t)));
             [apply C1; lia | reflexivity | reflexivity | rt_cbn; lia]) ].

Ltac chain_goal C0 C1 t :=
  intros ?E;
  first [ lia
        | (apply (chain_ok_ext _ (RtDeflate14.d_ls t)); [apply C0; lia | reflexivity | reflexivity | rt_cbn; lia])
        | (apply (chain_ok_ext _ (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + 32768)
          (RtDeflate14.d_ls t)));
             [apply C1; lia | reflexivity | reflexivity | rt_cbn; lia]) ].

(* [split] would also open [ms_chain_ok]'s conjunction (it introduces), so the shape is spelled out *)
Ltac rp_close_w w C0 C1 Hws t :=
  split;
  [ unfold fr; rt_cbn; repeat split
  | unfold rp, chain_m; rt_cbn; rewrite ?Hws;
    split; [split; [lia | split; chain_goal_w w C0 C1 t] | split; [lia | split; lia]] ].

Ltac rp_close C0 C1 Hws t :=
  split;
  [ unfold fr; rt_cbn; repeat split
  | unfold rp, chain_m; rt_cbn; rewrite ?Hws;
    split; [split; [lia | split; chain_goal C0 C1 t] | split; [lia | split; lia]] ].

Lemma rt_wupd_rp_w : forall w g used t, RtDeflate14.d_cfg t = g -> rp t -> Chunk.dg_w_size g = (2 ^ w) ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = (2 * 2 ^ w) -> 0 <= used ->
  fr t (RtDeflate14.dst_win_update g used t) /\ rp (RtDeflate14.dst_win_update g used t).
Proof.
  intros w g used t Eg Hr Hws Hwz Hu. subst g.
  unfold RtDeflate14.dst_win_update. destruct (Z.eqb_spec used 0) as [E|E]; [split; [apply fr_refl | exact Hr]|].
  cbv zeta. rewrite Hws.
  destruct Hr as (Ch & I & H & S0). destruct Ch as (Cm & C0 & C1). rewrite Hws in C1. rewrite Hwz in H, S0.
  destruct (Z.leb_spec (2 ^ w) used) as [U|U].
  - rp_close_w w C0 C1 Hws t.
  - rewrite Hwz.
    destruct (Z.leb_spec ((2 * 2 ^ w) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) used) as [Sl|Sl].
    + rt_cbn.
      destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ w)) (RtDeflate14.ls_insert
        (RtDeflate14.d_ls t))) as [Li|Li];
        destruct (Z.ltb_spec (PngModel.Trees.ts_matches (RtDeflate14.d_ts t)) 2) as [Lm|Lm]; unfold RtDeflate14.zmin;
        repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
        rp_close_w w C0 C1 Hws t.
    + rt_cbn. unfold RtDeflate14.zmin.
      repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
        rp_close_w w C0 C1 Hws t.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply mt0_inv_to_g; eassumption)
  | (apply rt_bi_to_g; eassumption)
  | (apply em_core_b0_to_w; eassumption)
  | (apply em_core_bl_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_wupd_rp : forall g used t, RtDeflate14.d_cfg t = g -> rp t -> Chunk.dg_w_size g = 32768 ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536 -> 0 <= used ->
  fr t (RtDeflate14.dst_win_update g used t) /\ rp (RtDeflate14.dst_win_update g used t).
Proof.
  intros. first [ eapply (rt_wupd_rp_w 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_wupd_rp_w 15); via_g_close ].
Qed.

Lemma rt_slide_rp_w : forall w g t, RtDeflate14.d_cfg t = g -> rp t -> Chunk.dg_w_size g = (2 ^ w) ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = (2 * 2 ^ w) -> RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <=
    RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  fr t (fst (rt_t_slide g t)) /\ rp (fst (rt_t_slide g t)).
Proof.
  intros w g t Eg Hr Hws Hwz Hbs. subst g.
  unfold rt_t_slide. cbv zeta. rewrite Hws, Hwz.
  destruct Hr as (Ch & I & H & S0). destruct Ch as (Cm & C0 & C1). rewrite Hws in C1. rewrite Hwz in H, S0.
  destruct (((2 * 2 ^ w) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <? Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t)))
            && ((2 ^ w) <=? RtDeflate14.ls_blockstart (RtDeflate14.d_ls t))) eqn:C.
  - apply andb_true_iff in C as [_ C2]. apply Z.leb_le in C2.
    rt_cbn.
    destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ w)) (RtDeflate14.ls_insert
      (RtDeflate14.d_ls t))) as [Li|Li];
      destruct (Z.ltb_spec (PngModel.Trees.ts_matches (RtDeflate14.d_ts t)) 2) as [Lm|Lm]; rp_close_w w C0 C1 Hws t.
  - rt_cbn. rp_close_w w C0 C1 Hws t.
Qed.
Lemma rt_slide_rp : forall g t, RtDeflate14.d_cfg t = g -> rp t -> Chunk.dg_w_size g = 32768 ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 65536 -> RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <=
    RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  fr t (fst (rt_t_slide g t)) /\ rp (fst (rt_t_slide g t)).
Proof.
  intros. first [ eapply (rt_slide_rp_w 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_slide_rp_w 15); via_g_close ].
Qed.

Lemma rt_fill_rp_w : forall w g t h, RtDeflate14.d_cfg t = g -> rp t -> Chunk.dg_w_size g = (2 ^ w) -> 0 <= h ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + h <= RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) ->
  fr t (rt_t_fill g t h) /\ rp (rt_t_fill g t h).
Proof.
  intros w g t h Eg Hr Hws Hh Hsh. subst g.
  assert (Z0 : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  unfold rt_t_fill. cbv zeta. rewrite Hws. unfold RtDeflate14.zmin.
  destruct (Z.ltb_spec (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) h) as [Lh|Lh].
  - destruct (Z.eqb_spec (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) 0) as [E|E]; [split; [apply fr_refl |
    exact Hr]|].
    destruct Hr as (Ch & I & H & S0). destruct Ch as (Cm & C0 & C1). rewrite Hws in C1.
    rt_cbn.
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
      rp_close_w w C0 C1 Hws t.
  - destruct (Z.eqb_spec h 0) as [E|E]; [split; [apply fr_refl | exact Hr]|].
    destruct Hr as (Ch & I & H & S0). destruct Ch as (Cm & C0 & C1). rewrite Hws in C1.
    rt_cbn.
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
      rp_close_w w C0 C1 Hws t.
Qed.
Lemma rt_fill_rp : forall g t h, RtDeflate14.d_cfg t = g -> rp t -> Chunk.dg_w_size g = 32768 -> 0 <= h ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + h <= RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) ->
  fr t (rt_t_fill g t h) /\ rp (rt_t_fill g t h).
Proof.
  intros. first [ eapply (rt_fill_rp_w 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_fill_rp_w 15); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Which block states RT's deflate_stored returns                        *)
(* ------------------------------------------------------------------------- *)

Lemma rt_final_nfd : forall g flush t, fst (rt_tail_final_g g flush t) <> RtDeflate14.FinishDone.
Proof.
  intros g flush t. unfold rt_tail_final_g. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; discriminate.
Qed.

Lemma rt_final_nf : forall g t, fst (rt_tail_final_g g Base.Z_NO_FLUSH t) = RtDeflate14.NeedMore.
Proof.
  intros g t. unfold rt_tail_final_g. cbv zeta. change (Z.eqb Base.Z_NO_FLUSH Base.Z_FINISH) with false.
  cbn [andb Z.eqb].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; reflexivity.
Qed.

Lemma rt_step_last_nf : forall mb t, snd (fst (RtDeflate14.dst_step Base.Z_NO_FLUSH mb t)) = 0.
Proof.
  intros mb t. unfold RtDeflate14.dst_step. cbv zeta. change (Z.eqb Base.Z_NO_FLUSH Base.Z_FINISH) with false.
  cbn [andb].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma rt_loop_last_nf : forall n mb t, fst (RtDeflate14.dst_loop n Base.Z_NO_FLUSH mb t) = 0.
Proof.
  induction n as [|n IH]; intros mb t; cbn [RtDeflate14.dst_loop]; [reflexivity|].
  pose proof (rt_step_last_nf mb t) as E.
  destruct (RtDeflate14.dst_step Base.Z_NO_FLUSH mb t) as [[b last] t1]. cbn [snd fst] in E. subst last.
  destruct b; [reflexivity|]. cbn [Z.eqb]. apply IH.
Qed.

Lemma rt_stored_bs0 : forall t, fst (RtDeflate14.deflate_stored Base.Z_NO_FLUSH t) = RtDeflate14.NeedMore.
Proof.
  intros t. unfold RtDeflate14.deflate_stored. cbv zeta.
  rewrite rt_loop_last_nf. cbn [negb Z.eqb].
  rewrite (rt_tail_eq_g _ _ Base.Z_NO_FLUSH (or_introl eq_refl)). apply rt_final_nf.
Qed.

Lemma rt_stored_bs4 : forall t, fst (RtDeflate14.deflate_stored Base.Z_FINISH t) <> RtDeflate14.BlockDone.
Proof.
  intros t. unfold RtDeflate14.deflate_stored. cbv zeta.
  destruct (negb (fst (RtDeflate14.dst_loop _ Base.Z_FINISH _ t) =? 0)); [cbn [fst]; discriminate|].
  rewrite (rt_tail_eq_g _ _ Base.Z_FINISH (or_intror eq_refl)).
  unfold rt_tail_final_g. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; discriminate.
Qed.

Lemma rt_hw_rp : forall t, rp t -> fr t (RtDeflate14.dst_highwater t) /\ rp (RtDeflate14.dst_highwater t).
Proof.
  intros t Hr. unfold RtDeflate14.dst_highwater.
  destruct (Z.ltb_spec (RtDeflate14.ls_highwater (RtDeflate14.d_ls t)) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)))
    as [L|L];
    [|split; [apply fr_refl | exact Hr]].
  destruct Hr as (Ch & I & H & S0). destruct Ch as (Cm & C0 & C1).
  split; [unfold fr; cbn; repeat split|].
  unfold rp, chain_m. cbn [RtDeflate14.d_cfg RtDeflate14.d_ls RtDeflate14.d_ts RtDeflate14.setD_ls
    RtDeflate14.setL_highwater RtDeflate14.ls_insert RtDeflate14.ls_strstart
                           RtDeflate14.ls_highwater RtDeflate14.ls_windowsize].
  split; [|split; [exact I|split; [lia|exact S0]]].
  split; [exact Cm|]. split.
  - intros E. apply (chain_ok_ext _ (RtDeflate14.d_ls t)); [exact (C0 E) | reflexivity | reflexivity | cbn; lia].
  - intros E. apply (chain_ok_ext _ (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) +
    Chunk.dg_w_size (RtDeflate14.d_cfg t))
                                       (RtDeflate14.d_ls t))); [exact (C1 E) | reflexivity | reflexivity | cbn; lia].
Qed.
