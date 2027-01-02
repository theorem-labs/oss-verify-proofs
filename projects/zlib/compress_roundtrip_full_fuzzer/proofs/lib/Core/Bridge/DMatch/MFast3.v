(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast3 — group M: pair D14, the RT-side facts of a trip and the
    insert loop after a match.

    - [rt_lm_facts]: RT's [longest_match] reports a length in
      [[0, lookahead]] and a start that is either the old [match_start] or a
      chain position in [[1, strstart)].
    - [rt_df_l1_facts]: RT's window state after the insert and the search
      ([df_l1]), field by field.
    - [m_dfi]: S5's [deflate_fast_insert] (counter in [match_length], fuel
      exactly that) against RT's [df_insert] (counter [n], fuel [n + 1],
      [match_length] untouched).  Inside the loop S5's [match_length] is
      RT's counter, so the relation is taken against RT's state with
      [match_length := n]; both end with it at 0. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast2
  Core.Bridge.DMatch.MChainW.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  RT's longest_match: range of its answers                              *)
(* ------------------------------------------------------------------------- *)

(** J2-G2 batch: the walk stays on the reachable slots [WS] ([MChainW.pv_cl]); and a start that is still the
    old one comes with the old best length (no hit moved neither). *)
(** J2-G2 batch: the walk stays on the reachable slots [WS] ([MChainW.pv_cl]); and a start that is still the
    old one comes with the old best length (no hit moved neither). *)
Lemma rt_lm_loop_facts_g : forall gw f c st ms0 b0 (WS : Z -> Prop),
  0 <= RtDeflate14.x_limit c ->
  (forall q, WS q -> RtDeflate14.x_prev c q = 0 \/ (RtDeflate14.x_prev c q < RtDeflate14.x_scan c /\ WS (Z.land
    (RtDeflate14.x_prev c q) (2 ^ gw - 1)))) ->
  RtDeflate14.x_wmask c = (2 ^ gw - 1) ->
  1 <= RtDeflate14.m_cur st < RtDeflate14.x_scan c -> WS (Z.land (RtDeflate14.m_cur st) (2 ^ gw - 1)) ->
  (RtDeflate14.m_start st = ms0 /\ RtDeflate14.m_best st = b0) \/ (1 <= RtDeflate14.m_start st < RtDeflate14.x_scan c /\
    b0 <= RtDeflate14.m_best st) ->
  let r := RtDeflate14.lm_loop f c st in
  (RtDeflate14.m_start r = ms0 /\ RtDeflate14.m_best r = b0) \/ (1 <= RtDeflate14.m_start r < RtDeflate14.x_scan c /\ b0
    <= RtDeflate14.m_best r).
Proof.
  induction f as [|f IH]; intros c st ms0 b0 WS Hlim Hpv Hwm Hcur Hcw Hst r; subst r; cbn [RtDeflate14.lm_loop];
    [exact Hst|].
  assert (Hn : ((RtDeflate14.m_start (RtDeflate14.lm_next c st) = ms0 /\ RtDeflate14.m_best (RtDeflate14.lm_next c st) =
    b0)
                \/ (1 <= RtDeflate14.m_start (RtDeflate14.lm_next c st) < RtDeflate14.x_scan c /\ b0 <=
                  RtDeflate14.m_best (RtDeflate14.lm_next c st)))
               /\ RtDeflate14.m_cur (RtDeflate14.lm_next c st) = RtDeflate14.m_cur st).
  { unfold RtDeflate14.lm_next. destruct (RtDeflate14.lm_hit c st) eqn:Eh; cbn [RtDeflate14.m_start RtDeflate14.m_best
    RtDeflate14.m_cur].
    - unfold RtDeflate14.lm_hit in Eh. apply andb_prop in Eh as [_ Eh]. apply Z.ltb_lt in Eh.
      split; [right; split; [lia|]; destruct Hst as [[_ B]|[_ B]]; lia | reflexivity].
    - split; [exact Hst | reflexivity]. }
  destruct Hn as (N1 & N3).
  unfold RtDeflate14.lm_step. cbv zeta. rewrite Hwm.
  destruct (RtDeflate14.lm_hit c st && (RtDeflate14.x_nice c <=? RtDeflate14.lm_len c st)); [exact N1|].
  destruct (Hpv _ Hcw) as [P|[P W]].
  - rewrite P. destruct (Z.ltb_spec (RtDeflate14.x_limit c) 0); [lia|]. cbn [andb RtDeflate14.m_start
    RtDeflate14.m_best].
    exact N1.
  - destruct (Z.ltb_spec (RtDeflate14.x_limit c) (RtDeflate14.x_prev c (Z.land (RtDeflate14.m_cur st) (2 ^ gw - 1)))) as
    [Lt|Ge];
      cbn [andb].
    + destruct (negb (RtDeflate14.m_chain (RtDeflate14.lm_next c st) - 1 =? 0)).
      * apply (IH _ _ _ _ WS); cbn [RtDeflate14.m_cur RtDeflate14.m_start RtDeflate14.m_best]; try assumption. lia.
      * cbn [RtDeflate14.m_start RtDeflate14.m_best]. exact N1.
    + cbn [RtDeflate14.m_start RtDeflate14.m_best]. exact N1.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_lm_loop_facts : forall f c st ms0 b0 (WS : Z -> Prop),
  0 <= RtDeflate14.x_limit c ->
  (forall q, WS q -> RtDeflate14.x_prev c q = 0 \/ (RtDeflate14.x_prev c q < RtDeflate14.x_scan c /\ WS (Z.land
    (RtDeflate14.x_prev c q) 32767))) ->
  RtDeflate14.x_wmask c = 32767 ->
  1 <= RtDeflate14.m_cur st < RtDeflate14.x_scan c -> WS (Z.land (RtDeflate14.m_cur st) 32767) ->
  (RtDeflate14.m_start st = ms0 /\ RtDeflate14.m_best st = b0) \/ (1 <= RtDeflate14.m_start st < RtDeflate14.x_scan c /\
    b0 <= RtDeflate14.m_best st) ->
  let r := RtDeflate14.lm_loop f c st in
  (RtDeflate14.m_start r = ms0 /\ RtDeflate14.m_best r = b0) \/ (1 <= RtDeflate14.m_start r < RtDeflate14.x_scan c /\ b0
    <= RtDeflate14.m_best r).
Proof.
  intros. first [ eapply (rt_lm_loop_facts_g 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_lm_loop_facts_g 15); via_g_close ].
Qed.

Lemma rt_lm_facts_b_g : forall gw g l cm (WS : Z -> Prop),
  Chunk.dg_w_mask g = (2 ^ gw - 1) -> Chunk.dg_max_dist g = (2 ^ gw - 262) ->
  1 <= cm < RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_prevlen l <= 258 -> 0 <= RtDeflate14.ls_lookahead l ->
  (forall q, WS q -> RtDeflate14.ls_prev l q = 0 \/ (RtDeflate14.ls_prev l q < RtDeflate14.ls_strstart l /\ WS (Z.land
    (RtDeflate14.ls_prev l q) (2 ^ gw - 1)))) ->
  WS (Z.land cm (2 ^ gw - 1)) ->
  let r := RtDeflate14.longest_match g l cm in
  (0 <= fst r <= RtDeflate14.ls_lookahead l /\ fst r <= 258)
  /\ ((snd r = RtDeflate14.ls_matchstart l /\ fst r <= RtDeflate14.ls_prevlen l) \/ 1 <= snd r < RtDeflate14.ls_strstart
    l).
Proof.
  intros gw g l cm WS Hwm Hmd Hcm Hpl Hla Hpv Hcw r. subst r.
  pose proof (RtDeflate14.longest_match_le_MAX g l cm ltac:(change Chunk.MAX_MATCH with 258; lia)) as Hmax.
  change Chunk.MAX_MATCH with 258 in Hmax.
  assert (Hrest : 0 <= fst (RtDeflate14.longest_match g l cm) <= RtDeflate14.ls_lookahead l
                  /\ ((snd (RtDeflate14.longest_match g l cm) = RtDeflate14.ls_matchstart l
                       /\ fst (RtDeflate14.longest_match g l cm) <= RtDeflate14.ls_prevlen l)
                      \/ 1 <= snd (RtDeflate14.longest_match g l cm) < RtDeflate14.ls_strstart l)).
  { unfold RtDeflate14.longest_match. cbv zeta. rewrite Hmd, Hwm.
    match goal with |- context [RtDeflate14.lm_loop ?f ?c ?st] =>
      pose proof ((rt_lm_loop_facts_g gw) f c st (RtDeflate14.ls_matchstart l) (RtDeflate14.ls_prevlen l) WS) as RL;
      cbn [RtDeflate14.x_limit RtDeflate14.x_prev RtDeflate14.x_scan RtDeflate14.x_wmask RtDeflate14.m_cur
        RtDeflate14.m_start RtDeflate14.m_best] in RL;
      revert RL; destruct (RtDeflate14.lm_loop f c st) as [m1 m2 m3 m4 m5 m6]; intros RL
    end.
    cbn [RtDeflate14.m_start RtDeflate14.m_best fst snd] in RL |- *.
    assert (Hl0 : 0 <= (if (2 ^ gw - 262) <? RtDeflate14.ls_strstart l then RtDeflate14.ls_strstart l - (2 ^ gw - 262)
      else RtDeflate14.NIL))
      by (destruct (Z.ltb_spec (2 ^ gw - 262) (RtDeflate14.ls_strstart l)); unfold RtDeflate14.NIL; lia).
    specialize (RL Hl0 Hpv eq_refl Hcm Hcw (or_introl (conj eq_refl eq_refl))).
    destruct RL as [[R1 R2]|[R1 R2]];
      (match goal with |- context [if ?c then _ else _] => destruct c eqn:E end;
       [apply Z.leb_le in E | apply Z.leb_gt in E]);
      (split; [lia|]);
      [left; split; [exact R1 | lia] | left; split; [exact R1 | lia] | right; exact R1 | right; exact R1]. }
  destruct Hrest as [A C]. split; [split; [exact A | exact Hmax] | exact C].
Qed.
Lemma rt_lm_facts_b : forall g l cm (WS : Z -> Prop),
  Chunk.dg_w_mask g = 32767 -> Chunk.dg_max_dist g = 32506 ->
  1 <= cm < RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_prevlen l <= 258 -> 0 <= RtDeflate14.ls_lookahead l ->
  (forall q, WS q -> RtDeflate14.ls_prev l q = 0 \/ (RtDeflate14.ls_prev l q < RtDeflate14.ls_strstart l /\ WS (Z.land
    (RtDeflate14.ls_prev l q) 32767))) ->
  WS (Z.land cm 32767) ->
  let r := RtDeflate14.longest_match g l cm in
  (0 <= fst r <= RtDeflate14.ls_lookahead l /\ fst r <= 258)
  /\ ((snd r = RtDeflate14.ls_matchstart l /\ fst r <= RtDeflate14.ls_prevlen l) \/ 1 <= snd r < RtDeflate14.ls_strstart
    l).
Proof.
  intros. first [ eapply (rt_lm_facts_b_g 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_lm_facts_b_g 15); via_g_close ].
Qed.

Lemma rt_lm_facts_g : forall gw g l cm (WS : Z -> Prop),
  Chunk.dg_w_mask g = (2 ^ gw - 1) -> Chunk.dg_max_dist g = (2 ^ gw - 262) ->
  1 <= cm < RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_prevlen l <= 258 -> 0 <= RtDeflate14.ls_lookahead l ->
  (forall q, WS q -> RtDeflate14.ls_prev l q = 0 \/ (RtDeflate14.ls_prev l q < RtDeflate14.ls_strstart l /\ WS (Z.land
    (RtDeflate14.ls_prev l q) (2 ^ gw - 1)))) ->
  WS (Z.land cm (2 ^ gw - 1)) ->
  let r := RtDeflate14.longest_match g l cm in
  (0 <= fst r <= RtDeflate14.ls_lookahead l /\ fst r <= 258)
  /\ (snd r = RtDeflate14.ls_matchstart l \/ 1 <= snd r < RtDeflate14.ls_strstart l).
Proof.
  intros gw g l cm WS Hwm Hmd Hcm Hpl Hla Hpv Hcw r.
  destruct ((rt_lm_facts_b_g gw) g l cm WS Hwm Hmd Hcm Hpl Hla Hpv Hcw) as [A [[C _]|C]];
    split; [exact A | left; exact C | exact A | right; exact C].
Qed.
Lemma rt_lm_facts : forall g l cm (WS : Z -> Prop),
  Chunk.dg_w_mask g = 32767 -> Chunk.dg_max_dist g = 32506 ->
  1 <= cm < RtDeflate14.ls_strstart l -> 0 <= RtDeflate14.ls_prevlen l <= 258 -> 0 <= RtDeflate14.ls_lookahead l ->
  (forall q, WS q -> RtDeflate14.ls_prev l q = 0 \/ (RtDeflate14.ls_prev l q < RtDeflate14.ls_strstart l /\ WS (Z.land
    (RtDeflate14.ls_prev l q) 32767))) ->
  WS (Z.land cm 32767) ->
  let r := RtDeflate14.longest_match g l cm in
  (0 <= fst r <= RtDeflate14.ls_lookahead l /\ fst r <= 258)
  /\ (snd r = RtDeflate14.ls_matchstart l \/ 1 <= snd r < RtDeflate14.ls_strstart l).
Proof.
  intros. first [ eapply (rt_lm_facts_g 15); via_g_close
    | apply s5_geom_of_g; eapply (rt_lm_facts_g 15); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's window state after the insert and the search                     *)
(* ------------------------------------------------------------------------- *)

Lemma rt_df_l1_facts_g : forall gw gm p0,
  mt_inv_g gw gm p0 -> RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= (2 * 2 ^ gw) ->
  let l := RtDeflate14.d_ls p0 in
  let l1 := RiskIface.df_l1 p0 in
  RtDeflate14.ls_window l1 = RtDeflate14.ls_window l /\ RtDeflate14.ls_strstart l1 = RtDeflate14.ls_strstart l
  /\ RtDeflate14.ls_lookahead l1 = RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_blockstart l1 =
    RtDeflate14.ls_blockstart l
  /\ RtDeflate14.ls_highwater l1 = RtDeflate14.ls_highwater l /\ RtDeflate14.ls_matchavail l1 =
    RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_insert l1 = RtDeflate14.ls_insert l /\ RtDeflate14.ls_prevlen l1 = RtDeflate14.ls_prevlen l
  /\ RtDeflate14.ls_windowsize l1 = RtDeflate14.ls_windowsize l /\ RtDeflate14.ls_prevmatch l1 =
    RtDeflate14.ls_prevmatch l
  /\ (RtDeflate14.ls_matchlen l1 = RtDeflate14.ls_matchlen l \/ (0 <= RtDeflate14.ls_matchlen l1 <=
    RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_matchlen l1 <= 258))
  /\ (RtDeflate14.ls_matchstart l1 = RtDeflate14.ls_matchstart l \/ 1 <= RtDeflate14.ls_matchstart l1 <
    RtDeflate14.ls_strstart l).
Proof.
  intros gw gm p0 Hm Hroom l l1. subst l l1.
  pose proof ((m_cfg_facts_g gw gm) p0 Hm) as Hc. pose proof ((mtg_ms _ _) p0 Hm) as Hms.
  pose proof (RiskIface.mi_chain _ Hms) as Hch. pose proof (RiskIface.mi_look _ Hms) as Hla0.
  pose proof ((mtg_ml _ _) p0 Hm) as Hml.
  unfold RiskIface.df_l1. cbv zeta.
  destruct (Z.leb Chunk.MIN_MATCH (RtDeflate14.ls_lookahead (RtDeflate14.d_ls p0))).
  - destruct ((rt_ins_prev_ok_g gw gm) (RtDeflate14.d_cfg p0) (RtDeflate14.d_ls p0) Hc Hch) as (H0 & H1 & Hpv0).
    destruct ((rt_ins_facts_g gw gm) (RtDeflate14.d_cfg p0) (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0))
      (RtDeflate14.d_ls p0)
                ltac:(destruct (cfg_geom _ _ _ Hc); lia) ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc))
      as (_ & _ & _ & _ & Jw & Jss & Jla & Jml & Jpl & Jms & Jpm & Jma & Jbs & Jins & Jhw & Jws).
    set (r := RtDeflate14.insert_string (RtDeflate14.d_cfg p0) (RtDeflate14.ls_strstart (RtDeflate14.d_ls p0))
      (RtDeflate14.d_ls p0)) in *.
    destruct (negb (fst r =? RtDeflate14.NIL) && (RtDeflate14.ls_strstart (snd r) - fst r <=? Chunk.dg_max_dist
      (RtDeflate14.d_cfg p0))) eqn:EC.
    + apply andb_prop in EC as [EC1 _]. apply negb_true_iff, Z.eqb_neq in EC1. unfold RtDeflate14.NIL in EC1.
      destruct Hpv0 as [Hh0|(WS & Hpv7 & Hw7)]; [exfalso; exact (EC1 Hh0)|].
      destruct ((rt_lm_facts_g gw) (RtDeflate14.d_cfg p0) (snd r) (fst r) WS ((cfg_w_mask _ _) _ Hc) ((cfg_max_dist _ _)
        _ Hc))
        as [K1 K2]; rewrite ?Jss, ?Jpl, ?Jla; try lia.
      { intros q Hq. exact (proj2 (Hpv7 q Hq)). }
      { exact Hw7. }
      rt_ls. rewrite Jw, Jss, Jla, Jbs, Jhw, Jma, Jins, Jpl, Jws, Jpm.
      rewrite ?Jla, ?Jms, ?Jss in K1, K2 |- *.
      repeat (split; [reflexivity|]). split; [right; exact K1 | exact K2].
    + rewrite Jw, Jss, Jla, Jbs, Jhw, Jma, Jins, Jpl, Jws, Jpm, Jml, Jms.
      repeat (split; [reflexivity|]). split; left; reflexivity.
  - cbn [fst snd]. unfold RtDeflate14.NIL. cbn [Z.eqb negb andb].
    repeat (split; [reflexivity|]). split; left; reflexivity.
Qed.
Lemma rt_df_l1_facts : forall p0,
  mt_inv p0 -> RtDeflate14.ls_strstart (RtDeflate14.d_ls p0) + 262 <= 65536 ->
  let l := RtDeflate14.d_ls p0 in
  let l1 := RiskIface.df_l1 p0 in
  RtDeflate14.ls_window l1 = RtDeflate14.ls_window l /\ RtDeflate14.ls_strstart l1 = RtDeflate14.ls_strstart l
  /\ RtDeflate14.ls_lookahead l1 = RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_blockstart l1 =
    RtDeflate14.ls_blockstart l
  /\ RtDeflate14.ls_highwater l1 = RtDeflate14.ls_highwater l /\ RtDeflate14.ls_matchavail l1 =
    RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_insert l1 = RtDeflate14.ls_insert l /\ RtDeflate14.ls_prevlen l1 = RtDeflate14.ls_prevlen l
  /\ RtDeflate14.ls_windowsize l1 = RtDeflate14.ls_windowsize l /\ RtDeflate14.ls_prevmatch l1 =
    RtDeflate14.ls_prevmatch l
  /\ (RtDeflate14.ls_matchlen l1 = RtDeflate14.ls_matchlen l \/ (0 <= RtDeflate14.ls_matchlen l1 <=
    RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_matchlen l1 <= 258))
  /\ (RtDeflate14.ls_matchstart l1 = RtDeflate14.ls_matchstart l \/ 1 <= RtDeflate14.ls_matchstart l1 <
    RtDeflate14.ls_strstart l).
Proof.
  intros. first [ eapply (rt_df_l1_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_df_l1_facts_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The insert loop after a match                                         *)
(* ------------------------------------------------------------------------- *)

Lemma m_s5_dfi_S : forall f s,
  ubsan_halts.Z.DeflateBlk.deflate_fast_insert (S f) s
  = let s1 := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
    let s2 := fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s1
      (ubsan_halts.Z.DeflateState.ds_strstart s1)) in
    let s3 := ubsan_halts.Z.DeflateState.set_match_length s2 (ubsan_halts.Z.DeflateState.ds_match_length s2 - 1) in
    if negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_match_length s3) 0) then ubsan_halts.Z.DeflateBlk.deflate_fast_insert
      f s3 else s3.
Proof. intros f s. cbn [ubsan_halts.Z.DeflateBlk.deflate_fast_insert]. cbv zeta. destruct
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string _ _). reflexivity.
  Qed.

(** The RT fields [df_insert] leaves alone, and where it leaves [strstart]. *)
Definition dfi_frame (l l' : RtDeflate14.LSt) (n : Z) : Prop :=
  RtDeflate14.ls_window l' = RtDeflate14.ls_window l /\ RtDeflate14.ls_strstart l' = RtDeflate14.ls_strstart l + n
  /\ RtDeflate14.ls_lookahead l' = RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_matchlen l' = RtDeflate14.ls_matchlen l
  /\ RtDeflate14.ls_prevlen l' = RtDeflate14.ls_prevlen l /\ RtDeflate14.ls_matchstart l' = RtDeflate14.ls_matchstart l
  /\ RtDeflate14.ls_prevmatch l' = RtDeflate14.ls_prevmatch l /\ RtDeflate14.ls_matchavail l' =
    RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_blockstart l' = RtDeflate14.ls_blockstart l /\ RtDeflate14.ls_insert l' = RtDeflate14.ls_insert l
  /\ RtDeflate14.ls_highwater l' = RtDeflate14.ls_highwater l /\ RtDeflate14.ls_windowsize l' =
    RtDeflate14.ls_windowsize l.

Theorem m_dfi_g : forall gw gm f m s T l n,
  lz_rel s (RtDeflate14.setD_ls (RtDeflate14.setL_matchlen n l) T) -> s5_geom_g gw gm s -> cfg_facts_g gw gm
    (RtDeflate14.d_cfg T) ->
  RtDeflate14.ls_windowsize l = (2 * 2 ^ gw) ->
  1 <= n -> n <= Z.of_nat f -> n < Z.of_nat m ->
  0 <= RtDeflate14.ls_strstart l -> RtDeflate14.ls_strstart l + n + 2 < (2 * 2 ^ gw) ->
  lz_rel (ubsan_halts.Z.DeflateBlk.deflate_fast_insert f s)
         (RtDeflate14.setD_ls (RtDeflate14.setL_matchlen 0 (RtDeflate14.df_insert m (RtDeflate14.d_cfg T) n l)) T)
  /\ nonlz_view (ubsan_halts.Z.DeflateBlk.deflate_fast_insert f s) = nonlz_view s
  /\ dfi_frame l (RtDeflate14.df_insert m (RtDeflate14.d_cfg T) n l) n.
Proof.
  induction f as [|f IH]; intros m s T l n Hl Hg Hc Hws Hn1 Hnf Hnm Hss0 Hss1; [lia|].
  destruct m as [|m]; [lia|].
  rewrite m_s5_dfi_S. cbn [RtDeflate14.df_insert]. cbv zeta.
  set (g := RtDeflate14.d_cfg T) in *.
  set (ss := RtDeflate14.ls_strstart l) in *.
  pose proof (lzr_ss _ _ Hl) as Ess. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_matchlen
    RtDeflate14.ls_strstart] in Ess. fold ss in Ess.
  (* strstart + 1 *)
  assert (A1 : lz_rel (ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1))
                      (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (ss + 1) (RtDeflate14.setL_matchlen n l)) T))
    by (apply lz_set_strstart; [exact Hl | rewrite Ess; reflexivity]).
  set (s1 := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1)) in *.
  assert (Ess1 : ubsan_halts.Z.DeflateState.ds_strstart s1 = ss + 1) by (subst s1; rewrite ds_strstart__set_strstart;
    lia).
  rewrite Ess1.
  assert (Hg1 : s5_geom_g gw gm s1) by (subst s1; destruct Hg; constructor; assumption).
  set (L1 := RtDeflate14.setL_strstart (ss + 1) (RtDeflate14.setL_matchlen n l)).
  (* the insert at strstart + 1 *)
  destruct ((m_insert_string_g gw gm) s1 (RtDeflate14.setD_ls L1 T) (ss + 1) A1 Hg1 Hc ltac:(subst L1; rt_ls; exact Hws)
              ltac:(lia) ltac:(lia)) as (_ & I2 & I3).
  cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls] in I2. rewrite rt_setD_ls_ls in I2. fold g in I2.
  set (s2 := fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s1 (ss
    + 1))) in *.
  pose proof (lzr_ml _ _ I2) as Eml2. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Eml2.
  destruct ((rt_ins_facts_g gw gm) g (ss + 1) L1 ltac:(destruct (cfg_geom _ _ _ Hc); lia) ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc))
    as (_ & _ & _ & _ & Jw & Jss & Jla & Jml & Jpl & Jms & Jpm & Jma & Jbs & Jins & Jhw & Jws).
  rewrite Jml in Eml2. subst L1. cbn [RtDeflate14.setL_strstart RtDeflate14.setL_matchlen RtDeflate14.ls_matchlen] in
    Eml2.
  (* match_length - 1 *)
  set (l2 := snd (RtDeflate14.insert_string g (RtDeflate14.ls_strstart (RtDeflate14.setL_strstart (ss + 1) l))
    (RtDeflate14.setL_strstart (ss + 1) l))).
  assert (A3 : lz_rel (ubsan_halts.Z.DeflateState.set_match_length s2 (ubsan_halts.Z.DeflateState.ds_match_length s2 -
    1))
                      (RtDeflate14.setD_ls (RtDeflate14.setL_matchlen (n - 1) l2) T)).
  { pose proof (lz_set_match_length s2 T _ (ubsan_halts.Z.DeflateState.ds_match_length s2 - 1) (n - 1) I2 ltac:(rewrite
    Eml2; reflexivity))
      as H. exact H. }
  set (s3 := ubsan_halts.Z.DeflateState.set_match_length s2 (ubsan_halts.Z.DeflateState.ds_match_length s2 - 1)) in *.
  assert (Eml3 : ubsan_halts.Z.DeflateState.ds_match_length s3 = n - 1) by (subst s3; rewrite
    ds_match_length__set_match_length; lia).
  rewrite Eml3.
  assert (Hv3 : nonlz_view s3 = nonlz_view s)
    by (transitivity (nonlz_view s2); [reflexivity|]; transitivity (nonlz_view s1); [exact I3 | reflexivity]).
  (* RT fields of l2 *)
  destruct ((rt_ins_facts_g gw gm) g (ss + 1) (RtDeflate14.setL_strstart (ss + 1) l) ltac:(destruct (cfg_geom _ _ _ Hc);
    lia) ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc))
    as (_ & _ & _ & _ & Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
  cbn [RtDeflate14.setL_strstart RtDeflate14.ls_window RtDeflate14.ls_strstart RtDeflate14.ls_lookahead
    RtDeflate14.ls_matchlen RtDeflate14.ls_prevlen
       RtDeflate14.ls_matchstart RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail RtDeflate14.ls_blockstart
         RtDeflate14.ls_insert RtDeflate14.ls_highwater
       RtDeflate14.ls_windowsize] in Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
  change (snd (RtDeflate14.insert_string g (ss + 1) (RtDeflate14.setL_strstart (ss + 1) l))) with l2 in *.
  rt_ls. fold ss. fold l2.
  destruct (Z.eqb_spec (n - 1) 0) as [E0|E0]; cbn [negb].
  - rewrite E0 in A3. split; [exact A3|]. split; [exact Hv3|].
    unfold dfi_frame. rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
  - assert (Hg3 : s5_geom_g gw gm s3) by (exact ((m_geom_nonlz_g gw gm) s s3 Hv3 Hg)).
    destruct (IH m s3 T l2 (n - 1) A3 Hg3 Hc ltac:(rewrite Kws; exact Hws) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(rewrite Kss; lia) ltac:(rewrite Kss; lia)) as (R1 & R2 & R3).
    fold g in R1, R3.
    split; [exact R1|]. split; [rewrite R2; exact Hv3|].
    destruct R3 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
    unfold dfi_frame. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12.
    rewrite Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
Qed.
Theorem m_dfi : forall f m s T l n,
  lz_rel s (RtDeflate14.setD_ls (RtDeflate14.setL_matchlen n l) T) -> s5_geom s -> cfg_facts (RtDeflate14.d_cfg T) ->
  RtDeflate14.ls_windowsize l = 65536 ->
  1 <= n -> n <= Z.of_nat f -> n < Z.of_nat m ->
  0 <= RtDeflate14.ls_strstart l -> RtDeflate14.ls_strstart l + n + 2 < 65536 ->
  lz_rel (ubsan_halts.Z.DeflateBlk.deflate_fast_insert f s)
         (RtDeflate14.setD_ls (RtDeflate14.setL_matchlen 0 (RtDeflate14.df_insert m (RtDeflate14.d_cfg T) n l)) T)
  /\ nonlz_view (ubsan_halts.Z.DeflateBlk.deflate_fast_insert f s) = nonlz_view s
  /\ dfi_frame l (RtDeflate14.df_insert m (RtDeflate14.d_cfg T) n l) n.
Proof.
  intros. first [ eapply (m_dfi_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_dfi_g 15 8); via_g_close ].
Qed.
