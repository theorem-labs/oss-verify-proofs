(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MLazy2 — group M: pair D15, the insert loop after a match
    ([m_dsi]).

    S5's [deflate_slow_insert] against RT's [ds_insert]: both count down in
    [prev_length] (the bug-for-bug counter of [deflate.c:1983-1987]) and
    insert at each new [strstart] up to [max_insert]; S5's fuel is the
    counter, RT's the counter + 1.  [m_dsi] relates them and gives RT's
    frame ([dsi_frame]: [strstart] up by the counter, [prev_length] 0,
    every other read field kept). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MLm2
  Core.Bridge.DMatch.MLm3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma m_s5_dsi_S : forall f s mi,
  ubsan_halts.Z.DeflateBlk.deflate_slow_insert (S f) s mi
  = let s1 := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1) in
    let s2 := if Z.leb (ubsan_halts.Z.DeflateState.ds_strstart s1) mi then fst
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s1
      (ubsan_halts.Z.DeflateState.ds_strstart s1)) else s1 in
    let s3 := ubsan_halts.Z.DeflateState.set_prev_length s2 (ubsan_halts.Z.DeflateState.ds_prev_length s2 - 1) in
    if negb (Z.eqb (ubsan_halts.Z.DeflateState.ds_prev_length s3) 0) then ubsan_halts.Z.DeflateBlk.deflate_slow_insert f
      s3 mi else s3.
Proof. intros f s mi. reflexivity. Qed.

(** The RT fields one conditional insert leaves alone. *)
Definition cin_frame (l l' : RtDeflate14.LSt) : Prop :=
  RtDeflate14.ls_window l' = RtDeflate14.ls_window l /\ RtDeflate14.ls_strstart l' = RtDeflate14.ls_strstart l
  /\ RtDeflate14.ls_lookahead l' = RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_matchlen l' = RtDeflate14.ls_matchlen l
  /\ RtDeflate14.ls_prevlen l' = RtDeflate14.ls_prevlen l /\ RtDeflate14.ls_matchstart l' = RtDeflate14.ls_matchstart l
  /\ RtDeflate14.ls_prevmatch l' = RtDeflate14.ls_prevmatch l /\ RtDeflate14.ls_matchavail l' =
    RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_blockstart l' = RtDeflate14.ls_blockstart l /\ RtDeflate14.ls_insert l' = RtDeflate14.ls_insert l
  /\ RtDeflate14.ls_highwater l' = RtDeflate14.ls_highwater l /\ RtDeflate14.ls_windowsize l' =
    RtDeflate14.ls_windowsize l.

(** One conditional insert at [str] (S5's [if strstart <= max_insert]). *)
(** One conditional insert at [str] (S5's [if strstart <= max_insert]). *)
Lemma m_cond_insert_g : forall gw gm s T l str mi,
  lz_rel s (RtDeflate14.setD_ls l T) -> s5_geom_g gw gm s -> cfg_facts_g gw gm (RtDeflate14.d_cfg T) ->
    RtDeflate14.ls_windowsize l = (2 * 2 ^ gw) ->
  0 <= str -> mi + 2 < (2 * 2 ^ gw) ->
  let s2 := if Z.leb str mi then fst
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s str) else s in
  let l2 := if Z.leb str mi then snd (RtDeflate14.insert_string (RtDeflate14.d_cfg T) str l) else l in
  lz_rel s2 (RtDeflate14.setD_ls l2 T) /\ nonlz_view s2 = nonlz_view s /\ cin_frame l l2.
Proof.
  intros gw gm s T l str mi Hl Hg Hc Hws Hs0 Hmi s2 l2. subst s2 l2.
  destruct (Z.leb_spec str mi) as [Le|Gt].
  - destruct ((m_insert_string_g gw gm) s (RtDeflate14.setD_ls l T) str Hl Hg Hc Hws Hs0 ltac:(lia)) as (_ & I2 & I3).
    cbn [RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.setD_ls] in I2, I3. rewrite rt_setD_ls_ls in I2.
    destruct ((rt_ins_facts_g gw gm) (RtDeflate14.d_cfg T) str l ltac:(destruct (cfg_geom _ _ _ Hc); lia)
      ((cfg_hash_mask _ _) _ Hc) ((cfg_w_mask _ _) _ Hc))
      as (_ & _ & _ & _ & Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
    split; [exact I2|]. split; [exact I3|].
    unfold cin_frame. repeat split; assumption.
  - split; [exact Hl|]. split; [reflexivity|].
    unfold cin_frame. repeat split; reflexivity.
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

Lemma m_cond_insert : forall s T l str mi,
  lz_rel s (RtDeflate14.setD_ls l T) -> s5_geom s -> cfg_facts (RtDeflate14.d_cfg T) -> RtDeflate14.ls_windowsize l =
    65536 ->
  0 <= str -> mi + 2 < 65536 ->
  let s2 := if Z.leb str mi then fst
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s str) else s in
  let l2 := if Z.leb str mi then snd (RtDeflate14.insert_string (RtDeflate14.d_cfg T) str l) else l in
  lz_rel s2 (RtDeflate14.setD_ls l2 T) /\ nonlz_view s2 = nonlz_view s /\ cin_frame l l2.
Proof.
  intros. first [ eapply (m_cond_insert_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_cond_insert_g 15 8); via_g_close ].
Qed.

(** The RT fields [ds_insert] leaves alone, where it leaves [strstart], and
    its counter at 0. *)
Definition dsi_frame (l l' : RtDeflate14.LSt) (n : Z) : Prop :=
  RtDeflate14.ls_window l' = RtDeflate14.ls_window l /\ RtDeflate14.ls_strstart l' = RtDeflate14.ls_strstart l + n
  /\ RtDeflate14.ls_lookahead l' = RtDeflate14.ls_lookahead l /\ RtDeflate14.ls_matchlen l' = RtDeflate14.ls_matchlen l
  /\ RtDeflate14.ls_prevlen l' = 0 /\ RtDeflate14.ls_matchstart l' = RtDeflate14.ls_matchstart l
  /\ RtDeflate14.ls_prevmatch l' = RtDeflate14.ls_prevmatch l /\ RtDeflate14.ls_matchavail l' =
    RtDeflate14.ls_matchavail l
  /\ RtDeflate14.ls_blockstart l' = RtDeflate14.ls_blockstart l /\ RtDeflate14.ls_insert l' = RtDeflate14.ls_insert l
  /\ RtDeflate14.ls_highwater l' = RtDeflate14.ls_highwater l /\ RtDeflate14.ls_windowsize l' =
    RtDeflate14.ls_windowsize l.

Theorem m_dsi_g : forall gw gm f m s T l mi,
  lz_rel s (RtDeflate14.setD_ls l T) -> s5_geom_g gw gm s -> cfg_facts_g gw gm (RtDeflate14.d_cfg T) ->
  RtDeflate14.ls_windowsize l = (2 * 2 ^ gw) ->
  1 <= RtDeflate14.ls_prevlen l -> RtDeflate14.ls_prevlen l <= Z.of_nat f -> RtDeflate14.ls_prevlen l < Z.of_nat m ->
  0 <= RtDeflate14.ls_strstart l -> mi + 2 < (2 * 2 ^ gw) ->
  lz_rel (ubsan_halts.Z.DeflateBlk.deflate_slow_insert f s mi) (RtDeflate14.setD_ls (RtDeflate14.ds_insert m
    (RtDeflate14.d_cfg T) mi l) T)
  /\ nonlz_view (ubsan_halts.Z.DeflateBlk.deflate_slow_insert f s mi) = nonlz_view s
  /\ dsi_frame l (RtDeflate14.ds_insert m (RtDeflate14.d_cfg T) mi l) (RtDeflate14.ls_prevlen l).
Proof.
  induction f as [|f IH]; intros m s T l mi Hl Hg Hc Hws Hn1 Hnf Hnm Hss0 Hmi; [lia|].
  destruct m as [|m]; [lia|].
  rewrite m_s5_dsi_S. cbn [RtDeflate14.ds_insert]. cbv zeta.
  set (g := RtDeflate14.d_cfg T) in *.
  set (ss := RtDeflate14.ls_strstart l) in *.
  set (n := RtDeflate14.ls_prevlen l) in *.
  pose proof (lzr_ss _ _ Hl) as Ess. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Ess. fold ss in Ess.
  (* strstart + 1 *)
  assert (A1 : lz_rel (ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1))
    (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (ss + 1) l) T))
    by (apply lz_set_strstart; [exact Hl | rewrite Ess; reflexivity]).
  set (s1 := ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s + 1)) in *.
  assert (Ess1 : ubsan_halts.Z.DeflateState.ds_strstart s1 = ss + 1) by (subst s1; rewrite ds_strstart__set_strstart;
    lia).
  rewrite Ess1. rt_ls. fold ss.
  assert (Hg1 : s5_geom_g gw gm s1) by (subst s1; destruct Hg; constructor; assumption).
  set (L1 := RtDeflate14.setL_strstart (ss + 1) l) in *.
  (* the conditional insert *)
  destruct ((m_cond_insert_g gw gm) s1 T L1 (ss + 1) mi A1 Hg1 Hc ltac:(subst L1; rt_ls; exact Hws) ltac:(lia) Hmi)
    as (C1 & C2 & C3).
  cbv zeta in C1, C2, C3.
  fold g in C1, C3.
  set (s2 := if ss + 1 <=? mi then fst
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateLz.insert_string s1 (ss + 1)) else
    s1) in *.
  set (l2 := if ss + 1 <=? mi then snd (RtDeflate14.insert_string g (ss + 1) L1) else L1) in *.
  destruct C3 as (Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
  subst L1. rt_ls.
  cbn [RtDeflate14.setL_strstart RtDeflate14.ls_window RtDeflate14.ls_strstart RtDeflate14.ls_lookahead
    RtDeflate14.ls_matchlen RtDeflate14.ls_prevlen
       RtDeflate14.ls_matchstart RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail RtDeflate14.ls_blockstart
         RtDeflate14.ls_insert RtDeflate14.ls_highwater
       RtDeflate14.ls_windowsize] in Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
  fold ss n in Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
  (* prev_length - 1 *)
  pose proof (lzr_pl _ _ C1) as Epl2. cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Epl2.
  assert (A3 : lz_rel (ubsan_halts.Z.DeflateState.set_prev_length s2 (ubsan_halts.Z.DeflateState.ds_prev_length s2 - 1))
                      (RtDeflate14.setD_ls (RtDeflate14.setL_prevlen (n - 1) l2) T))
    by (apply lz_set_prev_length; [exact C1 | rewrite Epl2, Kpl; reflexivity]).
  set (s3 := ubsan_halts.Z.DeflateState.set_prev_length s2 (ubsan_halts.Z.DeflateState.ds_prev_length s2 - 1)) in *.
  assert (Epl3 : ubsan_halts.Z.DeflateState.ds_prev_length s3 = n - 1)
    by (subst s3; rewrite ds_prev_length__set_prev_length, Epl2, Kpl; reflexivity).
  rewrite Epl3. rewrite Kpl.
  assert (Hv3 : nonlz_view s3 = nonlz_view s)
    by (transitivity (nonlz_view s2); [reflexivity|]; rewrite C2; reflexivity).
  destruct (Z.eqb_spec (n - 1) 0) as [E0|E0]; cbn [negb].
  - split; [exact A3|]. split; [exact Hv3|].
    unfold dsi_frame. rt_ls. rewrite Kw, Kss, Kla, Kml, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
  - assert (Hg3 : s5_geom_g gw gm s3) by (exact ((m_geom_nonlz_g gw gm) s s3 Hv3 Hg)).
    destruct (IH m s3 T (RtDeflate14.setL_prevlen (n - 1) l2) mi A3 Hg3 Hc ltac:(rt_ls; rewrite Kws; exact Hws)
                ltac:(rt_ls; lia) ltac:(rt_ls; lia) ltac:(rt_ls; lia) ltac:(rt_ls; rewrite Kss; lia) Hmi)
      as (R1 & R2 & R3).
    fold g in R1, R3.
    split; [exact R1|]. split; [rewrite R2; exact Hv3|].
    destruct R3 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
    rt_ls. unfold dsi_frame.
    rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12. rt_ls.
    rewrite Kw, Kss, Kla, Kml, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
Qed.
Theorem m_dsi : forall f m s T l mi,
  lz_rel s (RtDeflate14.setD_ls l T) -> s5_geom s -> cfg_facts (RtDeflate14.d_cfg T) ->
  RtDeflate14.ls_windowsize l = 65536 ->
  1 <= RtDeflate14.ls_prevlen l -> RtDeflate14.ls_prevlen l <= Z.of_nat f -> RtDeflate14.ls_prevlen l < Z.of_nat m ->
  0 <= RtDeflate14.ls_strstart l -> mi + 2 < 65536 ->
  lz_rel (ubsan_halts.Z.DeflateBlk.deflate_slow_insert f s mi) (RtDeflate14.setD_ls (RtDeflate14.ds_insert m
    (RtDeflate14.d_cfg T) mi l) T)
  /\ nonlz_view (ubsan_halts.Z.DeflateBlk.deflate_slow_insert f s mi) = nonlz_view s
  /\ dsi_frame l (RtDeflate14.ds_insert m (RtDeflate14.d_cfg T) mi l) (RtDeflate14.ls_prevlen l).
Proof.
  intros. first [ eapply (m_dsi_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (m_dsi_g 15 8); via_g_close ].
Qed.

(** RT's half alone (the loop facts, without S5). *)
(** RT's half alone (the loop facts, without S5). *)
Lemma rt_dsi_frame_g : forall gw gm m g mi l, 0 <= gm ->
  Chunk.dg_hash_mask g = (2 ^ (gm + 7) - 1) -> Chunk.dg_w_mask g = (2 ^ gw - 1) ->
  1 <= RtDeflate14.ls_prevlen l -> RtDeflate14.ls_prevlen l < Z.of_nat m ->
  dsi_frame l (RtDeflate14.ds_insert m g mi l) (RtDeflate14.ls_prevlen l).
Proof.
  induction m as [|m IH]; intros g mi l Hm0 Hhm Hwm Hn Hm; [lia|].
  cbn [RtDeflate14.ds_insert]. cbv zeta. rt_ls.
  set (L1 := RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l + 1) l).
  assert (C : cin_frame L1 (if RtDeflate14.ls_strstart l + 1 <=? mi
                            then snd (RtDeflate14.insert_string g (RtDeflate14.ls_strstart l + 1) L1) else L1)).
  { destruct (RtDeflate14.ls_strstart l + 1 <=? mi); [|unfold cin_frame; repeat split; reflexivity].
    destruct ((rt_ins_facts_g gw gm) g (RtDeflate14.ls_strstart l + 1) L1 Hm0 Hhm Hwm)
      as (_ & _ & _ & _ & Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
    unfold cin_frame. repeat split; assumption. }
  set (l2 := if RtDeflate14.ls_strstart l + 1 <=? mi then snd (RtDeflate14.insert_string g (RtDeflate14.ls_strstart l +
    1) L1) else L1) in *.
  destruct C as (Kw & Kss & Kla & Kml & Kpl & Kms & Kpm & Kma & Kbs & Kins & Khw & Kws).
  subst L1. rt_ls.
  cbn [RtDeflate14.setL_strstart RtDeflate14.ls_window RtDeflate14.ls_strstart RtDeflate14.ls_lookahead
    RtDeflate14.ls_matchlen RtDeflate14.ls_prevlen
       RtDeflate14.ls_matchstart RtDeflate14.ls_prevmatch RtDeflate14.ls_matchavail RtDeflate14.ls_blockstart
         RtDeflate14.ls_insert RtDeflate14.ls_highwater
       RtDeflate14.ls_windowsize] in Kw, Kss, Kla, Kml, Kpl, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
  rewrite Kpl.
  destruct (Z.eqb_spec (RtDeflate14.ls_prevlen l - 1) 0) as [E0|E0].
  - unfold dsi_frame. rt_ls. rewrite Kw, Kss, Kla, Kml, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
  - destruct (IH g mi (RtDeflate14.setL_prevlen (RtDeflate14.ls_prevlen l - 1) l2) Hm0 Hhm Hwm ltac:(rt_ls; lia)
    ltac:(rt_ls; lia))
      as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
    unfold dsi_frame. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12. rt_ls.
    rewrite Kw, Kss, Kla, Kml, Kms, Kpm, Kma, Kbs, Kins, Khw, Kws.
    repeat (split; [reflexivity || lia|]). reflexivity.
Qed.
Lemma rt_dsi_frame : forall m g mi l,
  Chunk.dg_hash_mask g = 32767 -> Chunk.dg_w_mask g = 32767 ->
  1 <= RtDeflate14.ls_prevlen l -> RtDeflate14.ls_prevlen l < Z.of_nat m ->
  dsi_frame l (RtDeflate14.ds_insert m g mi l) (RtDeflate14.ls_prevlen l).
Proof.
  intros. first [ eapply (rt_dsi_frame_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_dsi_frame_g 15 8); via_g_close ].
Qed.
